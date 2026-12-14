-- Prove2me | solution 1 for PauliPureTomo.lemma_24
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T23:59:50.895024+00:00
-- url     : https://prove2.me/submissions/bc026ca3-0bd9-481f-a7ee-42318aee6218

import Mathlib
import Definitions.hex_ad.hex_af.Def_PauliPureTomo_levelOf
open PauliPureTomo
set_option autoImplicit false
noncomputable section
namespace RadTail

theorem weight_nonneg {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (b : Bool) :
    0 ≤ radWeight x b := by
  rcases hx with ⟨hx₀, hx₁⟩
  cases b <;> norm_num [radWeight, sgn] <;> linarith

theorem prod_nonneg {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {m : ℕ} (y : Fin m → Bool) :
    0 ≤ ∏ a, radWeight x (y a) :=
  Finset.prod_nonneg fun _ _ => weight_nonneg hx _

theorem weight_sum (x : ℝ) : ∑ b, radWeight x b = 1 := by
  norm_num [Fintype.sum_bool, radWeight, sgn]
  ring

theorem total (x : ℝ) (m : ℕ) :
    (∑ y : Fin m → Bool, ∏ a, radWeight x (y a)) = 1 := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin m => Bool) (fun _ b => radWeight x b)]
  simp only [weight_sum, Finset.prod_const_one]

theorem inter {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (m : ℕ) (P Q : (ℕ → Bool) → Prop) :
    radProb x m P + radProb x m Q - 1 ≤ radProb x m (fun y => P y ∧ Q y) := by
  classical
  unfold radProb
  rw [sub_le_iff_le_add]
  conv_rhs => rhs; rw [← total x m]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have hp := prod_nonneg hx y
  by_cases hP : P (extendStream y) <;> by_cases hQ : Q (extendStream y) <;>
    simp [hP, hQ, hp]

private theorem exp_one {x t : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (ht : |t| ≤ 1 / 2) :
    (∑ b, radWeight x b * Real.exp (t * (sgn b - x))) ≤ Real.exp (t ^ 2) := by
  have h : ∀ b, |t * (sgn b - x)| ≤ 1 := by
    intro b
    have hb : |sgn b - x| ≤ 2 := by
      rcases hx with ⟨hx₀, hx₁⟩
      cases b <;> norm_num [sgn, abs_le] <;> constructor <;> linarith
    rw [abs_mul]
    exact (mul_le_mul ht hb (abs_nonneg _) (by norm_num)).trans (by norm_num)
  calc
    _ ≤ ∑ b, radWeight x b * (1 + t * (sgn b - x) + (t * (sgn b - x)) ^ 2) := by
      refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg hx b)
      linarith only [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le (h b))).2]
    _ = 1 + t ^ 2 - (t * x) ^ 2 := by
      norm_num [Fintype.sum_bool, radWeight, sgn]
      ring
    _ ≤ _ := by linarith only [sq_nonneg (t * x), Real.add_one_le_exp (t ^ 2)]

private theorem exp_set {x t : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (ht : |t| ≤ 1 / 2)
    {m : ℕ} (s : Finset (Fin m)) :
    (∑ y : Fin m → Bool, (∏ a, radWeight x (y a)) *
      Real.exp (t * ∑ a ∈ s, (sgn (y a) - x))) ≤ Real.exp ((s.card : ℝ) * t ^ 2) := by
  let f (a : Fin m) (b : Bool) := radWeight x b *
    (if a ∈ s then Real.exp (t * (sgn b - x)) else 1)
  calc
    _ = ∑ y : Fin m → Bool, ∏ a, f a (y a) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [f]
      rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter,
        Finset.mul_sum, Real.exp_sum]
    _ = ∏ a, ∑ b, f a b := (Fintype.prod_sum (κ := fun _ : Fin m => Bool) f).symm
    _ = ∏ a ∈ s, ∑ b, f a b := by
      refine (Finset.prod_subset (Finset.subset_univ _) ?_).symm
      intro a _ ha
      simp only [f, if_neg ha, mul_one, weight_sum]
    _ ≤ ∏ _a ∈ s, Real.exp (t ^ 2) := by
      refine Finset.prod_le_prod (fun a _ => Finset.sum_nonneg fun b _ => ?_) ?_
      · unfold f
        exact mul_nonneg (weight_nonneg hx _) (by split <;> positivity)
      · intro a ha
        simpa only [f, if_pos ha] using exp_one hx ht
    _ = _ := by rw [Finset.prod_const, Real.exp_nat_mul]

private theorem exp_block {x t : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (ht : |t| ≤ 1 / 2)
    {m start n : ℕ} (hfit : start + n ≤ m) (hn : 0 < n) :
    (∑ y : Fin m → Bool, (∏ a, radWeight x (y a)) *
      Real.exp (t * ((blockMean (extendStream y) start n - x) * n))) ≤
        Real.exp ((n : ℝ) * t ^ 2) := by
  let e : Fin n ↪ Fin m := {
    toFun := fun i => ⟨start + i.val, by omega⟩
    inj' := by
      intro i j hij
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hij)) }
  let s := Finset.univ.map e
  have hc : s.card = n := by simp [s]
  have hs (y : Fin m → Bool) :
      (∑ a ∈ s, (sgn (y a) - x)) = (blockMean (extendStream y) start n - x) * n := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hc, nsmul_eq_mul, sub_mul, blockMean,
      div_mul_cancel₀ _ (by positivity : (n : ℝ) ≠ 0), mul_comm x]
    rw [← Fin.sum_univ_eq_sum_range (fun a => sgn (extendStream y (start + a))) n]
    unfold s
    rw [Finset.sum_map]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [extendStream, dif_pos (by omega : start + a.val < m)]
    rfl
  have h := exp_set hx ht s
  simp_rw [hs, hc] at h
  exact h

private theorem exp_cover {z t : ℝ} (n : ℕ) (ht : 0 ≤ t) (hz : 2 * t < z) :
    1 ≤ Real.exp (-2 * n * t ^ 2) * Real.exp (t * (z * n)) := by
  rw [← Real.exp_add, Real.one_le_exp_iff]
  nlinarith only [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hz.le)) (Nat.cast_nonneg (α := ℝ) n)]

private theorem block_raw {x t : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 2)
    {m start n : ℕ} (hfit : start + n ≤ m) (hn : 0 < n) :
    1 - 2 * Real.exp (-(n : ℝ) * t ^ 2) ≤
      radProb x m (fun y => |blockMean y start n - x| ≤ 2 * t) := by
  classical
  let w (y : Fin m → Bool) := ∏ a, radWeight x (y a)
  let Z (y : Fin m → Bool) := blockMean (extendStream y) start n - x
  let f (u : ℝ) (y : Fin m → Bool) := Real.exp (-2 * n * t ^ 2) *
    Real.exp (u * (Z y * n))
  have hf (u : ℝ) (hu : |u| = t) :
      (∑ y, w y * f u y) ≤ Real.exp (-(n : ℝ) * t ^ 2) := by
    have h := exp_block hx (hu.le.trans ht') hfit hn
    calc
      _ = Real.exp (-2 * n * t ^ 2) * ∑ y, w y * Real.exp (u * (Z y * n)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _
      _ ≤ Real.exp (-2 * n * t ^ 2) * Real.exp ((n : ℝ) * u ^ 2) :=
        mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
      _ = _ := by
        rw [← Real.exp_add, ← sq_abs u, hu]
        congr 1
        ring
  rw [sub_le_iff_le_add, two_mul (Real.exp _), ← add_assoc]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (hf t (abs_of_nonneg ht)))
    (hf (-t) (by rw [abs_neg, abs_of_nonneg ht])))
  unfold radProb
  conv_lhs => rw [← total x m]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have hp : 0 ≤ w y := prod_nonneg hx y
  change w y ≤ w y * (if |Z y| ≤ 2 * t then 1 else 0) + w y * f t y + w y * f (-t) y
  rw [← mul_add, ← mul_add]
  apply le_mul_of_one_le_right hp
  have hpos (u : ℝ) : 0 ≤ f u y := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  split
  · linarith only [hpos t, hpos (-t)]
  next hz =>
    rcases lt_abs.mp (lt_of_not_ge hz) with h | h
    · have h₁ : 1 ≤ f t y := exp_cover n ht h
      linarith only [h₁, hpos (-t)]
    · have h₂ : 1 ≤ f (-t) y := by
        unfold f
        simpa only [neg_mul, mul_neg] using exp_cover n ht h
      linarith only [h₂, hpos t]

theorem block (K : ℕ) (hK : 1000000 ≤ K) (α : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) (m start j : ℕ)
    (hfit : start + 4 ^ j * baseN0 K α ≤ m) :
    1 - 2 * α ^ 4 ≤ radProb x m (fun y =>
      |blockMean y start (4 ^ j * baseN0 K α) - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ j) := by
  let t := 0.025 * ((1 : ℝ) / 2) ^ j
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 / 2 := by
    unfold t
    linarith only [pow_le_one₀ (n := j) (by norm_num : 0 ≤ (1 : ℝ) / 2) (by norm_num)]
  have hl : 0 < Real.log (1 / α) := Real.log_pos (one_lt_one_div hα hα1)
  have hb : 0 < baseN0 K α := Nat.mul_pos (by omega) (Nat.ceil_pos.mpr hl)
  have hn : 0 < 4 ^ j * baseN0 K α := by positivity
  have he : 0.05 * ((1 : ℝ) / 2) ^ j = 2 * t := by unfold t; ring
  rw [he]
  refine le_trans ?_ (block_raw hx ht ht' hfit hn)
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)) _
  have htj : (4 : ℝ) ^ j * t ^ 2 = 0.025 ^ 2 := by
    unfold t
    rw [mul_pow, mul_left_comm, ← pow_mul, mul_comm j 2, pow_mul, ← mul_pow]
    norm_num
  have hlb : 1000000 * Real.log (1 / α) ≤ (baseN0 K α : ℝ) := by
    unfold baseN0
    rw [Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast hK) (Nat.le_ceil _) hl.le (Nat.cast_nonneg _)
  have halpha : Real.log (1 / α) = -Real.log α := by rw [one_div, Real.log_inv]
  rw [← Real.exp_log (pow_pos hα 4), Real.exp_le_exp, Real.log_pow, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, neg_mul, mul_right_comm, htj]
  norm_num
  linarith only [hlb, hl, halpha]

end RadTail

namespace P19

lemma mono {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (m : ℕ)
    {P Q : (ℕ → Bool) → Prop} (h : ∀ y, P y → Q y) : radProb x m P ≤ radProb x m Q := by
  classical
  unfold radProb
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ ?_
  · split_ifs with hP hQ hQ
    · exact le_rfl
    · exact (hQ (h _ hP)).elim
    · exact zero_le_one
    · exact le_rfl
  · exact RadTail.prod_nonneg hx y

-- At a positive selected level, the preceding test has failed.
lemma upper {x z : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (j : ℕ)
    (hfail : 0 < j → |z| ≤ ((1 : ℝ) / 2) ^ (j - 1))
    (hgood : |z - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ (j - 1)) :
    |x| ≤ 2.2 * ((1 : ℝ) / 2) ^ j := by
  cases j with
  | zero =>
      have hx' : |x| ≤ 1 := abs_le.mpr hx
      norm_num
      linarith
  | succ j =>
      specialize hfail (Nat.succ_pos j)
      simp only [Nat.add_sub_cancel] at hfail hgood
      rw [pow_succ]
      linarith [abs_sub_abs_le_abs_sub x z, abs_sub_comm x z,
        show 0 < ((1 : ℝ) / 2) ^ j by positivity]

end P19

namespace P21

lemma product_bound {x a b : ℝ} {j : ℕ} (hx : |x| ≤ 2.2 * ((1 : ℝ) / 2) ^ j)
    (ha : |a - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ j)
    (hb : |b - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ j) :
    a * b ≤ 16 / 4 ^ j := by
  have bound (z : ℝ) (hz : |z - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ j) :
      |z| ≤ 4 * ((1 : ℝ) / 2) ^ j := by
    linarith only [hx, hz, abs_sub_abs_le_abs_sub z x,
      show 0 < ((1 : ℝ) / 2) ^ j by positivity]
  calc
    _ ≤ |a * b| := le_abs_self _
    _ = |a| * |b| := abs_mul _ _
    _ ≤ (4 * ((1 : ℝ) / 2) ^ j) * (4 * ((1 : ℝ) / 2) ^ j) :=
      mul_le_mul (bound _ ha) (bound _ hb) (abs_nonneg _) (by positivity)
    _ = 16 * (((1 : ℝ) / 2) * (1 / 2)) ^ j := by rw [mul_pow]; ring
    _ = _ := by
      rw [show ((1 : ℝ) / 2) * (1 / 2) = 1 / 4 by norm_num, div_pow, one_pow]
      ring

-- If levelCheck is nonzero, the preceding test and the two mean estimates
-- force the product below its truncation threshold.
lemma agreement {K j : ℕ} {α x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (y : ℕ → Bool)
    (ha : |mu1 K α j y - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ j)
    (hb : |mu2 K α j y - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ j)
    (hp : |blockMean y (mLevel K α j / 2) (4 ^ (j - 1) * baseN0 K α) - x| ≤
      0.05 * ((1 : ℝ) / 2) ^ (j - 1)) :
    uStat K α j y * levelCheck K α j y = uTilde K α j y * levelCheck K α j y := by
  by_cases h : levelCheck K α j y = 0
  · simp [h]
  have hx' : |x| ≤ 2.2 * ((1 : ℝ) / 2) ^ j := by
    unfold levelCheck at h
    split at h
    next i hf =>
      have hi : i = j := by
        by_contra hne
        simp [hne] at h
      subst i
      simp only [List.find?_range_eq_some, Bool.not_eq_true', decide_eq_false_iff_not,
        not_lt] at hf
      exact P19.upper hx j (fun hj => hf.2.2 (j - 1) (by omega)) hp
    next => exact (h rfl).elim
  unfold uTilde
  rw [min_eq_left (show uStat K α j y ≤ 16 / 4 ^ j from product_bound hx' ha hb)]

end P21

private lemma clip_prob (K : ℕ) (hK : 1000000 ≤ K) (α : ℝ) (ha : 0 < α) (ha' : α < 1)
    (j : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    1 - 6 * α ^ 4 ≤ radProb x (mLevel K α j) (fun y =>
      uStat K α j y * levelCheck K α j y = uTilde K α j y * levelCheck K α j y) := by
  let m := mLevel K α j
  have hm : m = 4 ^ j * baseN0 K α * 4 := by unfold m mLevel; ring
  have hq : m / 4 = 4 ^ j * baseN0 K α := by rw [hm, Nat.mul_div_cancel _ (by decide)]
  let A := fun y => |mu1 K α j y - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ j
  let B := fun y => |mu2 K α j y - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ j
  let P := fun y => |blockMean y (m / 2) (4 ^ (j - 1) * baseN0 K α) - x| ≤
    0.05 * ((1 : ℝ) / 2) ^ (j - 1)
  have hA : 1 - 2 * α ^ 4 ≤ radProb x m A := by
    unfold A mu1
    rw [show mLevel K α j / 4 = 4 ^ j * baseN0 K α from hq]
    exact RadTail.block K hK α ha ha' x hx m 0 j (by omega)
  have hB : 1 - 2 * α ^ 4 ≤ radProb x m B := by
    unfold B mu2
    rw [show mLevel K α j / 4 = 4 ^ j * baseN0 K α from hq]
    exact RadTail.block K hK α ha ha' x hx m (4 ^ j * baseN0 K α) j (by omega)
  have hP : 1 - 2 * α ^ 4 ≤ radProb x m P := by
    apply RadTail.block K hK α ha ha' x hx m (m / 2) (j - 1)
    have hp : 4 ^ (j - 1) * baseN0 K α ≤ 4 ^ j * baseN0 K α :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have hAB := RadTail.inter hx m A B
  have hABP := RadTail.inter hx m (fun y => A y ∧ B y) P
  refine le_trans ?_ (hABP.trans (P19.mono hx m ?_))
  · linarith only [hA, hB, hP, hAB]
  · exact fun y hy => P21.agreement hx y hy.1.1 hy.1.2 hy.2

namespace P22Proof

private abbrev SeqB := ℕ → Bool
private def dropB (m : ℕ) (y : SeqB) : SeqB := fun i => y (m + i)
private def localB (m : ℕ) (f : SeqB → ℝ) : Prop :=
  ∀ y z, (∀ i < m, y i = z i) → f y = f z

private lemma dropB_append {m n : ℕ} (a : Fin m → Bool) (b : Fin n → Bool) :
    dropB m (extendStream (Fin.append a b)) = extendStream b := by
  funext i
  by_cases hi : i < n
  · simp only [dropB, extendStream, dif_pos (Nat.add_lt_add_left hi m), dif_pos hi]
    exact Fin.append_right a b ⟨i, hi⟩
  · simp [dropB, extendStream, hi]

private lemma rad_one (x : ℝ) (m : ℕ) : radExp x m (fun _ => 1) = 1 := by
  have hd : ∑ b : Bool, radWeight x b = 1 := by
    simp [radWeight, sgn]
    ring
  simp only [radExp, mul_one]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => radWeight x b)]
  simp only [hd, Finset.prod_const_one]

private lemma rad_split (x : ℝ) (m n : ℕ) (f g : SeqB → ℝ) (hf : localB m f) :
    radExp x (m+n) (fun y => f y * g (dropB m y)) = radExp x m f * radExp x n g := by
  unfold radExp
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := Bool) m n), Fintype.sum_prod_type,
      Fintype.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have ha : f (extendStream (Fin.append a b)) = f (extendStream a) := by
    apply hf
    intro i hi
    simp only [extendStream, dif_pos (show i < m+n by omega), dif_pos hi]
    exact Fin.append_left a b ⟨i, hi⟩
  change (∏ i, radWeight x (Fin.append a b i)) *
    (f (extendStream (Fin.append a b)) * g (dropB m (extendStream (Fin.append a b)))) = _
  rw [ha, dropB_append, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  ring

private lemma rad_prefix (x : ℝ) {m n : ℕ} (hmn : m ≤ n) (f : SeqB → ℝ) (hf : localB m f) :
    radExp x n f = radExp x m f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  simpa only [mul_one, rad_one] using rad_split x m k f (fun _ => 1) hf

private lemma rad_coord (x : ℝ) {m i : ℕ} (hi : i < m) :
    radExp x m (fun y => sgn (y i)) = x := by
  have h := rad_split x i 1 (fun _ => 1) (fun y => sgn (y 0)) (by intro _ _ _; rfl)
  simp only [dropB, add_zero, one_mul, rad_one] at h
  rw [rad_prefix x hi _ (by intro y z h; exact congrArg sgn (h i (by omega))), h]
  unfold radExp
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm]
  simp [extendStream, sgn, radWeight]
  ring

private lemma mean_local (n : ℕ) : localB n (fun y => blockMean y 0 n) := by
  intro y z hyz
  dsimp only [blockMean]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [zero_add, hyz i (Finset.mem_range.mp hi)]

private lemma mean_exp (x : ℝ) {n : ℕ} (hn : 0 < n) :
    radExp x n (fun y => blockMean y 0 n) = x := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [radExp, blockMean, zero_add, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : (∑ i ∈ Finset.range n, radExp x n (fun y => sgn (y i))) = ∑ _i ∈ Finset.range n, x :=
    Finset.sum_congr rfl fun _ hi => rad_coord x (Finset.mem_range.mp hi)
  unfold radExp at h
  rw [h]
  simp [hn']

private def testB (K : ℕ) (α : ℝ) (y : SeqB) (b : ℕ) : Bool :=
  decide (((1 : ℝ) / 2) ^ b < |blockMean y 0 (4 ^ b * baseN0 K α)|)

private def tagB (K : ℕ) (α : ℝ) (j : ℕ) (y : SeqB) : ℝ :=
  if (List.range (j+1)).find? (testB K α y) = some j then 1 else 0

private lemma tag_local (K : ℕ) (α : ℝ) (j : ℕ) :
    localB (4 ^ j * baseN0 K α) (tagB K α j) := by
  intro y z hyz
  have h : (List.range (j+1)).find? (testB K α y) =
      (List.range (j+1)).find? (testB K α z) := by
    apply List.find?_congr
    intro b hb
    have hle : 4 ^ b * baseN0 K α ≤ 4 ^ j * baseN0 K α :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ
        (List.mem_range.mp hb)))
    have he : blockMean y 0 (4 ^ b * baseN0 K α) = blockMean z 0 (4 ^ b * baseN0 K α) :=
      mean_local _ y z (fun i hi => hyz i (hi.trans_le hle))
    unfold testB
    rw [he]
  unfold tagB
  rw [h]

private lemma find_prefix (p : ℕ → Bool) {j k : ℕ} (hjk : j ≤ k) :
    ((List.range (k+1)).find? p = some j) ↔ ((List.range (j+1)).find? p = some j) := by
  have h : k+1 = j+1+(k-j) := by omega
  rw [h, List.range_add, List.find?_append]
  cases (List.range (j+1)).find? p with
  | some a => rfl
  | none =>
    change ((List.map (fun n => j + 1 + n) (List.range (k-j))).find? p = some j) ↔ _
    constructor
    · intro hf
      obtain ⟨a, _, ha⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
      omega
    · simp

private lemma tag_prob (K : ℕ) (α x : ℝ) (j : ℕ) (hj : j ≤ levelsJ α) :
    radExp x (4 ^ j * baseN0 K α) (tagB K α j) = levelProbAt K α x j := by
  have hle : 4 ^ j * baseN0 K α ≤ levelLen K α :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj)
  rw [← rad_prefix x hle _ (tag_local K α j)]
  unfold radExp levelProbAt radProb
  apply Finset.sum_congr rfl
  intro y _
  have hiff : levelOf K α (extendStream y) = j ↔
      (List.range (j+1)).find? (testB K α (extendStream y)) = some j := by
    rw [← find_prefix _ hj]
    change (match (List.range (levelsJ α + 1)).find? (testB K α (extendStream y)) with
      | some b => b
      | none => levelsJ α + 1) = j ↔ _
    cases (List.range (levelsJ α + 1)).find? (testB K α (extendStream y)) with
    | some a => simp
    | none => simp; omega
  simp only [tagB, hiff]

private lemma mean_drop (y : SeqB) (s n : ℕ) :
    blockMean (dropB s y) 0 n = blockMean y s n := by
  simp only [blockMean, dropB, zero_add]

private lemma check_tag (K : ℕ) (α : ℝ) (j : ℕ) (y : SeqB) :
    levelCheck K α j y = tagB K α j (dropB (mLevel K α j / 2) y) := by
  unfold levelCheck tagB testB
  simp only [mean_drop]
  cases (List.range (j+1)).find? (fun b => decide (((1 : ℝ) / 2) ^ b <
    |blockMean y (mLevel K α j / 2) (4 ^ b * baseN0 K α)|)) <;> simp

private lemma unclipped_exp (K : ℕ) (α x : ℝ) (j : ℕ) (hj : j ≤ levelsJ α)
    (hbase : 0 < baseN0 K α) :
    radExp x (mLevel K α j) (fun y => uStat K α j y * levelCheck K α j y) =
      x ^ 2 * levelProbAt K α x j := by
  let n := 4 ^ j * baseN0 K α
  have hn : 0 < n := by unfold n; positivity
  have hM : mLevel K α j = 4 * n := by unfold mLevel n; ring
  have hQ : mLevel K α j / 4 = n := by omega
  have hH : mLevel K α j / 2 = n + n := by omega
  calc
    _ = radExp x (n + (n + (n + n))) (fun y => blockMean y 0 n *
        (blockMean (dropB n y) 0 n * tagB K α j (dropB n (dropB n y)))) := by
      rw [show mLevel K α j = n + (n + (n+n)) by omega]
      congr 1
      funext y
      have h : dropB n (dropB n y) = dropB (n+n) y := by
        funext i
        simp [dropB, add_assoc]
      rw [h, mean_drop, check_tag, hH]
      unfold uStat mu1 mu2
      rw [hQ, mul_assoc]
    _ = _ := by
      rw [rad_split x n (n + (n+n)) _ (fun z => blockMean z 0 n * tagB K α j (dropB n z))
          (mean_local n), rad_split x n (n+n) _ (tagB K α j) (mean_local n),
          mean_exp x hn, rad_prefix x (Nat.le_add_right n n) _ (tag_local K α j),
          tag_prob K α x j hj, sq, mul_assoc]

private lemma rad_diff (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) (m : ℕ) (f g : SeqB → ℝ)
    (h : ∀ y, |f y - g y| ≤ 1) :
    |radExp x m f - radExp x m g| ≤ 1 - radProb x m (fun y => f y = g y) := by
  have hw (b : Bool) : 0 ≤ radWeight x b := by
    cases b <;> simp [radWeight, sgn] <;> linarith [hx.1, hx.2]
  rw [← rad_one x m]
  unfold radExp radProb
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro y _
  have hp : 0 ≤ ∏ i, radWeight x (y i) := Finset.prod_nonneg fun _ _ => hw _
  rw [← mul_sub, abs_mul, abs_of_nonneg hp, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ hp
  by_cases heq : f (extendStream y) = g (extendStream y)
  · simp [heq]
  · simpa [heq] using h (extendStream y)

private lemma mean_bound (y : SeqB) (s n : ℕ) : |blockMean y s n| ≤ 1 := by
  have h : |∑ i ∈ Finset.range n, sgn (y (s+i))| ≤ (n : ℝ) := by
    have he (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp [he]
  rw [blockMean, abs_div, Nat.abs_cast]
  exact (div_le_div_of_nonneg_right h (by positivity)).trans (div_self_le_one _)

private lemma clip_bound (K : ℕ) (α : ℝ) (j : ℕ) (y : SeqB) :
    |uStat K α j y * levelCheck K α j y - uTilde K α j y * levelCheck K α j y| ≤ 1 := by
  have hu : uStat K α j y ≤ 1 := by
    apply (le_abs_self _).trans
    unfold uStat mu1 mu2
    rw [abs_mul]
    exact mul_le_one₀ (mean_bound _ _ _) (abs_nonneg _) (mean_bound _ _ _)
  have hd : |uStat K α j y - uTilde K α j y| ≤ 1 := by
    unfold uTilde
    rcases le_total (uStat K α j y) (16 / 4 ^ j) with h | h
    · simp [min_eq_left h]
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      exact (sub_le_self _ (by positivity)).trans hu
  rw [← sub_mul, abs_mul, check_tag]
  unfold tagB
  split <;> simp [hd]

end P22Proof
open P22Proof


private lemma bias (K : ℕ) (hK : 1000000 ≤ K) (α : ℝ) (ha : 0 < α) (ha' : α < 1)
    (j : ℕ) (hj : j ≤ levelsJ α) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |radExp x (mLevel K α j) (rhatJT K α j) - x ^ 2 * levelProbAt K α x j| ≤ 6 * α ^ 4 := by
  have hb : 0 < baseN0 K α := by
    refine Nat.mul_pos (by omega) (Nat.ceil_pos.mpr (Real.log_pos (one_lt_one_div ha ha')))
  rw [← unclipped_exp K α x j hj hb, abs_sub_comm]
  apply (rad_diff x hx _ _ _ (clip_bound K α j)).trans
  linarith only [clip_prob K hK α ha ha' j x hx]

private lemma tag_bounds (K : ℕ) (α : ℝ) (j : ℕ) (y : ℕ → Bool) :
    levelCheck K α j y = 0 ∨
      (levelCheck K α j y = 1 ∧ ((1 : ℝ) / 2) ^ j <
        |blockMean y (mLevel K α j / 2) (4 ^ j * baseN0 K α)|) := by
  unfold levelCheck
  split
  next i hf =>
    by_cases h : i = j
    · subst i
      simp only [List.find?_range_eq_some, decide_eq_true_eq] at hf
      exact Or.inr ⟨if_pos rfl, hf.1⟩
    · exact Or.inl (if_neg h)
  next => exact Or.inl rfl

private lemma pos_agree {K j : ℕ} {α x : ℝ} (y : ℕ → Bool)
    (ha : |mu1 K α j y - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ j)
    (hb : |mu2 K α j y - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ j)
    (hp : |blockMean y (mLevel K α j / 2) (4 ^ j * baseN0 K α) - x| ≤
      0.05 * ((1 : ℝ) / 2) ^ j) :
    max (rhatJT K α j y) 0 = rhatJT K α j y := by
  apply max_eq_left
  unfold rhatJT
  rcases tag_bounds K α j y with h | ⟨h, ht⟩
  · simp [h]
  rw [h, mul_one]
  refine le_min ?_ (by positivity)
  unfold uStat
  rw [abs_le] at ha hb hp
  have hd : 0 < ((1 : ℝ) / 2) ^ j := by positivity
  rcases lt_abs.mp ht with h1 | h1
  · exact mul_nonneg (by linarith) (by linarith)
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

private lemma pos_prob (K : ℕ) (hK : 1000000 ≤ K) (α : ℝ) (ha : 0 < α) (ha' : α < 1)
    (j : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    1 - 6 * α ^ 4 ≤ radProb x (mLevel K α j) (fun y =>
      max (rhatJT K α j y) 0 = rhatJT K α j y) := by
  let m := mLevel K α j
  have hm : m = 4 ^ j * baseN0 K α * 4 := by unfold m mLevel; ring
  have hq : m / 4 = 4 ^ j * baseN0 K α := by rw [hm, Nat.mul_div_cancel _ (by decide)]
  let A := fun y => |mu1 K α j y - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ j
  let B := fun y => |mu2 K α j y - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ j
  let P := fun y => |blockMean y (m / 2) (4 ^ j * baseN0 K α) - x| ≤
    0.05 * ((1 : ℝ) / 2) ^ j
  have hA : 1 - 2 * α ^ 4 ≤ radProb x m A := by
    unfold A mu1
    rw [show mLevel K α j / 4 = 4 ^ j * baseN0 K α from hq]
    exact RadTail.block K hK α ha ha' x hx m 0 j (by omega)
  have hB : 1 - 2 * α ^ 4 ≤ radProb x m B := by
    unfold B mu2
    rw [show mLevel K α j / 4 = 4 ^ j * baseN0 K α from hq]
    exact RadTail.block K hK α ha ha' x hx m (4 ^ j * baseN0 K α) j (by omega)
  have hP : 1 - 2 * α ^ 4 ≤ radProb x m P := by
    apply RadTail.block K hK α ha ha' x hx m (m / 2) j
    omega
  have hAB := RadTail.inter hx m A B
  have hABP := RadTail.inter hx m (fun y => A y ∧ B y) P
  refine le_trans ?_ (hABP.trans (P19.mono hx m ?_))
  · linarith only [hA, hB, hP, hAB]
  · exact fun y hy => pos_agree y hy.1.1 hy.1.2 hy.2


private lemma pos_bound (K : ℕ) (α : ℝ) (j : ℕ) (y : ℕ → Bool) :
    max (rhatJT K α j y) 0 ∈ Set.Icc (0 : ℝ) (16 / 4 ^ j) ∧
      |max (rhatJT K α j y) 0 - rhatJT K α j y| ≤ 1 := by
  have hlo : -1 ≤ uStat K α j y := by
    have h : |uStat K α j y| ≤ 1 := by
      unfold uStat mu1 mu2
      rw [abs_mul]
      exact mul_le_one₀ (mean_bound _ _ _) (abs_nonneg _) (mean_bound _ _ _)
    exact (abs_le.mp h).1
  have hp : (0:ℝ) ≤ 16 / 4 ^ j := by positivity
  have hy : rhatJT K α j y ∈ Set.Icc (-1 : ℝ) (16 / 4 ^ j) := by
    unfold rhatJT uTilde
    rcases tag_bounds K α j y with h | ⟨h, _⟩
    · rw [h, mul_zero]
      exact ⟨by norm_num, hp⟩
    rw [h, mul_one]
    exact ⟨le_min hlo (by linarith), min_le_right _ _⟩
  refine ⟨⟨le_max_right _ _, max_le hy.2 hp⟩, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _)), sub_le_iff_le_add]
  exact max_le (by linarith) (by linarith [hy.1])

private lemma correction (K : ℕ) (hK : 1000000 ≤ K) (α : ℝ) (ha : 0 < α) (ha' : α < 1)
    (j : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    radExp x (mLevel K α j) (fun y => max (rhatJT K α j y) 0 - rhatJT K α j y) ≤
      6 * α ^ 4 := by
  have hd := rad_diff x hx (mLevel K α j) (fun y => max (rhatJT K α j y) 0)
    (rhatJT K α j) (fun y => (pos_bound K α j y).2)
  have hb := pos_prob K hK α ha ha' j x hx
  refine le_trans ?_ (show _ ≤ 6 * α ^ 4 from hd.trans (by linarith only [hb]))
  unfold radExp
  simp only [mul_sub, Finset.sum_sub_distrib]
  exact le_abs_self _
namespace P24

variable {Ω : Type*} [Fintype Ω] {T : ℕ}

private lemma mgf (w X : Ω → ℝ) (hw : ∑ a, w a = 1)
    (hw0 : ∀ a, 0 ≤ w a) {B : ℝ} (hX : ∀ a, X a ∈ Set.Icc (0 : ℝ) B)
    {u t : ℝ} (hu : |u| = t) (ht : t * B ≤ 1) :
    ∑ a, w a * Real.exp (u * X a) ≤
      Real.exp ((u + t ^ 2 * B) * ∑ a, w a * X a) := by
  refine le_trans ?_ (Real.add_one_le_exp _)
  conv_rhs => rhs; rw [← hw]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mul_left_comm]
  have hx := (hX a).1
  have hB := (hX a).2
  have hux : |u * X a| ≤ 1 := by
    rw [abs_mul, hu, abs_of_nonneg hx]
    exact (mul_le_mul_of_nonneg_left hB (hu ▸ abs_nonneg u)).trans ht
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hux)).2
  have he2 : (u * X a)^2 ≤ t ^ 2 * B * X a := by
    rw [mul_pow, ← hu, sq_abs, mul_assoc, sq (X a)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB hx) (sq_nonneg _)
  have hf : Real.exp (u * X a) ≤ (u + t ^ 2 * B) * X a + 1 := by
    linarith only [he, he2]
  simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left hf (hw0 a)

private lemma product_mgf (T : ℕ) (w X : Ω → ℝ) (hw : ∑ a, w a = 1)
    (hw0 : ∀ a, 0 ≤ w a) {B : ℝ} (hX : ∀ a, X a ∈ Set.Icc (0 : ℝ) B)
    {u t : ℝ} (hu : |u| = t) (ht : t * B ≤ 1)
    (M : ℝ) (hM : ∑ a, w a * X a = M) (hErr : t ^ 2 * B * (T * M) ≤ 1)
    (α : ℝ) (ha : 0 < α) :
    ∑ s : Fin T → Ω, (∏ i, w (s i)) *
      Real.exp (u * ((∑ i, X (s i)) - T * M) - (1 + 2 * Real.log (1 / α))) ≤ α ^ 2 := by
  let c := -u * (T * M) - (1 + 2 * Real.log (1 / α))
  calc
    _ = (∑ a, w a * Real.exp (u * X a)) ^ T * Real.exp c := by
      have h := Fintype.prod_sum (κ := fun _ : Fin T => Ω)
        (fun _ a => w a * Real.exp (u * X a))
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
      rw [h, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.prod_mul_distrib, mul_assoc, ← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_add]
      congr 2
      unfold c
      ring
    _ ≤ Real.exp ((u + t ^ 2 * B) * M) ^ T * Real.exp c := by
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ _) (Real.exp_nonneg _)
      · exact Finset.sum_nonneg fun a _ => mul_nonneg (hw0 a) (Real.exp_nonneg _)
      · rw [← hM]
        exact mgf w X hw hw0 hX hu ht
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_log (pow_pos ha 2),
        Real.exp_le_exp, Real.log_pow]
      unfold c
      rw [one_div, Real.log_inv]
      norm_num
      linarith only [hErr]
private lemma marginal23 {Ω : Type*} [Fintype Ω] {T : ℕ}
    (w g : Ω → ℝ) (hw : ∑ a, w a = 1) (t : Fin T) :
    ∑ s : Fin T → Ω, (∏ i, w (s i)) * g (s t) = ∑ a, w a * g a := by
  let h (i : Fin T) (a : Ω) := w a * if i = t then g a else 1
  calc
    _ = ∑ s : Fin T → Ω, ∏ i, h i (s i) := by
      apply Finset.sum_congr rfl
      intro s _
      unfold h
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ _)]
    _ = ∏ i, ∑ a, h i a := (Fintype.prod_sum (κ := fun _ => Ω) h).symm
    _ = ∑ a, w a * g a := by
      rw [Finset.prod_eq_single t]
      · simp [h]
      · intro i _ hi
        simp [h, hi, hw]
      · simp

private lemma mean23 {Ω : Type*} [Fintype Ω] {T : ℕ} (hT : 0 < T)
    (w g : Ω → ℝ) (hw : ∑ a, w a = 1) :
    ∑ s : Fin T → Ω, (∏ i, w (s i)) * ((∑ t, g (s t)) / T) = ∑ a, w a * g a := by
  simp only [← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [marginal23 w g hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have ht : (T : ℝ) ≠ 0 := by positivity
  field_simp

private lemma tail_cover {D t γ X Y M a : ℝ} (ht : 0 ≤ t)
    (htD : t * D = γ) (ha : 0 < a) (hXY : Y ≤ X) {b R : ℝ}
    (hMR : |M - R| ≤ b) :
    1 ≤ (if |Y - R| ≤ D + a + b then (1 : ℝ) else 0) +
         Real.exp (t * (X - M) - γ) + Real.exp (-t * (X - M) - γ) + (X - Y) / a := by
  have h1 := Real.exp_nonneg (t * (X - M) - γ)
  have h2 := Real.exp_nonneg (-t * (X - M) - γ)
  have h3 := div_nonneg (sub_nonneg.mpr hXY) ha.le
  split
  · linarith
  next h =>
    by_cases he : a ≤ X - Y
    · linarith only [h1, h2, (le_div_iff₀ ha).mpr (by simpa using he : 1 * a ≤ X - Y)]
    have he' : D < |X - M| := by
      by_contra! hx
      apply h
      rw [abs_le] at hMR hx ⊢
      constructor <;> linarith
    rcases lt_abs.mp he' with hp | hn
    · have h := mul_le_mul_of_nonneg_left hp.le ht
      have hh : 1 ≤ Real.exp (t * (X - M) - γ) := Real.one_le_exp_iff.mpr (by linarith)
      linarith
    · have h := mul_le_mul_of_nonneg_left hn.le ht
      have hh : 1 ≤ Real.exp (-t * (X - M) - γ) := Real.one_le_exp_iff.mpr (by linarith)
      linarith

private lemma finite_tail (hT : 0 < (T : ℝ)) (α M R b B : ℝ) (ha : 0 < α) (hB : 0 < B)
    (w X Y : Ω → ℝ) (hw : ∑ a, w a = 1) (hw0 : ∀ a, 0 ≤ w a)
    (hX : ∀ a, X a ∈ Set.Icc (0 : ℝ) B) (hY : ∀ a, Y a ≤ X a)
    (hM : ∑ a, w a * X a = M) (hMR : |M - R| ≤ b)
    (hXY : ∑ a, w a * (X a - Y a) ≤ 6 * α ^ 4) :
    1 - 8 * α ^ 2 ≤
      ∑ s : Fin T → Ω, (∏ i, w (s i)) *
        (if |(∑ i, Y (s i)) / T - R| ≤
          (1 + 2 * Real.log (1 / α)) * (Real.sqrt (B * (T * M)) + B) / T + α ^ 2 + b
        then 1 else 0) := by
  have hM0 : 0 ≤ M := by
    rw [← hM]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hw0 a) (hX a).1
  let L := Real.sqrt (B * (T * M)) + B
  have hL : 0 < L := by unfold L; positivity
  let t := L⁻¹
  have ht : 0 ≤ t := (inv_pos.mpr hL).le
  have htB : t * B ≤ 1 := by
    rw [show t = L⁻¹ from rfl, inv_mul_le_iff₀ hL, mul_one]
    exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hErr : t ^ 2 * B * (T * M) ≤ 1 := by
    have hs : B * (T * M) ≤ L ^ 2 := by
      have h := Real.sq_sqrt (show 0 ≤ B * (T * M) by positivity)
      exact h.ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right hB.le) _)
    rw [show t = L⁻¹ from rfl, inv_pow, mul_assoc, inv_mul_le_iff₀ (by positivity : 0 < L^2),
      mul_one]
    exact hs
  let γ := 1 + 2 * Real.log (1 / α)
  let W (s : Fin T → Ω) := ∏ i, w (s i)
  let F (u : ℝ) (s : Fin T → Ω) := Real.exp (u * ((∑ i, X (s i)) - T * M) - γ)
  let Z (s : Fin T → Ω) := ((∑ i, (X (s i) - Y (s i))) / T) / α ^ 2
  have hw1 : ∑ s, W s = 1 := by
    unfold W
    rw [← Fintype.prod_sum (κ := fun _ : Fin T => Ω) (fun _ => w)]
    simp only [hw, Finset.prod_const_one]
  have hZ : ∑ s, W s * Z s ≤ 6 * α ^ 2 := by
    unfold Z W
    simp only [← mul_div_assoc _ _ (α ^ 2), ← Finset.sum_div _ _ (α ^ 2)]
    rw [mean23 (by exact_mod_cast hT : 0 < T) w (fun a => X a - Y a) hw]
    rw [div_le_iff₀ (by positivity : 0 < α ^ 2)]
    linarith only [hXY]
  have hF (u : ℝ) (hu : |u| = t) : ∑ s, W s * F u s ≤ α ^ 2 :=
    product_mgf T w X hw hw0 hX hu htB M hM hErr α ha
  rw [sub_le_iff_le_add]
  have hsum : ∑ s, W s * F t s + ∑ s, W s * F (-t) s + ∑ s, W s * Z s ≤ 8 * α ^ 2 := by
    linarith only [hF t (abs_of_nonneg ht), hF (-t) (by rw [abs_neg, abs_of_nonneg ht]), hZ]
  refine le_trans ?_ (add_le_add le_rfl hsum)
  conv_lhs => rw [← hw1]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  change W s ≤ W s * _ + (W s * F t s + W s * F (-t) s + W s * Z s)
  rw [← mul_add, ← mul_add, ← mul_add, ← add_assoc, ← add_assoc]
  apply le_mul_of_one_le_right (Finset.prod_nonneg fun i _ => hw0 _)
  have hD : (t * T) * (γ * L / T) = γ := by
    unfold t
    field_simp
  have hs : (∑ i, Y (s i)) / T ≤ (∑ i, X (s i)) / T :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hY (s i)) hT.le
  have hf := tail_cover (mul_nonneg ht hT.le) hD (by positivity : 0 < α ^ 2) hs hMR
  have hpos : t * T * ((∑ i, X (s i)) / T - M) = t * ((∑ i, X (s i)) - T * M) := by
    field_simp
  rw [neg_mul, hpos, ← neg_mul, ← sub_div, ← Finset.sum_sub_distrib] at hf
  exact hf

private lemma level_scale (j : ℕ) {α : ℝ} (ha : 0 < α) :
    (16 / (4 : ℝ) ^ j) / tLevel α j ≤ 16 * α ^ 2 := by
  have ht : (0 : ℝ) < tLevel α j := by
    have h : 0 < tLevel α j := Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast h
  rw [div_le_iff₀ ht]
  calc
    _ = (16 * α ^ 2) * ((α ^ 2)⁻¹ / 4 ^ j) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)

private lemma radius {α M R B T : ℝ} (ha : 0 < α) (ha' : α < 1)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hB : 0 < B) (hT : 0 < T) (hBT : B / T ≤ 16 * α ^ 2)
    (hMR : |M - R| ≤ 12 * α ^ 2) :
    (1 + 2 * Real.log (1 / α)) * (Real.sqrt (B * (T * M)) + B) / T + α ^ 2 + 12 * α ^ 2 ≤
      100 * (1 + Real.log (1 / α)) ^ 1 * (α * Real.sqrt R + α ^ 2) := by
  have hlog := Real.log_pos (one_lt_one_div ha ha')
  have hm : Real.sqrt M ≤ Real.sqrt R + 4 * α := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith only [(abs_le.mp hMR).2, Real.sq_sqrt hR, sq_nonneg α,
      mul_nonneg ha.le (Real.sqrt_nonneg R)]
  have hb : Real.sqrt (B / T) ≤ 4 * α :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by linarith only [hBT]⟩
  have he : Real.sqrt (B * (T * M)) / T = Real.sqrt (B / T) * Real.sqrt M := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq hT.le, ← Real.sqrt_div (by positivity)]
    rw [Real.sqrt_sq hT.le]
    congr 1
    field_simp
  have hL : (Real.sqrt (B * (T * M)) + B) / T ≤
      4 * α * (Real.sqrt R + 4 * α) + 16 * α ^ 2 := by
    rw [add_div, he]
    exact add_le_add (mul_le_mul hb hm (Real.sqrt_nonneg M) (by positivity)) hBT
  rw [mul_div_assoc, pow_one]
  have h := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 1 + 2 * Real.log (1 / α))
  have hp := mul_nonneg ha.le (Real.sqrt_nonneg R)
  linarith only [h, hp, sq_nonneg α, mul_nonneg hlog.le hp, mul_nonneg hlog.le (sq_nonneg α)]

end P24
namespace P24

private lemma mean_upper {N m : ℕ} (hN : 1 ≤ N) (v : Fin N → ℝ)
    (g : (ℕ → Bool) → ℝ) (f : Fin N → ℝ) (b : ℝ)
    (hg : ∀ i, radExp (v i) m g ≤ f i + b) :
    (∑ z : Fin N × (Fin m → Bool),
        ((1 : ℝ) / N * ∏ a, radWeight (v z.1) (z.2 a)) * g (extendStream z.2)) ≤
      (∑ i, f i) / N + b := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_succ_le hN
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc, ← Finset.mul_sum]
  change 1 / (N : ℝ) * (∑ i, radExp (v i) m g) ≤ _
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hg i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 / (N : ℝ))).trans_eq ?_
  field_simp

private lemma mean_bias {N m : ℕ} (hN : 1 ≤ N) (v : Fin N → ℝ)
    (g : (ℕ → Bool) → ℝ) (f : Fin N → ℝ) (b : ℝ)
    (hg : ∀ i, |radExp (v i) m g - f i| ≤ b) :
    |(∑ z : Fin N × (Fin m → Bool),
        ((1 : ℝ) / N * ∏ a, radWeight (v z.1) (z.2 a)) * g (extendStream z.2)) -
      (∑ i, f i) / N| ≤ b := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_succ_le hN
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc, ← Finset.mul_sum]
  change |1 / (N : ℝ) * (∑ i, radExp (v i) m g) - (∑ i, f i) / N| ≤ _
  rw [one_div, inv_mul_eq_div, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
    abs_of_pos hn, div_le_iff₀ hn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hg i
  simpa [mul_comm] using h

end P24

open P24 in
theorem solution :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ α : ℝ, 0 < α → α < 1 →
      ∀ (N : ℕ), 1 ≤ N → ∀ v : Fin N → ℝ, (∀ i, v i ∈ Set.Icc (-1 : ℝ) 1) →
        ∀ j ≤ levelsJ α,
          1 - C * α ^ 2 ≤ rhatLevelProb K α v j (fun r =>
            |r - rTrue K α v j| ≤
              C * (1 + Real.log (1 / α)) ^ k * (α * Real.sqrt (rTrue K α v j) + α ^ 2)) := by
  classical
  refine ⟨1000000, fun K hK => ⟨100, 1, by norm_num, ?_⟩⟩
  intro α ha ha' N hN v hv j hj
  let m := mLevel K α j
  let Ω := Fin N × (Fin m → Bool)
  let w (z : Ω) := (1 : ℝ) / N * ∏ a, radWeight (v z.1) (z.2 a)
  let Y (z : Ω) := rhatJT K α j (extendStream z.2)
  let X (z : Ω) := max (Y z) 0
  let M := ∑ z, w z * X z
  let R := rTrue K α v j
  let B := 16 / (4 : ℝ) ^ j
  have hB : 0 < B := by unfold B; positivity
  have ht : 0 < tLevel α j := Nat.ceil_pos.mpr (by positivity)
  have hT : (0 : ℝ) < tLevel α j := by exact_mod_cast ht
  have hw : ∑ z, w z = 1 := by
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
    rw [Fintype.sum_prod_type]
    simp only [w, ← Finset.mul_sum, RadTail.total, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hw0 (z : Ω) : 0 ≤ w z :=
    mul_nonneg (by positivity) (RadTail.prod_nonneg (hv z.1) z.2)
  have hX (z : Ω) : X z ∈ Set.Icc (0 : ℝ) B := (pos_bound K α j (extendStream z.2)).1
  have hY (z : Ω) : Y z ≤ X z := le_max_left _ _
  have hM : 0 ≤ M := Finset.sum_nonneg fun z _ => mul_nonneg (hw0 z) (hX z).1
  have hR : 0 ≤ R := by
    unfold R rTrue
    refine div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) ?_) (by positivity)
    unfold levelProbAt radProb
    refine Finset.sum_nonneg fun y _ => mul_nonneg (RadTail.prod_nonneg (hv i) y) ?_
    split <;> norm_num
  have hXY : ∑ z, w z * (X z - Y z) ≤ 6 * α ^ 4 := by
    have h := mean_upper (m := m) hN v (fun y => max (rhatJT K α j y) 0 - rhatJT K α j y)
      (fun _ => 0) (6 * α ^ 4) fun i => by
        rw [zero_add]
        exact correction K hK α ha ha' j (v i) (hv i)
    simp only [Finset.sum_const_zero, zero_div, zero_add] at h
    exact h
  have hMR : |M - R| ≤ 12 * α ^ 2 := by
    have hb : |(∑ z, w z * Y z) - R| ≤ 6 * α ^ 4 :=
      mean_bias (m := m) hN v (rhatJT K α j) (fun i => v i ^ 2 * levelProbAt K α (v i) j)
        _ fun i => bias K hK α ha ha' j hj (v i) (hv i)
    have hle : (∑ z, w z * Y z) ≤ M :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hY z) (hw0 z)
    simp only [mul_sub, Finset.sum_sub_distrib] at hXY
    change M - _ ≤ _ at hXY
    have ha4 : α ^ 4 ≤ α ^ 2 := pow_le_pow_of_le_one ha.le ha'.le (by decide)
    rw [abs_le] at hb ⊢
    constructor <;> linarith only [hXY, hb, hle, ha4, sq_nonneg α]
  have htail := finite_tail hT α M R (12 * α ^ 2) B ha hB w X Y hw hw0 hX hY rfl hMR hXY
  have hr := radius ha ha' hR hM hB hT (level_scale j ha) hMR
  refine le_trans (by linarith only [sq_nonneg α] : 1 - 100 * α ^ 2 ≤ 1 - 8 * α ^ 2)
    (htail.trans ?_)
  unfold rhatLevelProb
  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_
    (Finset.prod_nonneg fun i _ => hw0 (s i))
  split
  next h =>
    have hh : |rhatLevel K α j s - rTrue K α v j| ≤
        100 * (1 + Real.log (1 / α)) ^ 1 * (α * Real.sqrt (rTrue K α v j) + α ^ 2) :=
      h.trans hr
    exact le_of_eq (if_pos hh).symm
  next =>
    split <;> norm_num
