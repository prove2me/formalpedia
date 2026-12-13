-- Prove2me | solution 1 for PauliPureTomo.lemma_19
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T21:22:55.295035+00:00
-- url     : https://prove2.me/submissions/95b8a3b7-0f53-4de7-b418-768fd94da591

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

namespace P19

lemma dyadic {α : ℝ} (ha : 0 < α) : ((1 : ℝ) / 2) ^ levelsJ α ≤ α := by
  rw [div_pow, one_pow, one_div_le (by positivity) ha, ← Real.rpow_natCast,
    ← Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)]
  exact Nat.le_ceil _

lemma union_loss {α : ℝ} (ha : 0 < α) (ha' : α < 1) :
    ((levelsJ α : ℝ) + 1) * (2 * α ^ 4) ≤ 4 * α ^ 2 := by
  have hh : 1 < 1 / α := (one_lt_div ha).mpr ha'
  have hc : (levelsJ α : ℝ) < Real.logb 2 (1 / α) + 1 :=
    Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) hh.le)
  have hbound : (levelsJ α : ℝ) + 1 ≤ (1 / α) * 2 := by
    calc
      _ ≤ (2 : ℝ) ^ levelsJ α := by
        exact_mod_cast (show levelsJ α + 1 ≤ 2 ^ levelsJ α from Nat.lt_two_pow_self)
      _ = (2 : ℝ) ^ (levelsJ α : ℝ) := (Real.rpow_natCast ..).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 (1 / α) + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hc.le
      _ = _ := by rw [Real.rpow_add_one (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  calc
    _ ≤ 1 / α * 2 * (2 * α ^ 4) := mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = 4 * α ^ 3 := by field_simp; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha.le ha'.le (by decide)) (by norm_num)

lemma selection {K : ℕ} {α x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (y : ℕ → Bool)
    (h : ∀ i ≤ levelsJ α, |blockMean y 0 (4 ^ i * baseN0 K α) - x| ≤
      0.05 * ((1 : ℝ) / 2) ^ i) :
    (levelOf K α y ≤ levelsJ α →
        0.9 * ((1 : ℝ) / 2) ^ levelOf K α y ≤ |x| ∧
          |x| ≤ 2.2 * ((1 : ℝ) / 2) ^ levelOf K α y) ∧
      (levelOf K α y = levelsJ α + 1 → |x| ≤ 2.2 * ((1 : ℝ) / 2) ^ levelsJ α) := by
  unfold levelOf
  split
  next j hf =>
    simp only [List.find?_range_eq_some, List.mem_range, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hf
    obtain ⟨ht, hj, hf⟩ := hf
    refine ⟨fun hj' => ⟨?_, ?_⟩, fun he => by omega⟩
    · have ha := abs_sub_abs_le_abs_sub (blockMean y 0 (4 ^ j * baseN0 K α)) x
      linarith only [ht, ha, h j hj', show 0 < ((1 : ℝ) / 2) ^ j by positivity]
    · exact upper hx j (fun hj'' => hf (j - 1) (by omega)) (h _ (by omega))
  next hf =>
    simp only [List.find?_range_eq_none, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt] at hf
    refine ⟨fun hj => by omega, fun _ => ?_⟩
    have ha := abs_sub_abs_le_abs_sub x (blockMean y 0 (4 ^ levelsJ α * baseN0 K α))
    rw [abs_sub_comm] at ha
    linarith only [ha, hf (levelsJ α) (by omega), h (levelsJ α) le_rfl,
      show 0 < ((1 : ℝ) / 2) ^ levelsJ α by positivity]

end P19

theorem solution :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α → α < 1 →
      2.2 * ((1 : ℝ) / 2) ^ levelsJ α ≤ 2.2 * α ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        1 - C * α ^ 2 ≤ radProb x (levelLen K α) (fun y =>
          (levelOf K α y ≤ levelsJ α →
            0.9 * ((1 : ℝ) / 2) ^ levelOf K α y ≤ |x| ∧
              |x| ≤ 2.2 * ((1 : ℝ) / 2) ^ levelOf K α y) ∧
          (levelOf K α y = levelsJ α + 1 → |x| ≤ 2.2 * ((1 : ℝ) / 2) ^ levelsJ α)) := by
  refine ⟨1000000, fun K hK => ⟨4, by norm_num, ?_⟩⟩
  intro α ha ha'
  refine ⟨mul_le_mul_of_nonneg_left (P19.dyadic ha) (by norm_num), ?_⟩
  intro x hx
  let m := levelLen K α
  let E := fun (i : ℕ) (y : ℕ → Bool) =>
    |blockMean y 0 (4 ^ i * baseN0 K α) - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ i
  have single (i : ℕ) (hi : i ≤ levelsJ α) : 1 - 2 * α ^ 4 ≤ radProb x m (E i) := by
    apply RadTail.block K hK α ha ha' x hx m 0 i
    rw [zero_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi)
  have joint (j : ℕ) (hj : j ≤ levelsJ α) :
      1 - ((j : ℝ) + 1) * (2 * α ^ 4) ≤ radProb x m (fun y => ∀ i ≤ j, E i y) := by
    induction j with
    | zero => simpa using single 0 hj
    | succ j ih =>
      have h := RadTail.inter hx m (fun y => ∀ i ≤ j, E i y) (E (j + 1))
      refine le_trans ?_ (h.trans (P19.mono hx m ?_))
      · push_cast
        linarith only [ih (by omega), single (j + 1) hj]
      · intro y hy i hi
        rcases Nat.eq_or_lt_of_le hi with he|hl
        · exact he ▸ hy.2
        · exact hy.1 _ (by omega)
  exact (sub_le_sub_left (P19.union_loss ha ha') 1).trans
    ((joint (levelsJ α) le_rfl).trans (P19.mono hx m (P19.selection hx)))
