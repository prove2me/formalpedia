-- Prove2me | solution 1 for OracleDistill.lemma_33
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:03:39.283369+00:00
-- url     : https://prove2.me/submissions/a429d570-c3ee-45a2-8656-779768a9ab5a

import Mathlib
import Definitions.hex_2e.hex_3e.Def_OracleDistill_Constructions

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false


namespace W42H

abbrev Cube (n : ℕ) := Fin n → Bool

noncomputable def sg (b : Bool) : ℝ := if b then -1 else 1

lemma sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

/-- Functions on the cube of (multilinear) degree at most `d`, defined by peeling off the first
coordinate: `f(x) = g(x') + sg(x₀) h(x')` with `deg g ≤ d`, `deg h ≤ d - 1` (and `h = 0` if `d = 0`). -/
def Deg : (n : ℕ) → ℕ → (Cube n → ℝ) → Prop
  | 0, _, _ => True
  | n + 1, d, f => ∃ g h : Cube n → ℝ, Deg n d g ∧ (d = 0 → h = fun _ => 0) ∧ Deg n (d - 1) h ∧
      ∀ x, f x = g (Fin.tail x) + sg (x 0) * h (Fin.tail x)

lemma deg_const : ∀ (n d : ℕ) (c : ℝ), Deg n d (fun _ => c)
  | 0, _, _ => trivial
  | n + 1, d, c => ⟨fun _ => c, fun _ => 0, deg_const n d c, fun _ => rfl, deg_const n (d - 1) 0,
      fun x => by simp⟩

lemma deg_add : ∀ (n d : ℕ) (f g : Cube n → ℝ), Deg n d f → Deg n d g →
    Deg n d (fun x => f x + g x)
  | 0, _, _, _, _, _ => trivial
  | n + 1, d, f, g, ⟨g1, h1, hg1, hh1z, hh1, hf⟩, ⟨g2, h2, hg2, hh2z, hh2, hg⟩ =>
      ⟨fun x => g1 x + g2 x, fun x => h1 x + h2 x, deg_add n d g1 g2 hg1 hg2,
        fun hd => by rw [hh1z hd, hh2z hd]; funext x; simp,
        deg_add n (d - 1) h1 h2 hh1 hh2, fun x => by dsimp only; rw [hf x, hg x]; ring⟩

lemma deg_smul : ∀ (n d : ℕ) (c : ℝ) (f : Cube n → ℝ), Deg n d f → Deg n d (fun x => c * f x)
  | 0, _, _, _, _ => trivial
  | n + 1, d, c, f, ⟨g1, h1, hg1, hh1z, hh1, hf⟩ =>
      ⟨fun x => c * g1 x, fun x => c * h1 x, deg_smul n d c g1 hg1,
        fun hd => by rw [hh1z hd]; funext x; simp,
        deg_smul n (d - 1) c h1 hh1, fun x => by dsimp only; rw [hf x]; ring⟩

lemma deg_mono : ∀ (n d d' : ℕ) (f : Cube n → ℝ), Deg n d f → d ≤ d' → Deg n d' f
  | 0, _, _, _, _, _ => trivial
  | n + 1, d, d', f, ⟨g1, h1, hg1, hh1z, hh1, hf⟩, hdd => by
      by_cases hd : d = 0
      · refine ⟨g1, h1, deg_mono n d d' g1 hg1 hdd, fun _ => hh1z hd, ?_, hf⟩
        rw [hh1z hd]; exact deg_const n (d' - 1) 0
      · exact ⟨g1, h1, deg_mono n d d' g1 hg1 hdd, fun hd' => absurd (by omega) hd,
          deg_mono n (d - 1) (d' - 1) h1 hh1 (by omega), hf⟩

lemma deg_zero_const : ∀ (n : ℕ) (f : Cube n → ℝ), Deg n 0 f → ∃ k, ∀ x, f x = k
  | 0, f, _ => ⟨f (fun i => Fin.elim0 i), fun x => by congr 1; funext i; exact Fin.elim0 i⟩
  | n + 1, f, ⟨g1, h1, hg1, hh1z, _, hf⟩ => by
      obtain ⟨k, hk⟩ := deg_zero_const n g1 hg1
      refine ⟨k, fun x => ?_⟩
      rw [hf x, hk, hh1z rfl]; simp

lemma deg_sum (n d : ℕ) {ι : Type} (s : Finset ι) (F : ι → Cube n → ℝ)
    (hF : ∀ i ∈ s, Deg n d (F i)) : Deg n d (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using deg_const n d 0
  | insert a s ha ih =>
    have h1 := hF a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have := deg_add n d _ _ h1 h2
    simpa [Finset.sum_insert ha] using this

lemma deg_ind : ∀ (n : ℕ) (i : Fin n), Deg n 1 (fun x => if x i then (1 : ℝ) else 0)
  | 0, i => Fin.elim0 i
  | n + 1, i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · refine ⟨fun _ => 1 / 2, fun _ => -1 / 2, deg_const n 1 _, fun h => absurd h one_ne_zero,
          deg_const n 0 _, fun x => ?_⟩
        dsimp only
        cases h : x 0 <;> simp [sg, h] <;> norm_num
      · refine ⟨fun y => if y j then 1 else 0, fun _ => 0, deg_ind n j,
          fun h => absurd h one_ne_zero, deg_const n 0 0, fun x => ?_⟩
        dsimp only
        by_cases h : x j.succ = true <;> simp [h, Fin.tail]

lemma deg_mul : ∀ (n d : ℕ) (f g : Cube n → ℝ), Deg n d f → Deg n 1 g →
    Deg n (d + 1) (fun x => f x * g x)
  | 0, _, _, _, _, _ => trivial
  | n + 1, d, f, g, ⟨g1, h1, hg1, hh1z, hh1, hf⟩, ⟨a, c, ha, _, hc, hg⟩ => by
      obtain ⟨k, hk⟩ := deg_zero_const n c hc
      -- f g = (g1 a + k h1) + sg (k g1 + h1 a)
      refine ⟨fun y => g1 y * a y + k * h1 y, fun y => k * g1 y + h1 y * a y, ?_,
        fun h => absurd h (Nat.succ_ne_zero d), ?_, fun x => ?_⟩
      · apply deg_add
        · exact deg_mul n d g1 a hg1 ha
        · exact deg_mono n (d - 1) (d + 1) _ (deg_smul n (d - 1) k h1 hh1) (by omega)
      · show Deg n d (fun y => k * g1 y + h1 y * a y)
        apply deg_add
        · exact deg_smul n d k g1 hg1
        · by_cases hd : d = 0
          · rw [hh1z hd]; simpa using deg_const n d 0
          · have := deg_mul n (d - 1) h1 a hh1 ha
            rwa [show d - 1 + 1 = d by omega] at this
      · dsimp only
        rw [hf x, hg x, hk]
        have := sg_sq (x 0)
        linear_combination (h1 (Fin.tail x) * k) * this

noncomputable def wt {n : ℕ} (x : Cube n) : ℝ := ∑ i, if x i then (1 : ℝ) else 0

lemma deg_wt (n : ℕ) : Deg n 1 (fun x => wt x) :=
  deg_sum n 1 Finset.univ _ (fun i _ => deg_ind n i)

lemma deg_wt_pow (n : ℕ) : ∀ k : ℕ, Deg n k (fun x => wt x ^ k)
  | 0 => by simpa using deg_const n 0 1
  | k + 1 => by
      have := deg_mul n k _ _ (deg_wt_pow n k) (deg_wt n)
      simpa [pow_succ] using this

lemma deg_poly (n d : ℕ) (f : Polynomial ℝ) (hf : f.natDegree ≤ d) :
    Deg n d (fun x => f.eval (wt x)) := by
  have e : ∀ x : Cube n, f.eval (wt x) =
      ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k * wt x ^ k := by
    intro x; rw [Polynomial.eval_eq_sum_range]
  have := deg_sum n d (Finset.range (f.natDegree + 1)) (fun k x => f.coeff k * wt x ^ k)
    (fun k hk => deg_mono n k d _ (deg_smul n k (f.coeff k) _ (deg_wt_pow n k))
      (by simp at hk; omega))
  simpa [e] using this

end W42H

namespace W42H

lemma two_point (a b : ℝ) :
    (|a + b| ^ 3 + |a - b| ^ 3) / 2 ≤ (a ^ 2 + 2 * b ^ 2) ^ ((3 : ℝ) / 2) := by
  have hR0 : 0 ≤ a ^ 2 + 2 * b ^ 2 := by positivity
  have hL0 : 0 ≤ (|a + b| ^ 3 + |a - b| ^ 3) / 2 := by positivity
  have key1 : (a ^ 2 + 2 * b ^ 2) ^ 3 - (a ^ 3 + 3 * a * b ^ 2) ^ 2 =
      3 * (a * b ^ 2) ^ 2 + 8 * (b ^ 3) ^ 2 := by ring
  have key2 : (a ^ 2 + 2 * b ^ 2) ^ 3 - (3 * a ^ 2 * b + b ^ 3) ^ 2 =
      a ^ 2 * (a ^ 2 - 3 / 2 * b ^ 2) ^ 2 + 15 / 4 * a ^ 2 * b ^ 4 + 7 * b ^ 6 := by ring
  have hk1 : 0 ≤ 3 * (a * b ^ 2) ^ 2 + 8 * (b ^ 3) ^ 2 := by positivity
  have hk2 : 0 ≤ a ^ 2 * (a ^ 2 - 3 / 2 * b ^ 2) ^ 2 + 15 / 4 * a ^ 2 * b ^ 4 + 7 * b ^ 6 := by
    positivity
  have hsq : ((|a + b| ^ 3 + |a - b| ^ 3) / 2) ^ 2 ≤ (a ^ 2 + 2 * b ^ 2) ^ 3 := by
    rcases le_total 0 (a + b) with h1 | h1 <;> rcases le_total 0 (a - b) with h2 | h2
    · rw [abs_of_nonneg h1, abs_of_nonneg h2]
      have : ((a + b) ^ 3 + (a - b) ^ 3) / 2 = a ^ 3 + 3 * a * b ^ 2 := by ring
      rw [this]; linarith
    · rw [abs_of_nonneg h1, abs_of_nonpos h2]
      have : ((a + b) ^ 3 + (-(a - b)) ^ 3) / 2 = 3 * a ^ 2 * b + b ^ 3 := by ring
      rw [this]; linarith
    · rw [abs_of_nonpos h1, abs_of_nonneg h2]
      have : ((-(a + b)) ^ 3 + (a - b) ^ 3) / 2 = -(3 * a ^ 2 * b + b ^ 3) := by ring
      rw [this, neg_sq]; linarith
    · rw [abs_of_nonpos h1, abs_of_nonpos h2]
      have : ((-(a + b)) ^ 3 + (-(a - b)) ^ 3) / 2 = -(a ^ 3 + 3 * a * b ^ 2) := by ring
      rw [this, neg_sq]; linarith
  have e : (a ^ 2 + 2 * b ^ 2) ^ ((3 : ℝ) / 2) = Real.sqrt ((a ^ 2 + 2 * b ^ 2) ^ 3) := by
    rw [Real.sqrt_eq_rpow, show ((a ^ 2 + 2 * b ^ 2) ^ 3 : ℝ) =
      (a ^ 2 + 2 * b ^ 2) ^ ((3 : ℕ) : ℝ) by rw [Real.rpow_natCast], ← Real.rpow_mul hR0]
    norm_num
  rw [e, ← Real.sqrt_sq hL0]
  exact Real.sqrt_le_sqrt hsq

noncomputable def A2 (n : ℕ) (f : Cube n → ℝ) : ℝ := (∑ x, f x ^ 2) / 2 ^ n
noncomputable def A3 (n : ℕ) (f : Cube n → ℝ) : ℝ := (∑ x, |f x| ^ 3) / 2 ^ n

lemma sum_cube_succ (n : ℕ) (F : Cube (n + 1) → ℝ) :
    ∑ x, F x = ∑ y : Cube n, (F (Fin.cons false y) + F (Fin.cons true y)) := by
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro y _
  simp only [Fin.consEquiv, Equiv.coe_fn_mk]
  ring

lemma rpow_sq_three_halves (t : ℝ) : (t ^ 2) ^ ((3 : ℝ) / 2) = |t| ^ 3 := by
  rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t)]
  norm_num

lemma rpow_cube_two_thirds (t : ℝ) (ht : 0 ≤ t) : (t ^ 3) ^ ((2 : ℝ) / 3) = t ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
  norm_num

lemma A2_nonneg (n : ℕ) (f : Cube n → ℝ) : 0 ≤ A2 n f := by unfold A2; positivity
lemma A3_nonneg (n : ℕ) (f : Cube n → ℝ) : 0 ≤ A3 n f := by unfold A3; positivity

end W42H

namespace W42H

lemma minkowski_step (n : ℕ) (g h : Cube n → ℝ) :
    (∑ y : Cube n, (g y ^ 2 + 2 * h y ^ 2) ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) ≤
      (∑ y : Cube n, |g y| ^ 3) ^ ((2 : ℝ) / 3) + 2 * (∑ y : Cube n, |h y| ^ 3) ^ ((2 : ℝ) / 3) := by
  have hM := Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := fun y => g y ^ 2)
    (g := fun y => 2 * h y ^ 2) (p := (3 : ℝ) / 2) (by norm_num)
    (fun y _ => by positivity) (fun y _ => by positivity)
  have e1 : (1 : ℝ) / (3 / 2) = 2 / 3 := by norm_num
  rw [e1] at hM
  have e2 : ∀ y : Cube n, (g y ^ 2) ^ ((3 : ℝ) / 2) = |g y| ^ 3 := fun y => rpow_sq_three_halves _
  have e3 : ∀ y : Cube n, (2 * h y ^ 2) ^ ((3 : ℝ) / 2) = (2 : ℝ) ^ ((3 : ℝ) / 2) * |h y| ^ 3 := by
    intro y
    rw [Real.mul_rpow (by norm_num) (by positivity), rpow_sq_three_halves]
  simp_rw [e2, e3] at hM
  rw [← Finset.mul_sum, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by norm_num)] at hM
  norm_num at hM
  exact hM

theorem hyper : ∀ (n d : ℕ) (f : Cube n → ℝ), Deg n d f →
    A3 n f ^ ((2 : ℝ) / 3) ≤ 2 ^ d * A2 n f
  | 0, d, f, _ => by
      unfold A3 A2
      rw [Fintype.sum_unique, Fintype.sum_unique]
      simp only [pow_zero, div_one]
      rw [rpow_cube_two_thirds _ (abs_nonneg _), sq_abs]
      have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
      nlinarith [sq_nonneg (f default)]
  | n + 1, d, f, ⟨g, h, hg, hhz, hh, hf⟩ => by
      have IHg := hyper n d g hg
      have IHh := hyper n (d - 1) h hh
      have hfF : ∀ y, f (Fin.cons false y) = g y + h y := by
        intro y; rw [hf]; simp [sg]
      have hfT : ∀ y, f (Fin.cons true y) = g y - h y := by
        intro y; rw [hf]; simp [sg]; ring
      have h2n : (0 : ℝ) < 2 ^ n := by positivity
      -- the 2-norm splits
      have hA2 : A2 (n + 1) f = A2 n g + A2 n h := by
        unfold A2
        rw [sum_cube_succ]
        simp_rw [hfF, hfT]
        have e : ∀ y : Cube n, (g y + h y) ^ 2 + (g y - h y) ^ 2 = 2 * (g y ^ 2 + h y ^ 2) := by
          intro y; ring
        simp_rw [e]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, pow_succ]
        field_simp
      -- the 3-norm is controlled by the two-point inequality
      have hA3 : A3 (n + 1) f ≤ (∑ y : Cube n, (g y ^ 2 + 2 * h y ^ 2) ^ ((3 : ℝ) / 2)) / 2 ^ n := by
        unfold A3
        rw [sum_cube_succ]
        simp_rw [hfF, hfT]
        have hpt : ∀ y : Cube n, |g y + h y| ^ 3 + |g y - h y| ^ 3 ≤
            2 * (g y ^ 2 + 2 * h y ^ 2) ^ ((3 : ℝ) / 2) := by
          intro y; have := two_point (g y) (h y); linarith
        have hs := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => hpt y)
        rw [← Finset.mul_sum] at hs
        rw [pow_succ, div_le_div_iff₀ (by positivity) h2n]
        nlinarith
      have hT0 : 0 ≤ ∑ y : Cube n, (g y ^ 2 + 2 * h y ^ 2) ^ ((3 : ℝ) / 2) :=
        Finset.sum_nonneg fun y _ => by positivity
      have hstep : A3 (n + 1) f ^ ((2 : ℝ) / 3) ≤
          A3 n g ^ ((2 : ℝ) / 3) + 2 * A3 n h ^ ((2 : ℝ) / 3) := by
        calc A3 (n + 1) f ^ ((2 : ℝ) / 3)
            ≤ ((∑ y : Cube n, (g y ^ 2 + 2 * h y ^ 2) ^ ((3 : ℝ) / 2)) / 2 ^ n) ^ ((2 : ℝ) / 3) :=
              Real.rpow_le_rpow (A3_nonneg _ _) hA3 (by norm_num)
          _ = (∑ y : Cube n, (g y ^ 2 + 2 * h y ^ 2) ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) /
                ((2 : ℝ) ^ n) ^ ((2 : ℝ) / 3) := Real.div_rpow hT0 h2n.le _
          _ ≤ ((∑ y : Cube n, |g y| ^ 3) ^ ((2 : ℝ) / 3) +
                2 * (∑ y : Cube n, |h y| ^ 3) ^ ((2 : ℝ) / 3)) / ((2 : ℝ) ^ n) ^ ((2 : ℝ) / 3) :=
              div_le_div_of_nonneg_right (minkowski_step n g h) (by positivity)
          _ = A3 n g ^ ((2 : ℝ) / 3) + 2 * A3 n h ^ ((2 : ℝ) / 3) := by
              unfold A3
              rw [Real.div_rpow (Finset.sum_nonneg fun y _ => by positivity) h2n.le,
                Real.div_rpow (Finset.sum_nonneg fun y _ => by positivity) h2n.le]
              ring
      rw [hA2]
      by_cases hd : d = 0
      · have h0 : h = fun _ => 0 := hhz hd
        have hA3h : A3 n h = 0 := by rw [h0]; simp [A3]
        have hA2h : A2 n h = 0 := by rw [h0]; simp [A2]
        rw [hA3h, Real.zero_rpow (by norm_num)] at hstep
        rw [hA2h, add_zero]
        linarith
      · have e : (2 : ℝ) ^ d = 2 * 2 ^ (d - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [e] at IHg ⊢
        linarith

end W42H

namespace W42H

noncomputable def odSupp' {n : ℕ} (a : Bits n) : Finset (Fin n) :=
  Finset.univ.filter fun i => a i = true

lemma card_weight {n : ℕ} (j : ℕ) :
    (Finset.univ.filter fun a : Bits n => weight a = j).card = n.choose j := by
  have hc := Finset.card_powersetCard j (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin] at hc
  rw [← hc]
  apply Finset.card_nbij' (fun a => odSupp' a) (fun s i => decide (i ∈ s))
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
    have hc : (odSupp' a).card = weight a := rfl
    simp [Finset.mem_powersetCard, hc, ha]
  · intro s hs
    have hs' := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hs)
    have hf : (Finset.univ.filter fun i => decide (i ∈ s) = true) = s := by ext i; simp
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    unfold weight
    rw [hf]; exact hs'.2
  · intro a ha
    funext i
    simp [odSupp']
  · intro s hs
    ext i
    simp [odSupp']

lemma wt_eq {n : ℕ} (x : Cube n) : wt x = (weight x : ℝ) := by
  unfold wt weight
  rw [Finset.sum_boole]

lemma weight_le {n : ℕ} (x : Bits n) : weight x ≤ n := by
  unfold weight
  calc (Finset.univ.filter fun i => x i = true).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_filter_le _ _
    _ = n := by simp

lemma sum_by_weight (n : ℕ) (φ : ℕ → ℝ) :
    ∑ x : Cube n, φ (weight x) = ∑ w ∈ Finset.range (n + 1), (n.choose w : ℝ) * φ w := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
    (g := fun x : Cube n => weight x) (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (weight_le x)))]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])]
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  have := card_weight (n := n) w
  exact_mod_cast this

theorem main33 (n d : ℕ) (f : Polynomial ℝ) (hf : f.natDegree ≤ d)
    (hnorm : ∑ w ∈ Finset.range (n + 1), piBin n w * f.eval (w : ℝ) ^ 2 = 1)
    (S : Finset ℕ) (hS : S ⊆ Finset.range (n + 1)) :
    ∑ w ∈ S, piBin n w * f.eval (w : ℝ) ^ 2 ≤
      (2 : ℝ) ^ d * (∑ w ∈ S, piBin n w) ^ ((1 : ℝ) / 3) := by
  set F : Cube n → ℝ := fun x => f.eval (wt x) with hF
  have hdeg : Deg n d F := deg_poly n d f hf
  have hyp := hyper n d F hdeg
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  -- normalization: A2 F = 1
  have hA2 : A2 n F = 1 := by
    unfold A2
    have e := sum_by_weight n (fun w => f.eval (w : ℝ) ^ 2)
    simp only [hF, wt_eq]
    rw [e, ← hnorm, Finset.sum_div]
    apply Finset.sum_congr rfl; intro w _
    unfold piBin; ring
  rw [hA2, mul_one] at hyp
  -- the set A = {x : weight x ∈ S}
  have hSsum : ∑ w ∈ S, piBin n w * f.eval (w : ℝ) ^ 2 =
      (∑ x : Cube n, F x ^ 2 * (if weight x ∈ S then 1 else 0)) / 2 ^ n := by
    have e := sum_by_weight n (fun w => f.eval (w : ℝ) ^ 2 * (if w ∈ S then 1 else 0))
    calc ∑ w ∈ S, piBin n w * f.eval (w : ℝ) ^ 2
        = ∑ w ∈ S, (n.choose w : ℝ) * (f.eval (w : ℝ) ^ 2 * (if w ∈ S then 1 else 0)) / 2 ^ n := by
          apply Finset.sum_congr rfl; intro w hw
          simp only [hw, if_true, mul_one]
          unfold piBin; ring
      _ = ∑ w ∈ Finset.range (n + 1),
            (n.choose w : ℝ) * (f.eval (w : ℝ) ^ 2 * (if w ∈ S then 1 else 0)) / 2 ^ n :=
          Finset.sum_subset hS (fun w _ hw => by simp [hw])
      _ = (∑ w ∈ Finset.range (n + 1),
            (n.choose w : ℝ) * (f.eval (w : ℝ) ^ 2 * (if w ∈ S then 1 else 0))) / 2 ^ n :=
          (Finset.sum_div _ _ _).symm
      _ = (∑ x : Cube n, F x ^ 2 * (if weight x ∈ S then 1 else 0)) / 2 ^ n := by
          rw [← e]; simp only [hF, wt_eq]
  have hPS : ∑ w ∈ S, piBin n w = (∑ x : Cube n, (if weight x ∈ S then (1 : ℝ) else 0)) / 2 ^ n := by
    have e := sum_by_weight n (fun w => (if w ∈ S then (1 : ℝ) else 0))
    calc ∑ w ∈ S, piBin n w
        = ∑ w ∈ S, (n.choose w : ℝ) * (if w ∈ S then (1 : ℝ) else 0) / 2 ^ n := by
          apply Finset.sum_congr rfl; intro w hw
          simp only [hw, if_true, mul_one]
          unfold piBin; ring
      _ = ∑ w ∈ Finset.range (n + 1), (n.choose w : ℝ) * (if w ∈ S then (1 : ℝ) else 0) / 2 ^ n :=
          Finset.sum_subset hS (fun w _ hw => by simp [hw])
      _ = (∑ w ∈ Finset.range (n + 1), (n.choose w : ℝ) * (if w ∈ S then (1 : ℝ) else 0)) / 2 ^ n :=
          (Finset.sum_div _ _ _).symm
      _ = (∑ x : Cube n, (if weight x ∈ S then (1 : ℝ) else 0)) / 2 ^ n := by rw [← e]
  -- Hölder with exponents 3/2 and 3
  have hpq : Real.HolderConjugate ((3 : ℝ) / 2) 3 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) (f := fun x : Cube n => F x ^ 2)
    (g := fun x : Cube n => if weight x ∈ S then (1 : ℝ) else 0) hpq
    (fun x _ => by positivity) (fun x _ => by split_ifs <;> norm_num)
  have e1 : ∀ x : Cube n, (F x ^ 2) ^ ((3 : ℝ) / 2) = |F x| ^ 3 := fun x => rpow_sq_three_halves _
  have e2 : ∀ x : Cube n, (if weight x ∈ S then (1 : ℝ) else 0) ^ (3 : ℝ) =
      (if weight x ∈ S then (1 : ℝ) else 0) := by
    intro x; split_ifs <;> simp
  simp_rw [e1, e2] at hH
  rw [show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num] at hH
  -- divide by 2^n
  set P := ∑ x : Cube n, |F x| ^ 3 with hP
  set C := ∑ x : Cube n, (if weight x ∈ S then (1 : ℝ) else 0) with hC
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun x _ => by positivity
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num
  have hsplit : (2 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ ((2 : ℝ) / 3) * ((2 : ℝ) ^ n) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_add h2n]; norm_num
  rw [hSsum, hPS]
  calc (∑ x : Cube n, F x ^ 2 * (if weight x ∈ S then 1 else 0)) / 2 ^ n
      ≤ P ^ ((2 : ℝ) / 3) * C ^ ((1 : ℝ) / 3) / 2 ^ n := div_le_div_of_nonneg_right hH h2n.le
    _ = (P / 2 ^ n) ^ ((2 : ℝ) / 3) * (C / 2 ^ n) ^ ((1 : ℝ) / 3) := by
        rw [Real.div_rpow hP0 h2n.le, Real.div_rpow hC0 h2n.le]
        conv_lhs => rw [hsplit]
        field_simp
    _ ≤ (2 : ℝ) ^ d * (C / 2 ^ n) ^ ((1 : ℝ) / 3) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact hyp

end W42H

/-- **Lemma 33** (Hypercontractive mass bound; arXiv:2609.31596v1, Lemma 33, p. 75). Let
`f : {0, …, n} → ℝ` be any polynomial of degree at most `d`, normalized so that
`∑_{w=0}^n π(w) f(w)² = 1`. Then for any subset `S ⊆ {0, …, n}`,
`∑_{w∈S} π(w) f(w)² ≤ 2^d (∑_{w∈S} π(w))^{1/3}` (E30). -/
theorem solution (n d : ℕ) (f : Polynomial ℝ) (hf : f.natDegree ≤ d)
    (hnorm : ∑ w ∈ Finset.range (n + 1), piBin n w * f.eval (w : ℝ) ^ 2 = 1)
    (S : Finset ℕ) (hS : S ⊆ Finset.range (n + 1)) :
    ∑ w ∈ S, piBin n w * f.eval (w : ℝ) ^ 2 ≤
      (2 : ℝ) ^ d * (∑ w ∈ S, piBin n w) ^ ((1 : ℝ) / 3) :=
  W42H.main33 n d f hf hnorm S hS
