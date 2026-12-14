-- Prove2me | solution 1 for KissingNumber.NegativeGraph.cycle_41_two_small_edge_vertices
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-14T19:36:29.804964+00:00
-- url     : https://prove2.me/submissions/51b74c50-0d82-4332-a5a4-6e32bba14060

import Definitions.hex_77.hex_0a.Def_KissingNumber
open scoped BigOperators InnerProductSpace

set_option autoImplicit false

/-! An unconditional structural restriction for arbitrary 41-point codes:
sets with all absolute inner products at most one half have size at most 20.
Frobenius projection onto trace-free symmetric matrices gives the elementary
quartic LP inequality. No assumption of antipodal symmetry is used. -/

open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096

namespace KissingNumber
namespace NegativeGraph

abbrev Axes := Fin 5 × Fin 5

noncomputable def dot {ι : Type} [Fintype ι] (a b : ι → ℝ) : ℝ := ∑ k, a k * b k

noncomputable def delta (a b : Fin 5) : ℝ := if a = b then 1 else 0

noncomputable def moment (x : Fin 5 → ℝ) (a : Axes) : ℝ :=
  x a.1 * x a.2 - delta a.1 a.2 / 5

noncomputable def projection (a b : Axes) : ℝ :=
  (delta a.1 b.1 * delta a.2 b.2 + delta a.1 b.2 * delta a.2 b.1) / 2 -
  delta a.1 a.2 * delta b.1 b.2 / 5

lemma moment_symm (x : Fin 5 → ℝ) (a b : Fin 5) :
    moment x (a,b) = moment x (b,a) := by
  simp only [moment]
  rw [mul_comm (x a) (x b)]
  simp [delta, eq_comm]

lemma moment_trace (x : Fin 5 → ℝ) (hx : dot x x = 1) :
    ∑ a : Fin 5, moment x (a,a) = 0 := by
  simp [moment, delta, Finset.sum_sub_distrib]
  change dot x x - 1 = 0
  simp [hx]

lemma projection_moment (x : Fin 5 → ℝ) (hx : dot x x = 1) (a : Axes) :
    (∑ b, projection a b * moment x b) = moment x a := by
  classical
  rcases a with ⟨u,v⟩
  calc
    _ = (∑ b : Axes, delta u b.1 * (delta v b.2 * moment x b)) / 2 +
        (∑ b : Axes, delta v b.1 * (delta u b.2 * moment x b)) / 2 -
        delta u v * (∑ b : Fin 5, moment x (b,b)) / 5 := by
      have hd : (∑ b : Axes, delta b.1 b.2 * moment x b) = ∑ b : Fin 5, moment x (b,b) := by
        simp [Fintype.sum_prod_type, delta]
      rw [← hd]
      simp only [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      simp only [projection, Prod.fst, Prod.snd]
      ring
    _ = _ := by
      rw [moment_trace x hx]
      simp [Fintype.sum_prod_type, delta, moment_symm x v u]

private def idelta (a b : Fin 5) : ℤ := if a = b then 1 else 0

private def projectionNum (a b : Axes) : ℤ :=
  5 * (idelta a.1 b.1 * idelta a.2 b.2 + idelta a.1 b.2 * idelta a.2 b.1) -
  2 * idelta a.1 a.2 * idelta b.1 b.2

private lemma cast_idelta (a b : Fin 5) : (idelta a b : ℝ) = delta a b := by
  by_cases h : a = b <;> simp [idelta, delta, h]

private lemma projection_eq (a b : Axes) : projection a b = (projectionNum a b : ℝ) / 10 := by
  simp only [projectionNum, projection, Int.cast_sub, Int.cast_mul, Int.cast_add,
    Int.cast_ofNat, cast_idelta]
  ring

lemma projection_norm_sq : (∑ a : Axes × Axes, (projection a.1 a.2)^2) = 14 := by
  have h : (∑ a : Axes × Axes, (projectionNum a.1 a.2)^2) = (1400 : ℤ) := by
    decide +kernel
  have hr := congrArg (fun k : ℤ => (k : ℝ)) h
  simp only [Int.cast_sum, Int.cast_pow, Int.cast_ofNat] at hr
  simp_rw [projection_eq, div_pow, ← Finset.sum_div, hr]
  norm_num

lemma dot_moment (x y : Fin 5 → ℝ) (hx : dot x x = 1) (hy : dot y y = 1) :
    dot (moment x) (moment y) = (dot x y)^2 - 1/5 := by
  classical
  have hd (w : Fin 5 → ℝ) : (∑ a : Axes, delta a.1 a.2 * (w a.1 * w a.2)) = dot w w := by
    simp [Fintype.sum_prod_type, delta, dot]
  have hdd : (∑ a : Axes, delta a.1 a.2 * delta a.1 a.2) = (5 : ℝ) := by
    rw [Fintype.sum_prod_type]
    have h (a b : Fin 5) : delta a b * delta a b = delta a b := by
      by_cases h : a = b <;> simp [delta, h]
    simp [h, delta]
  calc
    _ = (∑ a : Axes, (x a.1 * y a.1) * (x a.2 * y a.2)) -
        (∑ a : Axes, delta a.1 a.2 * (x a.1 * x a.2)) / 5 -
        (∑ a : Axes, delta a.1 a.2 * (y a.1 * y a.2)) / 5 +
        (∑ a : Axes, delta a.1 a.2 * delta a.1 a.2) / 25 := by
      simp only [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      unfold dot
      apply Finset.sum_congr rfl
      intro a _
      unfold moment
      ring
    _ = _ := by
      rw [hd, hd, hdd, hx, hy]
      simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, dot]
      ring

lemma sum_moment_nonneg {ι : Type} [Fintype ι] (S : ι → Axes → ℝ) :
    0 ≤ ∑ i, ∑ j, dot (S i) (S j) := by
  have h : (∑ i, ∑ j, dot (S i) (S j)) = ∑ a, (∑ i, S i a)^2 := by
    rw [← Fintype.sum_prod_type (fun i : ι × ι => dot (S i.1) (S i.2))]
    unfold dot
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
  rw [h]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma dot_energy {ι : Type} [Fintype ι] (S : ι → Axes → ℝ) :
    (∑ i, ∑ j, (dot (S i) (S j))^2) =
      ∑ a : Axes × Axes, (∑ i, S i a.1 * S i a.2)^2 := by
  rw [← Fintype.sum_prod_type (fun i : ι × ι => (dot (S i.1) (S i.2))^2)]
  have h₁ (i : ι × ι) : (dot (S i.1) (S i.2))^2 =
      ∑ a : Axes × Axes, (S i.1 a.1 * S i.1 a.2) * (S i.2 a.1 * S i.2 a.2) := by
    rw [Fintype.sum_prod_type]
    simp only [dot, sq, Finset.sum_mul_sum]
    iterate 2 (apply Finset.sum_congr rfl; intro _ _)
    ring
  have h₂ (a : Axes × Axes) : (∑ i, S i a.1 * S i a.2)^2 =
      ∑ i : ι × ι, (S i.1 a.1 * S i.1 a.2) * (S i.2 a.1 * S i.2 a.2) := by
    rw [Fintype.sum_prod_type]
    simp [sq, Finset.sum_mul_sum]
  simp_rw [h₁, h₂]
  exact Finset.sum_comm

lemma moment_energy {ι : Type} [Fintype ι] (x : ι → Fin 5 → ℝ)
    (hx : ∀ i, dot (x i) (x i) = 1) :
    ((Fintype.card ι : ℝ) * (4/5))^2 ≤ 14 *
      ∑ i, ∑ j, (dot (moment (x i)) (moment (x j)))^2 := by
  let S := fun i => moment (x i)
  let B : Axes × Axes → ℝ := fun a => ∑ i, S i a.1 * S i a.2
  let P : Axes × Axes → ℝ := fun a => projection a.1 a.2
  have h : (∑ a, P a * B a) = (Fintype.card ι : ℝ) * (4/5) := by
    simp only [B, P, S, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hi (i : ι) : (∑ a : Axes × Axes, projection a.1 a.2 *
        (moment (x i) a.1 * moment (x i) a.2)) = 4/5 := by
      rw [Fintype.sum_prod_type]
      have hab (a : Axes) : (∑ b, projection a b * (moment (x i) a * moment (x i) b)) =
          moment (x i) a * moment (x i) a := by
        calc
          _ = moment (x i) a * (∑ b, projection a b * moment (x i) b) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun b _ => ?_)
            ring
          _ = _ := by rw [projection_moment (x i) (hx i) a]
      simp_rw [hab]
      change dot (moment (x i)) (moment (x i)) = _
      rw [dot_moment _ _ (hx i) (hx i), hx i]
      norm_num
    simp only [hi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ P B
  rw [h] at hc
  exact hc.trans_eq (by rw [projection_norm_sq, dot_energy])

end NegativeGraph
end KissingNumber

open scoped BigOperators InnerProductSpace

namespace KissingNumber.NegativeGraph

noncomputable def quartic (t : ℝ) : ℝ := t^2 * (t^2 - 1/4)

lemma quartic_on_interval {t : ℝ} (h : |t| ≤ 1/2) : quartic t ≤ 0 := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have hs : t^2 ≤ 1/4 := by nlinarith [mul_nonneg (by linarith : 0 ≤ t + 1/2) (sub_nonneg.mpr hu)]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hs)

lemma quartic_eq_zero {t : ℝ} (h : quartic t = 0) : t^2 = 0 ∨ t^2 = 1/4 := by
  rw [quartic, mul_eq_zero] at h
  exact h.imp id (fun h => sub_eq_zero.mp h)

lemma quartic_expansion {ι : Type} [Fintype ι] (x : ι → Fin 5 → ℝ)
    (hx : ∀ i, dot (x i) (x i) = 1) :
    (∑ i, ∑ j, quartic (dot (x i) (x j))) =
      (∑ i, ∑ j, (dot (moment (x i)) (moment (x j)))^2) +
      (3/20) * (∑ i, ∑ j, dot (moment (x i)) (moment (x j))) -
      (Fintype.card ι : ℝ)^2 / 100 := by
  have h (i j : ι) : quartic (dot (x i) (x j)) =
      (dot (moment (x i)) (moment (x j)))^2 +
      (3/20) * dot (moment (x i)) (moment (x j)) - 1/100 := by
    rw [dot_moment _ _ (hx i) (hx j)]
    unfold quartic
    ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

lemma quartic_energy {ι : Type} [Fintype ι] (x : ι → Fin 5 → ℝ)
    (hx : ∀ i, dot (x i) (x i) = 1) :
    (Fintype.card ι : ℝ)^2 / 28 +
      (3/20) * (∑ i, ∑ j, dot (moment (x i)) (moment (x j))) ≤
        ∑ i, ∑ j, quartic (dot (x i) (x j)) := by
  rw [quartic_expansion x hx]
  nlinarith only [moment_energy x hx]

private lemma compare_to_diagonal {ι : Type} [Fintype ι] [DecidableEq ι]
    (x : ι → Fin 5 → ℝ) (hx : ∀ i, dot (x i) (x i) = 1)
    (hsep : ∀ i j, i ≠ j → |dot (x i) (x j)| ≤ 1/2) (i j : ι) :
    quartic (dot (x i) (x j)) ≤ if i = j then 3/4 else 0 := by
  by_cases h : i = j
  · subst j
    norm_num [hx, quartic]
  · simpa [h] using quartic_on_interval (hsep i j h)

private lemma trace_free_zero {ι : Type} [Fintype ι] (S : ι → Axes → ℝ)
    (h : ∑ i, ∑ j, dot (S i) (S j) = 0) (a : Axes) : ∑ i, S i a = 0 := by
  have he : (∑ i, ∑ j, dot (S i) (S j)) = ∑ a, (∑ i, S i a)^2 := by
    rw [← Fintype.sum_prod_type (fun i : ι × ι => dot (S i.1) (S i.2))]
    unfold dot
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
  rw [he, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at h
  exact mul_self_eq_zero.mp (by simpa only [pow_two] using h a (Finset.mem_univ a))

private lemma zero_row {ι : Type} [Fintype ι] (S : ι → Axes → ℝ)
    (h : ∀ a, ∑ i, S i a = 0) (i : ι) : ∑ j, dot (S i) (S j) = 0 := by
  simp only [dot]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, h]

/-- The projective cardinality bound in dimension five, via degree four and
    an integrality obstruction at the equality case. -/
theorem projective_cap {ι : Type} [Fintype ι] (x : ι → Fin 5 → ℝ)
    (hx : ∀ i, dot (x i) (x i) = 1)
    (hsep : ∀ i j, i ≠ j → |dot (x i) (x j)| ≤ 1/2) : Fintype.card ι ≤ 20 := by
  classical
  let D (i j : ι) : ℝ := if i = j then 3/4 else 0
  let G (i j : ι) : ℝ := quartic (dot (x i) (x j))
  have hD : (∑ i, ∑ j, D i j) = (Fintype.card ι : ℝ) * (3/4) := by
    simp [D]
  have hle (i j : ι) : G i j ≤ D i j := compare_to_diagonal x hx hsep _ _
  have htot : (∑ i, ∑ j, G i j) ≤ (Fintype.card ι : ℝ) * (3/4) := by
    rw [← hD]
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hle i j))
  have he := quartic_energy x hx
  have hm := sum_moment_nonneg (fun i => moment (x i))
  by_contra! hcap
  have hn : (21 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcap
  have hnr : (Fintype.card ι : ℝ) = 21 := by
    change _ ≤ ∑ i, ∑ j, G i j at he
    nlinarith [sq_nonneg ((Fintype.card ι : ℝ) - 21)]
  have hnc : Fintype.card ι = 21 := by exact_mod_cast hnr
  have heq : (∑ i, ∑ j, G i j) = (Fintype.card ι : ℝ) * (3/4) := by
    change _ ≤ ∑ i, ∑ j, G i j at he
    rw [hnr] at he htot ⊢
    linarith
  have hmeq : (∑ i, ∑ j, dot (moment (x i)) (moment (x j))) = 0 := by
    change _ ≤ ∑ i, ∑ j, G i j at he
    rw [heq, hnr] at he
    linarith
  have hgap : (∑ i, ∑ j, (D i j - G i j)) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    rw [heq, hD, sub_self]
  have hzero (i j : ι) : G i j = D i j := by
    have hh (p q : ι) : 0 ≤ D p q - G p q := sub_nonneg.mpr (hle p q)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun p _ => Finset.sum_nonneg (fun q _ => hh p q))).mp hgap i (Finset.mem_univ i)
    exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun q _ => hh i q)).mp hi j (Finset.mem_univ j))).symm
  let i : ι := Classical.choice (Fintype.card_pos_iff.mp (by omega))
  have hrow := zero_row (fun j => moment (x j)) (trace_free_zero _ hmeq) i
  simp_rw [dot_moment _ _ (hx i) (hx _), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hnr] at hrow
  have hterm (j : ι) : (dot (x i) (x j))^2 =
      (if j = i then 1 else 0) + (if j ≠ i ∧ (dot (x i) (x j))^2 = 1/4 then 1/4 else 0) := by
    by_cases hij : j = i
    · subst j
      simp [hx]
    have hz : quartic (dot (x i) (x j)) = 0 := by
      simpa [G, D, Ne.symm hij] using hzero i j
    rcases quartic_eq_zero hz with h | h <;> norm_num [hij, h]
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib] at hrow
  rw [show (∑ j : ι, if j = i then (1 : ℝ) else 0) = 1 by simp, ← Finset.sum_filter] at hrow
  simp only [Finset.sum_const, nsmul_eq_mul] at hrow
  let d := (Finset.univ.filter (fun j : ι => j ≠ i ∧ (dot (x i) (x j))^2 = 1/4)).card
  change 1 + (d : ℝ) * (1/4) - 21 * (1/5) = 0 at hrow
  have hintegral : ((d : ℝ) * 5) = 64 := by linarith
  have impossible : d * 5 = 64 := by exact_mod_cast hintegral
  omega

end KissingNumber.NegativeGraph

open scoped BigOperators
namespace KissingNumber.NegativeGraph

abbrev MomentCoordinates := Axes ⊕ (Axes × Axes)

/-- Feature for the centered, shifted projective quartic. Its norm and inner
products use the ordinary dot product on the indicated finite real coordinates. -/
noncomputable def quarticFeature (s : ℝ) (x : Fin 5 → ℝ) : MomentCoordinates → ℝ
  | .inl a => Real.sqrt (2/5-s) * moment x a
  | .inr (a,b) => moment x a * moment x b - (2/35)*projection a b

private lemma feature_projection (x : Fin 5 → ℝ) (hx : dot x x = 1) :
    (∑ a : Axes × Axes, (moment x a.1 * moment x a.2) * projection a.1 a.2) = 4/5 := by
  rw [Fintype.sum_prod_type]
  have h (a : Axes) : (∑ b, (moment x a * moment x b) * projection a b) = (moment x a)^2 := by
    calc
      _ = moment x a * (∑ b, projection a b * moment x b) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = _ := by rw [projection_moment x hx, sq]
  simp_rw [h, sq]
  change dot (moment x) (moment x) = _
  rw [dot_moment x x hx hx, hx]
  norm_num

private lemma tensor_pair (a b : Axes → ℝ) :
    (∑ p : Axes × Axes, (a p.1 * a p.2) * (b p.1 * b p.2)) = (dot a b)^2 := by
  rw [Fintype.sum_prod_type, dot, sq, Finset.sum_mul_sum]
  iterate 2 (apply Finset.sum_congr rfl; intro _ _)
  ring

noncomputable def shiftedQuartic (s t : ℝ) := t^2*(t^2-s) - (3/35-s/5)

theorem dot_quarticFeature (s : ℝ) (hs : s ≤ 2/5) (x y : Fin 5 → ℝ)
    (hx : dot x x = 1) (hy : dot y y = 1) :
    dot (quarticFeature s x) (quarticFeature s y) = shiftedQuartic s (dot x y) := by
  change (∑ a, quarticFeature s x a * quarticFeature s y a) = _
  rw [Fintype.sum_sum_type]
  have h₁ : (∑ a : Axes, quarticFeature s x (.inl a) * quarticFeature s y (.inl a)) =
      (2/5-s)*dot (moment x) (moment y) := by
    unfold dot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [quarticFeature]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (sub_nonneg.mpr hs)]
  have h₂ : (∑ a : Axes × Axes, quarticFeature s x (.inr a) * quarticFeature s y (.inr a)) =
      (dot (moment x) (moment y))^2 - (2/35)*(4/5) - (2/35)*(4/5) + (2/35)^2*14 := by
    have h (p : Axes × Axes) : quarticFeature s x (.inr p) * quarticFeature s y (.inr p) =
        (moment x p.1 * moment x p.2)*(moment y p.1 * moment y p.2) -
        (2/35)*((moment x p.1 * moment x p.2)*projection p.1 p.2) -
        (2/35)*((moment y p.1 * moment y p.2)*projection p.1 p.2) +
        (2/35)^2*(projection p.1 p.2)^2 := by
      rcases p with ⟨a,b⟩
      simp only [quarticFeature]
      ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      tensor_pair, feature_projection x hx, feature_projection y hy, projection_norm_sq]
  rw [h₁, h₂, dot_moment x y hx hy]
  unfold shiftedQuartic
  ring

/-- Squared feature distance, expressed entirely in the original Gram entry. -/
theorem quarticFeature_distance_sq (s : ℝ) (hs : s ≤ 2/5) (x y : Fin 5 → ℝ)
    (hx : dot x x = 1) (hy : dot y y = 1) :
    (∑ a, (quarticFeature s x a - quarticFeature s y a)^2) =
      2*(1-(dot x y)^2)*((dot x y)^2+1-s) := by
  have he (a : MomentCoordinates) :
      (quarticFeature s x a - quarticFeature s y a)^2 =
        quarticFeature s x a * quarticFeature s x a +
        quarticFeature s y a * quarticFeature s y a -
        2*(quarticFeature s x a * quarticFeature s y a) := by ring
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  change dot (quarticFeature s x) (quarticFeature s x) +
    dot (quarticFeature s y) (quarticFeature s y) -
    2*dot (quarticFeature s x) (quarticFeature s y) = _
  rw [dot_quarticFeature s hs x x hx hx, dot_quarticFeature s hs y y hy hy,
    dot_quarticFeature s hs x y hx hy, hx, hy]
  unfold shiftedQuartic
  ring

theorem dot_sum_quarticFeature {ι : Type*} [Fintype ι] (s : ℝ) (hs : s ≤ 2/5)
    (x : ι → Fin 5 → ℝ) (hx : ∀ i, dot (x i) (x i) = 1) :
    (∑ a, (∑ i, quarticFeature s (x i) a)^2) =
      ∑ i, ∑ j, shiftedQuartic s (dot (x i) (x j)) := by
  simp_rw [← dot_quarticFeature s hs _ _ (hx _) (hx _)]
  rw [← Fintype.sum_prod_type (fun i : ι × ι =>
    dot (quarticFeature s (x i.1)) (quarticFeature s (x i.2)))]
  unfold dot
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type]

end KissingNumber.NegativeGraph

open scoped BigOperators
namespace KissingNumber.NegativeGraph

/-- A local exchange relates two Gram energy bounds by the exact distance
between the feature vectors of the two exchanged points. -/
theorem witnessSwap_sq {ι : Type*} [Fintype ι] (s : ℝ) (hs : s ≤ 2/5)
    (x : ι → Fin 5 → ℝ) (u v : Fin 5 → ℝ)
    (hu : dot u u = 1) (hv : dot v v = 1) (B₁ B₂ : ℝ)
    (h₁ : (∑ a, ((∑ i, quarticFeature s (x i) a) + quarticFeature s u a)^2) ≤ B₁)
    (h₂ : (∑ a, ((∑ i, quarticFeature s (x i) a) + quarticFeature s v a)^2) ≤ B₂) :
    2*(1-(dot u v)^2)*((dot u v)^2+1-s) ≤ 2*(B₁+B₂) := by
  rw [← quarticFeature_distance_sq s hs u v hu hv]
  have h (a : MomentCoordinates) : (quarticFeature s u a - quarticFeature s v a)^2 ≤
      2*((((∑ i, quarticFeature s (x i) a) + quarticFeature s u a)^2) +
        (((∑ i, quarticFeature s (x i) a) + quarticFeature s v a)^2)) := by
    nlinarith only [sq_nonneg ((2:ℝ)*(∑ i, quarticFeature s (x i) a) +
      quarticFeature s u a + quarticFeature s v a)]
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => h a)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  linarith only [hsum, h₁, h₂]

private lemma sum_pair_bound (f : Fin 21 → Fin 21 → ℝ) (C D : ℝ)
    (p q : Fin 21) (hpq : p ≠ q)
    (hd : ∀ i, f i i = D)
    (he : f p q ≤ C ∧ f q p ≤ C)
    (ho : ∀ i j, i ≠ j → ¬ (i = p ∧ j = q) → ¬ (i = q ∧ j = p) → f i j ≤ 0) :
    (∑ i, ∑ j, f i j) ≤ 21*D + 2*C := by
  let g (i j : Fin 21) := ((if i = j then D else 0) +
    (if i = p ∧ j = q then C else 0) + (if i = q ∧ j = p then C else 0))
  have h (i j : Fin 21) : f i j ≤ g i j := by
    by_cases h : i = j
    · subst j
      have h₁ : ¬(i = p ∧ i = q) := fun ⟨h₁,h₂⟩ => hpq (h₁.symm.trans h₂)
      have h₂ : ¬(i = q ∧ i = p) := fun ⟨hq',hp'⟩ => h₁ ⟨hp',hq'⟩
      simp [g, hd, h₁, h₂]
    by_cases hp : i = p ∧ j = q
    · rcases hp with ⟨rfl,rfl⟩
      simpa [g, hpq, hpq.symm] using he.1
    by_cases hq : i = q ∧ j = p
    · rcases hq with ⟨rfl,rfl⟩
      simpa [g, hpq, hpq.symm] using he.2
    simpa [g, h, hp, hq] using ho i j h hp hq
  calc
    _ ≤ ∑ i, ∑ j, g i j := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = _ := by
      have hterm (p q : Fin 21) : (∑ i : Fin 21, ∑ j : Fin 21,
          if i = p ∧ j = q then C else 0) = C := by
        have hrow (i : Fin 21) : (∑ j : Fin 21, if i = p ∧ j = q then C else 0) =
            if i = p then C else 0 := by
          by_cases hi : i = p <;> simp [hi]
        simp_rw [hrow]
        simp
      simp only [g, Finset.sum_add_distrib, hterm, Finset.sum_ite_eq, Finset.mem_univ,
        if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

noncomputable def rawQuartic (s t : ℝ) := t^2*(t^2-s)

/-- If just one pair in a 21-set can contribute positively, the feature
sum has a small squared norm in terms of the exceptional quartic value. -/
theorem witness_budget (s : ℝ) (hs : s ≤ 2/5) (x : Fin 21 → Fin 5 → ℝ)
    (hx : ∀ i, dot (x i) (x i) = 1) (p q : Fin 21) (hpq : p ≠ q) (C : ℝ)
    (he : rawQuartic s (dot (x p) (x q)) ≤ C)
    (ho : ∀ i j, i ≠ j → ¬ (i = p ∧ j = q) → ¬ (i = q ∧ j = p) →
      rawQuartic s (dot (x i) (x j)) ≤ 0) :
    (∑ a, (∑ i, quarticFeature s (x i) a)^2) ≤ 2*C + (336/5)*(s-1/4) := by
  rw [dot_sum_quarticFeature s hs x hx]
  have hev : rawQuartic s (dot (x q) (x p)) ≤ C := by simpa [dot, mul_comm] using he
  have hh := sum_pair_bound (fun i j => rawQuartic s (dot (x i) (x j))) C (1-s)
    p q hpq (fun i => by simp [hx i, rawQuartic]) ⟨he,hev⟩ ho
  have hh' (t : ℝ) : shiftedQuartic s t = rawQuartic s t - (3/35-s/5) := rfl
  simp_rw [hh', Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [hh]

end KissingNumber.NegativeGraph

open scoped BigOperators
namespace KissingNumber.NegativeGraph

/-- Evaluating a witness feature sum at an external unit vector controls
how much positive quartic contribution that vector must supply. -/
theorem witnessOutside_sq (s : ℝ) (hs : s ≤ 2/5) (x : Fin 21 → Fin 5 → ℝ)
    (hx : ∀ i, dot (x i) (x i) = 1) (y : Fin 5 → ℝ) (hy : dot y y = 1) (B C : ℝ)
    (hB : (∑ a, (∑ i, quarticFeature s (x i) a)^2) ≤ B)
    (hC : (∑ i, rawQuartic s (dot (x i) y)) ≤ C)
    (hC' : C ≤ 21*(3/35-s/5)) :
    (21*(3/35-s/5) - C)^2 ≤ B * shiftedQuartic s 1 := by
  let S : MomentCoordinates → ℝ := fun a => ∑ i, quarticFeature s (x i) a
  let Y := quarticFeature s y
  have hY : (∑ a, Y a ^ 2) = shiftedQuartic s 1 := by
    simp only [Y, sq]
    change dot (quarticFeature s y) (quarticFeature s y) = _
    rw [dot_quarticFeature s hs y y hy hy, hy]
  have hY0 : 0 ≤ shiftedQuartic s 1 := by
    rw [← hY]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSY : (∑ a, S a * Y a) = (∑ i, rawQuartic s (dot (x i) y)) - 21*(3/35-s/5) := by
    simp only [S, Finset.sum_mul]
    rw [Finset.sum_comm]
    change (∑ i, dot (quarticFeature s (x i)) (quarticFeature s y)) = _
    have he (t : ℝ) : shiftedQuartic s t = rawQuartic s t - (3/35-s/5) := rfl
    simp_rw [dot_quarticFeature s hs _ y (hx _) hy, he,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ S Y
  rw [hSY, hY] at hc
  have hn := mul_le_mul_of_nonneg_right hB hY0
  have hneg : 0 ≤ C - (∑ i, rawQuartic s (dot (x i) y)) := by linarith
  have hneg' : 0 ≤ 42*(3/35-s/5) - C - (∑ i, rawQuartic s (dot (x i) y)) := by linarith
  nlinarith only [hc, hn, mul_nonneg hneg hneg']

/-- At cutoff .726, a low one-edge witness cannot miss a vertex whose total
quartic incidence into the witness is at most twice the low-edge maximum. -/
theorem witnessOutside_light_726 (x : Fin 21 → Fin 5 → ℝ)
    (hx : ∀ i, dot (x i) (x i) = 1) (y : Fin 5 → ℝ) (hy : dot y y = 1)
    (p q : Fin 21) (hpq : p ≠ q)
    (he : rawQuartic ((1/2+1/250000:ℝ)^2) (dot (x p) (x q)) ≤
      rawQuartic ((1/2+1/250000:ℝ)^2) (726/1000))
    (ho : ∀ i j, i ≠ j → ¬ (i = p ∧ j = q) → ¬ (i = q ∧ j = p) →
      rawQuartic ((1/2+1/250000:ℝ)^2) (dot (x i) (x j)) ≤ 0)
    (hY : (∑ i, rawQuartic ((1/2+1/250000:ℝ)^2) (dot (x i) y)) ≤
      2*rawQuartic ((1/2+1/250000:ℝ)^2) (726/1000)) : False := by
  let s : ℝ := (1/2+1/250000)^2
  have hs : s ≤ 2/5 := by norm_num [s]
  let C := 2*rawQuartic s (726/1000)
  have hB := witness_budget s hs x hx p q hpq (rawQuartic s (726/1000)) he ho
  have hC : C ≤ 21*(3/35-s/5) := by norm_num [C, s, rawQuartic]
  have h := witnessOutside_sq s hs x hx y hy _ C hB hY hC
  norm_num [C, s, rawQuartic, shiftedQuartic] at h

end KissingNumber.NegativeGraph

open scoped BigOperators
namespace KissingNumber.NegativeGraph

noncomputable def robustSquareCut : ℝ := (1/2+1/250000)^2

lemma rawQuartic_le_zero_of_abs (t : ℝ) (h : |t| ≤ 1/2+1/250000) :
    rawQuartic robustSquareCut t ≤ 0 := by
  have hsq : t^2 ≤ robustSquareCut := by
    rw [robustSquareCut, ← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg t) h 2
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (sub_nonpos.mpr hsq)

lemma rawQuartic_le_light (t : ℝ) (h : |t| ≤ 726/1000) :
    rawQuartic robustSquareCut t ≤ rawQuartic robustSquareCut (726/1000) := by
  have hsq : t^2 ≤ (726/1000:ℝ)^2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg t) h 2
  have hpos : 0 ≤ t^2 + (726/1000:ℝ)^2 - robustSquareCut := by
    have hc : robustSquareCut ≤ (726/1000:ℝ)^2 := by norm_num [robustSquareCut]
    linarith only [hc, sq_nonneg t]
  unfold rawQuartic
  nlinarith only [mul_nonneg (sub_nonneg.mpr hsq) hpos]

/-- A light one-edge witness cannot have an outsider whose only possible
robust negative incidences go to at most two specified light neighbors. -/
theorem witnessOutside_two_light (x : Fin 21 → Fin 5 → ℝ)
    (hx : ∀ i, dot (x i) (x i) = 1) (y : Fin 5 → ℝ) (hy : dot y y = 1)
    (p q : Fin 21) (hpq : p ≠ q) (S : Finset (Fin 21)) (hc : S.card ≤ 2)
    (he : |dot (x p) (x q)| ≤ 726/1000)
    (ho : ∀ i j, i ≠ j → ¬ (i = p ∧ j = q) → ¬ (i = q ∧ j = p) →
      |dot (x i) (x j)| ≤ 1/2+1/250000)
    (hO : ∀ i ∉ S, |dot (x i) y| ≤ 1/2+1/250000)
    (hS : ∀ i ∈ S, |dot (x i) y| ≤ 726/1000) : False := by
  let K := rawQuartic robustSquareCut (726/1000)
  have hK : 0 ≤ K := by norm_num [K, rawQuartic, robustSquareCut]
  have hh (i : Fin 21) : rawQuartic robustSquareCut (dot (x i) y) ≤
      if i ∈ S then K else 0 := by
    by_cases h : i ∈ S
    · simpa [h, K] using rawQuartic_le_light _ (hS i h)
    · simpa [h] using rawQuartic_le_zero_of_abs _ (hO i h)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hh i)
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul] at hsum
  have hbound := mul_le_mul_of_nonneg_right (show (S.card:ℝ) ≤ 2 by exact_mod_cast hc) hK
  exact witnessOutside_light_726 x hx y hy p q hpq
    (rawQuartic_le_light _ he) (fun i j h₁ h₂ h₃ => rawQuartic_le_zero_of_abs _ (ho i j h₁ h₂ h₃))
    (hsum.trans hbound)

end KissingNumber.NegativeGraph

namespace KissingNumber.NegativeGraph

/-- The 21 points in a once-around alternating window of the odd cycle. -/
def cycleWindow (r : Fin 41) (i : Fin 21) : Fin 41 :=
  ⟨(r.val + 2*i.val)%41, Nat.mod_lt _ (by decide)⟩

private lemma mod_cases (n : ℕ) (hn : n < 82) : n % 41 = n ∨ n % 41 + 41 = n := by
  by_cases ht : n < 41
  · exact Or.inl (Nat.mod_eq_of_lt ht)
  · right
    rw [Nat.mod_eq_sub_mod (by omega : 41 ≤ n), Nat.mod_eq_of_lt (by omega : n - 41 < 41)]
    omega

lemma cycleWindow_injective (r : Fin 41) : Function.Injective (cycleWindow r) := by
  intro i j h
  have hh := congrArg Fin.val h
  change (r.val+2*i.val)%41 = (r.val+2*j.val)%41 at hh
  apply Fin.ext
  omega

lemma cycleWindow_meet {r s : Fin 41} (hrs : (r.val+1)%41 = s.val) {j k : Fin 21}
    (he : cycleWindow r j = cycleWindow s k) : cycleWindow r j = r := by
  have hh := congrArg Fin.val he
  change (r.val+2*j.val)%41 = (s.val+2*k.val)%41 at hh
  have hmod : (s.val+2*k.val)%41 = (r.val+1+2*k.val)%41 := by
    rw [← hrs, Nat.mod_add_mod]
  rw [hmod] at hh
  have ha := mod_cases (r.val+2*j.val) (by omega)
  have hb := mod_cases (r.val+1+2*k.val) (by omega)
  rw [← hh] at hb
  have hzero : j.val = 0 := by
    clear he hrs hmod hh
    omega
  apply Fin.ext
  change (r.val+2*j.val)%41 = r.val
  rw [hzero]
  omega

lemma cycleWindow_oddEdge {r : Fin 41} {i j : Fin 21}
    (h : ((cycleWindow r i).val+1)%41 = (cycleWindow r j).val ∨
      ((cycleWindow r j).val+1)%41 = (cycleWindow r i).val) :
    (i = 0 ∧ j = 20) ∨ (i = 20 ∧ j = 0) := by
  change ((r.val+2*i.val)%41+1)%41 = (r.val+2*j.val)%41 ∨
    ((r.val+2*j.val)%41+1)%41 = (r.val+2*i.val)%41 at h
  simp only [Fin.ext_iff, Fin.val_zero]
  change (i.val = 0 ∧ j.val = 20) ∨ (i.val = 20 ∧ j.val = 0)
  have hi := mod_cases (r.val+2*i.val) (by omega)
  have hj := mod_cases (r.val+2*j.val) (by omega)
  rcases h with h | h
  · have hh := mod_cases ((r.val+2*i.val)%41+1) (by omega)
    rw [h] at hh
    clear h
    omega
  · have hh := mod_cases ((r.val+2*j.val)%41+1) (by omega)
    rw [h] at hh
    clear h
    omega

end KissingNumber.NegativeGraph

namespace KissingNumber.NegativeGraph

/-- Cyclic adjacency in the coordinate presentation of the pure cycle. -/
def cyclicAdj (a b : Fin 41) : Prop := (a.val+1)%41 = b.val ∨ (b.val+1)%41 = a.val

private lemma cyclicAdj_targets (v w : Fin 41) (h : cyclicAdj w v) :
    w ∈ ({⟨(v.val+40)%41, Nat.mod_lt _ (by decide)⟩,
      ⟨(v.val+1)%41, Nat.mod_lt _ (by decide)⟩} : Finset (Fin 41)) := by
  rcases h with h | h
  · apply Finset.mem_insert.mpr
    left
    apply Fin.ext
    change w.val = (v.val+40)%41
    omega
  · apply Finset.mem_insert_of_mem
    apply Finset.mem_singleton.mpr
    exact Fin.ext h.symm

/-- The middle vertex of two light edges must lie in every light 21-window. -/
theorem light_neighbors_mem_cycleWindow (x : Fin 41 → Fin 5 → ℝ)
    (hx : ∀ i, dot (x i) (x i) = 1)
    (ho : ∀ a b, a ≠ b → ¬cyclicAdj a b → |dot (x a) (x b)| ≤ 1/2+1/250000)
    (r v : Fin 41) (hr : |dot (x (cycleWindow r 0)) (x (cycleWindow r 20))| ≤ 726/1000)
    (hv : ∀ w, cyclicAdj w v → |dot (x w) (x v)| ≤ 726/1000) :
    ∃ i, cycleWindow r i = v := by
  classical
  by_contra! hn
  let S := Finset.univ.filter (fun i : Fin 21 => cyclicAdj (cycleWindow r i) v)
  let T : Finset (Fin 41) := {⟨(v.val+40)%41, Nat.mod_lt _ (by decide)⟩,
    ⟨(v.val+1)%41, Nat.mod_lt _ (by decide)⟩}
  have him : S.image (cycleWindow r) ⊆ T := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact cyclicAdj_targets v _ (Finset.mem_filter.mp hi).2
  have hc := Finset.card_le_card him
  rw [Finset.card_image_of_injective _ (cycleWindow_injective r)] at hc
  have hT : T.card ≤ 2 := by
    dsimp [T]
    exact (Finset.card_insert_le _ _).trans (by simp)
  refine witnessOutside_two_light (x ∘ cycleWindow r) (fun i => hx _) (x v) (hx v) 0 20
    (by decide) S (hc.trans hT) hr ?_ ?_ ?_
  · intro i j hij h₁ h₂
    refine ho _ _ (fun h => hij (cycleWindow_injective r h)) (fun h => ?_)
    exact (cycleWindow_oddEdge h).elim h₁ h₂
  · intro i hi
    exact ho _ _ (hn i) (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  · intro i hi
    exact hv _ (Finset.mem_filter.mp hi).2

/-- A pure 41-cycle cannot have two different vertices each incident to two
light edges. Apply the outsider argument to two windows sharing one vertex. -/
theorem subsingleton_two_light_centers (x : Fin 41 → Fin 5 → ℝ)
    (hx : ∀ i, dot (x i) (x i) = 1)
    (ho : ∀ a b, a ≠ b → ¬cyclicAdj a b → |dot (x a) (x b)| ≤ 1/2+1/250000)
    (v w : Fin 41)
    (hv : ∀ t, cyclicAdj t v → |dot (x t) (x v)| ≤ 726/1000)
    (hw : ∀ t, cyclicAdj t w → |dot (x t) (x w)| ≤ 726/1000) : v = w := by
  let r : Fin 41 := ⟨(v.val+1)%41, Nat.mod_lt _ (by decide)⟩
  have h₀ (a : Fin 41) : cycleWindow a 0 = a := by
    apply Fin.ext
    change (a.val+2*0)%41 = a.val
    omega
  have hp (a : Fin 41) : ((cycleWindow a 20).val+1)%41 = a.val := by
    change ((a.val+2*20)%41+1)%41 = a.val
    rw [Nat.mod_add_mod]
    omega
  have hr : (v.val+1)%41 = r.val := rfl
  have he : cycleWindow r 20 = v := by
    apply Fin.ext
    have h := hp r
    omega
  have hsym (a b : Fin 41) : dot (x a) (x b) = dot (x b) (x a) := by
    simp only [dot, mul_comm]
  obtain ⟨i, hi⟩ := light_neighbors_mem_cycleWindow x hx ho v w
    (by rw [h₀, hsym]; exact hv _ (Or.inl (hp v))) hw
  obtain ⟨j, hj⟩ := light_neighbors_mem_cycleWindow x hx ho r w
    (by rw [h₀, he]; exact hv _ (Or.inr hr)) hw
  exact (hi.symm.trans (cycleWindow_meet hr (hi.trans hj.symm))).symm

end KissingNumber.NegativeGraph

theorem solution (x : Fin 41 → Fin 5 → ℝ) (hx : ∀ i, (∑ k, x i k * x i k) = 1) :
    let adjacent : Fin 41 → Fin 41 → Prop := fun a b =>
      (a.val+1)%41 = b.val ∨ (b.val+1)%41 = a.val
    (∀ a b, a ≠ b → ¬adjacent a b → |∑ k, x a k * x b k| ≤ 1/2+1/250000) →
    ∀ v w, (∀ t, adjacent t v → |∑ k, x t k * x v k| ≤ 726/1000) →
      (∀ t, adjacent t w → |∑ k, x t k * x w k| ≤ 726/1000) → v = w := by
  dsimp only
  intro ho v w hv hw
  exact KissingNumber.NegativeGraph.subsingleton_two_light_centers x hx ho v w hv hw

#print axioms solution
