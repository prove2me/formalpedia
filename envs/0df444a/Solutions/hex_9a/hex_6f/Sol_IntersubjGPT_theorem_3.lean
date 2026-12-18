-- Prove2me | solution 1 for IntersubjGPT.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:09:23.694721+00:00
-- url     : https://prove2.me/submissions/3bfc01a9-f682-4334-8027-de28cffe7bd7

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_3e.hex_1b.Def_IntersubjGPT_Quantum

open IntersubjGPT
open scoped InnerProductSpace

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A positive operator `T` with `Re⟨T x, x⟩ = 0` kills `x` (via `T = √T √T`). -/
private lemma t3_pos_apply_eq_zero {T : H →L[ℂ] H} (hT : 0 ≤ T) {x : H}
    (hx : RCLike.re ⟪T x, x⟫_ℂ = 0) : T x = 0 := by
  set R := CFC.sqrt T with hRdef
  have hRR : R * R = T := CFC.sqrt_mul_sqrt_self T hT
  have hR : IsSelfAdjoint R := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T)
  have h1 : ⟪T x, x⟫_ℂ = ⟪R x, R x⟫_ℂ := by
    rw [← hRR, ContinuousLinearMap.mul_apply]
    exact hR.isSymmetric (R x) x
  have h2 : R x = 0 := by
    rw [h1, inner_self_eq_norm_sq] at hx
    simpa using hx
  rw [← hRR, ContinuousLinearMap.mul_apply, h2, map_zero]

/-- `0 ≤ b ≤ a` implies `ker a ⊆ ker b`. -/
private lemma t3_ker_le {a b : H →L[ℂ] H} (hb : 0 ≤ b) (hba : b ≤ a) :
    LinearMap.ker (a : H →ₗ[ℂ] H) ≤ LinearMap.ker (b : H →ₗ[ℂ] H) := by
  intro x hx
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
  apply t3_pos_apply_eq_zero hb
  have h1 : 0 ≤ RCLike.re ⟪b x, x⟫_ℂ :=
    ((ContinuousLinearMap.nonneg_iff_isPositive b).mp hb).re_inner_nonneg_left x
  have h2 : 0 ≤ RCLike.re ⟪(a - b) x, x⟫_ℂ :=
    ((ContinuousLinearMap.le_def b a).mp hba).re_inner_nonneg_left x
  simp only [ContinuousLinearMap.sub_apply, hx, zero_sub, inner_neg_left, map_neg] at h2
  linarith


/-- Cauchy–Schwarz inequality for the positive form `(u, z) ↦ ⟨a u, z⟩`. -/
private lemma t3_cs {a : H →L[ℂ] H} (ha : 0 ≤ a) (u z : H) :
    ‖⟪a u, z⟫_ℂ‖ ^ 2 ≤ RCLike.re ⟪a u, u⟫_ℂ * RCLike.re ⟪a z, z⟫_ℂ := by
  set R := CFC.sqrt a with hRdef
  have hRR : R * R = a := CFC.sqrt_mul_sqrt_self a ha
  have hR : IsSelfAdjoint R := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg a)
  have e1 : ∀ y y' : H, ⟪a y, y'⟫_ℂ = ⟪R y, R y'⟫_ℂ := by
    intro y y'
    rw [← hRR, ContinuousLinearMap.mul_apply]
    exact hR.isSymmetric (R y) y'
  rw [e1 u z, e1 u u, e1 z z, inner_self_eq_norm_sq, inner_self_eq_norm_sq]
  have h := norm_inner_le_norm (𝕜 := ℂ) (R u) (R z)
  have h0 : 0 ≤ ‖⟪R u, R z⟫_ℂ‖ := norm_nonneg _
  calc ‖⟪R u, R z⟫_ℂ‖ ^ 2 ≤ (‖R u‖ * ‖R z‖) ^ 2 := by gcongr
    _ = ‖R u‖ ^ 2 * ‖R z‖ ^ 2 := by ring


/-- For `0 ≤ a ≤ 1`, the operator `a - a²` is positive. -/
private lemma t3_sub_sq_nonneg {a : H →L[ℂ] H} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : 0 ≤ a - a * a := by
  have hapos := (ContinuousLinearMap.nonneg_iff_isPositive a).mp ha0
  have hsa : IsSelfAdjoint a := IsSelfAdjoint.of_nonneg ha0
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  have hsym : (a - a * a : H →L[ℂ] H).IsSymmetric := by
    have hsq : IsSelfAdjoint (a * a) := by simpa [pow_two] using hsa.pow 2
    have h2 : IsSelfAdjoint (a - a * a) := hsa.sub hsq
    exact h2.isSymmetric
  refine ⟨hsym, fun z => ?_⟩
  show 0 ≤ RCLike.re ⟪(a - a * a) z, z⟫_ℂ
  have e1 : ⟪(a * a) z, z⟫_ℂ = ⟪a z, a z⟫_ℂ := by
    rw [ContinuousLinearMap.mul_apply]
    exact hsa.isSymmetric (a z) z
  rw [ContinuousLinearMap.sub_apply, inner_sub_left, map_sub, e1, inner_self_eq_norm_sq]
  -- `‖a z‖² ≤ Re⟨a z, z⟩` by Cauchy–Schwarz and `a ≤ 1`
  have hcs := t3_cs ha0 z (a z)
  have hle : RCLike.re ⟪a (a z), a z⟫_ℂ ≤ ‖a z‖ ^ 2 := by
    have h1 := ((ContinuousLinearMap.le_def a 1).mp ha1).re_inner_nonneg_left (a z)
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left,
      map_sub, inner_self_eq_norm_sq] at h1
    linarith
  have hz0 : 0 ≤ RCLike.re ⟪a z, z⟫_ℂ := hapos.re_inner_nonneg_left z
  have hn : ‖⟪a z, a z⟫_ℂ‖ = ‖a z‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [hn] at hcs
  -- `‖a z‖⁴ ≤ Re⟨a z, z⟩ ‖a z‖²`
  have h4 : (‖a z‖ ^ 2) ^ 2 ≤ RCLike.re ⟪a z, z⟫_ℂ * ‖a z‖ ^ 2 := by
    calc (‖a z‖ ^ 2) ^ 2 ≤ RCLike.re ⟪a z, z⟫_ℂ * RCLike.re ⟪a (a z), a z⟫_ℂ := hcs
      _ ≤ RCLike.re ⟪a z, z⟫_ℂ * ‖a z‖ ^ 2 := by gcongr
  by_cases hz : ‖a z‖ ^ 2 = 0
  · rw [hz]; linarith
  · have hpos : 0 < ‖a z‖ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hz)
    have : ‖a z‖ ^ 2 ≤ RCLike.re ⟪a z, z⟫_ℂ := by
      by_contra hcon
      push_neg at hcon
      have := mul_lt_mul_of_pos_right hcon hpos
      nlinarith
    linarith

end General

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X : Type*} [Fintype X] (A : X → H →L[ℂ] H) (hA : IsPOVM A) :
    IsPVM A ↔ IsCompletelyIntersubjective (qEffects H) 1 A := by
  classical
  have hA0 : ∀ y, 0 ≤ A y := fun y => (hA.1 y).1
  have hA1 : ∀ y, A y ≤ 1 := fun y => (hA.1 y).2
  have h01 : (0 : H →L[ℂ] H) ≤ 1 := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    exact ContinuousLinearMap.isPositive_one
  -- `1 - A x = ∑_{y ≠ x} A y`
  have hcompl : ∀ x, ∑ y ∈ Finset.univ.erase x, A y = 1 - A x := by
    intro x
    rw [← hA.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), add_sub_cancel_left]
  constructor
  · -- PVM ⇒ completely intersubjective
    intro hPVM
    have hidem : ∀ x, A x * A x = A x := fun x => (hPVM.2 x).isIdempotentElem
    -- distinct elements of a PVM are orthogonal
    have horth : ∀ x x', x ≠ x' → ∀ z, A x' (A x z) = 0 := by
      intro x x' hxx' z
      have hle : A x' ≤ 1 - A x := by
        rw [← hcompl x]
        exact Finset.single_le_sum (f := A) (fun i _ => hA0 i)
          (Finset.mem_erase.mpr ⟨Ne.symm hxx', Finset.mem_univ x'⟩)
      have hker := t3_ker_le (hA0 x') hle
      have hz : A x z ∈ LinearMap.ker ((1 - A x : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.one_apply, ← ContinuousLinearMap.mul_apply, hidem, sub_self]
      have := hker hz
      rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at this
    intro Y _ _ B hB hcg D hD
    obtain ⟨π, hπ⟩ := hcg
    obtain ⟨⟨hDeff, _⟩, hD1, hD2⟩ := hD
    have hBapp : ∀ y x z, π x ≠ y → B y (A x z) = 0 := by
      intro y x z hxy
      rw [← hπ y, ContinuousLinearMap.sum_apply]
      refine Finset.sum_eq_zero fun x' hx' => ?_
      have hx'y : π x' = y := (Finset.mem_filter.mp hx').2
      exact horth x x' (fun h => hxy (h ▸ hx'y)) z
    have hoff : ∀ y y', y ≠ y' → D (y, y') = 0 := by
      intro y y' hyy'
      have hd0 : 0 ≤ D (y, y') := (hDeff (y, y')).1
      have hle1 : D (y, y') ≤ B y := by
        rw [← hD1 y]
        exact Finset.single_le_sum (f := fun y'' => D (y, y'')) (fun i _ => (hDeff (y, i)).1)
          (Finset.mem_univ y')
      have hle2 : D (y, y') ≤ B y' := by
        rw [← hD2 y']
        exact Finset.single_le_sum (f := fun y'' => D (y'', y')) (fun i _ => (hDeff (i, y')).1)
          (Finset.mem_univ y)
      have hk1 := t3_ker_le hd0 hle1
      have hk2 := t3_ker_le hd0 hle2
      have hdA : ∀ x z, D (y, y') (A x z) = 0 := by
        intro x z
        by_cases hx : π x = y
        · have hm : A x z ∈ LinearMap.ker ((B y' : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
            rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
            exact hBapp y' x z (fun h => hyy' (hx.symm.trans h))
          have := hk2 hm
          rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at this
        · have hm : A x z ∈ LinearMap.ker ((B y : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
            rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
            exact hBapp y x z hx
          have := hk1 hm
          rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at this
      refine ContinuousLinearMap.ext fun z => ?_
      have hz : z = ∑ x, A x z := by
        rw [← ContinuousLinearMap.sum_apply, hA.2, ContinuousLinearMap.one_apply]
      rw [hz, map_sum, ContinuousLinearMap.zero_apply]
      exact Finset.sum_eq_zero fun x _ => hdA x z
    have hdiag : ∑ y, D (y, y) = ∑ y, B y := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← hD1 y, Finset.sum_eq_single y (fun y' _ hy' => hoff y y' (Ne.symm hy'))
        (fun h => absurd (Finset.mem_univ y) h)]
    rw [hdiag, hB.2, one_smul]
  · -- completely intersubjective ⇒ PVM
    intro hCIS
    refine ⟨hA, fun x => ?_⟩
    set a := A x with ha
    have hsa : IsSelfAdjoint a := IsSelfAdjoint.of_nonneg (hA0 x)
    -- the two-outcome coarse-graining `(a, 1 - a)`
    let π : X → Bool := fun x' => decide (x' = x)
    let B : Bool → H →L[ℂ] H := fun t => if t then a else 1 - a
    have hBcg : IsCoarseGraining A B := by
      refine ⟨π, fun t => ?_⟩
      cases t
      · simp only [π, B, decide_eq_false_iff_not, Bool.false_eq_true, if_false]
        rw [← hcompl x]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext y; simp
      · simp only [π, B, decide_eq_true_eq, if_true]
        rw [Finset.filter_eq' Finset.univ x, if_pos (Finset.mem_univ x), Finset.sum_singleton]
    have hBmeas : B ∈ Meas (qEffects H) 1 Bool := by
      refine ⟨fun t => ?_, ?_⟩
      · cases t
        · simp only [B, Bool.false_eq_true, if_false]
          exact ⟨sub_nonneg.mpr (hA1 x), sub_le_self _ (hA0 x)⟩
        · simp only [B, if_true]
          exact hA.1 x
      · simp [B]
    have hIS := hCIS Bool B hBmeas hBcg
    -- every effect below both `a` and `1 - a` vanishes
    have hsharp : ∀ b : H →L[ℂ] H, 0 ≤ b → b ≤ a → b ≤ 1 - a → b = 0 := by
      intro b hb0 hba hb1
      let D : Bool × Bool → H →L[ℂ] H := fun q =>
        if q.1 = q.2 then (if q.1 then a - b else 1 - a - b) else b
      have hD : D ∈ JM (qEffects H) 1 B B := by
        refine ⟨⟨fun q => ?_, ?_⟩, fun t => ?_, fun t => ?_⟩
        · obtain ⟨t, t'⟩ := q
          cases t <;> cases t' <;> simp only [D, Bool.false_eq_true, if_true, if_false,
            Bool.true_eq_false]
          · refine ⟨sub_nonneg.mpr hb1, ?_⟩
            calc 1 - a - b ≤ 1 - a := sub_le_self _ hb0
              _ ≤ 1 := sub_le_self _ (hA0 x)
          · exact ⟨hb0, hba.trans (hA1 x)⟩
          · exact ⟨hb0, hba.trans (hA1 x)⟩
          · exact ⟨sub_nonneg.mpr hba, (sub_le_self _ hb0).trans (hA1 x)⟩
        · simp only [Fintype.sum_prod_type, Fintype.sum_bool, D, if_true, if_false,
            Bool.true_eq_false, Bool.false_eq_true]
          abel
        · cases t <;> simp only [Fintype.sum_bool, D, B, if_true, if_false, Bool.true_eq_false,
            Bool.false_eq_true] <;> abel
        · cases t <;> simp only [Fintype.sum_bool, D, B, if_true, if_false, Bool.true_eq_false,
            Bool.false_eq_true] <;> abel
      have h := hIS D hD
      simp only [Fintype.sum_bool, D, if_true, one_smul, Bool.false_eq_true, if_false] at h
      have h' := sub_nonneg.mpr h
      have e : a - b + (1 - a - b) - 1 = -(b + b) := by abel
      rw [e, neg_nonneg] at h'
      exact le_antisymm ((le_add_of_nonneg_left hb0).trans h') hb0
    -- apply it to `b = a - a²`
    have hb0 : 0 ≤ a - a * a := t3_sub_sq_nonneg (hA0 x) (hA1 x)
    have hba : a - a * a ≤ a := by
      rw [sub_le_self_iff]
      have := star_mul_self_nonneg a
      rwa [hsa.star_eq] at this
    have hb1 : a - a * a ≤ 1 - a := by
      rw [← sub_nonneg]
      have e : 1 - a - (a - a * a) = star (1 - a) * (1 - a) := by
        rw [((IsSelfAdjoint.one (R := H →L[ℂ] H)).sub hsa).star_eq]
        noncomm_ring
      rw [e]
      exact star_mul_self_nonneg _
    have hz := hsharp _ hb0 hba hb1
    have hidem : a * a = a := by
      rw [sub_eq_zero] at hz
      exact hz.symm
    exact ⟨hidem, hsa⟩
