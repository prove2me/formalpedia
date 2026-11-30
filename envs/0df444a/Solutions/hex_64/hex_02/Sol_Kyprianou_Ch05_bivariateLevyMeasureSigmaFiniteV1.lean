-- Prove2me | solution 1 for Kyprianou.Ch05.bivariateLevyMeasureSigmaFiniteV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:27:08.400623+00:00
-- url     : https://prove2.me/submissions/8b8ce281-c11c-4834-8436-250a0caac806

import Mathlib
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

/-- Finite first moment near the origin, quadrant support and no origin
atom imply sigma finiteness for a bivariate subordinator jump measure. -/
theorem solution
    (Pi : Measure (Real × Real))
    (hSupport : Pi ((Ici (0 : Real)).prod (Ici (0 : Real)))ᶜ = 0)
    (hZero : Pi {((0 : Real), (0 : Real))} = 0)
    (hInt : (∫⁻ z : Real × Real,
      ENNReal.ofReal (min (1 : Real) (z.1 + z.2)) ∂Pi) < ⊤) :
    SigmaFinite Pi := by
  classical
  let D : Set (Real × Real) := {z | z.1 + z.2 ≤ 0}
  have hDsub : D ⊆ ((Ici (0 : Real)).prod (Ici (0 : Real)))ᶜ ∪
      {((0 : Real), (0 : Real))} := by
    intro p hp
    by_cases hq : p ∈ (Ici (0 : Real)).prod (Ici (0 : Real))
    · have h1 : 0 ≤ p.1 := hq.1
      have h2 : 0 ≤ p.2 := hq.2
      have hs : p.1 + p.2 ≤ 0 := hp
      exact Or.inr (Set.mem_singleton_iff.mpr
        (Prod.ext (by linarith) (by linarith)))
    · exact Or.inl hq
  have hD : Pi D = 0 :=
    measure_mono_null hDsub (measure_union_null hSupport hZero)
  let E (n : Nat) : Set (Real × Real) :=
    {z | 1 / ((n : Real) + 1) ≤ z.1 + z.2}
  let S (n : Nat) := D ∪ E n
  have hE (n : Nat) : Pi (E n) < ⊤ := by
    let c : Real := 1 / ((n : Real) + 1)
    have hc : 0 < c := by positivity
    have hc1 : c ≤ 1 := by
      dsimp [c]
      rw [div_le_iff₀ (by positivity : 0 < (n : Real) + 1)]
      nlinarith [Nat.cast_nonneg (α := Real) n]
    have hm : MeasurableSet (E n) :=
      measurableSet_le measurable_const (measurable_fst.add measurable_snd)
    have hb : ENNReal.ofReal c * Pi (E n) ≤
        ∫⁻ z : Real × Real,
          ENNReal.ofReal (min (1 : Real) (z.1 + z.2)) ∂Pi := by
      calc
        _ = ∫⁻ z, (E n).indicator (fun _ => ENNReal.ofReal c) z ∂Pi := by
          rw [lintegral_indicator hm, lintegral_const, Measure.restrict_apply_univ]
        _ ≤ _ := by
          apply lintegral_mono
          intro z
          by_cases hz : z ∈ E n
          · rw [Set.indicator_of_mem hz]
            exact ENNReal.ofReal_le_ofReal (le_min hc1 hz)
          · simp [Set.indicator_of_notMem hz]
    by_contra! hf
    rw [top_unique hf, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hc))] at hb
    exact (not_le_of_gt hInt) hb
  apply Measure.sigmaFinite_of_countable (S := Set.range S) (Set.countable_range S)
  · rintro B ⟨n,rfl⟩
    calc
      Pi (S n) ≤ Pi D + Pi (E n) := measure_union_le _ _
      _ < ⊤ := by simpa [hD] using hE n
  · ext z
    simp only [Set.mem_sUnion, Set.mem_range, Set.mem_univ, iff_true]
    by_cases h : z.1 + z.2 ≤ 0
    · exact ⟨S 0, ⟨0,rfl⟩, Or.inl h⟩
    · obtain ⟨n,hn⟩ := exists_nat_one_div_lt (lt_of_not_ge h)
      exact ⟨S n, ⟨n,rfl⟩, Or.inr hn.le⟩
