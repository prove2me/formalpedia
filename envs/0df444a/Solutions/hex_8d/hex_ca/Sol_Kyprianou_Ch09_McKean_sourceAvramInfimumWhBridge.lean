-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.sourceAvramInfimumWhBridge
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T05:24:32.978794+00:00
-- url     : https://prove2.me/submissions/366b3748-0ff1-43d0-92a8-d820e9147ea6

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_d8.hex_a3.Thm_Kyprianou_Ch09_McKean_mckeanActualKilledInfimum
import Theorems.hex_ea.hex_ad.Thm_Kyprianou_Ch09_McKean_sourceClockIndependentInfimumLaw
import Theorems.hex_0f.hex_ec.Thm_Kyprianou_Ch09_McKean_avramPositiveInfimumCrossIdentity
import Theorems.hex_0f.hex_11.Thm_Kyprianou_Ch09_AppellLane_canonicalMeasurableExponentialClock

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal
set_option autoImplicit false

/-- Put the actual Chapter 9 measured clock and the original-clock Avram
Wiener–Hopf calculation on the same running-infimum observation. The
matched a.e. paths come from the existing Chapter 8 Avram realization. -/
theorem solution {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (F F' : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q φ : ℝ)
    (hX : SourceModel P X F) (he : AEMeasurable e ν) (hDomain : McKeanDomain P ν X q e)
    (A : AvramDividend.Classical.SpectrallyNegativeLevy P F')
    (hA : ∀ᵐ w ∂P, ∀ t, A.X t w = X t w)
    (hq : 0 < q) (hφ : 0 < φ) (hRoot : A.ψ φ = q) :
    ∀ b : ℝ, 0 ≤ b → b < φ → A.ψ b < q →
      φ*(q-A.ψ b)*(∫ p : Ω × E, Real.exp (b*pathInfAt X (e p.2) p.1) ∂P.prod ν) =
        q*(φ-b) := by
  let μ := expMeasure q
  let u := fun r : ℝ => (r.toNNReal : WithTop ℝ≥0)
  obtain ⟨hμ,hu,hs⟩ := Kyprianou.Ch09.AppellLane.canonicalMeasurableExponentialClock q hq
  haveI : IsProbabilityMeasure μ := hμ
  have hd : McKeanDomain P μ X q u := ⟨Or.inr ⟨hq,hs⟩,Or.inl hq⟩
  have hI := Kyprianou.Ch09.McKean.mckeanActualKilledInfimum P μ F X u q 1 hX
    hu.aemeasurable zero_lt_one hd
  let J := fun p : Ω × ℝ =>
    sInf { y : ℝ | ∃ t : ℝ≥0, t ≤ p.2.toNNReal ∧ y = A.X t p.1 }
  have hMatch : J =ᵐ[P.prod μ] (fun p => pathInfAt X (u p.2) p.1) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hA] with p hp
    unfold J pathInfAt
    congr 1
    ext y
    simp only [mem_setOf_eq, mem_image, u, WithTop.coe_le_coe, hp]
    exact exists_congr (fun t => ⟨fun h => ⟨h.1,h.2.symm⟩,fun h => ⟨h.1,h.2.symm⟩⟩)
  have hJ : AEMeasurable J (P.prod μ) := hI.1.congr hMatch.symm
  have hJ₀ : ∀ᵐ p ∂P.prod μ, J p ≤ 0 := by
    filter_upwards [hI.2,hMatch] with p h hp
    exact hp ▸ h
  intro b hb hbφ hGap
  rw [Kyprianou.Ch09.McKean.sourceClockIndependentInfimumLaw P ν μ F X q hq hX
    e he hDomain u hu.aemeasurable hd b]
  have hR := Kyprianou.Ch09.McKean.avramPositiveInfimumCrossIdentity
    A q φ b hq hφ hRoot hb hbφ hGap hJ hJ₀
  have hEq : (∫ p, Real.exp (b*J p) ∂P.prod μ) =
      (∫ p, Real.exp (b*pathInfAt X (u p.2) p.1) ∂P.prod μ) :=
    integral_congr_ae (hMatch.mono fun _ hp => congrArg (fun y => Real.exp (b*y)) hp)
  change φ*(q-A.ψ b)*(∫ p, Real.exp (b*J p) ∂P.prod μ) = _ at hR
  rwa [hEq] at hR
