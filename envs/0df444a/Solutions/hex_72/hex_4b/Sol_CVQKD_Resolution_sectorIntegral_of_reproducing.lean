-- Prove2me | solution 1 for CVQKD.Resolution.sectorIntegral_of_reproducing
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:15.884266+00:00
-- url     : https://prove2.me/submissions/d3447f30-c5ed-4e94-8c8b-b378bb898f66

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_85.hex_0a.Def_CVQKD_Resolution_AmplitudeAnalysis
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_72.hex_f9.Def_CVQKD_Resolution_Integrability
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure
import Theorems.hex_a9.hex_a4.Thm_CVQKD_Resolution_extract_sector_integral_of_reproducing
import Theorems.hex_be.hex_29.Thm_CVQKD_Resolution_integrable_rawSectorMatrixElement_weightedMeasure
import Theorems.hex_d8.hex_a5.Thm_CVQKD_Resolution_integrable_sectorAmplitude_weightedMeasure
import Theorems.hex_07.hex_90.Thm_CVQKD_Resolution_integral_sectorMatrixElement_eq_weightedMeasure
import Theorems.hex_fa.hex_11.Thm_CVQKD_Resolution_span_coherentSector_matrixBall_eq_pairSector
import Mathlib.Topology.Order.Compact

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Set Metric Real
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (n : ℕ) (hn : 4 ≤ n)
    (hrep : ∀ (k : ℕ) (u : PhysicalSpace n), u ∈ pairSector n k →
      ∀ A ∈ matrixBall,
        (∫ Z, inner ℂ u (coherentSector n k Z) *
          (1 - Z.conjTranspose * A).det⁻¹ ^ n ∂weightedMeasure n) =
            inner ℂ u (coherentSector n k A))
    (k l : ℕ) (u v : PhysicalSpace n) (hu : u ∈ pairSector n k) (hv : v ∈ pairSector n l) :
    (∫ Z, sectorMatrixElement n k l u v Z ∂manuscriptMeasure n) =
      if k = l then inner ℂ u v else 0 := by
  classical
  rw [integral_sectorMatrixElement_eq_weightedMeasure hn]
  have hv' : v ∈ Submodule.span ℂ
      {w : PhysicalSpace n | ∃ A ∈ matrixBall, w = coherentSector n l A} := by
    rw [span_coherentSector_matrixBall_eq_pairSector]
    exact hv
  refine Submodule.span_induction (p := fun v _ =>
    (∫ Z, rawSectorMatrixElement n k l u v Z ∂weightedMeasure n) =
      if k = l then inner ℂ u v else 0) ?_ ?_ ?_ ?_ hv'
  · rintro v ⟨A, hA, rfl⟩
    have he := extract_sector_integral_of_reproducing n hn k l
      (fun Z => inner ℂ u (coherentSector n k Z))
      (measurable_sectorAmplitude n k u) (integrable_sectorAmplitude_weightedMeasure hn k u)
      (fun z A => by rw [coherentSector_phase, inner_smul_right])
      (hrep k u hu) A hA
    by_cases hkl : k = l
    · subst l
      simpa only [rawSectorMatrixElement, if_pos rfl] using he
    · simpa only [rawSectorMatrixElement, if_neg hkl] using he
  · simp [rawSectorMatrixElement]
  · intro v w _ _ ihv ihw
    simp only [rawSectorMatrixElement, inner_add_right, mul_add]
    change (∫ Z, rawSectorMatrixElement n k l u v Z +
      rawSectorMatrixElement n k l u w Z ∂weightedMeasure n) = _
    rw [integral_add (integrable_rawSectorMatrixElement_weightedMeasure hn k l u v)
      (integrable_rawSectorMatrixElement_weightedMeasure hn k l u w)]
    rw [ihv, ihw]
    split_ifs <;> simp
  · intro a v _ ihv
    have he : (fun Z => rawSectorMatrixElement n k l u (a • v) Z) =
        fun Z => a * rawSectorMatrixElement n k l u v Z := by
      funext Z
      simp only [rawSectorMatrixElement, inner_smul_right]
      ring
    rw [he, integral_const_mul, ihv]
    split_ifs <;> simp [inner_smul_right]
