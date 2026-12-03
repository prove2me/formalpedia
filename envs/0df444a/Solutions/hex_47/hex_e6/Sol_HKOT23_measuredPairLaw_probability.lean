-- Prove2me | solution 1 for HKOT23.measuredPairLaw_probability
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:05:20.852385+00:00
-- url     : https://prove2.me/submissions/49f0764e-ba94-4483-a300-8bf9c1281252

import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
import Theorems.hex_b5.hex_7a.Thm_section5_unitary_act_norm
section
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Matrix

namespace HKOT23.PureTomography

theorem unitary_born_sum {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (u : EuclideanSpace ℂ I) (hu : ‖u‖=1) :
    (∑ i, Complex.normSq ((U *ᵥ u.ofLp) i))=1 := by
  have he := EuclideanSpace.norm_sq_eq (act U u)
  erw [section5_unitary_act_norm U hU u, hu, one_pow] at he
  simpa only [act, WithLp.ofLp_toLp, Complex.normSq_eq_norm_sq] using he.symm















end HKOT23.PureTomography

end
section
set_option autoImplicit false
open MeasureTheory

namespace HKOT23

theorem singleBornWeight_measurable {d : ℕ} (u : EuclideanSpace ℂ (Fin d)) :
    Measurable (singleBornWeight u) := by
  apply measurable_from_prod_countable_left
  intro j
  have he (i j : Fin d) : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      (U : Matrix (Fin d) (Fin d) ℂ) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  apply Continuous.measurable
  unfold singleBornWeight
  simp only [Matrix.mulVec,Matrix.conjTranspose_apply,dotProduct]
  apply Complex.continuous_normSq.comp
  exact continuous_finsetSum _ (fun i _ => (he _ _).star.mul continuous_const)

theorem singleBornWeight_sum {d : ℕ} (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1)
    (U : Matrix.unitaryGroup (Fin d) ℂ) : ∑ j, singleBornWeight u (U,j)=1 := by
  exact PureTomography.unitary_born_sum _ (by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mem U.property) u hu





end HKOT23

end
set_option autoImplicit false
open MeasureTheory
namespace HKOT23
end HKOT23
open HKOT23
theorem solution {d : ℕ}
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) : IsProbabilityMeasure (HKOT23.measuredPairLaw μ u) := by
  constructor
  rw [HKOT23.measuredPairLaw,withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [lintegral_prod _ (HKOT23.singleBornWeight_measurable u).ennreal_ofReal.aemeasurable]
  have he (U : Matrix.unitaryGroup (Fin d) ℂ) :
      (∫⁻ j, ENNReal.ofReal (HKOT23.singleBornWeight u (U,j)) ∂Measure.count)=1 := by
    rw [lintegral_count,tsum_fintype,← ENNReal.ofReal_sum_of_nonneg]
    · rw [HKOT23.singleBornWeight_sum u hu U]
      norm_num
    · intro j _
      exact Complex.normSq_nonneg _
  simp only [he,lintegral_const,measure_univ,mul_one]
