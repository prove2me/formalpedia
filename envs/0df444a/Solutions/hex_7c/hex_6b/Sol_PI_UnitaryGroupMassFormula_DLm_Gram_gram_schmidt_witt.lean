-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.Gram.gram_schmidt_witt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:22:02.004904+00:00
-- url     : https://prove2.me/submissions/e888ce4c-b663-4dba-a408-829c3b7694ea

import Definitions.hex_9b.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_GfEqOfZhat
import Definitions.hex_08.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFlWitt
import Definitions.hex_09.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FibreOrbits_FibreOrbitOf
import Definitions.hex_1f.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FixedFrameProperty
import Definitions.hex_72.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MajorantEstimate
import Definitions.hex_4a.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FixedPointsGramVector
import Definitions.hex_3a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFlagVector
import Definitions.hex_0a.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PGsWitt
import Theorems.hex_12.hex_a3.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_fibreOrbit_all
import Theorems.hex_7b.hex_17.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_parabolic_levi_unipotent_decomp
import Theorems.hex_db.hex_b0.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_closed
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_2f.hex_27.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_unipotent_normal_unitary
import Theorems.hex_a5.hex_78.Thm_PI_UnitaryGroupMassFormula_DLm_unipotent_integral_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm PI.UnitaryGroupMassFormula.DLm.Gram
namespace PI.UnitaryGroupMassFormula.DLm.Gram
theorem _root_.solution : GsWitt := by
  intro k r z z' hk hr hz hz' g₁ hg₁ g₂ hg₂ hG hZ
  obtain ⟨s, hs, s', hs', e⟩ := fibreOrbit_all k r z z' ⟨hk, hz, hz'⟩ g₁ hg₁ g₂ hg₂ hG hZ
  obtain ⟨h, hh, m, hm, rfl⟩ := parabolic_levi_unipotent_decomp hz hs
  obtain ⟨h', hh', m', hm', rfl⟩ := parabolic_levi_unipotent_decomp hz' hs'
  have Gz := PI.UnitaryGroupMassFormula.DLm.unipotent_integral_closed k r z hz
  have Gz' := PI.UnitaryGroupMassFormula.DLm.unipotent_integral_closed k r z' hz'
  have Wz := Formalism.FourierDecayAlt.P.weyl_subgroup_closed k r z
  have hhu := Wz.unit h hh
  have hhu' := (Formalism.FourierDecayAlt.P.weyl_subgroup_closed k r z').unit h' hh'
  have hx : h * m⁻¹ * h⁻¹ ∈ C2.N0set k r z := unipotent_normal_unitary hz hh (Gz.inv_mem m hm)
  refine ⟨h⁻¹, Wz.inv_mem h hh, (h * m⁻¹ * h⁻¹)⁻¹, Gz.inv_mem _ hx, h' * m' * h'⁻¹, unipotent_normal_unitary hz' hh' hm', h', hh',
    ?_⟩
  rw [Matrix.nonsing_inv_nonsing_inv _ (Gz.unit _ hx), e, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hhu, Matrix.nonsing_inv_mul h' hhu',
    Matrix.mul_one]
end PI.UnitaryGroupMassFormula.DLm.Gram
