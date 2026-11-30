-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.Gram.parabolic_levi_unipotent_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:10:47.573128+00:00
-- url     : https://prove2.me/submissions/be1b3485-d58c-4308-b227-16c74a389e3d

import Definitions.hex_9b.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_GfEqOfZhat
import Definitions.hex_08.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFlWitt
import Definitions.hex_09.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FibreOrbits_FibreOrbitOf
import Definitions.hex_1f.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FixedFrameProperty
import Definitions.hex_72.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MajorantEstimate
import Definitions.hex_4a.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FixedPointsGramVector
import Definitions.hex_3a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFlagVector
import Definitions.hex_0a.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PGsWitt
import Theorems.hex_7e.hex_93.Thm_Formalism_FourierDecayAlt_P_C2x7_one_mem_UW
import Theorems.hex_fb.hex_a5.Thm_Formalism_FourierDecayAlt_P_unipotent_map_frame
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_57.hex_79.Thm_PI_PolynomialProperness_one_mem_UW
import Theorems.hex_1c.hex_5d.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_one_mem_UW
import Theorems.hex_0c.hex_61.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_one_mem_UW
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
theorem _root_.solution {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) {s : B.Mat k r}
    (hs : s ∈ C2.CurvatureSupportSet k r z) : ∃ h ∈ UWset k r z, ∃ m ∈ C2.N0set k r z, s = h * m := by
  obtain ⟨⟨h, hh, m, hm, rfl⟩, hu⟩ := hs
  have hF := Formalism.FourierDecayAlt.P.unipotent_map_frame k r z hz
  have h1N : (1 : B.Mat k r) ∈ Nset k r := ((PI.UnitaryGroupMassFormula.DLm.unipotent_integral_closed k r z hz).one_mem).1
  have hS_h : h ∈ Sset k r z := ⟨h, hh, 1, h1N, (mul_one h).symm⟩
  have hS_m : m ∈ Sset k r z := ⟨1, one_mem_UW z, m, hm, (one_mul m).symm⟩
  have e := (hF.1 h hS_h).2.2 m hS_m
  rw [hF.2 h hh, Matrix.one_mul, hu] at e
  exact ⟨h, hh, m, ⟨hm, e.symm⟩, rfl⟩
end PI.UnitaryGroupMassFormula.DLm.Gram
