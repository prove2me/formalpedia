-- Prove2me | solution 1 for GlobalTheory.KerStd.HostLog.norm_constantCoeff_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:07:30.490411+00:00
-- url     : https://prove2.me/submissions/7861678f-3704-488e-8e10-7bcd67b59187

import Mathlib
import Definitions.hex_7d.hex_4c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementE
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_ed.hex_2a.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_IsHypPair
import Definitions.hex_44.hex_fb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_RenameBlockSingleVariableSeries
import Definitions.hex_92.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SingleLetterBiextensionRelation
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsConstantCoeffOne
import Theorems.hex_47.hex_46.Thm_GlobalTheory_KerStd_HostLog_constantCoeff_subst
import Theorems.hex_71.hex_98.Thm_GlobalTheory_KerStd_HostLog_constantCoeff_factor
import Theorems.hex_8b.hex_0a.Thm_Formalism_ELL_FormalGroupPointsTorsion_two_le
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_90.hex_c9.Thm_Formalism_L2_Th1_C_Pts_constantCoeff_subst
import Theorems.hex_e8.hex_36.Thm_Formalism_L2_Th1_C_Pts_constantCoeff_subst_l
import Theorems.hex_35.hex_ed.Thm_Formalism_L2_Th1_C_WeierstrassCurveSeries_logPair
import Theorems.hex_d5.hex_7a.Thm_Formalism_L2_Th1_D_BrC_logPair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (thetaS phFF NormRel)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog at1 lgF)
open GlobalTheory GlobalTheory.KerStd
namespace GlobalTheory.KerStd
namespace HostLog
theorem _root_.solution {l : ℕ} [Fact l.Prime] {g2 g3 s2 ε : MaximalUnramifiedExtension l} {n : Type} [Fintype n]
    {Θ : MvPowerSeries n ℂ_[l]} (h : HostLog l g2 g3 s2 ε Θ) : ‖MvPowerSeries.constantCoeff Θ‖ ≤ 1 := by
  have hp := Formalism.L2.Th1.D.BrC.logPair (K := ℂ_[l]) (Fact.out : l.Prime).two_le
  have h0 := h 0
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, HostLog.constantCoeff_factor, one_mul,
    HostLog.constantCoeff_subst] at h0
  · exact h0
  · exact fun i => Formalism.L2.Th1.C.Pts.constantCoeff_subst_l hp (MvPowerSeries.constantCoeff_X i)
end HostLog
end GlobalTheory.KerStd
