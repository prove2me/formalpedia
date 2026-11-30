-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.sx_dwork
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:31:06.367659+00:00
-- url     : https://prove2.me/submissions/e80a116a-e0de-4c36-9457-e3acabb67b19

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_95.hex_cd.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_WModel
import Definitions.hex_b3.hex_c7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LocalComponentGL
import Definitions.hex_da.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PositivityConditionHolds
import Theorems.hex_bb.hex_dd.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_norm_p
import Theorems.hex_3b.hex_ac.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_ultra
import Theorems.hex_18.hex_df.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_sig_frob
import Theorems.hex_da.hex_35.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_integral_iff
import Theorems.hex_b8.hex_65.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_expS_eq
import Theorems.hex_83.hex_61.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_div_p_iff
import Theorems.hex_86.hex_ed.Thm_Formalism_InvariantFactorPaths_G7_WModel_abv_le_one_iff
import Theorems.hex_7c.hex_2d.Thm_Formalism_InvariantFactorPaths_G7_WModel_abv_le_pow_iff
import Theorems.hex_11.hex_4a.Thm_Formalism_InvariantFactorPaths_G7_WModel_norm_def
import Theorems.hex_68.hex_7b.Thm_Formalism_InvariantFactorPaths_G7_dwork_multivariable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (WModel.nf WModel.norm_def WModel.abv_le_one_iff WModel.abv_le_pow_iff)
attribute [local instance] Formalism.InvariantFactorPaths.G7.WModel.nf
variable (p : ℕ) [hp : Fact p.Prime]
attribute [local instance] sx_charZero
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution : DworkLemma p := by
  intro _ n Ps h0
  have := sx_ultra p
  have h := Formalism.InvariantFactorPaths.G7.dwork_multivariable (K0 p) (Fin n) p (sigK p).toRingHom hp.out (sx_norm_p p) (sx_sig_frob p) Ps h0
  rw [sx_expS_eq p h0, ← sx_integral_iff, h, sx_div_p_iff]
  unfold Formalism.InvariantFactorPaths.G7.frobVar
  rw [MvPowerSeries.smul_eq_C_mul]
end Formalism.MainNotions.FormalGroupSystem.Pf
