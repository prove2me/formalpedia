-- Prove2me | solution 1 for PI.LevelKSplit.W.MVA.modulus_all_extensions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:08:55.615888+00:00
-- url     : https://prove2.me/submissions/c6a6001c-535b-47df-a2a3-b20a2af14770

import Mathlib
import Definitions.hex_01.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_ContinuousFirstOrbitMap
import Definitions.hex_90.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_OrthogonalInvarianceOfStableRankOne
import Definitions.hex_d2.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_ModulusAllExtensions
import Theorems.hex_4e.hex_5d.Thm_PI_LevelKSplit_W_MVA_modVAll_of_vmod
import Theorems.hex_1c.hex_c2.Thm_PI_VolSemiDirect_W_Cj_unipotent_modulus_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LevelKSplit PI.LevelKSplit.W PI.LevelKSplit.W.MVA
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct
namespace PI.LevelKSplit.W.MVA
theorem _root_.solution : PI.LevelKSplit.W.CD.ModVAll :=
  modVAll_of_vmod PI.VolSemiDirect.W.Cj.unipotent_modulus_holds
end PI.LevelKSplit.W.MVA
