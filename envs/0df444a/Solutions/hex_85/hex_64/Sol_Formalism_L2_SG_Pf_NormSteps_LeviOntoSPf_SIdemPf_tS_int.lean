-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.SIdemPf.tS_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:38:08.787042+00:00
-- url     : https://prove2.me/submissions/63c26c9c-29d5-4af7-9691-b85b746e0af7

import Mathlib
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_d1.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS
import Definitions.hex_60.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsSIdem
import Theorems.hex_7b.hex_02.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_SIdemPf_tS_apply
import Theorems.hex_b4.hex_50.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_SIdemPf_val_g_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Polynomial Formalism.L2.SG.Pf.unitaryCongruence
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf
open Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.SIdemPf
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.SIdemPf
theorem _root_.solution : tS X ∈ Formalism.UG.intAd X.B.I.F := fun v => by
  show tS X v ∈ v.adicCompletionIntegers X.B.I.F
  rw [tS_apply]
  split_ifs with h
  · exact zero_mem _
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, val_g_eq X v h, inv_one]
end Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.SIdemPf
