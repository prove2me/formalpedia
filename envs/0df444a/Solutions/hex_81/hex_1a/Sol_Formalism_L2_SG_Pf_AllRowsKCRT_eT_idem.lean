-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsKCRT.eT_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:51:39.677184+00:00
-- url     : https://prove2.me/submissions/9bac074d-b4ba-4b58-9064-7c2d34a47184

import Mathlib
import Definitions.hex_bc.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_AllRowsOf
import Definitions.hex_61.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZGlueA
import Definitions.hex_54.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKCRT
import Theorems.hex_10.hex_19.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_comp_mul
import Theorems.hex_a4.hex_4c.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_eT_of_mem
import Theorems.hex_32.hex_42.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_eT_of_not


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsKCRT
open NumberField Matrix IsDedekindDomain Formalism.MainNotions.S Formalism.L2.SG.Pf.unitaryCongruence
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F]
open LatDictZ.Z5
namespace Formalism.L2.SG.Pf.AllRowsKCRT
theorem _root_.solution (T : Set (HeightOneSpectrum (𝓞 F))) : eT T * eT T = eT T := by
  refine FiniteAdeleRing.ext (K := F) fun v => ?_
  rw [comp_mul]
  by_cases hv : v ∈ T
  · rw [eT_of_mem hv, one_mul]
  · rw [eT_of_not hv, zero_mul]
end Formalism.L2.SG.Pf.AllRowsKCRT
