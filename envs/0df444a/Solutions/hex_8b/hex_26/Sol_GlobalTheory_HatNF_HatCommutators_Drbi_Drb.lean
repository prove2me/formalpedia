-- Prove2me | solution 1 for GlobalTheory.HatNF.HatCommutators.Drbi_Drb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:31:58.938962+00:00
-- url     : https://prove2.me/submissions/ba6ae05e-7676-4f98-92a1-5ca71cace380

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_b6.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_R0MemNfSpanOfHatHyp
import Theorems.hex_65.hex_92.Thm_GlobalTheory_HatNF_HatCommutators_ofFn_mul_inv
import Theorems.hex_a0.hex_44.Thm_GlobalTheory_HatNF_HatCommutators_cb_mem
import Theorems.hex_8a.hex_c8.Thm_GlobalTheory_HatNF_HatCommutators_cbi_mem
import Theorems.hex_ef.hex_95.Thm_GlobalTheory_HatNF_HatCommutators_fcomm
import Theorems.hex_f6.hex_6e.Thm_Formalism_FourierDecayAlt_P_Fr8_fcomm
import Theorems.hex_64.hex_88.Thm_Formalism_FourierDecayAlt_P_Mx6_fcomm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.HatCommutators
variable {A : Type} [Ring A] [Algebra ℂ A]
variable {r : ℕ} (L : LevelData A r)
namespace GlobalTheory.HatNF.HatCommutators
theorem _root_.solution : L.Drbi * L.Drb = 1 :=
  ofFn_mul_inv _ _ L.cbi_cb fun l m => fcomm L (cb_mem L l) (cbi_mem L m)
end GlobalTheory.HatNF.HatCommutators
