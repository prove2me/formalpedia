-- Prove2me | solution 1 for GlobalTheory.T.ample_nsmul_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:41:35.843271+00:00
-- url     : https://prove2.me/submissions/c6840ce5-98ed-40eb-b408-899df6b29b12

import Mathlib
import Definitions.hex_81.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmpleNsmul
import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_e9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmpleNsmulStatement
import Theorems.hex_0c.hex_0b.Thm_GlobalTheory_ProjVar_Var_ample_nsmul
import Theorems.hex_77.hex_02.Thm_GlobalTheory_SS_AmpCub_ample
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ProjVar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] (Y : Var F) (Δ : Y.Dv) (n : ℕ), 0 < n → Y.ample Δ → Y.ample (n • Δ) := by
  first | exact @GlobalTheory.ProjVar.Var.ample_nsmul | exact GlobalTheory.ProjVar.Var.ample_nsmul | (intros; apply GlobalTheory.ProjVar.Var.ample_nsmul <;> assumption)
end _root_.GlobalTheory.T
