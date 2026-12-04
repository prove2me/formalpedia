-- Prove2me | solution 1 for GlobalTheory.RealInd.Stages.restr_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:23:25.243934+00:00
-- url     : https://prove2.me/submissions/1af1a23f-ef26-44a0-a10c-94da01a9f856

import Mathlib
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_d0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrOfNotMem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.REAL GlobalTheory.FlagMeas GlobalTheory.RealInd
open GlobalTheory GlobalTheory.RealInd GlobalTheory.RealInd.Stages
variable {n a b : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.RealInd.Stages
theorem _root_.solution {U : Type} [Zero U] {M : Subgroup (UJ ε)} (F : UJ ε → U) (g : UJ ε) {m : UJ ε}
    (hm : m ∉ M) : restr M F g m = 0 := Set.indicator_of_notMem hm _
end GlobalTheory.RealInd.Stages
