-- Prove2me | solution 1 for GlobalTheory.RealInd.Stages.stageFun_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:03:39.639146+00:00
-- url     : https://prove2.me/submissions/9f0aa772-95b6-4594-a1a8-8aace0a16643

import Mathlib
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_d0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrOfNotMem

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
theorem _root_.solution {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    {M : Subgroup (UJ ε)} {Fsp : Submodule ℂ (UJ ε → U)} (ι : Fsp →ₗ[ℂ] V) {F : UJ ε → U} {g : UJ ε}
    (h : restr M F g ∈ Fsp) : stageFun M Fsp ι F g = ι ⟨_, h⟩ := dif_pos h
end GlobalTheory.RealInd.Stages
