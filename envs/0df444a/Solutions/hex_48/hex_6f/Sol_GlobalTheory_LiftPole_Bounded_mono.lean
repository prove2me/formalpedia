-- Prove2me | solution 1 for GlobalTheory.LiftPole.Bounded.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:11:26.914667+00:00
-- url     : https://prove2.me/submissions/8b417fd7-285a-4f2c-a480-640e6c079288

import Mathlib
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SimplePoleTwistedLift
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_b4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyEqOfIsZetaCont
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LiftPole
open scoped Topology
open NumberField IsDedekindDomain Filter GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.SimplePoleTwistedLift
variable {K : Type} [Field K] [NumberField K] {T : Set (HeightOneSpectrum (𝓞 K))}
namespace GlobalTheory.LiftPole
namespace Bounded
theorem _root_.solution {c : Fam K} {r : ℕ} {κ κ' : ℝ} (h : Bounded T c r κ) (hκ : κ ≤ κ') : Bounded T c r κ' :=
  fun w hw => ⟨(h w hw).1, fun b hb => ((h w hw).2 b hb).trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (one_lt_absNorm w).le) hκ)⟩
end Bounded
end GlobalTheory.LiftPole
