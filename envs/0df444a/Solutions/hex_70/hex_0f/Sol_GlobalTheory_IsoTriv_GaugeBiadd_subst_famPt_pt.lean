-- Prove2me | solution 1 for GlobalTheory.IsoTriv.GaugeBiadd.subst_famPt_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:28:28.317534+00:00
-- url     : https://prove2.me/submissions/4ceca445-c0c4-4b6c-b576-69903230b6c6

import Mathlib
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_05.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonGaugeBiadditiveOfLogSumActionLinear
import Theorems.hex_5b.hex_97.Thm_GlobalTheory_IsoTriv_GaugeBiadd_hs_famPt
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IsoTriv GlobalTheory.IsoTriv.GaugeBiadd
open MvPowerSeries
open ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.LawLog
open ReciprocityTheory.ChartRestriction.G.TB (dAct)
variable {C : Type} [Field C] {d : ℕ} {σ : Type}
namespace GlobalTheory.IsoTriv.GaugeBiadd
theorem _root_.solution {n : ℕ} {x : Fin n → Fin d → MvPowerSeries σ C} (hx : ∀ j i, constantCoeff (x j i) = 0)
    (j : Fin n) : (fun i => (subst (famPt x) (pt C d j i) : MvPowerSeries σ C)) = x j :=
  funext fun i => subst_X (hs_famPt hx) _
end GlobalTheory.IsoTriv.GaugeBiadd
