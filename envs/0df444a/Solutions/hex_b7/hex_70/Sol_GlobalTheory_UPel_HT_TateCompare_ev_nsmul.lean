-- Prove2me | solution 1 for GlobalTheory.UPel.HT.TateCompare.ev_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:41:06.108553+00:00
-- url     : https://prove2.me/submissions/0c37e774-20e1-4d16-b8bc-b92267ee82cf

import Mathlib
import Definitions.hex_c9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqPowOfModEqSim
import Definitions.hex_44.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSimSys
import Theorems.hex_94.hex_14.Thm_GlobalTheory_UPel_HT_TateCompare_ev_zsmul
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.TateCompare
variable {p : ℕ} [Fact p.Prime] {D : Datum p}
variable {k : Type} [Field k] {Q : Type} [Group Q] {act : D.O → Q → Q} {e : ℕ → Q → Q → kˣ → Prop}
namespace GlobalTheory.UPel.HT.TateCompare
theorem _root_.solution (I : TateIsoO D k Q act e) (n : ℕ) (c : ℕ) (x : D.La) : I.ev n (c • x) = I.ev n x ^ c := by
  rw [← natCast_zsmul, ev_zsmul, zpow_natCast]
end GlobalTheory.UPel.HT.TateCompare
