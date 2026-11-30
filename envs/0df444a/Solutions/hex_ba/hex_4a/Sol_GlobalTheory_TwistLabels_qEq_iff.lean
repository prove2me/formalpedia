-- Prove2me | solution 1 for GlobalTheory.TwistLabels.qEq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:22:15.708763+00:00
-- url     : https://prove2.me/submissions/5cfc3ca4-5ca7-4fe7-976c-bec920a87f43

import Mathlib
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
import Definitions.hex_95.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionLabelSystemTwistByCompatibleRoots
import Theorems.hex_37.hex_e3.Thm_GlobalTheory_TwistLabels_rel_mul
import Theorems.hex_49.hex_77.Thm_GlobalTheory_TwistLabels_rel_inj
import Theorems.hex_cc.hex_cc.Thm_GlobalTheory_TwistLabels_rel_fun
import Theorems.hex_23.hex_b9.Thm_GlobalTheory_TwistLabels_rel_triv
import Theorems.hex_57.hex_bb.Thm_GlobalTheory_Ex_NumD_qEq_iff
import Theorems.hex_ad.hex_bc.Thm_ReciprocityTheory_ChartRestriction_G_Chart_rel_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.ModelData
open GlobalTheory GlobalTheory.TwistLabels
variable {O : Type} [CommRing O] {N : NumD O} {k : ℕ} {β : N.Form k} {u r : Oˣ} {j : ℕ}
namespace GlobalTheory.TwistLabels
theorem _root_.solution (h : r ^ j = u) {p q : N.QT j} {p' q' : (N.twist β u).QT j} (hp : TwRel β u r p p')
    (hq : TwRel β u r q q') : (N.twist β u).QEq p' q' ↔ N.QEq p q := by
  rw [NumD.qEq_iff, NumD.qEq_iff]
  refine exists_congr fun (z : N.X) => ?_
  have t := rel_mul hp (rel_triv (β := β) h z)
  exact ⟨fun e => rel_inj hq (e ▸ t), fun e => rel_fun hq (e ▸ t)⟩
end GlobalTheory.TwistLabels
