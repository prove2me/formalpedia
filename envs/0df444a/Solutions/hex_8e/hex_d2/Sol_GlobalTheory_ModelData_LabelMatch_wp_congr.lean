-- Prove2me | solution 1 for GlobalTheory.ModelData.LabelMatch.wp_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:33:40.221187+00:00
-- url     : https://prove2.me/submissions/3fab23f6-fda8-4a20-8fd2-8f5ae96375cc

import Mathlib
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
import Definitions.hex_b0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationWeilPairingProperties
import Definitions.hex_44.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantTermRepresentativeDependenceStatement
import Definitions.hex_4e.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionLabelSystemsProportionalSeriesMatchTorsio
import Theorems.hex_22.hex_30.Thm_GlobalTheory_Ex_NumD_wp_swap
import Theorems.hex_b0.hex_56.Thm_GlobalTheory_Ex_WpPairing_wp_congr_left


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
open GlobalTheory GlobalTheory.ModelData GlobalTheory.ModelData.LabelMatch
variable {O : Type} [CommRing O] {N : NumD O}
namespace GlobalTheory.ModelData.LabelMatch
theorem _root_.solution {k : ℕ} {p p' q q' : N.QT k} (h : N.QEq p p') (h' : N.QEq q q') : N.wp p q = N.wp p' q' := by
  rw [WpPairing.wp_congr_left N h, N.wp_swap q p', WpPairing.wp_congr_left N h', ← N.wp_swap]
end GlobalTheory.ModelData.LabelMatch
