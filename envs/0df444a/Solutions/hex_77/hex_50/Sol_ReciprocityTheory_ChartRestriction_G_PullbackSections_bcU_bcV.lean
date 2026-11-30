-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.bcU_bcV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:50:15.901342+00:00
-- url     : https://prove2.me/submissions/0a22fca6-5b76-4b14-8ae9-e06d8c619890

import Definitions.hex_bc.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridgeA
import Definitions.hex_3d.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_BcField
import Definitions.hex_92.hex_f0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridge
import Theorems.hex_db.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_gxU_gxV
import Theorems.hex_ed.hex_4b.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_bcU_fst
import Theorems.hex_ce.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_bcV_fst
import Theorems.hex_3f.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_bcV_snd
import Theorems.hex_ca.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_bcU_bcPm
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
variable {S T : Type} [CommRing S] [CommRing T] (ψ : S →+* T) (x : Sp S ⟶ Xo.X)
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution : bcU ψ x ≫ bcV ψ x = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, bcV_fst, ← Category.assoc, bcU_bcPm, Category.assoc, gxU_gxV,
      Category.comp_id, Category.id_comp]
  · rw [Category.assoc, bcV_snd, bcU_fst, Category.id_comp]
end ReciprocityTheory.ChartRestriction.G.PullbackSections
