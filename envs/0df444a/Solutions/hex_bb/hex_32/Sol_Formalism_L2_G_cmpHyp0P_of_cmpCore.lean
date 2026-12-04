-- Prove2me | solution 1 for Formalism.L2.G.cmpHyp0P_of_cmpCore
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:42:12.043417+00:00
-- url     : https://prove2.me/submissions/4eef37b0-d0c4-4a79-b25b-daf93ad71220

import Definitions.hex_96.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieSurj
import Definitions.hex_ca.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_CmpHyp0P
import Definitions.hex_5f.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Sandwich
import Definitions.hex_73.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StabilizerCount
import Definitions.hex_66.hex_ac.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieLatFin
import Theorems.hex_33.hex_5a.Thm_Formalism_L2_G_comparison_lattice_span_eq
import Theorems.hex_bd.hex_00.Thm_Formalism_L2_G_evInj_rec
import Theorems.hex_d0.hex_4a.Thm_Formalism_L2_G_ptAll_rec
import Theorems.hex_c8.hex_fb.Thm_Formalism_L2_G_ptEx_rec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : Formalism.L2.Herm.Herm0 D} {T : ∀ u : D.what₂.Word, Forms0 D u} {Gt : GatTies D} {I : CmpIn D X}
namespace Formalism.L2.G
theorem _root_.solution (H : CmpCore T Gt I) (hG : ∀ u w hg, GatIs D X.lev0 u w hg) (hloc : ValIntRec T Gt I) :
    CmpHyp0P T Gt I where
  ex := H.ex
  evInj := fun u w hg => evInj_rec Gt I u w hg
  ptEx := fun u w hg => ptEx_rec X T u w hg I.B
  ptAll := fun u w hg => ptAll_rec X T u (H.same u) w hg I.B
  chi := H.chi
  latM := comparison_lattice_span_eq H hG hloc
end Formalism.L2.G
