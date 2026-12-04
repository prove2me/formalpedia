-- Prove2me | solution 1 for Formalism.L2.G.ptOne_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:24:12.703431+00:00
-- url     : https://prove2.me/submissions/375d3a0e-8680-4540-8821-79b8a12a2242

import Definitions.hex_53.hex_10.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtRec
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_c0.hex_2e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IntSplitOf
import Definitions.hex_cb.hex_db.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOneRec
import Theorems.hex_a3.hex_07.Thm_Formalism_L2_G_locInt_locAt
import Theorems.hex_37.hex_65.Thm_Formalism_L2_G_locHyp_locAt
import Theorems.hex_e4.hex_b2.Thm_Formalism_L2_G_bad_notOver
import Theorems.hex_70.hex_58.Thm_Formalism_L2_G_ptOne_of
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.BasicNotions.factResChar
variable {D : D7} (X : Formalism.L2.Herm.Herm0 D)
set_option maxHeartbeats 4000000
namespace Formalism.L2.G
theorem _root_.solution (T : ∀ u : D.what₂.Word, Forms0 D u) (u : D.what₂.Word) (hU : SameUloc X T u) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (B : GL (Fin D.R.k) D.host.E) (hB : FrRat X u w hg B)
    (hT : HypT (X.g u w hg)) : PtOne ((T u).cls0).lev (D.gat u w hg) (locAt X u w hg B) :=
  ptOne_of _ (locInt_locAt X u w hg B) (locHyp_locAt X T u hU w hg B hB hT)
    (bad_notOver u w hg)
end Formalism.L2.G
