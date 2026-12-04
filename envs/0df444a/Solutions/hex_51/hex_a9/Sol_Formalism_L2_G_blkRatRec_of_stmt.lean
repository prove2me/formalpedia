-- Prove2me | solution 1 for Formalism.L2.G.blkRatRec_of_stmt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:22:35.222632+00:00
-- url     : https://prove2.me/submissions/02dd45dc-7565-46c9-8398-fa3f48b6191b

import Definitions.hex_d7.hex_61.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieEvR
import Definitions.hex_bb.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RecAct
import Definitions.hex_aa.hex_db.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_BlockRationalityField
import Theorems.hex_da.hex_51.Thm_Formalism_L2_G_Cmp_tEL_emb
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
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG Formalism.L2.G.Cmp Matrix
open Formalism Formalism.L2 Formalism.L2.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option maxHeartbeats 4000000
namespace Formalism.L2.G
theorem _root_.solution (hS : BlockRationalityField) (X : Formalism.L2.Herm.Herm0 D) (Gt : GatTies D) (u : D.what₂.Word)
    (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (B : GL (Fin D.R.k) D.host.E) :
    BlockRationalityAtPlace X Gt u w hg B := by
  refine hS (D.gat u w hg).P (locAt X u w hg B).rk (Gt.gat_pos u w hg) _ _ D.what₂.embLL ((D.fm u).lam 0) ?_ ?_
  · intro v s i
    exact Gt.gat_lam u w hg v s i
  · intro τ
    refine ⟨bc (tEL D τ) ((locAt X u w hg B).B)⁻¹, ?_⟩
    ext a b
    exact (tEL_emb D τ _).symm
end Formalism.L2.G
