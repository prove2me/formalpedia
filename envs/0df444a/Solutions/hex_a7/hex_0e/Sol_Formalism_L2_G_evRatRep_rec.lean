-- Prove2me | solution 1 for Formalism.L2.G.evRatRep_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:55:51.496783+00:00
-- url     : https://prove2.me/submissions/159c35b8-cc00-4c0e-983e-e8c9b1889c24

import Definitions.hex_d1.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_EvenBlockRowActionEval
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_d7.hex_61.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieEvR
import Theorems.hex_8f.hex_36.Thm_Formalism_L2_G_evRat_of_blocks
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_63.hex_0a.Thm_Formalism_L2_Forms_lamT_zero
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
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.L2.G.Cmp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.Herm.Herm0 D}
set_option maxHeartbeats 4000000
namespace Formalism.L2.G
theorem _root_.solution (T : ∀ u : D.what₂.Word, Forms0 D u) (Gt : GatTies D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (B : GL (Fin D.R.k) D.host.E)
    (hb : BlockRationalityAtPlace X Gt u w hg B) :
    EvRatRep (embT D) D.what₂.embLL (D.gat u w hg) (locAt X u w hg B) (Gt.gat_pos u w hg) (embFr T u) := by
  intro x c
  obtain ⟨Pp, hPp, e⟩ := ((((T u).val0).rat _).1 ⟨x, rfl⟩).2 c
  obtain ⟨Q, hQ, hev⟩ := evRat_of_blocks hb Pp hPp
  refine ⟨Q, hQ, fun z => ?_⟩
  rw [hev z]
  show _ = (D.fm u).emb 0 x c (((T u).val0).eY.symm z)
  rw [e, Equiv.apply_symm_apply, lamT_zero]
end Formalism.L2.G
