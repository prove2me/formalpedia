-- Prove2me | solution 1 for Formalism.L2.G.Cmp.chainFirst_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:28:55.332442+00:00
-- url     : https://prove2.me/submissions/9df96575-e860-48ae-9493-60158753c62e

import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_0f.hex_b5.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_IsComplRatCompl
import Definitions.hex_15.hex_9c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ChainFirstChainK
import Theorems.hex_2a.hex_9b.Thm_Formalism_L2_G_Cmp_KLx_eq_KL
import Theorems.hex_e6.hex_a4.Thm_Formalism_L2_G_Cmp_chainFirst_Kz
import Theorems.hex_f0.hex_61.Thm_Formalism_BasicNotions_MemberForms_KL_spec
import Theorems.hex_09.hex_5b.Thm_Formalism_L2_G_Cmp_extK_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
variable {D : D7} (c : LatCmp D) (Tw : TwForms D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) {Fl : Fills (D.gat u w h)} (Lv : Levels Fl)
variable {c Tw u w h Lv}
namespace Formalism.L2.G.Cmp
theorem _root_.solution (M : CmpMaps c Tw u w h Lv) (Ch : Chain Lv) (j : ℕ) (hj : j < D.R.m)
    (hK : (Tw.fm u (D.what₂.muAt w)).KRat j)
    (hC : ∀ (x : ((Tw.fm u (D.what₂.muAt w)).lat j).V) (y : ((Tw.fm u (D.what₂.muAt w)).lat (j + 1)).V),
      (Tw.fm u (D.what₂.muAt w)).emb (j + 1) y = (D.chTw u (D.what₂.muAt w)).K j ((Tw.fm u (D.what₂.muAt w)).emb j x) →
      M.cmp (j + 1) y = Ch.Kz j (M.cmp j x))
    (F : Lv.Fm j) (hF : F ∈ spanK (M.cmp j)) : Ch.Kz j F = (chainFirst M).Kz j F := by
  rw [chainFirst_Kz M j hj]
  refine extK_unique _ _ _ _ _ (Ch.Kz j) (fun x => ?_) F hF
  rw [KLx_eq_KL j hK]
  exact (hC x _ ((Tw.fm u (D.what₂.muAt w)).KL_spec j hK x)).symm
end Formalism.L2.G.Cmp
