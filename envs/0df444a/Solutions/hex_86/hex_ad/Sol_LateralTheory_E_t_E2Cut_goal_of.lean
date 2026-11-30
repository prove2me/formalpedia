-- Prove2me | solution 1 for LateralTheory.E.t_E2Cut.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:07:57.592354+00:00
-- url     : https://prove2.me/submissions/40df9022-a8ec-4c4f-8b7d-6a6263084644

import Definitions.hex_f7.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterETwo
import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Theorems.hex_a2.hex_e2.Thm_LateralTheory_E_t_E2Cut_IsLine_bc
import Theorems.hex_95.hex_8a.Thm_LateralTheory_E_t_E2Cut_IL_bc
import Theorems.hex_be.hex_e6.Thm_LateralTheory_E_t_E2Cut_IL_qc
import Theorems.hex_e2.hex_a3.Thm_LateralTheory_E_t_E2Cut_IT_qc
import Theorems.hex_5b.hex_95.Thm_LateralTheory_E_t_E2Cut_IT_bc
import Theorems.hex_bc.hex_d2.Thm_LateralTheory_E_t_E2Cut_reduce
import Theorems.hex_19.hex_3f.Thm_LateralTheory_E_t_E2Cut_tower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E2Cut
namespace LateralTheory.E.t_E2Cut
theorem _root_.solution (hD : Desc) (hC : Cover) (h0 : HZero) (hA : AICAcyc) (l0 : LineZero) (l1 : LineOne) (l2 : LineHigh)
    (hI : IntPB) (hSt : Stein) (hF : Fib) (hCh : Chow) : LateralTheory.E.EtaleChapterETwo := by
  intro a1 a2 a3 a4 a5 a7 a8 a9 a10 _ b1 b2 b3 b4 b5 _ _ _ _ _ _ _ _ _ e1 q A _ _ hS hq X p _ i
  have H : Hyp := ⟨a1, a2, a3, a4, a5, a7, a8, a9, a10, b1, b2, b3, b4, b5, e1⟩
  have tw' : ∀ (B : Type) [CommRing B] [IsLocalRing B], SH B → IsUnit (q : B) → ∀ {Y : Scheme.{0}}
      (r : Y ⟶ Spec (CommRingCat.of B)), IT r → PB q i r := fun B _ _ hB hqB Y r hr => by
    have := tower H hD hC h0 hA l0 l1 l2 hI hSt hF q i B hB hqB r hr (𝟙 _) inferInstance
    rwa [Category.id_comp] at this
  refine reduce H hD hC q i A hq p fun Z h hh hZ => ?_
  obtain ⟨Z', c, hZ', hd, hc, hc'⟩ := hCh A h p hh hZ
  obtain ⟨_, _⟩ := hc.qc
  exact (hF H q i A hq c (h ≫ p) hZ' hZ fun B _ _ hB hqB t =>
    tw' B hB hqB _ (hc.bc t (IsPullback.of_hasPullback c t))).1 (tw' A hS hq _ hc')
end LateralTheory.E.t_E2Cut
