-- Prove2me | solution 1 for LateralTheory.E.t_E2Cut.line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:59:42.044784+00:00
-- url     : https://prove2.me/submissions/01b64243-7ab7-4dee-89d0-4d596173c52e

import Definitions.hex_f7.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterETwo
import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Theorems.hex_13.hex_e9.Thm_LateralTheory_E_t_E2Cut_IL_pre
import Theorems.hex_be.hex_e6.Thm_LateralTheory_E_t_E2Cut_IL_qc
import Theorems.hex_e2.hex_a3.Thm_LateralTheory_E_t_E2Cut_IT_qc
import Theorems.hex_da.hex_05.Thm_LateralTheory_E_t_E2Cut_IT_pre
import Theorems.hex_19.hex_bf.Thm_LateralTheory_E_t_E2Cut_unit_of
import Theorems.hex_2c.hex_08.Thm_LateralTheory_E_t_E2Cut_qcqs_of
import Theorems.hex_55.hex_56.Thm_LateralTheory_E_t_E2Cut_eqv_of
import Theorems.hex_bc.hex_d2.Thm_LateralTheory_E_t_E2Cut_reduce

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
theorem _root_.solution (H : Hyp) (hD : Desc) (hC : Cover) (h0 : HZero) (hA : AICAcyc) (l0 : LineZero) (l1 : LineOne) (l2 : LineHigh)
    (q : ℕ) (i : ℤ) (A : Type) [CommRing A] [IsLocalRing A] (hS : SH A) (hq : IsUnit (q : A))
    {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of A)) (hp : IL p) : PB q i p := by
  obtain ⟨_, _⟩ := hp.qc
  refine reduce H hD hC q i A hq p fun Z h hh hZ => ?_
  have hl := hp.pre h hh
  obtain ⟨_, _⟩ := qcqs_of (h ≫ p)
  refine eqv_of H.a9 _ (h0 H q _ hZ (l0 A hS _ hl hZ) (unit_of hq (h ≫ p)) i) (fun n hn => ?_)
    (fun n hn => hA H q Z hZ (unit_of hq (h ≫ p)) n i hn)
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
  · exact l1 H q i A hS hq _ hl hZ
  · exact l2 H q i A hq _ hl hZ n h2
end LateralTheory.E.t_E2Cut
