-- Prove2me | solution 1 for GlobalTheory.EZ.ev_map_dD_eq_diagCx_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:31:34.785693+00:00
-- url     : https://prove2.me/submissions/49225ced-62b9-4387-8d04-de3baa9aaf44

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_d1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousClassSubstitution
import Theorems.hex_3b.hex_f6.Thm_GlobalTheory_EZ_fc_succ_eq_delta
import Theorems.hex_2e.hex_20.Thm_GlobalTheory_EZ_ev_map_bop


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
universe u v
open GlobalTheory GlobalTheory.EZ
namespace GlobalTheory.EZ
theorem _root_.solution {C : Type u} [Category.{v} C] [Preadditive C]
    (Y : SimplicialObject (SimplicialObject C)) (n : ℕ) :
    (ev Y).map (dD (n + 1) n) = (diagCx Y).d (n + 1) n := by
  refine Eq.trans ?_ (AlternatingFaceMapComplex.obj_d_eq (diag.obj Y) n).symm
  rw [dD, if_pos rfl, Functor.map_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Functor.map_zsmul, ev_map_bop, fc_succ_eq_delta]
  rfl
end GlobalTheory.EZ
