-- Prove2me | solution 1 for LateralTheory.E.LeafDescCut.zmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:42:57.278068+00:00
-- url     : https://prove2.me/submissions/73ec4d59-a515-49fc-8f72-5bd21ff129ef

import Definitions.hex_ca.hex_d9.Def_Development_EtaleCohomology_EtaleSheaves_H1MultiplicativeGroup
import Definitions.hex_33.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescCut
import Theorems.hex_1a.hex_34.Thm_LateralTheory_E_LeafDescCut_mem_Z1_iff_cocycle
import Theorems.hex_82.hex_af.Thm_LateralTheory_E_LeafDescCut_p12_tensorProduct_map_eq_g3_p12
import Theorems.hex_7c.hex_87.Thm_LateralTheory_E_LeafDescCut_p13_tensorProduct_map_eq_g3_p13
import Theorems.hex_8a.hex_28.Thm_LateralTheory_E_LeafDescCut_p23_tensorProduct_map_eq_g3_p23

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H1MultiplicativeGroup
open scoped TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafDescCut
namespace LateralTheory.E.LeafDescCut
theorem _root_.solution : LeafZMap := by
  intro A _ U V g u hu
  rw [mem_Z1_iff_cocycle] at hu ⊢
  have ht : ((tmap A U V g u : (V.B ⊗[A] V.B)ˣ) : V.B ⊗[A] V.B) = Algebra.TensorProduct.map g g (u : U.B ⊗[A] U.B) := rfl
  rw [ht, p12_tensorProduct_map_eq_g3_p12, p13_tensorProduct_map_eq_g3_p13, p23_tensorProduct_map_eq_g3_p23, hu, map_mul]
end LateralTheory.E.LeafDescCut
