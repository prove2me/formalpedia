-- Prove2me | solution 1 for GlobalTheory.RingChain.MapDown.mv_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:09:51.541189+00:00
-- url     : https://prove2.me/submissions/f2b7212a-76be-4221-a64f-4792fcbbf6b4

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_77.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemBaseOf
import Theorems.hex_b0.hex_a9.Thm_GlobalTheory_ShFam_Pad_HTBound_Rep_map_one
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.MapDown
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {h : ℕ}
namespace GlobalTheory.RingChain.MapDown
theorem _root_.solution (φ : A →+* B) (x : Fin h → A) : mv φ 1 x = fun i => φ (x i) := by
  rw [mv, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mulVec]
end GlobalTheory.RingChain.MapDown
