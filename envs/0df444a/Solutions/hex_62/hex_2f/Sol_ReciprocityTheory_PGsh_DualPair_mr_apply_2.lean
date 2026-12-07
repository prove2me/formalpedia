-- Prove2me | solution 2 for ReciprocityTheory.PGsh.DualPair.mr_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:41:48.408568+00:00
-- url     : https://prove2.me/submissions/fa4bf1a8-fa88-45ca-bad2-54e5041c7b5f

import Definitions.hex_f4.hex_79.Def_ReciprocityTheory_DualLattices_LinPairStatement
import Definitions.hex_30.hex_25.Def_ReciprocityTheory_DualLattices_IsPairingValueAddRight
import Definitions.hex_8c.hex_72.Def_ReciprocityTheory_DualLattices_SubMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open ReciprocityTheory ReciprocityTheory.PGsh
universe u
variable {R₀ : Type u} [CommRing R₀]
open ReciprocityTheory.PGsh.DualPair
variable {R : LAlg R₀} (Dp : DualPair R)
theorem solution (r : (R : Type u)) (d : (Dp.D : Type u)) :
    (Dp.mr r).1 d = Dp.σ.1 (Dp.π.1 d) + Dp.σ.1 r * (d - Dp.σ.1 (Dp.π.1 d)) := by 
  rfl
