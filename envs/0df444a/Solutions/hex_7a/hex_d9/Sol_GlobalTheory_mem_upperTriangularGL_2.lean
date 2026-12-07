-- Prove2me | solution 2 for GlobalTheory.mem_upperTriangularGL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:40:20.013754+00:00
-- url     : https://prove2.me/submissions/a35b58e3-56c4-472a-8736-0a29059fa024

import Mathlib
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsAdaptedOfIsLocalRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module TensorProduct
open GlobalTheory
noncomputable section
variable (ι R : Type*) [CommRing R] [Fintype ι] [LinearOrder ι]
variable {ι R}
theorem solution {g : GL ι R} :
    g ∈ upperTriangularGL ι R ↔ ∀ i j, j < i → (g : Matrix ι ι R) i j = 0 := by 
  exact Iff.rfl
