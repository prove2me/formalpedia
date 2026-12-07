-- Prove2me | solution 2 for GlobalTheory.HullClasses.mem_mulLat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:48:43.518568+00:00
-- url     : https://prove2.me/submissions/4b8f5e2f-884b-4f3c-92ee-ee59d9650fd7

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_36.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntUnitOfMulLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma Polynomial
noncomputable section
open GlobalTheory GlobalTheory.HullClasses
variable {K : UQ} (B : InvAlg K)
theorem solution {O A : Type} [CommRing O] [CommRing A] [Algebra O A] (t y : A) (L : Submodule O A) :
    y ∈ mulLat O t L ↔ ∃ z ∈ L, t * z = y := by 
  exact Iff.rfl
