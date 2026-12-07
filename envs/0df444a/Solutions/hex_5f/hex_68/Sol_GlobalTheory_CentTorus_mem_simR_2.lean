-- Prove2me | solution 2 for GlobalTheory.CentTorus.mem_simR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:55:04.075154+00:00
-- url     : https://prove2.me/submissions/d2e5802d-2d63-4bb2-80be-6de7bf5ba4d7

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSub
import Definitions.hex_65.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSimR
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.LKTrip GlobalTheory.LKMid
open scoped TensorProduct
open GlobalTheory GlobalTheory.CentTorus
theorem solution {R : Type} [CommRing R] {A : Type} [CommRing A] [Algebra R A] {c : A →ₐ[R] A} {x : Aˣ} :
    x ∈ simR R c ↔ ∃ t : Rˣ, (x : A) * c x = algebraMap R A t := by 
  exact Iff.rfl
