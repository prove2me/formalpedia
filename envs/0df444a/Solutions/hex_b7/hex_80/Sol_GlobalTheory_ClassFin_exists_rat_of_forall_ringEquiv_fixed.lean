-- Prove2me | solution 1 for GlobalTheory.ClassFin.exists_rat_of_forall_ringEquiv_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:10:17.240318+00:00
-- url     : https://prove2.me/submissions/b99683e6-1665-4256-ade7-a357dc8addc4

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_c2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRingEquivApplyNeOfIsAlgebraic
import Definitions.hex_33.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRingEquivNeOfTranscendental
import Definitions.hex_4a.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatOfForallComplexRingEquivFixed
import Theorems.hex_bc.hex_f9.Thm_GlobalTheory_ClassFin_exists_ringEquiv_apply_ne_of_isAlgebraic
import Theorems.hex_e3.hex_f4.Thm_GlobalTheory_ClassFin_exists_ringEquiv_ne_of_transcendental


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin
open Matrix
open scoped Kronecker ComplexOrder TensorProduct
namespace GlobalTheory.ClassFin
namespace _root_.GlobalTheory.ClassFin
theorem _root_.solution :
    ∀ z : ℂ, (∀ σ : ℂ ≃+* ℂ, σ z = z) → ∃ q : ℚ, z = q := by
  intro z hz
  by_contra h
  push_neg at h
  by_cases ha : IsAlgebraic ℚ z
  · obtain ⟨σ, hσ⟩ := _root_.GlobalTheory.ClassFin.exists_ringEquiv_apply_ne_of_isAlgebraic z ha h
    exact hσ (hz σ)
  · obtain ⟨σ, hσ⟩ := _root_.GlobalTheory.ClassFin.exists_ringEquiv_ne_of_transcendental z ha
    exact hσ (hz σ)
end _root_.GlobalTheory.ClassFin
end GlobalTheory.ClassFin
