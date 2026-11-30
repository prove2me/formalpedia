-- Prove2me | solution 1 for GlobalTheory.SymplecticOrbit.per_moeb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:34:02.241997+00:00
-- url     : https://prove2.me/submissions/84fda445-64af-4e4b-813f-38eada1845c8

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_28.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSymplecticPreservesOrbits
import Theorems.hex_41.hex_ba.Thm_GlobalTheory_SymplecticOrbit_cmat_inv_mul
import Theorems.hex_3b.hex_1f.Thm_GlobalTheory_SymplecticOrbit_cmat_mul_fromRows_inv
import Theorems.hex_38.hex_8f.Thm_GlobalTheory_SymplecticOrbit_per_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SymplecticOrbit
variable {g : ℕ}
namespace GlobalTheory.SymplecticOrbit
theorem _root_.solution (γ : Sp g) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ) (x : Fl g) :
    per (moeb γ τ) (x ᵥ* (γ⁻¹).mat) = per τ x ᵥ* (den γ τ)⁻¹ := by
  have : (fun i => ((x ᵥ* (γ⁻¹).mat) i : ℂ)) = (fun i => (x i : ℂ)) ᵥ* cmat γ⁻¹ := by
    funext i
    simp only [vecMul, dotProduct, cmat, map_apply]
    push_cast
    rfl
  rw [per_eq, per_eq, this, ← cmat_mul_fromRows_inv γ hτ, vecMul_vecMul, vecMul_vecMul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, cmat_inv_mul, Matrix.one_mul]
end GlobalTheory.SymplecticOrbit
