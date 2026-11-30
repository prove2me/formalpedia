-- Prove2me | solution 1 for GroundTheory.LocalField.codim_invariants_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:02:50.946737+00:00
-- url     : https://prove2.me/submissions/782a19c2-5d5c-438e-8a05-8b0a9a35c882

import Mathlib
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
variable {H V : Type*} [Group H] [Fintype H] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
namespace GroundTheory.LocalField
theorem _root_.solution (ρ : Representation ℂ H V) :
    ((finrank ℂ V - finrank ℂ (invariants ρ) : ℕ) : ℂ) =
      (Nat.card H : ℂ)⁻¹ * ∑ h : H, (ρ.character 1 - ρ.character h) := by
  have hpos : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let _ : Invertible (Nat.card H : ℂ) := invertibleOfNonzero hpos
  have h1 := card_inv_mul_sum_char_eq_finrank ρ
  have hle : finrank ℂ (invariants ρ) ≤ finrank ℂ V := Submodule.finrank_le _
  rw [Nat.cast_sub hle, ← h1, Finset.sum_sub_distrib, mul_sub, char_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  field_simp
end GroundTheory.LocalField
