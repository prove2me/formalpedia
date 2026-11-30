-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CptInh.unit_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:53:49.548375+00:00
-- url     : https://prove2.me/submissions/b22ddcee-a9d6-4e57-bee6-caf0aef0ca35

import Mathlib
import Definitions.hex_ef.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCptGen
import Definitions.hex_7c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CptInh
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.CptInh
theorem _root_.solution (ξ : Spec (CommRingCat.of Ω) ⟶ X) (h : IsCptGen ξ) (p : Cpt ξ) (a : Ω) :
    unitAt ξ p a ↔ ∃ u, IsUnit u ∧ genMap ξ p u = a := by
  simp only [unitAt, regAt, RingHom.mem_range]
  constructor
  · rintro ⟨ha, ⟨u, rfl⟩, ⟨v, hv⟩⟩
    refine ⟨u, ?_, rfl⟩
    have e : genMap ξ p (u * v) = genMap ξ p 1 := by
      rw [map_mul, hv, map_one, mul_inv_cancel₀ ha]
    exact IsUnit.of_mul_eq_one v (h.inj p e)
  · rintro ⟨u, ⟨w, rfl⟩, rfl⟩
    have key : genMap ξ p ↑w * genMap ξ p ↑w⁻¹ = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    exact ⟨left_ne_zero_of_mul_eq_one key, ⟨↑w, rfl⟩, ⟨↑w⁻¹, eq_inv_of_mul_eq_one_right key⟩⟩
end GlobalTheory.CompanionTheory.Ar.CptInh
