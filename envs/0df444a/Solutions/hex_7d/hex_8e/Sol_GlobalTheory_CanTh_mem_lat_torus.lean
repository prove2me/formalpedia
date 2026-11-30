-- Prove2me | solution 1 for GlobalTheory.CanTh.mem_lat_torus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:29:04.180357+00:00
-- url     : https://prove2.me/submissions/4271975c-335f-4194-bda2-4c489321a10c

import Mathlib
import Definitions.hex_bc.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CubeIcoMeas
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_L2CanThEqInvSqrtTwoPowMulDetIm
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply


section
open Complex Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Real
namespace GlobalTheory.CanTh
noncomputable section
variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
variable (hs : τ.IsSymm) (hp : (τ.map Complex.im).PosDef)
  (φ : EuclideanSpace ℂ (Fin g) ≃ₗ[ℂ] (Fin g → ℂ))
variable (hφ : ∀ v w, Hf v w = hermForm (imInv τ) (φ v) (φ w))
private theorem eq_realCoord_of_eq_int_add_tau_mulVec {y : EuclideanSpace ℂ (Fin g)} {m n : Fin g → ℤ}
    (h : φ y = (fun i => (m i : ℂ)) + τ *ᵥ fun i => (n i : ℂ)) :
    y = realCoord hs hp φ fun j => ((Sum.elim m n j : ℤ) : ℝ) := by
  apply φ.injective
  rw [apply_realCoord, realPt_apply, h]
  simp
variable (a b : Fin g → ℝ)
end
end GlobalTheory.CanTh
end

set_option autoImplicit false
open Complex Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Real
open GlobalTheory GlobalTheory.CanTh
noncomputable section
variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
variable (hs : τ.IsSymm) (hp : (τ.map Complex.im).PosDef)
  (φ : EuclideanSpace ℂ (Fin g) ≃ₗ[ℂ] (Fin g → ℂ))
variable (hφ : ∀ v w, Hf v w = hermForm (imInv τ) (φ v) (φ w))
variable (a b : Fin g → ℝ)
namespace GlobalTheory.CanTh
theorem _root_.solution (y : EuclideanSpace ℂ (Fin g)) :
    y ∈ lat (torus hs hp φ hφ a b).b ↔
      ∃ m n : Fin g → ℤ, φ y = (fun i => (m i : ℂ)) + τ *ᵥ fun i => (n i : ℂ) := by
  show y ∈ lat (perBasis hs hp φ) ↔ _
  rw [mem_lat_perBasis]
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨fun i => k (.inl i), fun i => k (.inr i), ?_⟩
    rw [apply_realCoord, realPt_apply]
    simp
  · rintro ⟨m, n, h⟩
    exact ⟨Sum.elim m n, eq_realCoord_of_eq_int_add_tau_mulVec hs hp φ h⟩
end GlobalTheory.CanTh
