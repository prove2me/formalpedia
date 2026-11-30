-- Prove2me | solution 1 for GlobalTheory.SymplecticOrbit.isUnit_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:18:54.941479+00:00
-- url     : https://prove2.me/submissions/9f9b4af3-4d82-4cbd-a09c-f0584a512dbc

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_28.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSymplecticPreservesOrbits
import Theorems.hex_88.hex_0b.Thm_GlobalTheory_SymplecticOrbit_cmat_symp
import Theorems.hex_3d.hex_a5.Thm_GlobalTheory_SymplecticOrbit_cmat_mul_fromRows
import Theorems.hex_f4.hex_6f.Thm_GlobalTheory_SymplecticOrbit_im_form
import Theorems.hex_7c.hex_73.Thm_GlobalTheory_SymplecticOrbit_form_J
import Theorems.hex_33.hex_53.Thm_GlobalTheory_IsSiegel_dotProduct_pos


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
theorem _root_.solution (γ : Sp g) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ) :
    IsUnit (den γ τ) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  suffices H : ∀ v, den γ τ *ᵥ v = 0 → v = 0 by
    intro v w hvw
    exact sub_eq_zero.1 (H _ (by rw [mulVec_sub, hvw, sub_self]))
  intro v hv
  obtain ⟨u, hu⟩ : ∃ u : Fin g → ℂ,
      cmat γ *ᵥ Sum.elim (τ *ᵥ v) v = Sum.elim u (0 : Fin g → ℂ) := by
    have := congrArg (· *ᵥ v) (cmat_mul_fromRows γ τ)
    simp only [← mulVec_mulVec, fromRows_mulVec, one_mulVec, hv] at this
    exact ⟨_, this⟩
  have hu' : cmat γ *ᵥ Sum.elim (star (τ *ᵥ v)) (star v) = Sum.elim (star u) 0 := by
    funext i
    have h1 := congrArg (starRingEnd ℂ) (congrFun hu i)
    have h2 : (Sum.elim (star u) 0 : Fin g ⊕ Fin g → ℂ) i =
        starRingEnd ℂ ((Sum.elim u 0 : Fin g ⊕ Fin g → ℂ) i) := by
      rcases i with i | i <;> simp
    rw [h2, ← h1]
    generalize τ *ᵥ v = w
    simp [mulVec, dotProduct, cmat, Fintype.sum_sum_type]
  have h0 : Sum.elim (star (τ *ᵥ v)) (star v) ⬝ᵥ (J (Fin g) ℂ *ᵥ Sum.elim (τ *ᵥ v) v) = 0 := by
    rw [← cmat_symp γ, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      hu, hu', form_J]
    simp
  rw [form_J] at h0
  have h1 : (star v ⬝ᵥ (τ *ᵥ v)).im = 0 := by
    have : star (τ *ᵥ v) ⬝ᵥ v = star (star v ⬝ᵥ (τ *ᵥ v)) := by
      rw [← star_dotProduct]
    rw [this] at h0
    have := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at this
    linarith
  rw [im_form hτ.isSymm] at h1
  have n₁ := hτ.posDef.posSemidef.dotProduct_mulVec_nonneg (fun i => (v i).re)
  have n₂ := hτ.posDef.posSemidef.dotProduct_mulVec_nonneg (fun i => (v i).im)
  simp only [star_trivial] at n₁ n₂
  have r : (fun i => (v i).re) = 0 := by
    by_contra h
    linarith [hτ.dotProduct_pos h]
  have s : (fun i => (v i).im) = 0 := by
    by_contra h
    linarith [hτ.dotProduct_pos h]
  funext i
  exact Complex.ext (congrFun r i) (congrFun s i)
end GlobalTheory.SymplecticOrbit
