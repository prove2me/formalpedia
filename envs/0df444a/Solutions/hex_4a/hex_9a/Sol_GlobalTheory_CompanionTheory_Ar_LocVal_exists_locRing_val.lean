-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocVal.exists_locRing_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:35:10.00784+00:00
-- url     : https://prove2.me/submissions/0d1488ba-1026-4e4f-a169-1bbc967d4fb9

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_57.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationCoordsComplexPoint
import Theorems.hex_53.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_mem_locRing_of
import Theorems.hex_d1.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_isUnit_of_locHom_ne_zero
import Theorems.hex_61.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_isVal_ratio
import Theorems.hex_c0.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_isVal_section

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocVal
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable (y : (Σ k, ι k) → Ω) (w : (Σ k, ι k) → ℂ)
variable {y w}
namespace GlobalTheory.CompanionTheory.Ar.LocVal
theorem _root_.solution (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type)
    [Field Ω] (y : (Σ k, ι k) → Ω) (w : (Σ k, ι k) → ℂ)
    (hw : w ∈ Small.ptsOver ℂ (mCoordIdeal y)) :
    ∃ (W : Subring Ω) (φ : W →+* ℂ), (∀ a : W, φ a ≠ 0 → IsUnit a) ∧
      (∀ (k : K) (c e : ι k), w ⟨k, c⟩ ≠ 0 →
        ∃ h : y ⟨k, e⟩ / y ⟨k, c⟩ ∈ W, φ ⟨_, h⟩ * w ⟨k, c⟩ = w ⟨k, e⟩) ∧
      ∀ (a : K → ℤ) (s : Ω) (v : ℂ) (C : ∀ k, ι k), Small.HasVal y a s w v →
        (∀ k, w ⟨k, C k⟩ ≠ 0) →
        ∃ h : s * ∏ k, y ⟨k, C k⟩ ^ (-a k) ∈ W, φ ⟨_, h⟩ * ∏ k, w ⟨k, C k⟩ ^ a k = v := by
  refine ⟨locRing y w, locHom hw, isUnit_of_locHom_ne_zero hw, ?_, ?_⟩
  · intro k c e hc
    have hv := isVal_ratio hw k c e hc
    refine ⟨mem_locRing_of hv, ?_⟩
    have : locVal (⟨_, mem_locRing_of hv⟩ : locRing y w) = _ := locVal_eq hw hv
    show locVal _ * _ = _
    rw [this]
    field_simp
  · intro a s v C hv hC
    have hv' := isVal_section hw hv hC
    refine ⟨mem_locRing_of hv', ?_⟩
    have : locVal (⟨_, mem_locRing_of hv'⟩ : locRing y w) = _ := locVal_eq hw hv'
    show locVal _ * _ = _
    rw [this, mul_assoc, ← Finset.prod_mul_distrib]
    have : ∀ k, w ⟨k, C k⟩ ^ (-a k) * w ⟨k, C k⟩ ^ a k = 1 := fun k => by
      rw [← zpow_add₀ (hC k)]
      simp
    rw [Finset.prod_congr rfl fun k _ => this k]
    simp
end GlobalTheory.CompanionTheory.Ar.LocVal
