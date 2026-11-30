-- Prove2me | solution 1 for GroundTheory.Automorphic.Anisotropic.exists_pos_le_height_of_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:57:37.173615+00:00
-- url     : https://prove2.me/submissions/bff84254-27ad-4a7c-99f9-110915c8bc0c

import Mathlib
import Definitions.hex_1a.hex_68.Def_GroundTheory_AutomorphicForms_AnisotropicOrbit
import Definitions.hex_86.hex_1e.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
import Theorems.hex_81.hex_d3.Thm_GroundTheory_Automorphic_Reduction_adelicNorm_smul
import Theorems.hex_4a.hex_ce.Thm_GroundTheory_Automorphic_Reduction_hasFiniteContent_height
import Theorems.hex_ef.hex_dc.Thm_GroundTheory_Automorphic_Reduction_hasFiniteContent_ratVec
import Theorems.hex_d2.hex_c8.Thm_GroundTheory_Automorphic_Reduction_height_nonneg
import Theorems.hex_6a.hex_73.Thm_GroundTheory_Automorphic_Reduction_one_le_adelicNorm_ratVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField IsDedekindDomain Topology Set Matrix Filter
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K : Type*} [Field K] [NumberField K] {N m d : ℕ}
namespace GroundTheory.Automorphic.Anisotropic
theorem _root_.solution {n : ℕ} (G : Set (AdelicGLn.AdelicGL K n))
    (Φ : (Fin n → 𝔸[K]) → Fin m → 𝔸[K]) {C : ℝ} (hC : 0 < C) (hd : 0 < d)
    (hΦ : ∀ y, Reduction.HasFiniteContent y → Reduction.HasFiniteContent (Φ y) →
      Reduction.adelicNorm (Φ y) ≤ C * Reduction.adelicNorm y ^ d)
    (hG : ∀ g ∈ G, ∀ x : Fin n → K, x ≠ 0 → ∃ s : GroundTheory.Global.IdeleGroup K,
      1 ≤ (GroundTheory.Global.IdeleGroup.ideleModule K s : ℝ) ∧ ∃ z : Fin m → K, z ≠ 0 ∧
        Φ (Reduction.ratVec x ᵥ* (g : Matrix (Fin n) (Fin n) 𝔸[K])) =
          (s : 𝔸[K]) • Reduction.ratVec z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g ∈ G, ∀ x : Fin n → K, x ≠ 0 → ε ≤ Reduction.height g x := by
  refine ⟨min 1 C⁻¹, lt_min one_pos (inv_pos.2 hC), fun g hg x hx => ?_⟩
  obtain ⟨s, hs, z, hz, he⟩ := hG g hg x hx
  have hy := Reduction.hasFiniteContent_height g hx
  have hfz : Reduction.HasFiniteContent
      (Φ (Reduction.ratVec x ᵥ* (g : Matrix (Fin n) (Fin n) 𝔸[K]))) := by
    rw [he]
    exact (Reduction.hasFiniteContent_ratVec hz).smul s
  have h1 : 1 ≤ Reduction.adelicNorm (Φ (Reduction.ratVec x ᵥ* (g : Matrix (Fin n) (Fin n) 𝔸[K]))) := by
    rw [he, Reduction.adelicNorm_smul (Reduction.hasFiniteContent_ratVec hz)]
    exact one_le_mul_of_one_le_of_one_le hs (Reduction.one_le_adelicNorm_ratVec hz)
  have h2 := h1.trans (hΦ _ hy hfz)
  have h0 : 0 ≤ Reduction.height g x := Reduction.height_nonneg g x
  change 1 ≤ C * Reduction.height g x ^ d at h2
  by_cases h1' : 1 ≤ Reduction.height g x
  · exact (min_le_left _ _).trans h1'
  · replace h1' := not_le.1 h1'
    have hpow : Reduction.height g x ^ d ≤ Reduction.height g x := pow_le_of_le_one h0 h1'.le hd.ne'
    have h3 : 1 ≤ C * Reduction.height g x := h2.trans (mul_le_mul_of_nonneg_left hpow hC.le)
    refine (min_le_right _ _).trans ?_
    calc C⁻¹ = C⁻¹ * 1 := (mul_one _).symm
      _ ≤ C⁻¹ * (C * Reduction.height g x) := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hC.le)
      _ = Reduction.height g x := by rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
end GroundTheory.Automorphic.Anisotropic
