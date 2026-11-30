-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BmuDecomp.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:21:51.460692+00:00
-- url     : https://prove2.me/submissions/ad4980b1-73b8-4187-81aa-4c8a898ee374

import Mathlib
import Definitions.hex_1e.hex_e7.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGap
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_95.hex_20.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_IwaCore
import Definitions.hex_1f.hex_b3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DecompositionOfIwasawaLeviCartan
import Theorems.hex_1e.hex_77.Thm_GlobalTheory_CompanionTheory_BmuDecomp_iso_mul
import Theorems.hex_e0.hex_e9.Thm_GlobalTheory_CompanionTheory_BmuDecomp_iso_inv
import Theorems.hex_cc.hex_16.Thm_GlobalTheory_CompanionTheory_BmuDecomp_iso_exists_inv
import Theorems.hex_44.hex_63.Thm_GlobalTheory_CompanionTheory_BmuDecomp_uni_mul
import Theorems.hex_c0.hex_78.Thm_GlobalTheory_CompanionTheory_BmuDecomp_fix_inv
import Theorems.hex_73.hex_57.Thm_GlobalTheory_CompanionTheory_BmuDecomp_fix_mul
import Theorems.hex_11.hex_8d.Thm_GlobalTheory_CompanionTheory_BmuDecomp_hq_sq
import Theorems.hex_8f.hex_b3.Thm_GlobalTheory_CompanionTheory_BmuDecomp_conj_mem_N
import Theorems.hex_03.hex_6a.Thm_GlobalTheory_CompanionTheory_BmuDecomp_dg_mem
import Theorems.hex_6d.hex_0b.Thm_GlobalTheory_CompanionTheory_BmuDecomp_dg_mul
import Theorems.hex_fb.hex_7e.Thm_GlobalTheory_CompanionTheory_BmuDecomp_isTor_mul
import Theorems.hex_d2.hex_39.Thm_GlobalTheory_CompanionTheory_BmuDecomp_dg_comm
import Theorems.hex_88.hex_3d.Thm_CompanionTheory_D_Upq_QuotSetU_conj_mem_N


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants CompanionTheory.Bmu
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BmuDecomp
variable {k r : ℕ}
namespace GlobalTheory.CompanionTheory.BmuDecomp
theorem _root_.solution : AdaptExists → IwaQ → LeviQ → CartanQ → Decomp := by
  intro hA hI hL hC k r z Γ hk _ hΓ g hg
  obtain ⟨⟨Γ₀, hu0, hΓ0⟩, -⟩ := hA k r hk
  obtain ⟨hΓi, hΓf, ρ, -, hz⟩ := hΓ
  obtain ⟨Γ', hΓ1, hΓ2⟩ := iso_exists_inv hΓi hq_sq
  have hu0' : Γ₀ * Γ₀ᴴ = 1 := mul_eq_one_comm.mp hu0
  have hΓ'i := iso_inv hΓi hΓ1
  have hx : Γ' * g * Γ₀ ∈ UH (Hq k r) := iso_mul (iso_mul hΓ'i hg) hΓ0
  obtain ⟨s, hs, κ₁, hκ₁, hst, hu1, e1⟩ := hI k r hk _ hx
  obtain ⟨m, hm, t, μ, hμ, κ₂, hκ₂, ht, ht0, hu2, e2⟩ := hL k r hk s hs hst
  obtain ⟨h, hh, t', κ₃, hκ₃, hfix, ht', -, hu3, e3⟩ := hC k r hk μ hμ
  obtain ⟨h', hh1, hh2⟩ := iso_exists_inv hh.1 hq_sq
  have hh'i := iso_inv hh.1 hh1
  have hd := isTor_mul ht ht'
  refine ⟨Γ * h * Γ', ⟨iso_mul (iso_mul hΓi hh.1) hΓ'i, fun a => ⟨?_, ?_⟩, ?_⟩, (Γ * h') * m * (h * Γ'), ?_,
    fun i => t i * t' i, κ₃ * κ₂ * κ₁ * Γ₀ᴴ, hd, ?_, ?_, ?_⟩
  · exact fix_mul (fix_mul (hΓf a).1 (hh.2 a).1) (fix_inv hΓ2 (hΓf a).1)
  · exact fix_mul (fix_mul (hΓf a).2 (hh.2 a).2) (fix_inv hΓ2 (hΓf a).2)
  · rw [hz, mulVec_smul, mulVec_mulVec, Matrix.mul_assoc, hΓ2, Matrix.mul_one, ← mulVec_mulVec, hfix]
  · refine conj_mem_N (iso_mul hΓi hh'i) ?_ ?_ (fun a => ⟨?_, ?_⟩) hm
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc h', hh2, Matrix.one_mul, hΓ1]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Γ', hΓ2, Matrix.one_mul, hh1]
    · exact fix_mul (hΓf a).1 (fix_inv hh2 (hh.2 a).1)
    · exact fix_mul (hΓf a).2 (fix_inv hh2 (hh.2 a).2)
  · exact uni_mul (uni_mul (uni_mul hu3 hu2) hu1) (by rw [conjTranspose_conjTranspose]; exact hu0')
  · exact iso_mul (iso_mul hΓi (dg_mem hd)) (iso_mul (iso_mul (iso_mul hκ₃ hκ₂) hκ₁) (iso_inv hΓ0 hu0'))
  · have eg : g = Γ * (Γ' * g * Γ₀) * Γ₀ᴴ := by
      simp only [← Matrix.mul_assoc]
      rw [hΓ1, Matrix.one_mul, Matrix.mul_assoc, hu0', Matrix.mul_one]
    have c1 : ∀ X : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ, Γ' * (Γ * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hΓ2, Matrix.one_mul]
    have c2 : ∀ X : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ, h * (h' * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hh1, Matrix.one_mul]
    have c3 : ∀ X : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ, dg t * (h * X) = h * (dg t * X) :=
      fun X => by rw [← Matrix.mul_assoc, dg_comm ht ht0 hh, Matrix.mul_assoc]
    rw [eg, e1, e2, e3, ← dg_mul]
    simp only [Matrix.mul_assoc, c1, c2, c3]
end GlobalTheory.CompanionTheory.BmuDecomp
