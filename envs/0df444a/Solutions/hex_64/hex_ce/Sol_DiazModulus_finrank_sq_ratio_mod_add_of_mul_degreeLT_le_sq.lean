-- Prove2me | solution 1 for DiazModulus.finrank_sq_ratio_mod_add_of_mul_degreeLT_le_sq
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:30:18.52873+00:00
-- url     : https://prove2.me/submissions/9d34d0b5-1e98-4a44-be80-40c24cfd9104

import Mathlib
import Theorems.hex_39.hex_ab.Thm_DiazModulus_sq_le_degreeLT_of_le_degreeLT

open Polynomial

namespace DiazModulus

theorem finrank_sq_ratio_mod_add_of_mul_degreeLT_le_sq_aux_finrank_degreeLT {k : Type*} [Field k] (n : ℕ) :
    Module.finrank k (degreeLT k n) = n := by
  rw [(degreeLTEquiv k n).finrank_eq, Module.finrank_fin_fun]

/-- Step 3, second bullet: if `w·P_{2m−ρ} ⊆ F²` then `dim S² = dim F² − (2m − ρ + 1)`. -/
theorem finrank_sq_ratio_mod_add_of_mul_degreeLT_le_sq {k : Type*} [Field k] (m ρ : ℕ) (F : Submodule k k[X]) (hF : F ≤ degreeLT k (m + 1))
    (w f₀ : k[X]) (hw : w ≠ 0) (hρ : w.natDegree = ρ) (hρm : ρ ≤ 2 * m) (hf₀ : IsCoprime f₀ w)
    (hwF : ∀ z ∈ degreeLT k (2 * m + 1 - ρ), w * z ∈ F * F)
    (S : Submodule k (AdjoinRoot w)) (hS : ∀ s : AdjoinRoot w, s ∈ S ↔ ∃ f ∈ F, AdjoinRoot.mk w f = s * AdjoinRoot.mk w f₀) :
    Module.finrank k ↥(S * S) + (2 * m + 1 - ρ) = Module.finrank k ↥(F * F) := by
  classical
  have hF2 : F * F ≤ degreeLT k (2 * m + 1) := sq_le_degreeLT_of_le_degreeLT m F hF
  haveI : FiniteDimensional k ↥(F * F) := Submodule.finiteDimensional_of_le hF2
  obtain ⟨a, b, hab⟩ := hf₀
  set v : AdjoinRoot w := AdjoinRoot.mk w a with hv
  have hvu : v * AdjoinRoot.mk w f₀ = 1 := by
    have h := congrArg (AdjoinRoot.mk w) hab
    simp only [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, map_one] at h
    exact h
  have hSv : ∀ f ∈ F, v * AdjoinRoot.mk w f ∈ S := by
    intro f hf
    rw [hS]
    refine ⟨f, hf, ?_⟩
    rw [mul_comm v, mul_assoc, hvu, mul_one]
  set φ : k[X] →ₗ[k] AdjoinRoot w :=
    (LinearMap.mulLeft k (v * v)).comp (AdjoinRoot.mkₐ w).toLinearMap with hφ
  have hφa : ∀ f, φ f = v * v * AdjoinRoot.mk w f := fun f => rfl
  -- `S² = φ(F²)`
  have hSS : S * S = (F * F).map φ := by
    apply le_antisymm
    · apply Submodule.mul_le.2
      intro s hs t ht
      obtain ⟨f₁, hf₁, h₁⟩ := (hS s).1 hs
      obtain ⟨f₂, hf₂, h₂⟩ := (hS t).1 ht
      have hs' : s = v * AdjoinRoot.mk w f₁ := by
        rw [h₁, mul_comm s, ← mul_assoc, hvu, one_mul]
      have ht' : t = v * AdjoinRoot.mk w f₂ := by
        rw [h₂, mul_comm t, ← mul_assoc, hvu, one_mul]
      refine ⟨f₁ * f₂, Submodule.mul_mem_mul hf₁ hf₂, ?_⟩
      rw [hφa, hs', ht', map_mul]
      ring
    · rw [Submodule.map_le_iff_le_comap]
      apply Submodule.mul_le.2
      intro f₁ hf₁ f₂ hf₂
      rw [Submodule.mem_comap, hφa, map_mul]
      have := Submodule.mul_mem_mul (hSv f₁ hf₁) (hSv f₂ hf₂)
      convert this using 1
      ring
  set g : ↥(F * F) →ₗ[k] AdjoinRoot w := φ.domRestrict (F * F) with hg
  have hrange : LinearMap.range g = S * S := by
    rw [hg, LinearMap.range_domRestrict, hSS]
  let P := degreeLT k (2 * m + 1 - ρ)
  let L : P →ₗ[k] ↥(F * F) := LinearMap.codRestrict (F * F) ((LinearMap.mulLeft k w).comp P.subtype)
    (fun z => hwF z.1 z.2)
  have hLinj : Function.Injective L := by
    intro z₁ z₂ h
    have h' : w * z₁.1 = w * z₂.1 := congrArg Subtype.val h
    exact Subtype.ext (mul_left_cancel₀ hw h')
  have hker : LinearMap.range L = LinearMap.ker g := by
    ext ⟨f, hf⟩
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · rintro ⟨z, hz⟩
      have hz' : w * z.1 = f := congrArg Subtype.val hz
      rw [hg, LinearMap.domRestrict_apply, hφa]
      simp only
      rw [← hz', map_mul, AdjoinRoot.mk_self, zero_mul, mul_zero]
    · intro h0
      rw [hg, LinearMap.domRestrict_apply, hφa] at h0
      have hmk : AdjoinRoot.mk w f = 0 := by
        have := congrArg (fun x => AdjoinRoot.mk w f₀ * AdjoinRoot.mk w f₀ * x) h0
        simp only [mul_zero] at this
        rw [← this]
        calc AdjoinRoot.mk w f
            = (v * AdjoinRoot.mk w f₀) * (v * AdjoinRoot.mk w f₀) * AdjoinRoot.mk w f := by
              rw [hvu, one_mul, one_mul]
          _ = _ := by ring
      obtain ⟨z, rfl⟩ := (AdjoinRoot.mk_eq_zero).1 hmk
      have hzP : z ∈ P := by
        show z ∈ degreeLT k (2 * m + 1 - ρ)
        rw [Polynomial.mem_degreeLT]
        by_cases hz : z = 0
        · simp [hz]
        · have hfd := hF2 hf
          rw [Polynomial.mem_degreeLT] at hfd
          have hwz : w * z ≠ 0 := mul_ne_zero hw hz
          rw [← Polynomial.natDegree_lt_iff_degree_lt hwz, Polynomial.natDegree_mul hw hz] at hfd
          rw [← Polynomial.natDegree_lt_iff_degree_lt hz]
          omega
      exact ⟨⟨z, hzP⟩, rfl⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  rw [hrange, ← hker, LinearMap.finrank_range_of_inj hLinj,
    finrank_sq_ratio_mod_add_of_mul_degreeLT_le_sq_aux_finrank_degreeLT] at h1
  exact h1

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] (m ρ : ℕ) (F : Submodule k k[X]) (hF : F ≤ degreeLT k (m + 1))
    (w f₀ : k[X]) (hw : w ≠ 0) (hρ : w.natDegree = ρ) (hρm : ρ ≤ 2 * m) (hf₀ : IsCoprime f₀ w)
    (hwF : ∀ z ∈ degreeLT k (2 * m + 1 - ρ), w * z ∈ F * F)
    (S : Submodule k (AdjoinRoot w)) (hS : ∀ s : AdjoinRoot w, s ∈ S ↔ ∃ f ∈ F, AdjoinRoot.mk w f = s * AdjoinRoot.mk w f₀) :
    Module.finrank k ↥(S * S) + (2 * m + 1 - ρ) = Module.finrank k ↥(F * F) :=
  DiazModulus.finrank_sq_ratio_mod_add_of_mul_degreeLT_le_sq m ρ F hF w f₀ hw hρ hρm hf₀ hwF S hS
