-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.CP.exists_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:49:39.342258+00:00
-- url     : https://prove2.me/submissions/f4fdd89c-9a62-42ac-ae0f-3d88848204cb

import Definitions.hex_39.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_IsUnimodularCliffordLatticeStabilizer
import Definitions.hex_52.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_LatticeHomothetyOfEqUnimodular
import Theorems.hex_ca.hex_2d.Thm_UpperTheory_V_Z_Sym_Loc_CP_Uni_frame
import Theorems.hex_41.hex_bf.Thm_UpperTheory_V_Z_Sym_Loc_CP_Bf_int
import Theorems.hex_a7.hex_db.Thm_UpperTheory_V_Z_Sym_Loc_CP_Bf_symm
import Theorems.hex_6d.hex_7d.Thm_UpperTheory_V_Z_Sym_Loc_CP_coord
import Theorems.hex_72.hex_49.Thm_UpperTheory_V_Z_Sym_Loc_CP_mem_S0_of_sum_eq
import Theorems.hex_fc.hex_8e.Thm_UpperTheory_V_Z_Sym_Loc_CP_psi_anti


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.CP
open QuadraticAlgebra
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K}
  {c t s : K} {ε : Oˣ} {β : Etau K τ}
namespace UpperTheory.V.Z.Sym.Loc.CP
theorem _root_.solution (L : IsLoc O Δ) (hc : c = (τ ^ 2 - 4) * algebraMap O K ε * s ^ 2)
    (hβ : QuadraticAlgebra.norm β * algebraMap O K ε * s ^ 2 = 2 * t) {S : Set (K × Etau K τ)} (hS : Uni O c t S) :
    ∃ Λ, IsLat O τ Λ ∧ S = S0 s β Λ := by
  classical
  obtain ⟨e, heS, f, hfS, h, hhS, η, hee, hff, hef, heh, hfh, hhh, hspan⟩ := Uni.frame L hS
  haveI := L.frac
  have h2O : IsUnit (2 : O) := L.two
  have h2 : (2 : K) ≠ 0 := by
    have := (h2O.map (algebraMap O K)).ne_zero
    rwa [map_ofNat] at this
  set E : K := algebraMap O K ε with hE
  have hE0 : E ≠ 0 := (ε.isUnit.map (algebraMap O K)).ne_zero
  have hinvE : algebraMap O K ↑ε⁻¹ * E = 1 := by
    rw [hE, ← map_mul, Units.inv_mul, map_one]
  have anti : ∀ v w y, E • (psi s β v (psi s β w y) + psi s β w (psi s β v y))
      = (2 * Bf τ c t v w) • y := fun v w y => psi_anti hc hβ v w y
  have sq0 : ∀ v, Bf τ c t v v = 0 → ∀ y, psi s β v (psi s β v y) = 0 := by
    intro v hv y
    have := anti v v y
    rw [hv, mul_zero, zero_smul, ← two_smul K, smul_smul, smul_eq_zero] at this
    rcases this with h0 | h0
    · exact absurd h0 (mul_ne_zero hE0 h2)
    · exact h0
  have orth : ∀ v w, Bf τ c t v w = 0 → ∀ y, psi s β v (psi s β w y) = -psi s β w (psi s β v y) := by
    intro v w hvw y
    have := anti v w y
    rw [hvw, mul_zero, zero_smul, smul_eq_zero] at this
    rcases this with h0 | h0
    · exact absurd h0 hE0
    · exact eq_neg_of_add_eq_zero_left h0
  set κ : K := algebraMap O K (↑ε⁻¹ * 2) with hκ
  have hκ0 : κ ≠ 0 := by
    rw [hκ, map_mul, map_ofNat]
    exact mul_ne_zero (ε⁻¹.isUnit.map (algebraMap O K)).ne_zero h2
  have ef : ∀ y, psi s β e (psi s β f y) + psi s β f (psi s β e y) = κ • y := by
    intro y
    have := anti e f y
    rw [hef, mul_one] at this
    calc _ = (algebraMap O K ↑ε⁻¹ * E) • (psi s β e (psi s β f y) + psi s β f (psi s β e y)) := by
          rw [hinvE, one_smul]
      _ = κ • y := by rw [mul_smul, this, smul_smul, hκ, map_mul, map_ofNat]
  obtain ⟨w0, hw0⟩ : ∃ w0, psi s β e w0 ≠ 0 := by
    by_contra H
    push_neg at H
    have := ef 1
    rw [H (psi s β f 1), H 1, map_zero, add_zero, eq_comm, smul_eq_zero] at this
    rcases this with h0 | h0
    · exact hκ0 h0
    · exact one_ne_zero h0
  obtain ⟨y1, hy1d⟩ : ∃ y1, y1 = psi s β e w0 := ⟨_, rfl⟩
  obtain ⟨y2, hy2d⟩ : ∃ y2, y2 = psi s β f y1 := ⟨_, rfl⟩
  have hy1 : y1 ≠ 0 := hy1d ▸ hw0
  have pe1 : psi s β e y1 = 0 := by
    rw [hy1d]
    exact sq0 e hee w0
  have pf2 : psi s β f y2 = 0 := by
    rw [hy2d]
    exact sq0 f hff y1
  have pf1 : psi s β f y1 = y2 := hy2d.symm
  have pe2 : psi s β e y2 = κ • y1 := by
    have := ef y1
    rw [pe1, map_zero, add_zero, ← hy2d] at this
    exact this
  have hind : (y2 * star y1).im ≠ 0 := by
    intro H0
    have H1 : y2.im * y1.re = y2.re * y1.im := by
      simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star] at H0
      linear_combination H0
    obtain ⟨l, hl⟩ : ∃ l : K, y2 = l • y1 := by
      by_cases hr : y1.re = 0
      · have hi : y1.im ≠ 0 := fun hi => hy1 (QuadraticAlgebra.ext hr hi)
        refine ⟨y2.im / y1.im, ?_⟩
        rw [hr, mul_zero] at H1
        ext
        · simp only [QuadraticAlgebra.re_smul, smul_eq_mul, hr, mul_zero]
          rcases mul_eq_zero.mp H1.symm with h0 | h0
          · exact h0
          · exact absurd h0 hi
        · simp only [QuadraticAlgebra.im_smul, smul_eq_mul]
          field_simp
      · refine ⟨y2.re / y1.re, ?_⟩
        ext
        · simp only [QuadraticAlgebra.re_smul, smul_eq_mul]
          field_simp
        · simp only [QuadraticAlgebra.im_smul, smul_eq_mul]
          field_simp
          linear_combination H1
    have := pe2
    rw [hl, map_smul, pe1, smul_zero, eq_comm, smul_eq_zero] at this
    rcases this with h0 | h0
    · exact hκ0 h0
    · exact hy1 h0
  have hhe : Bf τ c t h e = 0 := by rw [Bf_symm, heh]
  have hhf : Bf τ c t h f = 0 := by rw [Bf_symm, hfh]
  obtain ⟨μ, hμ⟩ : ∃ μ : K, psi s β h y1 = μ • y1 := by
    obtain ⟨α, γ, hz⟩ : ∃ α γ : K, psi s β h y1 = α • y1 + γ • y2 := ⟨_, _, coord hind _⟩
    have hpz : psi s β e (psi s β h y1) = 0 := by
      rw [orth e h heh, pe1, map_zero, neg_zero]
    rw [hz, map_add, map_smul, map_smul, pe1, pe2, smul_zero, zero_add, smul_smul, smul_eq_zero] at hpz
    rcases hpz with h0 | h0
    · rcases mul_eq_zero.mp h0 with h1 | h1
      · exact ⟨α, by rw [hz, h1, zero_smul, add_zero]⟩
      · exact absurd h1 hκ0
    · exact absurd h0 hy1
  have ph2 : psi s β h y2 = -(μ • y2) := by
    rw [hy2d, orth h f hhf, hμ, map_smul]
  have hμ2 : E * (μ * μ) = algebraMap O K η := by
    have := anti h h y1
    rw [hhh, hμ, map_smul, hμ, smul_smul, ← two_smul K, smul_smul, smul_smul, ← sub_eq_zero, ← sub_smul,
      smul_eq_zero] at this
    rcases this with h0 | h0
    · have h0' : 2 * (E * (μ * μ) - algebraMap O K η) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp h0' with h1 | h1
      · exact absurd h1 h2
      · exact sub_eq_zero.mp h1
    · exact absurd h0 hy1
  obtain ⟨mμ, hmμ⟩ : ∃ mμ : O, algebraMap O K mμ = μ := by
    have hint : IsIntegral O μ := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C (((ε⁻¹ : Oˣ) : O) * (η : O)), Polynomial.monic_X_pow_sub_C _ two_ne_zero, ?_⟩
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      rw [map_mul, ← hμ2, ← mul_assoc, hinvE, one_mul, sq, sub_self]
    exact IsIntegrallyClosed.isIntegral_iff.mp hint
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Set (Etau K τ), ∀ b, b ∈ Λ ↔
      ∃ p q : O, b = algebraMap O K p • y1 + algebraMap O K q • y2 := ⟨_, fun _ => Iff.rfl⟩
  have hy1Λ : y1 ∈ Λ := (hΛ _).mpr ⟨1, 0, by simp⟩
  have hy2Λ : y2 ∈ Λ := (hΛ _).mpr ⟨0, 1, by simp⟩
  have hLat : IsLat O τ Λ := by
    refine ⟨⟨{y1, y2}, ?_⟩, ?_⟩
    · ext b
      rw [hΛ, Finset.coe_insert, Finset.coe_singleton, SetLike.mem_coe, Submodule.mem_span_pair]
      constructor
      · rintro ⟨p, q, rfl⟩
        exact ⟨p, q, by rw [algebraMap_smul, algebraMap_smul]⟩
      · rintro ⟨p, q, rfl⟩
        exact ⟨p, q, by rw [algebraMap_smul, algebraMap_smul]⟩
    · rw [eq_top_iff]
      intro b _
      rw [coord hind b]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span hy1Λ))
        (Submodule.smul_mem _ _ (Submodule.subset_span hy2Λ))
  have hsub : S ⊆ S0 s β Λ := by
    intro v hv
    obtain ⟨a, b, d, rfl⟩ := hspan v hv
    rw [mem_S0_of_sum_eq hΛ, ← algebraMap_smul K a e, ← algebraMap_smul K b f, ← algebraMap_smul K d h]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, pe1, pe2, pf1, pf2, hμ, ph2]
    constructor
    · refine (hΛ _).mpr ⟨d * mμ, b, ?_⟩
      rw [map_mul, hmμ]
      module
    · refine (hΛ _).mpr ⟨a * (↑ε⁻¹ * 2), -(d * mμ), ?_⟩
      rw [map_mul, ← hκ, map_neg, map_mul, hmμ]
      module
  have hsup : S0 s β Λ ⊆ S := by
    intro y hy
    rw [hS.dual]
    intro x hx
    exact Bf_int h2O hc hβ hind hΛ (hsub hx) hy
  exact ⟨Λ, hLat, Set.Subset.antisymm hsub hsup⟩
end UpperTheory.V.Z.Sym.Loc.CP
