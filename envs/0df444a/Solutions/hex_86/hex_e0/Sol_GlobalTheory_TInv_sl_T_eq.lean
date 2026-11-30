-- Prove2me | solution 1 for GlobalTheory.TInv.sl_T_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:36:22.728988+00:00
-- url     : https://prove2.me/submissions/7e9abd41-0c2d-4daa-8d44-ea18c5055e1d

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_8b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerRootOfInvariantTInvariant
import Theorems.hex_35.hex_cf.Thm_GlobalTheory_TInv_const_of_pow_eq_one
import Theorems.hex_fd.hex_64.Thm_GlobalTheory_TInv_exists_delta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped MatrixGroups
namespace GlobalTheory.TInv
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
private lemma sl_eq_self_of_pow_eq_one {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε)
    {L : ℕ} (hL : 0 < L) {x : X.K} (hx : x ^ L = 1) (g : GQ) : X.sl g x = x := by
  obtain ⟨c, rfl⟩ := const_of_pow_eq_one X hL hx
  exact (X.sl g).commutes c
end GlobalTheory.TInv
end
end

set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory GlobalTheory.TInv
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
namespace GlobalTheory.TInv
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) (N l n : ℕ)
    (hl : l.Prime) (hl2 : l ≠ 2) (hlN : ¬ l ∣ N) (hN : 1 ≤ N) (u : X.K) (hu : u ≠ 0)
    (hinv : Inv X (CongruenceSubgroup.Gamma1 (N * l ^ n)) (u ^ (l ^ n)))
    (hδ : ∀ δ ∈ CongruenceSubgroup.Gamma1 N, -δ ∈ CongruenceSubgroup.Gamma (l ^ n) →
      ∃ g : X.K, Inv X (CongruenceSubgroup.Gamma1 (N * l ^ n)) g ∧ (u * X.sl (ofSL δ) u) ^ (l ^ n) = g ^ (l ^ n)) :
    X.sl (ofSL ModularGroup.T) u = u := by
  have hL : 0 < l ^ n := pow_pos hl.pos n
  have hT : ModularGroup.T ∈ CongruenceSubgroup.Gamma1 (N * l ^ n) := by
    rw [CongruenceSubgroup.Gamma1_mem]
    simp [ModularGroup.coe_T]
  have huL : u ^ (l ^ n) ≠ 0 := pow_ne_zero _ hu
  obtain ⟨ζ, hTu⟩ : ∃ ζ : X.K, X.sl (ofSL ModularGroup.T) u = ζ * u :=
    ⟨X.sl (ofSL ModularGroup.T) u / u, (div_mul_cancel₀ _ hu).symm⟩
  have hζL : ζ ^ (l ^ n) = 1 := by
    have h1 : X.sl (ofSL ModularGroup.T) (u ^ (l ^ n)) = u ^ (l ^ n) := hinv _ hT
    rw [map_pow, hTu, mul_pow] at h1
    exact mul_right_cancel₀ huL (h1.trans (one_mul _).symm)
  have hζfix : ∀ h : GQ, X.sl h ζ = ζ := fun h => sl_eq_self_of_pow_eq_one X hL hζL h
  obtain ⟨M, hM, hMu⟩ := X.level u
  obtain ⟨δ, hδ1, hδl, hδM⟩ := exists_delta N M l n hl hlN hN hM
  obtain ⟨g, hg, hgL⟩ := hδ δ hδ1 hδl
  have hsu : X.sl (ofSL δ) u ≠ 0 := fun h =>
    hu ((X.sl (ofSL δ)).injective (h.trans (map_zero _).symm))
  have hP0 : u * X.sl (ofSL δ) u ≠ 0 := mul_ne_zero hu hsu
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_pow hL.ne'] at hgL
    exact hP0 ((pow_eq_zero_iff hL.ne').mp hgL)
  have hw : (u * X.sl (ofSL δ) u / g) ^ (l ^ n) = 1 := by
    rw [div_pow, hgL, div_self (pow_ne_zero _ hg0)]
  have hTP : X.sl (ofSL ModularGroup.T) (u * X.sl (ofSL δ) u) = u * X.sl (ofSL δ) u := by
    rw [← div_mul_cancel₀ (u * X.sl (ofSL δ) u) hg0, map_mul, sl_eq_self_of_pow_eq_one X hL hw, hg _ hT]
  obtain ⟨γ, hγ, hγeq⟩ : ∃ γ ∈ CongruenceSubgroup.Gamma M,
      δ * ModularGroup.T = ModularGroup.T * γ * δ := ⟨_, hδM, by group⟩
  have hTδ : X.sl (ofSL ModularGroup.T) (X.sl (ofSL δ) u) = ζ * X.sl (ofSL δ) u := by
    rw [← X.sl_mul, ← map_mul ofSL δ ModularGroup.T, hγeq, map_mul, map_mul, X.sl_mul, X.sl_mul, hTu,
      map_mul (X.sl (ofSL γ)), hζfix, hMu γ hγ, map_mul (X.sl (ofSL δ)), hζfix]
  have hsq : ζ ^ 2 = 1 := by
    have h := hTP
    rw [map_mul, hTu, hTδ] at h
    have h2 : ζ ^ 2 * (u * X.sl (ofSL δ) u) = 1 * (u * X.sl (ofSL δ) u) := by
      linear_combination h
    exact mul_right_cancel₀ hP0 h2
  have hodd : Odd (l ^ n) := (hl.odd_of_ne_two hl2).pow
  obtain ⟨k, hk⟩ := hodd
  have hζ1 : ζ = 1 := by
    have h3 : ζ ^ (l ^ n) = ζ := by rw [hk, pow_succ, pow_mul, hsq, one_pow, one_mul]
    rw [← h3, hζL]
  rw [hTu, hζ1, one_mul]
end GlobalTheory.TInv
