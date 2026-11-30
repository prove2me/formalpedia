-- Prove2me | solution 1 for GlobalTheory.KZ.FinLev.quot_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:53:04.677538+00:00
-- url     : https://prove2.me/submissions/90b75b95-0c6c-40b3-b524-df05985afe96

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_c2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMeromorphicRootOfMemModularFunctionTowerUnStatement
import Definitions.hex_8e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneCodiscreteGermIdentityAndUnitsStatement
import Definitions.hex_24.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoMobCodiscreteWithinStatement
import Definitions.hex_46.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlTwoPosRatMobiusUpperHalfPlanePropertiesStatement
import Definitions.hex_8e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerUnitsFiniteModPowersAtLevel
import Theorems.hex_6c.hex_84.Thm_GlobalTheory_KZ_FinLev_germ_eq_of_eqOn
import Theorems.hex_24.hex_12.Thm_GlobalTheory_KZ_FinLev_diff_comp
import Theorems.hex_a0.hex_52.Thm_GlobalTheory_KZ_FinLev_germ_ne_zero
import Theorems.hex_61.hex_6e.Thm_GlobalTheory_KZ_FinLev_eventually_ne_zero
import Theorems.hex_24.hex_41.Thm_GlobalTheory_KZ_FinLev_comp_ne_zero
import Theorems.hex_73.hex_d2.Thm_GlobalTheory_KZ_FinLev_exists_both_ne_zero
import Theorems.hex_23.hex_be.Thm_GlobalTheory_KZ_FinLev_comp_eventually
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_ca.hex_5f.Thm_GlobalTheory_T_upperHalfPlaneCodiscreteGerm_identity_and_units
import Theorems.hex_65.hex_52.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open Matrix GlobalTheory.KZ Filter Topology
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.FinLev
namespace GlobalTheory.KZ.FinLev
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) {M m : ℕ} (hM : 0 < M)
    (hm : 0 < m) (f r : X.Kˣ) {a b a' b' : ℂ → ℂ} (ha : DifferentiableOn ℂ a Hs) (hb : DifferentiableOn ℂ b Hs)
    (ha' : DifferentiableOn ℂ a' Hs) (hb' : DifferentiableOn ℂ b' Hs)
    (hab : X.an (f : X.K) * (b : Mero) ^ m = (a : Mero) ^ m)
    (hab' : X.an (r : X.K) * (b' : Mero) ^ m = (a' : Mero) ^ m)
    {z₂ z₃ : ℂ} (hz₂ : z₂ ∈ Hs) (hz₃ : z₃ ∈ Hs) (h₂ : b z₂ ≠ 0) (h₃ : a' z₃ ≠ 0)
    (hrel : ∀ γ ∈ CongruenceSubgroup.Gamma M, ∃ ζ : ℂ, RootRel a b γ ζ ∧ RootRel a' b' γ ζ) :
    ∃ g : X.Kˣ, (∀ γ ∈ CongruenceSubgroup.Gamma M, X.sl (ofSL γ) (g : X.K) = g) ∧ (f : X.K) = r * (g : X.K) ^ m := by
  have hs : ∀ᶠ z in codiscreteWithin Hs, z ∈ Hs := Filter.self_mem_codiscreteWithin Hs
  have hAd : DifferentiableOn ℂ (a * b') Hs := ha.mul hb'
  have hBd : DifferentiableOn ℂ (b * a') Hs := hb.mul ha'
  obtain ⟨z₀, hz₀, n1, n2⟩ := exists_both_ne_zero hb ha' hz₂ hz₃ h₂ h₃
  have hB0 : (b * a') z₀ ≠ 0 := by simp [n1, n2]
  have hBev : ∀ᶠ z in codiscreteWithin Hs, (b * a') z ≠ 0 := eventually_ne_zero hBd hz₀ hB0
  have hinv : ∀ γ ∈ CongruenceSubgroup.Gamma M, ∀ z ∈ Hs,
      (a * b') (mob (ofSL γ) z) * (b * a') z = (a * b') z * (b * a') (mob (ofSL γ) z) := by
    intro γ hγ z hz
    obtain ⟨ζ, h1, h2⟩ := hrel γ hγ
    have e1 := h1 z hz
    have e2 := h2 z hz
    simp only [Pi.mul_apply]
    linear_combination (b' (mob (ofSL γ) z) * a' z) * e1 - (a z * b (mob (ofSL γ) z)) * e2
  have hFr : X.an ((f * r⁻¹ : X.Kˣ) : X.K) * X.an (r : X.K) = X.an (f : X.K) := by
    rw [← map_mul, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  have hFAB : X.an ((f * r⁻¹ : X.Kˣ) : X.K) * ((b * a' : ℂ → ℂ) : Mero) ^ m = ((a * b' : ℂ → ℂ) : Mero) ^ m := by
    rw [Filter.Germ.coe_mul, Filter.Germ.coe_mul]
    linear_combination (-(X.an ((f * r⁻¹ : X.Kˣ) : X.K) * (b : Mero) ^ m)) * hab' +
      ((b : Mero) ^ m * (b' : Mero) ^ m) * hFr + (b' : Mero) ^ m * hab
  obtain ⟨φ, -, hφ, -⟩ := X.an_exp ((f * r⁻¹ : X.Kˣ) : X.K)
  have E1 : ∀ᶠ z in codiscreteWithin Hs, φ z * (b * a') z ^ m = (a * b') z ^ m := by
    have h := hFAB
    rw [hφ, ← Filter.Germ.coe_pow, ← Filter.Germ.coe_pow, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq] at h
    filter_upwards [h] with z hz
    simpa only [Pi.mul_apply, Pi.pow_apply] using hz
  have hgerm : ∀ γ ∈ CongruenceSubgroup.Gamma M,
      ((fun z => (a * b') (mob (ofSL γ) z) * (b * a') z : ℂ → ℂ) : Mero) =
        ((fun z => (a * b') z * (b * a') (mob (ofSL γ) z) : ℂ → ℂ) : Mero) :=
    fun γ hγ => germ_eq_of_eqOn (hinv γ hγ)
  have hpoly : ∃ P : Polynomial X.K, P ≠ 0 ∧ P.eval₂ X.an ((((a * b') / (b * a') : ℂ → ℂ)) : Mero) = 0 := by
    refine ⟨Polynomial.X ^ m - Polynomial.C ((f * r⁻¹ : X.Kˣ) : X.K), Polynomial.X_pow_sub_C_ne_zero hm _, ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hφ, ← Filter.Germ.coe_pow, sub_eq_zero,
      Filter.Germ.coe_eq]
    filter_upwards [E1, hBev] with z e hz
    simp only [Pi.pow_apply, Pi.div_apply]
    rw [div_pow, ← e]
    field_simp
  obtain ⟨g₀, hg₀⟩ := X.sat (a * b') (b * a') M hM hAd hBd (germ_ne_zero hBd hz₀ hB0) hgerm hpoly
  obtain ⟨ψ, -, hψ, -⟩ := X.an_exp g₀
  have G1 : ∀ᶠ z in codiscreteWithin Hs, ψ z * (b * a') z = (a * b') z := by
    rw [hψ, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq] at hg₀
    filter_upwards [hg₀] with z hz
    simpa only [Pi.mul_apply] using hz
  haveI : Nontrivial Mero := GlobalTheory.T.upperHalfPlaneCodiscreteGerm_identity_and_units.1
  have hinj : Function.Injective X.an := X.an.injective
  have hpowg : g₀ ^ m = ((f * r⁻¹ : X.Kˣ) : X.K) := by
    apply hinj
    rw [map_pow, hψ, hφ, ← Filter.Germ.coe_pow, Filter.Germ.coe_eq]
    filter_upwards [G1, E1, hBev] with z g e hz
    simp only [Pi.pow_apply]
    apply mul_right_cancel₀ (pow_ne_zero m hz)
    rw [e, ← g, mul_pow]
  have hg0 : g₀ ≠ 0 := by
    intro h
    rw [h, zero_pow hm.ne'] at hpowg
    exact (f * r⁻¹).ne_zero hpowg.symm
  have hinvg : ∀ γ ∈ CongruenceSubgroup.Gamma M, X.sl (ofSL γ) g₀ = g₀ := by
    intro γ hγ
    apply hinj
    rw [X.an_sl (ofSL γ) g₀ ψ hψ, hψ, Filter.Germ.coe_eq]
    obtain ⟨w, hw, hw0⟩ := comp_ne_zero hz₀ hB0 γ
    filter_upwards [comp_eventually γ G1, G1, hBev, eventually_ne_zero (diff_comp hBd γ) hw hw0, hs]
      with z g1 g2 m1 m2 hz
    beta_reduce at g1 m2 ⊢
    have e := hinv γ hγ z hz
    apply mul_right_cancel₀ (mul_ne_zero m1 m2)
    linear_combination ((b * a') z) * g1 - ((b * a') (mob (ofSL γ) z)) * g2 + e
  refine ⟨Units.mk0 g₀ hg0, hinvg, ?_⟩
  rw [Units.val_mk0, hpowg, Units.val_mul, mul_left_comm, Units.mul_inv, mul_one]
end GlobalTheory.KZ.FinLev
