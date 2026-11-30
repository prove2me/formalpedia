-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.lift_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:34:48.050266+00:00
-- url     : https://prove2.me/submissions/862c986c-b609-41f5-914f-0a680c88f684

import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
variable {A U : Type} [CommGroup A] [CommGroup U]
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {k : ℕ} (hk : Odd k) {t d : A} (ht : t ^ k = 1) (hd : d ^ k = 1) (φ' φ β ν' ν κ : A → U) (c e : U)
    (hga : ∀ y, φ (y * d) * β (y * d * t) * β y = φ y * β (y * t) * β (y * d))
    (hc : ∀ y, φ' y * β (y * (t * d)) = c * (φ y * β (y * t)))
    (p' : ∏ j ∈ Finset.range k, φ' ((t * d) ^ j) = 1) (p : ∏ j ∈ Finset.range k, φ (t ^ j) = 1)
    (s' : φ' (t * d)⁻¹ * ν' 1 * (φ' 1 * (ν' (t * d)⁻¹)⁻¹) = 1) (s : φ t⁻¹ * ν 1 * (φ 1 * (ν t⁻¹)⁻¹) = 1)
    (hν : ∀ y, ν' y = e * ν y) (hκ : ∀ y, β y = β y⁻¹ * ν y * κ y) (hκd : κ (t * d)⁻¹ = κ t⁻¹) : c = 1 := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : A → U, ∀ y, ψ y = φ y * (β (y * t) / β y) := ⟨_, fun _ => rfl⟩
  have hψd : ∀ y, ψ (y * d) = ψ y := by
    intro y
    rw [hψ, hψ, ← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff_mul_eq_mul]
    exact hga y
  have hψinv : ∀ y, ψ (y * d⁻¹) = ψ y := by
    intro y
    have := hψd (y * d⁻¹)
    rw [inv_mul_cancel_right] at this
    exact this.symm
  have hψpow : ∀ (j : ℕ) y, ψ (y * d ^ j) = ψ y := by
    intro j
    induction j with
    | zero => intro y; rw [pow_zero, _root_.mul_one]
    | succ j ih => intro y; rw [pow_succ, ← _root_.mul_assoc, hψd, ih]
  have hφ' : ∀ y, φ' y = c * (ψ y * β y) / β (y * (t * d)) := by
    intro y
    rw [eq_div_iff_mul_eq', hc, hψ, _root_.mul_assoc (φ y), div_mul_cancel]
  have hφ : ∀ y, φ y = ψ y * β y / β (y * t) := by
    intro y
    rw [hψ]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  have hψu : ∀ j : ℕ, ψ ((t * d) ^ j) = ψ (t ^ j) := by
    intro j
    rw [mul_pow, hψpow]
  have hu : (t * d) ^ k = 1 := by rw [mul_pow, ht, hd, _root_.one_mul]
  have hterm : ∀ j : ℕ, φ' ((t * d) ^ j) = (c * ψ (t ^ j)) * (β ((t * d) ^ j) / β ((t * d) ^ (j + 1))) := by
    intro j
    rw [hφ', hψu, pow_succ]
    simp only [div_eq_mul_inv, _root_.mul_assoc]
  have hψ1 : ∏ j ∈ Finset.range k, ψ (t ^ j) = 1 := by
    simp only [hψ, Finset.prod_mul_distrib, p, _root_.one_mul]
    simp only [← pow_succ]
    rw [Finset.prod_range_div (fun j => β (t ^ j)), ht, pow_zero, div_self']
  have hck : c ^ k = 1 := by
    have h1 := p'
    rw [Finset.prod_congr rfl (fun j _ => hterm j), Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range, hψ1, _root_.mul_one] at h1
    have htel : ∏ j ∈ Finset.range k, (β ((t * d) ^ j) / β ((t * d) ^ (j + 1))) = 1 := by
      rw [Finset.prod_range_div' (fun j => β ((t * d) ^ j)), hu, pow_zero, div_self']
    rwa [htel, _root_.mul_one] at h1
  have hβu : β (t * d)⁻¹ = β (t * d) * ν (t * d)⁻¹ * κ t⁻¹ := by
    conv_lhs => rw [hκ]
    rw [inv_inv, hκd]
  have hβt : β t⁻¹ = β t * ν t⁻¹ * κ t⁻¹ := by
    conv_lhs => rw [hκ]
    rw [inv_inv]
  have hψtd : ψ (t * d)⁻¹ = ψ t⁻¹ := by rw [mul_inv, hψinv]
  have key : ∀ (c ψa ψb βu βt β1 νu νt ν1 κa e : U),
      c * (ψa * (βu * νu * κa)) / β1 * (e * ν1) * (c * (ψb * β1) / βu * (e * νu)⁻¹) =
        c ^ 2 * (ψa * (βt * νt * κa) / β1 * ν1 * (ψb * β1 / βt * νt⁻¹)) := by
    intros
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_inv, ofMul_pow]
    abel
  have s2 := s'
  rw [hφ' (t * d)⁻¹, hφ' 1, hν, hν, inv_mul_cancel, _root_.one_mul, hψtd, hβu] at s2
  have s1 := s
  rw [hφ t⁻¹, hφ 1, inv_mul_cancel, _root_.one_mul, hβt] at s1
  rw [key, s1, _root_.mul_one] at s2
  obtain ⟨m, rfl⟩ := hk
  rw [pow_succ, pow_mul, s2, one_pow, _root_.one_mul] at hck
  exact hck
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
