-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.phiPow_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:51:25.729054+00:00
-- url     : https://prove2.me/submissions/44f3b575-8dac-414f-a29b-06ee319a0667

import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_87.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PhiPowAlg
import Theorems.hex_4a.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_H1_cub_rot
import Theorems.hex_9c.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_H1_hv_term
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {A U : Type} [CommGroup A] [CommGroup U] {θ : A → A → A → U}
private lemma eq_mul_div_mul_mul_inv_of_mul_inv_mul_eq {X Y R S F1 F0 : U} (e : X * R⁻¹ * S = Y * (F1 * F0⁻¹)) :
    X = Y * (F1 / F0) * R * S⁻¹ := by
  rw [div_eq_mul_inv, ← e]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel
end ReciprocityTheory.ChartRestriction.G.H1
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {A U : Type} [CommGroup A] [CommGroup U] {θ : A → A → A → U}
namespace ReciprocityTheory.ChartRestriction.G.H1
theorem _root_.solution (h : IsCub θ) (k : ℕ) (a b : A) :
    (∏ i ∈ Finset.range k, hv θ k (a * (b ^ k) ^ i) b (b ^ (k - 1 - i))) * cubN θ k 1 b a *
        (∏ i ∈ Finset.range k, θ a ((b ^ k) ^ i) b)⁻¹ =
      ∏ i ∈ Finset.range k, hv θ k ((b ^ k) ^ i) b (b ^ (k - 1 - i)) := by
  have hf : ∀ i ∈ Finset.range k, hv θ k (a * (b ^ k) ^ i) b (b ^ (k - 1 - i)) =
      hv θ k ((b ^ k) ^ i) b (b ^ (k - 1 - i)) *
        (θ a ((b ^ k) ^ (i + 1)) (b ^ (k - (i + 1))) / θ a ((b ^ k) ^ i) (b ^ (k - i))) *
        θ a ((b ^ k) ^ i) b * (θ a (b ^ (k - 1 - i)) b)⁻¹ := by
    intro i hi
    rw [Finset.mem_range] at hi
    have e := hv_term h k a ((b ^ k) ^ i) b (b ^ (k - 1 - i))
    have e1 : (b ^ k) ^ i * b ^ k = (b ^ k) ^ (i + 1) := (pow_succ _ _).symm
    have e2 : b ^ (k - 1 - i) * b = b ^ (k - i) := by
      rw [← pow_succ]
      congr 1
      omega
    have e3 : k - 1 - i = k - (i + 1) := by omega
    rw [e1, e2] at e
    rw [← e3]
    exact eq_mul_div_mul_mul_inv_of_mul_inv_mul_eq e
  have tel : ∏ i ∈ Finset.range k,
      (θ a ((b ^ k) ^ (i + 1)) (b ^ (k - (i + 1))) / θ a ((b ^ k) ^ i) (b ^ (k - i))) =
      θ a ((b ^ k) ^ k) (b ^ (k - k)) / θ a ((b ^ k) ^ 0) (b ^ (k - 0)) :=
    Finset.prod_range_div (fun j => θ a ((b ^ k) ^ j) (b ^ (k - j))) k
  have f1 : θ a ((b ^ k) ^ k) (b ^ (k - k)) = 1 := by
    rw [Nat.sub_self, pow_zero, ← cub_rot h 1 a, h.face]
  have f0 : θ a ((b ^ k) ^ 0) (b ^ (k - 0)) = 1 := by
    rw [pow_zero, cub_rot h a 1, h.face]
  have refl : ∏ i ∈ Finset.range k, θ a (b ^ (k - 1 - i)) b = ∏ i ∈ Finset.range k, θ a (b ^ i) b :=
    Finset.prod_range_reflect (fun j => θ a (b ^ j) b) k
  have cub : cubN θ k 1 b a = ∏ i ∈ Finset.range k, θ a (b ^ i) b := by
    simp only [cubN]
    apply Finset.prod_congr rfl
    intro i _
    rw [one_mul, cub_rot h a (b ^ i) b]
  rw [Finset.prod_congr rfl hf, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_inv_distrib, tel, refl, cub, f1, f0]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_div, ofMul_one]
  abel
end ReciprocityTheory.ChartRestriction.G.H1
