-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_emission_curve_piecewise_affine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:36:27.728101+00:00
-- url     : https://prove2.me/submissions/24bc3e95-adbe-4694-b3da-d11f6f2fbc8a

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Theorems.hex_7f.hex_99.Thm_CarbonPricingTraffic_section_7_affine_curve_constant_tail
import Theorems.hex_8c.hex_fe.Thm_CarbonPricingTraffic_section_7_affine_curve_lipschitz
import Theorems.hex_a3.hex_27.Thm_CarbonPricingTraffic_section_7_affine_emission_price_sensitivity

namespace CarbonPricingTraffic.ECP

lemma G1_affine (N : Inst) (g0 : N.Path → ℝ) (x : ℝ → N.Flow) (I : Set ℝ)
    (h : AffineOnSet x I) : AffineOnSet (fun l (_ : Unit) => N.G1 g0 (x l)) I := by
  obtain ⟨α, β, hαβ⟩ := h
  refine ⟨fun _ => ∑ p, g0 p * α p, fun _ => ∑ p, g0 p * β p, fun s hs => ?_⟩
  funext u
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hαβ s hs]
  simp only [Inst.G1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  ring

end CarbonPricingTraffic.ECP

open CarbonPricingTraffic in
theorem solution (N : Inst) (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ xf : ℝ → N.Flow, (∀ (l : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 l ↔ y = xf l) ∧
      ∃ n : ℕ, n ≤ 2 ^ Fintype.card N.Path ∧
        IsContPiecewiseAffine (fun l (_ : Unit) => N.G1 g0 (xf l)) n ∧
        Antitone (fun l => N.G1 g0 (xf l)) ∧
        ∃ T : ℝ, 0 ≤ T ∧ ∀ l, T ≤ l → ∀ y ∈ N.feasible, N.G1 g0 (xf l) ≤ N.G1 g0 y := by
  intro τ
  obtain ⟨xf, hu, n, hn, t, ht0, htm, hpc, htail, hminG, -⟩ :=
    section_7_affine_curve_constant_tail N A b g0 hA
  obtain ⟨-, -, -, xf', hxc', hu'⟩ := section_7_affine_curve_lipschitz N A b g0 hA
  obtain ⟨m, -, hsens⟩ := section_7_affine_emission_price_sensitivity N A b g0 hA
  have hxx : xf' = xf := by
    funext l
    exact (hu l (xf' l)).mp ((hu' l (xf' l)).mpr rfl)
  have hxc : Continuous xf := hxx ▸ hxc'
  have hmem : ∀ l, xf l ∈ N.WE1 τ g0 l := fun l => (hu l (xf l)).mpr rfl
  have hlast0 : 0 ≤ t (Fin.last n) := by rw [← ht0]; exact htm.monotone (Fin.zero_le _)
  refine ⟨xf, hu, n, hn, ⟨?_, t, ht0, htm, fun k => ECP.G1_affine N g0 xf _ (hpc k), ?_⟩, ?_,
    t (Fin.last n), hlast0, fun l hl y hy => ?_⟩
  · have : Continuous (fun x : N.Flow => N.G1 g0 x) := by
      unfold Inst.G1
      exact continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_apply p)
    exact (continuous_pi fun _ => this.comp hxc).continuousOn
  · refine ⟨fun _ => N.G1 g0 (xf (t (Fin.last n))), 0, fun s hs => ?_⟩
    funext u
    rw [smul_zero, add_zero]
    show N.G1 g0 (xf s) = _
    rw [htail s hs]
  · intro l₁ l₂ h
    exact (hsens l₁ l₂ h (xf l₁) (hmem l₁) (xf l₂) (hmem l₂)).1
  · rw [htail l hl]; exact hminG y hy
