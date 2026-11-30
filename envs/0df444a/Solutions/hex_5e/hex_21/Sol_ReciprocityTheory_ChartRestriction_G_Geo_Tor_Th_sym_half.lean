-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.Th.sym_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:25:06.345634+00:00
-- url     : https://prove2.me/submissions/b50eabd6-69fd-4f79-a14c-9bae607c6707

import Definitions.hex_44.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsPullSnd
import Definitions.hex_68.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsSymLiftCore
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c0.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Th_pow_f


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
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace Th
theorem _root_.solution {A U : Type} [CommGroup A] [CommGroup U] {ν f : A → U} {Y : A} {N : ℕ} (nn : ∀ u, ν u * ν u⁻¹ = ν 1 * ν 1)
    (cm : Commute (⟨Y, f⟩ : Th A U) ⟨Y, fun u => ν u * (ν (u * Y))⁻¹ * (f (u * Y)⁻¹)⁻¹⟩) (Yn : Y ^ N = 1)
    (cs : ∀ u, ((⟨Y, f⟩ : Th A U) ^ N).f u = ((⟨Y, f⟩ : Th A U) ^ N).f 1) :
    ((⟨Y, f⟩ : Th A U) * ⟨Y, fun u => ν u * (ν (u * Y))⁻¹ * (f (u * Y)⁻¹)⁻¹⟩).Sym ν N := by
  refine ⟨?_, fun u => ?_⟩
  · rw [cm.mul_pow]
    refine Th.ext ((congrArg₂ (· * ·) ((Th.theta_pow_x _ _).trans Yn) ((Th.theta_pow_x _ _).trans Yn)).trans (_root_.mul_one _))
      (funext fun u => ?_)
    rw [Th.mul_f, Th.theta_pow_x, Yn, _root_.mul_one, cs u, ← cs u⁻¹, Th.pow_f, Th.pow_f, ← Finset.prod_range_reflect]
    have tel : ∏ j ∈ Finset.range N, (ν (u * Y ^ j) * (ν (u * Y ^ j * Y))⁻¹) = 1 := by
      simp only [_root_.mul_assoc u, ← pow_succ, ← div_eq_mul_inv]
      rw [Finset.prod_range_div' (fun j => ν (u * Y ^ j)), Yn, pow_zero, div_self']
    show _ * ∏ j ∈ Finset.range N, (ν (u * Y ^ j) * (ν (u * Y ^ j * Y))⁻¹ * (f (u * Y ^ j * Y)⁻¹)⁻¹) = 1
    rw [Finset.prod_mul_distrib, tel, _root_.one_mul, Finset.prod_inv_distrib, mul_inv_eq_one]
    refine Finset.prod_congr rfl fun j hj => congrArg f ?_
    show u⁻¹ * Y ^ (N - 1 - j) = _
    rw [_root_.mul_assoc, ← pow_succ, mul_inv, _root_.mul_right_inj, eq_inv_iff_mul_eq_one, ← pow_add,
      show N - 1 - j + (j + 1) = N by have := Finset.mem_range.1 hj; omega, Yn]
  · have a₁ := congrArg Additive.ofMul (nn (u * Y⁻¹))
    have a₂ := congrArg Additive.ofMul (nn (u * (Y * Y)⁻¹))
    have e₁ : u * (Y * Y)⁻¹ * Y = u * Y⁻¹ := by rw [mul_inv, ← _root_.mul_assoc, inv_mul_cancel_right]
    have e₂ : u⁻¹ * Y = (u * Y⁻¹)⁻¹ := by rw [mul_inv, inv_inv]
    have e₃ : (u * Y⁻¹)⁻¹ * Y = (u * (Y * Y)⁻¹)⁻¹ := by rw [mul_inv, inv_inv, mul_inv, inv_inv, _root_.mul_assoc]
    simp only [Th.mul_f, Th.adapted_frame_mul_vecMulVec, e₁, e₂, e₃, inv_mul_cancel_right, inv_inv]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv] at a₁ a₂ ⊢
    linear_combination (norm := abel) a₁ - a₂
end Th
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
