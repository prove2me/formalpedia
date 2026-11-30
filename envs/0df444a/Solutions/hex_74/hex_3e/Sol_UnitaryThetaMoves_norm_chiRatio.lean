-- Prove2me | solution 1 for UnitaryThetaMoves.norm_chiRatio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:13:17.701761+00:00
-- url     : https://prove2.me/submissions/15e7682b-961d-48c0-8680-db6c688bca09

import Mathlib
import Definitions.hex_61.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_IdxSmith
import Definitions.hex_40.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_ThirdMomentLaw
import Theorems.hex_2c.hex_41.Thm_UnitaryThetaMoves_norm_units_zpow
import Theorems.hex_da.hex_48.Thm_UnitaryThetaMoves_norm_units_ne_zero
import Theorems.hex_88.hex_c7.Thm_UnitaryThetaMoves_norm_chi_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UnitaryThetaMoves
variable {C : Type*} [NormedField C] {Γ : Type*} [CommGroup Γ]
variable {V : Type*} [Fintype V]
namespace UnitaryThetaMoves
theorem _root_.solution (χ : Γ →* Cˣ) (H : Subgroup Γ) (hχH : ∀ h ∈ H, χ h = 1)
    (M M' : ℕ) (t : V → Γ) (Q : V → ℕ) (a a' : V → ℤ) (dg dg' dg₁ dg₂ u u' : Γ)
    (hu : u ∈ H) (hu' : u' ∈ H)
    (hk : dg₁ = dg * (∏ v, t v ^ a v) * u) (hk' : dg₂ = dg' * (∏ v, t v ^ a' v) * u')
    (hQ : ∀ v, (Q v : C) ≠ 0) (ht : ∀ v, ‖((χ (t v) : Cˣ) : C)‖ = ‖(Q v : C)‖) :
    ‖chiRatio χ M M' dg dg' dg₁ dg₂‖ = ∏ v, ‖(Q v : C)‖ ^ ((M' : ℤ) * a v - (M : ℤ) * a' v) := by
  subst hk hk'
  have hu1 : χ u = 1 := hχH u hu
  have hu1' : χ u' = 1 := hχH u' hu'
  have hQn : ∀ v, ‖(Q v : C)‖ ≠ 0 := fun v => norm_ne_zero_iff.mpr (hQ v)
  have hα := norm_units_ne_zero (χ dg)
  have hβ := norm_units_ne_zero (χ dg')
  have hprod : ∏ v, ‖(Q v : C)‖ ^ ((M' : ℤ) * a v - (M : ℤ) * a' v) =
      (∏ v, ‖(Q v : C)‖ ^ a v) ^ (M' : ℤ) * (∏ v, ‖(Q v : C)‖ ^ a' v) ^ (-(M : ℤ)) := by
    first
    | rw [← Finset.prod_zpow, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
    | rw [Finset.prod_zpow, Finset.prod_zpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← zpow_mul, ← zpow_mul, ← zpow_add₀ (hQn v)]
    congr 1
    ring
  simp only [chiRatio, Units.val_div_eq_div_val, Units.val_mul, norm_div, norm_mul, norm_units_zpow,
    map_mul, hu1, hu1', mul_one, norm_chi_prod χ t Q a ht, norm_chi_prod χ t Q a' ht]
  rw [hprod, mul_zpow, mul_zpow]
  first
  | (rw [div_eq_iff (mul_ne_zero (zpow_ne_zero _ hα) (zpow_ne_zero _ hβ))]
     ring)
  | (field_simp
     ring)
end UnitaryThetaMoves
