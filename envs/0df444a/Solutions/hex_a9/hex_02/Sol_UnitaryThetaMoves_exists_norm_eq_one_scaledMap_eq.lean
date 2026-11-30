-- Prove2me | solution 1 for UnitaryThetaMoves.exists_norm_eq_one_scaledMap_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:59:32.201881+00:00
-- url     : https://prove2.me/submissions/777d898b-fe3b-4e80-adfd-c95173da3d18

import Mathlib
import Definitions.hex_61.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_IdxSmith
import Definitions.hex_40.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_ThirdMomentLaw
import Theorems.hex_14.hex_96.Thm_UnitaryThetaMoves_norm_inv_mul_charRatio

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
variable {F M : Type*} [AddCommGroup F] [Module C F] [AddCommGroup M] [Module C M]
namespace UnitaryThetaMoves
theorem _root_.solution {V : Type*} [Fintype V] (χ : Γ →* Cˣ) (H : Subgroup Γ) (hχH : ∀ h ∈ H, χ h = 1)
    (M₀ M₀' : ℕ) (t : V → Γ) (Q : V → ℕ) (a a' : V → ℤ) (dg dg' dg₁ dg₂ u u' : Γ)
    (hu : u ∈ H) (hu' : u' ∈ H)
    (hk : dg₁ = dg * (∏ v, t v ^ a v) * u) (hk' : dg₂ = dg' * (∏ v, t v ^ a' v) * u')
    (hQ : ∀ v, (Q v : C) ≠ 0) (ht : ∀ v, ‖((χ (t v) : Cˣ) : C)‖ = ‖(Q v : C)‖)
    (n : ℕ) (hn : (n : C) = ∏ v, (Q v : C) ^ idxExp M₀ M₀' (a v) (a' v)) (s : C) (hs : s * s = n)
    (ΞTh : F →ₗ[C] M) (oneYP : F) (ThY : M) (hvac : MapsToUpToSign ΞTh oneYP ThY s) :
    ∃ κ : C, ‖κ‖ = 1 ∧ xiNat χ M₀ M₀' dg₁ dg₂ ΞTh oneYP = κ • eNat χ M₀ M₀' dg dg' ThY := by
  obtain ⟨ε, hε, hΞ⟩ := hvac
  have hn0 : (n : C) ≠ 0 := by
    rw [hn]
    exact Finset.prod_ne_zero_iff.mpr fun v _ => zpow_ne_zero _ (hQ v)
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply hn0
    rw [← hs, zero_mul]
  have hc0 : ((χ dg ^ (M₀' : ℤ) * χ dg' ^ (-(M₀ : ℤ)) : Cˣ) : C) ≠ 0 := Units.ne_zero _
  refine ⟨ε * (s⁻¹ * chiRatio χ M₀ M₀' dg dg' dg₁ dg₂), ?_, ?_⟩
  · rw [norm_mul, norm_inv_mul_charRatio χ H hχH M₀ M₀' t Q a a' dg dg' dg₁ dg₂ u u' hu hu' hk hk' hQ ht n hn s hs,
      mul_one]
    rcases hε with rfl | rfl
    · exact norm_one
    · rw [norm_neg, norm_one]
  · have hx : ΞTh oneYP = s⁻¹ • ε • ThY := by
      rw [← hΞ, map_smul, inv_smul_smul₀ hs0]
    simp only [xiNat, eNat, chiRatio, LinearMap.smul_apply, hx, smul_smul, Units.val_div_eq_div_val]
    congr 1
    first
    | (rw [mul_assoc ε, mul_assoc s⁻¹, div_mul_cancel₀ _ hc0]
       ring)
    | (field_simp
       ring)
end UnitaryThetaMoves
