-- Prove2me | solution 1 for GroundTheory.Automorphic.CompactAbelianFourier.exists_char_of_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:14:48.899927+00:00
-- url     : https://prove2.me/submissions/845c38b9-9615-42a6-8dec-3dc7a53d35d8

import Mathlib
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_df.hex_18.Def_GroundTheory_AutomorphicForms_HilbertSchmidtKernel
import Definitions.hex_e9.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsCharNeOne
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open MeasureTheory Filter Topology Module End
open scoped InnerProductSpace ComplexConjugate ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.CompactAbelianFourier
noncomputable section
set_option linter.unusedSectionVars false
variable {C : Type*} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
  [T2Space C]
namespace GroundTheory.Automorphic.CompactAbelianFourier
theorem _root_.solution {F : C → ℂ} (hF : Continuous F) {g : C} (hg : F 1 ≠ F g)
    (htr : ∀ h : C, ∃ c : ℂ, ∀ x, F (h * x) = c * F x) : ∃ χ : C →ₜ* Circle, χ g ≠ 1 := by
  have hF1 : F 1 ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := htr g
    have := hc 1
    rw [mul_one, h0, mul_zero] at this
    exact hg (h0.trans this.symm)
  have hmul : ∀ h x, F (h * x) = F h / F 1 * F x := by
    intro h x
    obtain ⟨c, hc⟩ := htr h
    have h1 := hc 1
    rw [mul_one] at h1
    rw [hc x, h1, mul_div_cancel_right₀ _ hF1]
  let χ₀ : C →* ℂ :=
    { toFun := fun h => F h / F 1
      map_one' := div_self hF1
      map_mul' := fun a b => by
        rw [hmul a b]
        field_simp }
  have hχc : Continuous χ₀ := hF.div_const _
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hχc.continuousOn
  have hle : ∀ h, ‖χ₀ h‖ ≤ 1 := by
    intro h
    by_contra hlt'
    have hlt := not_le.1 hlt'
    obtain ⟨n, hn⟩ := (tendsto_pow_atTop_atTop_of_one_lt hlt).eventually_gt_atTop M |>.exists
    have := hM (h ^ n) (Set.mem_univ _)
    rw [map_pow, norm_pow] at this
    linarith
  have hnorm : ∀ h, ‖χ₀ h‖ = 1 := by
    intro h
    refine le_antisymm (hle h) ?_
    have e : χ₀ h * χ₀ h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have := congrArg norm e
    rw [norm_mul, norm_one] at this
    nlinarith [hle h⁻¹, norm_nonneg (χ₀ h), norm_nonneg (χ₀ h⁻¹)]
  let χ : C →ₜ* Circle :=
    { toFun := fun h => ⟨χ₀ h, by simp [Submonoid.unitSphere, hnorm h]⟩
      map_one' := Subtype.ext (map_one χ₀)
      map_mul' := fun a b => Subtype.ext (map_mul χ₀ a b)
      continuous_toFun := hχc.subtype_mk fun h => by simp [Submonoid.unitSphere, hnorm h] }
  refine ⟨χ, fun h => hg ?_⟩
  have : χ₀ g = 1 := congrArg Subtype.val h
  have e : F g / F 1 = 1 := this
  rw [div_eq_one_iff_eq hF1] at e
  exact e.symm
end GroundTheory.Automorphic.CompactAbelianFourier
