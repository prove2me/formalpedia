-- Prove2me | solution 1 for GlobalTheory.Harm.exists_linearEquiv_comp_eq_and_apply_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:51:20.140988+00:00
-- url     : https://prove2.me/submissions/8c1198c6-aa7d-4742-83d9-26035689a7b9

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
import Theorems.hex_f3.hex_14.Thm_GlobalTheory_Harm_exists_linearEquiv_apply_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
open GlobalTheory GlobalTheory.Harm
variable {K V V' W ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V']
  [Module K V'] [AddCommGroup W] [Module K W]
namespace GlobalTheory.Harm
theorem _root_.solution [FiniteDimensional K V] {E E' : V →ₗ[K] W}
    (hE : Function.Surjective E) (hE' : Function.Surjective E') {v v' : ι → V}
    (hv : LinearIndependent K v) (hv' : LinearIndependent K v') (h : ∀ i, E (v i) = 0)
    (h' : ∀ i, E' (v' i) = 0) :
    ∃ g : V ≃ₗ[K] V, (∀ x, E' (g x) = E x) ∧ ∀ i, g (v i) = v' i := by
  obtain ⟨s, hs⟩ := E.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hE)
  obtain ⟨s', hs'⟩ := E'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hE')
  have hs1 (y) : E (s y) = y := LinearMap.congr_fun hs y
  have hs1' (y) : E' (s' y) = y := LinearMap.congr_fun hs' y
  have hd : finrank K (LinearMap.ker E) = finrank K (LinearMap.ker E') := by
    have h1 := E.finrank_range_add_finrank_ker
    have h2 := E'.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hE] at h1
    rw [LinearMap.range_eq_top.mpr hE'] at h2
    omega
  obtain ⟨e, he⟩ := exists_linearEquiv_apply_eq hd (v := fun i => ⟨v i, h i⟩)
    (w := fun i => ⟨v' i, h' i⟩) (LinearIndependent.of_comp (LinearMap.ker E).subtype hv)
    (LinearIndependent.of_comp (LinearMap.ker E').subtype hv')
  let π : V →ₗ[K] LinearMap.ker E :=
    LinearMap.codRestrict _ (LinearMap.id - s ∘ₗ E) fun x => by simp [hs1]
  have hπ (x) : (π x : V) = x - s (E x) := rfl
  let f : V →ₗ[K] V := s' ∘ₗ E + (LinearMap.ker E').subtype ∘ₗ e.toLinearMap ∘ₗ π
  have hf (x) : f x = s' (E x) + e (π x) := rfl
  have hEf (x) : E' (f x) = E x := by
    rw [hf, map_add, hs1', LinearMap.mem_ker.mp (e (π x)).2, add_zero]
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : E x = 0 := by rw [← hEf, hx, map_zero]
    rw [hf, h0, map_zero, zero_add, ZeroMemClass.coe_eq_zero, map_eq_zero_iff _ e.injective] at hx
    simpa [h0, hx] using (hπ x).symm
  refine ⟨LinearEquiv.ofInjectiveEndo f hinj, hEf, fun i => ?_⟩
  have : π (v i) = ⟨v i, h i⟩ := Subtype.ext (by simp [hπ, h i])
  change f (v i) = _
  rw [hf, h i, map_zero, zero_add, this, he]
end GlobalTheory.Harm
