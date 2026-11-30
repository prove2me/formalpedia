-- Prove2me | solution 1 for JHolomorphic.exists_clm_anticommute_of_isCompl_map
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-30T15:58:52.172713+00:00
-- url     : https://prove2.me/submissions/8b5dce39-cf29-4164-a89f-59ed2ea678dc

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Projection



namespace JHolomorphic

theorem exists_clm_anticommute_of_isCompl_map_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J₀ : E →L[ℝ] E)
    (hJ₀ : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) (L : Submodule ℝ E)
    (hL : IsCompl L (L.map (J₀ : E →ₗ[ℝ] E))) :
    ∃ R : E →L[ℝ] E, (∀ v ∈ L, R v = v) ∧ R.comp J₀ = -(J₀.comp R) := by
  set P : E →ₗ[ℝ] E := L.projection (L.map (J₀ : E →ₗ[ℝ] E)) hL with hP
  set R : E →L[ℝ] E := LinearMap.toContinuousLinearMap ((2 : ℝ) • P - LinearMap.id) with hR
  have hRv : ∀ v, R v = (2 : ℝ) • P v - v := fun v => rfl
  have hJJ : ∀ v, J₀ (J₀ v) = -v := fun v => by
    simpa using congrArg (fun T : E →L[ℝ] E => T v) hJ₀
  have hPL : ∀ v ∈ L, P v = v := fun v hv => Submodule.projection_apply_of_mem_left hL hv
  have hPM : ∀ v ∈ L.map (J₀ : E →ₗ[ℝ] E), P v = 0 := fun v hv =>
    Submodule.projection_apply_of_mem_right hL hv
  have hJmem : ∀ a ∈ L, J₀ a ∈ L.map (J₀ : E →ₗ[ℝ] E) := fun a ha => ⟨a, ha, rfl⟩
  refine ⟨R, fun v hv => by rw [hRv, hPL v hv]; module, ?_⟩
  ext v
  have hv : v ∈ L ⊔ L.map (J₀ : E →ₗ[ℝ] E) := by rw [hL.sup_eq_top]; trivial
  obtain ⟨a, ha, b, ⟨a', ha', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
  have hneg : -a' ∈ L := L.neg_mem ha'
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, map_add, hRv,
    LinearMap.coe_coe, ContinuousLinearMap.coe_coe, hJJ]
  rw [hPM _ (hJmem a ha), hPL _ hneg, hPL _ ha, hPM _ (hJmem a' ha')]
  simp only [map_sub, map_smul, map_add, map_neg, map_zero, smul_zero, hJJ]
  module

end JHolomorphic

open JHolomorphic

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J₀ : E →L[ℝ] E)
    (hJ₀ : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) (L : Submodule ℝ E)
    (hL : IsCompl L (L.map (J₀ : E →ₗ[ℝ] E))) :
    ∃ R : E →L[ℝ] E, (∀ v ∈ L, R v = v) ∧ R.comp J₀ = -(J₀.comp R) :=
  exists_clm_anticommute_of_isCompl_map_aux J₀ hJ₀ L hL
