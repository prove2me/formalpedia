-- Prove2me | solution 1 for Formalism.ExponentWindows.E.LC.lift_of_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T22:31:39.930698+00:00
-- url     : https://prove2.me/submissions/3fafb234-5932-4901-9959-e580c39b7f62

import Mathlib
import Definitions.hex_19.hex_93.Def_Formalism_DistinguishedUnitIdeals_LemmaCFull
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Definitions.hex_b1.hex_dd.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfNoDown
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
import Theorems.hex_85.hex_d4.Thm_Formalism_ExponentWindows_exists_proj_of_saturated


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.LC
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.ExponentWindows.E.LC
theorem _root_.solution (ϖ : O) (hϖ : Irreducible ϖ) {r₁ r₂ : ℕ} (C₁ : Submodule O (Fin r₁ → O))
    (C₂ : Submodule O (Fin r₂ → O)) (hsat : Saturated ϖ C₂)
    (prL : (Fin r₁ → O) →ₗ[O] (Fin r₂ → O)) (hmap : CMap C₁ C₂ prL) (t : O)
    (hcore : ∀ e ∈ C₂, ∀ lam : (Fin r₂ → O) →ₗ[O] O, lam e = 1 → ∀ a : O,
      (∀ v ∈ C₁, lam (prL v) ∈ Ideal.span {a}) → a ∣ t) :
    ∀ v ∈ C₂, ∃ v₁ ∈ C₁, prL v₁ = t • v := by
  classical
  have hle : C₁.map prL ≤ C₂ := by
    rintro _ ⟨v, hv, rfl⟩
    exact hmap v hv
  obtain ⟨o, n, snf⟩ := Submodule.smithNormalFormOfLE (Pi.basisFun O (Fin r₂)) (C₁.map prL) C₂ hle
  obtain ⟨f, hf0, hf1⟩ := exists_proj_of_saturated ϖ hϖ C₂ hsat
  let P : (Fin r₂ → O) →ₗ[O] C₂ := (LinearMap.id - f).codRestrict C₂ (fun v => hf1 v)
  have hP : ∀ (v : Fin r₂ → O) (hv : v ∈ C₂), P v = ⟨v, hv⟩ := by
    intro v hv
    apply Subtype.ext
    simp [P, hf0 v hv]
  have hmem : ∀ (v : Fin r₁ → O) (hv : v ∈ C₁),
      (⟨prL v, hmap v hv⟩ : C₂) ∈ (C₁.map prL).comap C₂.subtype := fun v hv => ⟨v, hv, rfl⟩
  have hbasis : ∀ i : Fin o, t • snf.bM i ∈ (C₁.map prL).comap C₂.subtype := by
    intro i
    have h1 : (snf.bM.coord i ∘ₗ P) (snf.bM i : Fin r₂ → O) = 1 := by
      rw [LinearMap.comp_apply, hP _ (snf.bM i).2]
      simp
    by_cases hi : i ∈ Set.range snf.f
    · obtain ⟨j, rfl⟩ := hi
      obtain ⟨q, hq⟩ := hcore _ (snf.bM (snf.f j)).2 _ h1 (snf.a j) (by
        intro v hv
        rw [LinearMap.comp_apply, hP _ (hmap v hv)]
        have h2 := snf.repr_apply_embedding_eq_repr_smul ⟨_, hmem v hv⟩ (i := j)
        rw [Module.Basis.coord_apply, h2, map_smul, Finsupp.smul_apply, smul_eq_mul]
        exact Ideal.mem_span_singleton.2 ⟨_, rfl⟩)
      have h3 : t • snf.bM (snf.f j) = q • (snf.bN j : C₂) := by
        rw [snf.snf, smul_smul, hq, mul_comm]
      rw [h3]
      exact Submodule.smul_mem _ _ (snf.bN j).2
    · have h0 := hcore _ (snf.bM i).2 _ h1 0 (by
        intro v hv
        rw [LinearMap.comp_apply, hP _ (hmap v hv)]
        have h2 := snf.repr_eq_zero_of_notMem_range ⟨_, hmem v hv⟩ hi
        rw [Module.Basis.coord_apply, h2]
        exact zero_mem _)
      rw [zero_dvd_iff] at h0
      rw [h0, zero_smul]
      exact zero_mem _
  intro v hv
  have hall : t • (⟨v, hv⟩ : C₂) ∈ (C₁.map prL).comap C₂.subtype := by
    rw [← snf.bM.sum_repr ⟨v, hv⟩, Finset.smul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [smul_comm]
    exact Submodule.smul_mem _ _ (hbasis i)
  obtain ⟨v₁, hv₁, h⟩ := hall
  exact ⟨v₁, hv₁, by simpa using h⟩
end Formalism.ExponentWindows.E.LC
