-- Prove2me | solution 1 for GPHigherGauge.Flatness.tau_secondOrder
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:20:12.782071+00:00
-- url     : https://prove2.me/submissions/e4651b05-d67a-4a26-b277-96102593021f

import Mathlib
import Definitions.hex_e4.hex_39.Def_GPHigherGauge_Flatness_tau

open scoped Manifold ContDiff

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type*} [TopologicalSpace H] [ChartedSpace F H] [Group H] [LieGroup 𝓘(ℝ, F) ∞ H]
    (t : H → G) (ht : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ t) (ht1 : t 1 = 1)
    (c : ℝ → H) (hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ c 0) (hc0 : c 0 = 1)
    (hc' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) c 0 = 0) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun a => t (c a)) 0 = 0 ∧
      deriv (deriv (fun a => extChartAt 𝓘(ℝ, E) (1 : G) (t (c a)))) 0 =
        GPHigherGauge.Flatness.tau t (deriv (deriv (fun a => extChartAt 𝓘(ℝ, F) (1 : H) (c a))) 0) := by
  have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) c 0 := hc.mdifferentiableAt (by simp)
  have htd : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) t (c 0) := (ht (c 0)).mdifferentiableAt (by simp)
  have hcomp : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun a => t (c a)) 0 := htd.comp 0 hcd
  refine ⟨?_, ?_⟩
  · have := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, F)) (I'' := 𝓘(ℝ, E)) (0:ℝ) htd hcd
    simp only [Function.comp_def] at this
    rw [this, hc']; simp
  · set γ : ℝ → F := fun a => extChartAt 𝓘(ℝ, F) (1 : H) (c a) with hγdef
    set T : F → E := fun y => extChartAt 𝓘(ℝ, E) (1 : G) (t ((extChartAt 𝓘(ℝ, F) (1 : H)).symm y)) with hTdef
    set p : F := extChartAt 𝓘(ℝ, F) (1 : H) 1 with hp
    have hγ : ContDiffAt ℝ ∞ γ 0 := by
      have h1 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (extChartAt 𝓘(ℝ, F) (1 : H)) (c 0) := by
        rw [hc0]; exact contMDiffAt_extChartAt
      exact contMDiffAt_iff_contDiffAt.1 (h1.comp 0 hc)
    have hT : ContDiffAt ℝ ∞ T p := by
      have h := ht (1 : H)
      have h2 := (contMDiffAt_iff.1 h).2
      rw [ht1] at h2
      simpa [hTdef, hp, Function.comp_def, ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] using h2
    have hγ0 : γ 0 = p := by simp [hγdef, hc0, hp]
    have hτ : GPHigherGauge.Flatness.tau t = fderiv ℝ T p := by
      have hd : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) t 1 := (ht 1).mdifferentiableAt (by simp)
      have h1 : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) t 1) = fderiv ℝ T p := by
        have hw : writtenInExtChartAt 𝓘(ℝ, F) 𝓘(ℝ, E) (1 : H) t = T := by
          funext y; simp [writtenInExtChartAt, hTdef, ht1]
        refine (if_pos hd).trans ?_
        rw [hw, ModelWithCorners.range_eq_univ, fderivWithin_univ]
      exact h1
    have hA : (fun a => extChartAt 𝓘(ℝ, E) (1 : G) (t (c a))) =ᶠ[nhds 0] fun a => T (γ a) := by
      have hsrc : ∀ᶠ a in nhds (0:ℝ), c a ∈ (extChartAt 𝓘(ℝ, F) (1 : H)).source := by
        exact hc.continuousAt.eventually_mem (by rw [hc0]; exact extChartAt_source_mem_nhds (I := 𝓘(ℝ, F)) (1 : H))
      filter_upwards [hsrc] with a ha
      have := (extChartAt 𝓘(ℝ, F) (1 : H)).left_inv ha
      simp only [hTdef, hγdef, this]
    have hγ'0 : deriv γ 0 = 0 := by
      have h1 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) c 0) = fderiv ℝ γ 0 := by
        have hw : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (0 : ℝ) c = γ := by
          funext y; simp [writtenInExtChartAt, hγdef, hc0, chartAt_self_eq]
        refine (if_pos hcd).trans ?_
        rw [hw, ModelWithCorners.range_eq_univ, fderivWithin_univ]
        simp [chartAt_self_eq]
        rfl
      have h2 : fderiv ℝ γ 0 = 0 := h1.symm.trans hc'
      show fderiv ℝ γ 0 1 = 0
      rw [h2]; rfl
    have hγ2 : ContDiffAt ℝ 2 γ 0 := hγ.of_le (by norm_cast)
    have hT2 : ContDiffAt ℝ 2 T p := hT.of_le (by norm_cast)
    have hγe : ∀ᶠ a in nhds (0:ℝ), DifferentiableAt ℝ γ a := by
      filter_upwards [hγ2.eventually (by simp)] with a ha
      exact ha.differentiableAt (by norm_num)
    have hTe : ∀ᶠ y in nhds p, DifferentiableAt ℝ T y := by
      filter_upwards [hT2.eventually (by simp)] with a ha
      exact ha.differentiableAt (by norm_num)
    have hTe' : ∀ᶠ a in nhds (0:ℝ), DifferentiableAt ℝ T (γ a) := by
      have := hγ.continuousAt.eventually_mem (hγ0 ▸ hTe)
      exact this
    have hB : deriv (fun a => T (γ a)) =ᶠ[nhds 0] fun a => fderiv ℝ T (γ a) (deriv γ a) := by
      filter_upwards [hγe, hTe'] with a h1 h2
      exact (h2.hasFDerivAt.comp_hasDerivAt a h1.hasDerivAt).deriv
    have hDT : DifferentiableAt ℝ (fderiv ℝ T) p :=
      (hT2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hγ' : DifferentiableAt ℝ (deriv γ) 0 := by
      have h := (hγ2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have e : deriv γ = fun a => fderiv ℝ γ a 1 := rfl
      rw [e]
      exact h.clm_apply (differentiableAt_const _)
    have hγ1 : HasDerivAt γ (deriv γ 0) 0 := (hγe.self_of_nhds).hasDerivAt
    have hC : HasDerivAt (fun a => fderiv ℝ T (γ a)) (fderiv ℝ (fderiv ℝ T) p (deriv γ 0)) 0 := by
      have hDT' : DifferentiableAt ℝ (fderiv ℝ T) (γ 0) := by rw [hγ0]; exact hDT
      have := hDT'.hasFDerivAt.comp_hasDerivAt (0:ℝ) hγ1
      rw [hγ0] at this
      exact this
    have hD := hC.clm_apply hγ'.hasDerivAt
    rw [hA.deriv.deriv_eq, hB.deriv_eq, hD.deriv, hγ'0, hτ, hγ0]
    simp
    rfl
