-- Prove2me | solution 1 for FiniteEnergyPlane.exists_velocity_mem_range_fderiv_of_mem_image
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-10T09:37:23.540794+00:00
-- url     : https://prove2.me/submissions/63ebad73-e588-4b00-8a73-adee7bfd56b1

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Theorems.hex_bf.hex_50.Thm_FiniteEnergyPlane_exists_straighteningChart_of_injective_fderiv



set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem exists_velocity_mem_range_fderiv_of_mem_image_aux {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, ∀ (c : ℝ → E) (c' : E) (τ : ℝ), HasDerivAt c c' τ → (∀ᶠ s in 𝓝 τ, c s ∈ f '' K) →
      ∃ y ∈ K, ∃ η : F, f y = c τ ∧ fderiv ℝ f y η = c' ∧ ‖η‖ ≤ C * ‖c'‖ := by
  -- a uniform lower bound for `Df` on `K`
  have hlow : ∃ m : ℝ, 0 < m ∧ ∀ y ∈ K, ∀ η : F, m * ‖η‖ ≤ ‖fderiv ℝ f y η‖ := by
    have hc : ContinuousOn (fun p : F × F => ‖fderiv ℝ f p.1 p.2‖) (K ×ˢ sphere (0 : F) 1) := by
      have h1 : ContinuousOn (fun p : F × F => fderiv ℝ f p.1) (K ×ˢ sphere (0 : F) 1) :=
        ((hf.continuousOn_fderiv_of_isOpen hU (by simp)).mono hKU).comp continuousOn_fst
          fun p hp => hp.1
      exact (h1.clm_apply continuousOn_snd).norm
    obtain ⟨m, hm, hmK⟩ := (hK.prod (isCompact_sphere (0 : F) 1)).exists_forall_le' hc (a := 0)
      (fun p hp => by
        rw [norm_pos_iff]
        intro h0
        have := hfimm p.1 (hKU hp.1) (h0.trans (map_zero _).symm)
        have h1 := mem_sphere_zero_iff_norm.1 hp.2
        rw [this, norm_zero] at h1
        exact zero_ne_one h1)
    refine ⟨m, hm, fun y hy η => ?_⟩
    by_cases hη : η = 0
    · simp [hη]
    · have hn : 0 < ‖η‖ := norm_pos_iff.2 hη
      have := hmK (y, ‖η‖⁻¹ • η) ⟨hy, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩
      simp only [map_smul, norm_smul, norm_inv, norm_norm] at this
      rwa [inv_mul_eq_div, le_div_iff₀ hn] at this
  obtain ⟨m, hm, hmK⟩ := hlow
  refine ⟨m⁻¹, fun c c' τ hc hcK => ?_⟩
  obtain ⟨y, hyK, hy⟩ := hcK.self_of_nhds
  have hyU := hKU hyK
  suffices h : ∃ η, fderiv ℝ f y η = c' by
    obtain ⟨η, hη⟩ := h
    refine ⟨y, hyK, η, hy, hη, ?_⟩
    have := hmK y hyK η
    rw [hη] at this
    rw [inv_mul_eq_div, le_div_iff₀ hm, mul_comm]
    exact this
  obtain ⟨A, Φ, Ψ, S, T, -, hSo, hTo, hyS, hΦs, hΨs, hΦST, hΨTS, hΨΦ, hΦΨ, -, hAy⟩ :=
    exists_straighteningChart_of_injective_fderiv f U hU hf y hyU (hfimm y hyU)
  obtain ⟨-, hΦy, hdΦy⟩ := hAy y hyS
  have hcT : c τ ∈ T := by rw [← hy, ← hΦy]; exact hΦST hyS
  have hΨc : Ψ (c τ) = A y := by rw [← hy, ← hΦy, hΨΦ _ hyS]
  set K' : Set F := K ∩ (A ⁻¹' S)ᶜ with hK'def
  have hK'c : IsCompact K' := hK.inter_right (hSo.preimage A.continuous).isClosed_compl
  have hfK'c : IsCompact (f '' K') :=
    hK'c.image_of_continuousOn (hf.continuousOn.mono fun y hy => hKU hy.1)
  have hnot : c τ ∉ f '' K' := by
    rintro ⟨x, hx, hxc⟩
    have : x = y := hfinj (hKU hx.1) hyU (hxc.trans hy.symm)
    exact hx.2 (this ▸ hyS)
  have hev : ∀ᶠ s in 𝓝 τ, c s ∈ T ∧ c s ∉ f '' K' :=
    (hc.continuousAt.eventually (hTo.mem_nhds hcT)).and
      (hc.continuousAt.eventually (hfK'c.isClosed.isOpen_compl.mem_nhds hnot))
  set P : Submodule ℝ E := LinearMap.range (A : F →ₗ[ℝ] E) with hP
  have hPc : IsClosed (P : Set E) := P.closed_of_finiteDimensional
  have hmem : ∀ᶠ s in 𝓝 τ, Ψ (c s) ∈ P := by
    filter_upwards [hev, hcK] with s hs hsK
    obtain ⟨x, hxK, hxc⟩ := hsK
    have hxS : A x ∈ S := by
      by_contra h
      exact hs.2 ⟨x, ⟨hxK, h⟩, hxc⟩
    rw [← hxc, ← (hAy x hxS).2.1, hΨΦ _ hxS]
    exact LinearMap.mem_range_self _ x
  have hΨd : HasDerivAt (fun s => Ψ (c s)) (fderiv ℝ Ψ (c τ) c') τ :=
    ((hΨs.contDiffAt (hTo.mem_nhds hcT)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ hc
  have hvP : fderiv ℝ Ψ (c τ) c' ∈ P := by
    refine hPc.mem_of_tendsto hΨd.tendsto_slope ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hmem] with s hs
    exact P.smul_mem _ (P.sub_mem hs hmem.self_of_nhds)
  obtain ⟨η, hη⟩ := hvP
  refine ⟨η, ?_⟩
  have hΦd : HasDerivAt (fun s => Φ (Ψ (c s))) (fderiv ℝ Φ (A y) (fderiv ℝ Ψ (c τ) c')) τ := by
    have h : HasFDerivAt Φ (fderiv ℝ Φ (A y)) (Ψ (c τ)) := by
      rw [hΨc]
      exact ((hΦs.contDiffAt (hSo.mem_nhds hyS)).differentiableAt (by simp)).hasFDerivAt
    exact h.comp_hasDerivAt τ hΨd
  have heq : c =ᶠ[𝓝 τ] fun s => Φ (Ψ (c s)) := by
    filter_upwards [hev] with s hs using (hΦΨ _ hs.1).symm
  have := hc.unique (hΦd.congr_of_eventuallyEq heq)
  rw [this, ← hη, ← hdΦy]
  rfl

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem solution {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, ∀ (c : ℝ → E) (c' : E) (τ : ℝ), HasDerivAt c c' τ → (∀ᶠ s in 𝓝 τ, c s ∈ f '' K) →
      ∃ y ∈ K, ∃ η : F, f y = c τ ∧ fderiv ℝ f y η = c' ∧ ‖η‖ ≤ C * ‖c'‖ :=
  exists_velocity_mem_range_fderiv_of_mem_image_aux f U hU hf hfinj hfimm K hK hKU
