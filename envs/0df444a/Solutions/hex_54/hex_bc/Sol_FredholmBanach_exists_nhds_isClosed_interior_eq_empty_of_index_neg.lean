-- Prove2me | solution 1 for FredholmBanach.exists_nhds_isClosed_interior_eq_empty_of_index_neg
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T21:37:05.438228+00:00
-- url     : https://prove2.me/submissions/86f9231c-a529-4e83-9b2d-e726d0d9570e

import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Theorems.hex_41.hex_16.Thm_FredholmBanach_exists_isTopCompl_bijective_of_range_eq_top_of_isFredholm
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Maps.Proper.Basic



namespace FredholmBanach

open Topology Metric Filter Set
open scoped ENNReal

theorem exists_nhds_isClosed_interior_eq_empty_of_index_neg_aux
    {Λ E Z : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (U : Set (Λ × E)) (hU : IsOpen U) (F : Λ × E → Z) (hF : ContDiffOn ℝ 1 F U)
    (q : Λ × E) (hqU : q ∈ U) (hq : F q = 0)
    (hrange : (fderiv ℝ F q).range = ⊤)
    (hfred : ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)).IsFredholm)
    (hind : index ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)) < 0) :
    ∃ W ∈ 𝓝 q, ∃ T : Set Λ, IsClosed T ∧ interior T = ∅ ∧
      ∀ w ∈ W, w ∈ U → F w = 0 → w.1 ∈ T := by
  set L := fderiv ℝ F q with hLdef
  obtain ⟨Λ₁, Λ₀, E₁, hΛ, hE, hfin, hdim, hbij⟩ :=
    exists_isTopCompl_bijective_of_range_eq_top_of_isFredholm L hrange hfred
  set A := L.comp (ContinuousLinearMap.inr ℝ Λ E) with hAdef
  set K := A.ker with hKdef
  haveI : FiniteDimensional ℝ K := hfred.finite_ker
  haveI := hfin
  have hKlt : Module.finrank ℝ K < Module.finrank ℝ Λ₀ := by
    have h : (Module.finrank ℝ K : ℤ) - Module.finrank ℝ (Z ⧸ A.range) < 0 := hind
    rw [hdim]
    omega
  haveI : IsClosed (Λ₁ : Set Λ) := hΛ.symm.isClosed'
  haveI : IsClosed (E₁ : Set E) := hE.isClosed'
  haveI : CompleteSpace Λ₁ := IsClosed.completeSpace_coe
  haveI : CompleteSpace E₁ := IsClosed.completeSpace_coe
  -- coordinates
  set eΛ := Submodule.prodEquivOfIsTopCompl Λ₁ Λ₀ hΛ with heΛ
  set eE := Submodule.prodEquivOfIsTopCompl K E₁ hE with heE
  set Φ : ((Λ₁ × K) × (Λ₀ × E₁)) ≃L[ℝ] Λ × E :=
    (ContinuousLinearEquiv.prodProdProdComm ℝ Λ₁ K Λ₀ E₁).trans (eΛ.prodCongr eE) with hΦ
  have hΦapp : ∀ v : (Λ₁ × K) × (Λ₀ × E₁),
      Φ v = ((v.1.1 : Λ) + (v.2.1 : Λ), (v.1.2 : E) + (v.2.2 : E)) := by
    intro v; rfl
  set G : (Λ₁ × K) × (Λ₀ × E₁) → Z := fun v => F (q + Φ v) with hGdef
  have hFq : ContDiffAt ℝ 1 F q := hF.contDiffAt (hU.mem_nhds hqU)
  have hG0 : G 0 = 0 := by simp [hGdef, hq]
  have cdf : ContDiffAt ℝ 1 G 0 := by
    have h1 : ContDiffAt ℝ 1 F (q + Φ 0) := by simpa using hFq
    exact h1.comp (0 : (Λ₁ × K) × (Λ₀ × E₁))
      (contDiffAt_const.add Φ.contDiff.contDiffAt)
  have hGd : HasFDerivAt G (L.comp (Φ : _ →L[ℝ] _)) 0 := by
    have h1 : HasFDerivAt F L (q + Φ 0) := by
      simpa using (hFq.differentiableAt one_ne_zero).hasFDerivAt
    exact h1.comp (0 : (Λ₁ × K) × (Λ₀ × E₁))
      (Φ.hasFDerivAt.const_add q)
  have if₂ : (fderiv ℝ G 0 ∘L .inr ℝ (Λ₁ × K) (Λ₀ × E₁)).IsInvertible := by
    rw [hGd.fderiv]
    set M := (L.comp (Φ : _ →L[ℝ] _)).comp (ContinuousLinearMap.inr ℝ (Λ₁ × K) (Λ₀ × E₁))
    have hM : ∀ v, M v = L ((v.1 : Λ), (v.2 : E)) := by
      intro v
      simp [M, hΦapp]
    have hMb : Function.Bijective M := by
      have : (M : Λ₀ × E₁ → Z) = fun v => L ((v.1 : Λ), (v.2 : E)) := funext hM
      rw [this]; exact hbij
    refine ⟨ContinuousLinearEquiv.ofBijective M
      (LinearMap.ker_eq_bot.2 hMb.1) (LinearMap.range_eq_top.2 hMb.2), ?_⟩
    rfl
  set ψ := cdf.implicitFunction one_ne_zero if₂ with hψdef
  have h1 := cdf.eventually_apply_eq_iff_implicitFunction one_ne_zero if₂
  have h2 := (cdf.contDiffAt_implicitFunction one_ne_zero if₂).eventually (by simp)
  rw [← hψdef] at h1 h2
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨ρ, hρ, hρP⟩ := Metric.eventually_nhds_iff.1 h2
  simp only [Prod.fst_zero] at hρP
  set r := min ε ρ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrε : r < ε := by have := min_le_left ε ρ; linarith
  have hrρ : r < ρ := by have := min_le_right ε ρ; linarith
  -- ψ is C¹ near every point of the closed `r`-ball
  have hψC : ∀ a : Λ₁, ∀ y : K, ‖a‖ < ρ → ‖y‖ < ρ → ContDiffAt ℝ 1 ψ (a, y) := by
    intro a y ha hy
    apply hρP
    rw [dist_zero_right, Prod.norm_def]
    exact max_lt ha hy
  set T' : Set (Λ₁ × Λ₀) :=
    {c | ‖c.1‖ ≤ r ∧ ∃ y : K, ‖y‖ ≤ r ∧ c.2 = (ψ (c.1, y)).1} with hT'
  set h : Λ ≃ₜ Λ₁ × Λ₀ := (Homeomorph.subRight q.1).trans eΛ.symm.toHomeomorph with hh
  have hhapp : ∀ p, h p = eΛ.symm (p - q.1) := fun p => rfl
  refine ⟨(fun w => Φ.symm (w - q)) ⁻¹' ball 0 r, ?_, h ⁻¹' T', ?_, ?_, ?_⟩
  · apply ContinuousAt.preimage_mem_nhds
    · exact (Φ.symm.continuous.comp (continuous_id.sub continuous_const)).continuousAt
    · simpa using ball_mem_nhds (0 : (Λ₁ × K) × (Λ₀ × E₁)) hr0
  · -- closedness
    apply IsClosed.preimage h.continuous
    have hB : IsCompact (closedBall (0 : K) r) := isCompact_closedBall 0 r
    haveI : CompactSpace (closedBall (0 : K) r) := isCompact_iff_compactSpace.1 hB
    set S : Set ((Λ₁ × Λ₀) × closedBall (0 : K) r) :=
      {z | ‖z.1.1‖ ≤ r} ∩ (fun z => z.1.2 - (ψ (z.1.1, (z.2 : K))).1) ⁻¹' {0} with hS
    have hSc : IsClosed S := by
      apply ContinuousOn.preimage_isClosed_of_isClosed _ _ isClosed_singleton
      · intro z hz
        apply ContinuousAt.continuousWithinAt
        apply ContinuousAt.sub (continuous_snd.comp continuous_fst).continuousAt
        have hz1 : ‖z.1.1‖ ≤ r := hz
        have hz2 : ‖(z.2 : K)‖ ≤ r := mem_closedBall_zero_iff.1 z.2.2
        have hc := (hψC z.1.1 z.2 (by linarith) (by linarith)).continuousAt
        exact ContinuousAt.comp (f := fun z : (Λ₁ × Λ₀) × closedBall (0 : K) r => (z.1.1, (z.2 : K)))
          (g := fun u => (ψ u).1) (continuous_fst.continuousAt.comp hc) (by fun_prop)
      · exact isClosed_le (continuous_norm.comp (continuous_fst.comp continuous_fst))
          continuous_const
    have hTS : T' = Prod.fst '' S := by
      ext c; constructor
      · rintro ⟨hc1, y, hy, hc2⟩
        exact ⟨(c, ⟨y, by simpa using hy⟩), ⟨hc1, by simp [hc2]⟩, rfl⟩
      · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
        refine ⟨hz1, z.2, mem_closedBall_zero_iff.1 z.2.2, ?_⟩
        simpa [sub_eq_zero] using hz2
    rw [hTS]; exact isClosedMap_fst_of_compactSpace _ hSc
  · -- empty interior
    have hT'i : interior T' = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro c hc
      have hcT : c ∈ T' := interior_subset hc
      have ha : ‖c.1‖ ≤ r := hcT.1
      set g : K → Λ₀ := fun y => (ψ (c.1, y)).1 with hg
      have hgC : ContDiffOn ℝ 1 g (ball (0 : K) ρ) := by
        intro y hy
        rw [mem_ball, dist_zero_right] at hy
        have := hψC c.1 y (by linarith) hy
        exact (contDiffAt_fst.comp _
          (this.comp y (contDiffAt_const.prodMk contDiffAt_id))).contDiffWithinAt
      have hdim' : dimH (closedBall (0 : K) r) < Module.finrank ℝ Λ₀ := by
        calc dimH (closedBall (0 : K) r) ≤ dimH (univ : Set K) := dimH_mono (subset_univ _)
          _ = Module.finrank ℝ K := Real.dimH_univ_eq_finrank K
          _ < Module.finrank ℝ Λ₀ := by exact_mod_cast hKlt
      have hd := hgC.dense_compl_image_of_dimH_lt_finrank (convex_ball 0 ρ)
        (closedBall_subset_ball hrρ) hdim'
      set O := (fun b : Λ₀ => (c.1, b)) ⁻¹' interior T' with hOdef
      have hO : IsOpen O := isOpen_interior.preimage (by fun_prop)
      obtain ⟨b, hbO, hbn⟩ := hd.inter_open_nonempty O hO ⟨c.2, by simpa [hOdef] using hc⟩
      obtain ⟨_, y, hy, hby⟩ := interior_subset hbO
      exact hbn ⟨y, by simpa using hy, by simpa [hg] using hby.symm⟩
    rw [← h.preimage_interior, hT'i, preimage_empty]
  · intro w hw _ hw0
    simp only [mem_preimage, mem_ball, dist_zero_right] at hw
    set v := Φ.symm (w - q) with hv
    have hΦv : Φ v = w - q := by simp [hv]
    have hGv : G v = 0 := by
      simp only [hGdef, hΦv, add_sub_cancel]; exact hw0
    have hψv : ψ v.1 = v.2 := (hεP (by rw [dist_zero_right]; linarith)).1 (by rw [hGv, hG0])
    have hv1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
    have hv11 : ‖v.1.1‖ ≤ ‖v.1‖ := norm_fst_le v.1
    have hv12 : ‖v.1.2‖ ≤ ‖v.1‖ := norm_snd_le v.1
    have hw1 : h w.1 = (v.1.1, v.2.1) := by
      rw [hhapp]
      have : w.1 - q.1 = eΛ (v.1.1, v.2.1) := by
        have := congrArg Prod.fst hΦv
        rw [hΦapp] at this
        simp only [Prod.fst_sub] at this
        rw [← this]; rfl
      rw [this, ContinuousLinearEquiv.symm_apply_apply]
    show h w.1 ∈ T'
    rw [hw1]
    refine ⟨by simp only; linarith, v.1.2, by linarith, ?_⟩
    simp only
    rw [show ((v.1.1, v.1.2) : Λ₁ × K) = v.1 from rfl, hψv]

end FredholmBanach

open FredholmBanach

open Topology

theorem solution
    {Λ E Z : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (U : Set (Λ × E)) (hU : IsOpen U) (F : Λ × E → Z) (hF : ContDiffOn ℝ 1 F U)
    (q : Λ × E) (hqU : q ∈ U) (hq : F q = 0)
    (hrange : (fderiv ℝ F q).range = ⊤)
    (hfred : ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)).IsFredholm)
    (hind : index ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)) < 0) :
    ∃ W ∈ 𝓝 q, ∃ T : Set Λ, IsClosed T ∧ interior T = ∅ ∧
      ∀ w ∈ W, w ∈ U → F w = 0 → w.1 ∈ T :=
  exists_nhds_isClosed_interior_eq_empty_of_index_neg_aux U hU F hF q hqU hq hrange hfred hind
