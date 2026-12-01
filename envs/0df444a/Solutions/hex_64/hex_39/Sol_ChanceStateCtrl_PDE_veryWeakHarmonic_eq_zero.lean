-- Prove2me | solution 1 for ChanceStateCtrl.PDE.veryWeakHarmonic_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:03:19.930526+00:00
-- url     : https://prove2.me/submissions/7207eb0d-61ea-4f2f-95c9-8372e9163c01

import Mathlib
import Definitions.hex_67.hex_33.Def_HunterPDE_Shared_WeakDeriv

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff Convolution

namespace ChanceStateCtrl.PDE.VWHAux


variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The `i`-th unit vector. -/
local notation "ee" i => EuclideanSpace.single i (1 : ℝ)

theorem multiIndexList_single (i : Fin d) :
    HunterPDE.Shared.multiIndexList (Pi.single i 1 : Fin d → ℕ) = [i] := by
  unfold HunterPDE.Shared.multiIndexList
  rw [show [i] = List.replicate 1 i from rfl, List.eq_replicate_iff]
  constructor
  · rw [List.length_flatMap]
    simp only [List.length_replicate]
    rw [← Fin.sum_univ_def]
    simp
  · intro b hb
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_replicate] at hb
    obtain ⟨j, hj, rfl⟩ := hb
    by_contra hne
    exact hj (by simp [hne])

theorem multiDeriv_single (u : E → ℝ) (i : Fin d) :
    HunterPDE.Shared.multiDeriv u (Pi.single i 1) = HunterPDE.Shared.partialDeriv u i := by
  unfold HunterPDE.Shared.multiDeriv
  rw [multiIndexList_single]
  rfl

theorem contDiff_dir {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (v : E) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ ψ x v) :=
  ((contDiff_infty_iff_fderiv.1 hψ).2).clm_apply contDiff_const

theorem hasCompactSupport_dir {ψ : E → ℝ} (hψ : HasCompactSupport ψ) (v : E) :
    HasCompactSupport (fun x => fderiv ℝ ψ x v) := by
  apply (hψ.fderiv ℝ).mono'
  intro x hx
  apply subset_tsupport
  intro h
  apply hx
  simp [h]

theorem tsupport_dir_subset (ψ : E → ℝ) (v : E) :
    tsupport (fun x => fderiv ℝ ψ x v) ⊆ tsupport ψ := by
  refine subset_trans ?_ (tsupport_fderiv_subset ℝ (f := ψ))
  apply closure_mono
  intro x hx h
  apply hx
  simp [h]

theorem isTestFunction_partialDeriv {D : Set E} {φ : E → ℝ}
    (hφ : HunterPDE.Shared.IsTestFunction D φ) (i : Fin d) :
    HunterPDE.Shared.IsTestFunction D (HunterPDE.Shared.partialDeriv φ i) :=
  ⟨contDiff_dir hφ.1 _, hasCompactSupport_dir hφ.2.1 _,
    (tsupport_dir_subset φ _).trans hφ.2.2⟩

theorem continuous_partialDeriv {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    Continuous (HunterPDE.Shared.partialDeriv φ i) :=
  (contDiff_dir hφ _).continuous

/-- The Laplacian `Δφ = ∑ᵢ ∂ᵢ∂ᵢφ` in terms of `partialDeriv`. -/
noncomputable def lap (φ : E → ℝ) (x : E) : ℝ :=
  ∑ i, HunterPDE.Shared.partialDeriv (HunterPDE.Shared.partialDeriv φ i) i x

theorem bdd_of_test {D : Set E} {φ : E → ℝ} (hφ : HunterPDE.Shared.IsTestFunction D φ) :
    ∃ C, ∀ x, ‖φ x‖ ≤ C :=
  hφ.1.continuous.bounded_above_of_compact_support hφ.2.1

theorem integrable_mul_test {D : Set E} (hDbdd : Bornology.IsBounded D) {f φ : E → ℝ}
    (hf : MemLp f 2 (volume.restrict D)) (hφ : HunterPDE.Shared.IsTestFunction D φ) :
    Integrable (fun x => f x * φ x) (volume.restrict D) := by
  have : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.2 hDbdd.measure_lt_top.ne
  have hf1 : Integrable f (volume.restrict D) := hf.integrable one_le_two
  obtain ⟨C, hC⟩ := bdd_of_test hφ
  exact hf1.mul_bdd hφ.1.continuous.aestronglyMeasurable (Eventually.of_forall hC)

/-- A one-variable second-derivative test: at a local maximum the second derivative is `≤ 0`. -/
theorem second_deriv_nonpos {g g1 : ℝ → ℝ} {c : ℝ} (hg : ∀ t, HasDerivAt g (g1 t) t)
    (hg1 : HasDerivAt g1 c 0) (hmax : IsLocalMax g 0) : c ≤ 0 := by
  by_contra hc
  push Not at hc
  have hd : deriv g = g1 := funext fun t => (hg t).deriv
  have hd0 : g1 0 = 0 := hmax.hasDerivAt_eq_zero (hg 0)
  have hmin : IsLocalMin g 0 :=
    isLocalMin_of_deriv_deriv_pos (by rw [hd, hg1.deriv]; exact hc) (by rw [hd]; exact hd0)
      (hg 0).continuousAt
  have hconst : ∀ᶠ t in 𝓝 (0 : ℝ), g t = g 0 := by
    filter_upwards [hmax, hmin] with t h1 h2
    exact le_antisymm h1 h2
  have hz : g1 =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hconst.eventually_nhds] with t ht
    rw [← hd]
    have : g =ᶠ[𝓝 t] fun _ => g 0 := ht
    rw [this.deriv_eq]
    simp
  have := (hg1.congr_of_eventuallyEq hz.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  linarith

/-- Derivative along a line of a convolution with a `C¹` compactly supported kernel. -/
theorem line_deriv_conv (L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) {W ψ : E → ℝ}
    (hW : LocallyIntegrable W volume) (hψc : HasCompactSupport ψ) (hψ : ContDiff ℝ 1 ψ)
    (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (W ⋆[L, volume] ψ) (x + s • v))
      ((W ⋆[L, volume] (fun a => fderiv ℝ ψ a v)) (x + t • v)) t := by
  have h1 := hψc.hasFDerivAt_convolution_right L hW hψ (x + t • v)
  have h2 : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have := h1.comp_hasDerivAt t h2
  refine this.congr_deriv ?_
  rw [convolution_precompR_apply L hW (hψc.fderiv ℝ) (hψ.continuous_fderiv one_ne_zero)]

theorem fderiv_reflect {ψ : E → ℝ} (hψ : Differentiable ℝ ψ) (x1 t v : E) :
    fderiv ℝ (fun t => ψ (x1 - t)) t v = -(fderiv ℝ ψ (x1 - t) v) := by
  have h : HasFDerivAt (fun t => ψ (x1 - t))
      ((fderiv ℝ ψ (x1 - t)).comp (-ContinuousLinearMap.id ℝ E)) t :=
    (hψ (x1 - t)).hasFDerivAt.comp t ((hasFDerivAt_id t).const_sub x1)
  rw [h.fderiv]
  simp

theorem lap_reflect {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x1 t : E) :
    lap (fun t => ψ (x1 - t)) t =
      ∑ i, fderiv ℝ (fun a => fderiv ℝ ψ a (EuclideanSpace.single i 1))
        (x1 - t) (EuclideanSpace.single i 1) := by
  unfold lap
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd1 : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hd2 : Differentiable ℝ (fun a => fderiv ℝ ψ a (EuclideanSpace.single i 1)) :=
    (contDiff_dir hψ _).differentiable (by simp)
  have e1 : HunterPDE.Shared.partialDeriv (fun t => ψ (x1 - t)) i =
      fun t => -(fderiv ℝ ψ (x1 - t) (EuclideanSpace.single i 1)) := by
    funext t
    exact fderiv_reflect hd1 x1 t _
  rw [e1]
  unfold HunterPDE.Shared.partialDeriv
  rw [fderiv_fun_neg, neg_apply]
  rw [fderiv_reflect hd2 x1 t, neg_neg]


/-- Weak maximum principle for very weakly harmonic functions continuous up to the boundary. -/
theorem weak_max_principle (hd : 0 < d) {D : Set E} (hDopen : IsOpen D)
    (hDbdd : Bornology.IsBounded D) {y : E → ℝ} (hyc : ContinuousOn y (closure D))
    (hy0 : ∀ x ∈ frontier D, y x = 0)
    (hharm : ∀ φ, HunterPDE.Shared.IsTestFunction D φ → ∫ x in D, y x * lap φ x = 0) :
    ∀ x ∈ closure D, y x ≤ 0 := by
  intro x₁ hx₁
  by_contra hpos
  push Not at hpos
  have hKc : IsCompact (closure D) := hDbdd.isCompact_closure
  obtain ⟨x0, hx0, hmax⟩ := hKc.exists_isMaxOn ⟨x₁, hx₁⟩ hyc
  set M := y x0 with hMdef
  have hM : 0 < M := lt_of_lt_of_le hpos (hmax hx₁)
  have hfr : ∀ x ∈ closure D, x ∉ D → x ∈ frontier D := fun x hx hxD => by
    rw [frontier, hDopen.interior_eq]; exact ⟨hx, hxD⟩
  set W : E → ℝ := (closure D).indicator y with hWdef
  have hWc : Continuous W := by
    apply continuous_indicator
    · intro a ha; exact hy0 a (frontier_closure_subset ha)
    · rwa [closure_closure]
  have hWD : ∀ x ∈ closure D, W x = y x := fun x hx => indicator_of_mem hx y
  have hWout : ∀ x ∉ closure D, W x = 0 := fun x hx => indicator_of_notMem hx y
  have hWsupp : HasCompactSupport W := HasCompactSupport.intro hKc (fun x hx => hWout x hx)
  set K := {x | M / 2 ≤ W x} with hKdef
  have hKsub : K ⊆ closure D := by
    intro x hx
    by_contra h
    have := hWout x h
    simp only [K, mem_ofPred_eq] at hx
    linarith
  have hKcpt : IsCompact K := hKc.of_isClosed_subset (isClosed_le continuous_const hWc) hKsub
  have hKD : K ⊆ D := by
    intro x hx
    by_contra h
    have h1 := hy0 x (hfr x (hKsub hx) h)
    have h2 : M / 2 ≤ W x := hx
    rw [hWD x (hKsub hx), h1] at h2
    linarith
  obtain ⟨δ1, hδ1, hsub⟩ := hKcpt.exists_cthickening_subset_open hDopen hKD
  set r := δ1 / 2 with hr
  have hr0 : 0 < r := by positivity
  set K' := cthickening r K with hK'
  have hball : ∀ x ∈ K', closedBall x r ⊆ D := by
    intro x hx
    refine subset_trans ?_ hsub
    refine subset_trans (closedBall_subset_cthickening hx r) ?_
    refine subset_trans (cthickening_cthickening_subset hr0.le hr0.le K) ?_
    rw [show r + r = δ1 by rw [hr]; ring]
  have hK'c : IsCompact K' := hKcpt.cthickening
  have hWx0 : W x0 = M := hWD x0 hx0
  have hx0K : x0 ∈ K := show M / 2 ≤ W x0 by rw [hWx0]; linarith
  have hx0K' : x0 ∈ K' := self_subset_cthickening K hx0K
  obtain ⟨R, hR⟩ := hK'c.isBounded.exists_norm_le
  set ε := M / (8 * (R ^ 2 + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεR : ∀ x ∈ K', ε * ‖x‖ ^ 2 ≤ M / 8 := by
    intro x hx
    have h1 : ‖x‖ ^ 2 ≤ R ^ 2 := by
      have := hR x hx
      have h0 := norm_nonneg x
      nlinarith
    have h2 : ε * ‖x‖ ^ 2 ≤ ε * (R ^ 2 + 1) := by
      apply mul_le_mul_of_nonneg_left _ hε0.le; linarith
    have h3 : ε * (R ^ 2 + 1) = M / 8 := by
      rw [hε]; field_simp
    linarith
  have hWuc : UniformContinuous W := hWsupp.uniformContinuous_of_continuous hWc
  obtain ⟨δ0, hδ0, hδ0'⟩ := Metric.uniformContinuous_iff.1 hWuc (M / 8) (by positivity)
  set δ := min r δ0 / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hδr : δ ≤ r := by
    have := min_le_left r δ0; rw [hδdef]; linarith
  have hδδ0 : δ < δ0 := by
    have := min_le_right r δ0; rw [hδdef]; linarith
  let ρ : ContDiffBump (0 : E) := ⟨δ / 2, δ, by positivity, by linarith⟩
  have hρout : ρ.rOut = δ := rfl
  set ψ := ρ.normed volume with hψdef
  have hψs : ContDiff ℝ ∞ ψ := ρ.contDiff_normed
  have hψc : HasCompactSupport ψ := ρ.hasCompactSupport_normed
  have hψ1 : ContDiff ℝ 1 ψ := hψs.of_le (by exact_mod_cast le_top)
  set L := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip with hL
  have hWli : LocallyIntegrable W volume := hWc.locallyIntegrable
  set V0 := W ⋆[L, volume] ψ with hV0
  have hclose : ∀ x, |V0 x - W x| ≤ M / 8 := by
    intro x
    have : V0 = ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W := convolution_flip _
    rw [this, ← Real.dist_eq]
    apply ρ.dist_normed_convolution_le hWc.aestronglyMeasurable
    intro z hz
    rw [hρout] at hz
    exact (hδ0' (lt_trans hz hδδ0)).le
  have hV0d : Differentiable ℝ V0 := fun x =>
    (hψc.hasFDerivAt_convolution_right L hWli hψ1 x).differentiableAt
  set V : E → ℝ := fun x => V0 x + ε * ‖x‖ ^ 2 with hV
  have hVc : Continuous V := hV0d.continuous.add (continuous_const.mul (continuous_norm.pow 2))
  obtain ⟨x1, hx1K', hx1max⟩ := hK'c.exists_isMaxOn ⟨x0, hx0K'⟩ hVc.continuousOn
  by_cases hint : x1 ∈ interior K'
  · have hloc : IsLocalMax V x1 := hx1max.isLocalMax (mem_interior_iff_mem_nhds.1 hint)
    have hballx1 : closedBall x1 r ⊆ D := hball x1 hx1K'
    have hdir : ∀ i : Fin d,
        (W ⋆[L, volume] (fun a => fderiv ℝ (fun b => fderiv ℝ ψ b (EuclideanSpace.single i 1)) a
          (EuclideanSpace.single i 1))) x1 + 2 * ε ≤ 0 := by
      intro i
      set v : E := EuclideanSpace.single i 1 with hv
      have hv1 : ‖v‖ = 1 := by simp [v]
      set ψv := fun a => fderiv ℝ ψ a v with hψv
      have hψvs : ContDiff ℝ ∞ ψv := contDiff_dir hψs v
      have hψvc : HasCompactSupport ψv := hasCompactSupport_dir hψc v
      have hψv1 : ContDiff ℝ 1 ψv := hψvs.of_le (by exact_mod_cast le_top)
      set c := inner ℝ x1 v with hc
      have hnorm : ∀ t : ℝ, ‖x1 + t • v‖ ^ 2 = ‖x1‖ ^ 2 + 2 * t * c + t ^ 2 := by
        intro t
        rw [norm_add_sq_real, inner_smul_right, norm_smul, hv1, Real.norm_eq_abs, mul_one, sq_abs]
        ring
      set g : ℝ → ℝ := fun t => V (x1 + t • v) with hg
      set g1 : ℝ → ℝ := fun t => (W ⋆[L, volume] ψv) (x1 + t • v) + ε * (2 * c + 2 * t)
        with hg1def
      have hgd : ∀ t, HasDerivAt g (g1 t) t := by
        intro t
        have h1 := line_deriv_conv L hWli hψc hψ1 x1 v t
        have a1 : HasDerivAt (fun s : ℝ => 2 * s * c) (2 * c) t := by
          simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).mul_const c
        have a2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        have a3 := ((a1.const_add (‖x1‖ ^ 2)).add a2).const_mul ε
        have := h1.add a3
        refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        simp only [g, V, V0, hnorm, Pi.add_apply]
      have hg1 : HasDerivAt g1
          ((W ⋆[L, volume] (fun a => fderiv ℝ ψv a v)) x1 + 2 * ε) 0 := by
        have h1 := line_deriv_conv L hWli hψvc hψv1 x1 v 0
        have a1 : HasDerivAt (fun s : ℝ => ε * (2 * c + 2 * s)) (ε * (2 * 1)) 0 :=
          (((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_add (2 * c)).const_mul ε
        have := h1.add a1
        simp only [zero_smul, add_zero] at this
        exact this.congr_deriv (by ring)
      have hmaxg : IsLocalMax g 0 := by
        have ht : Tendsto (fun t : ℝ => x1 + t • v) (𝓝 0) (𝓝 x1) := by
          have : Continuous (fun t : ℝ => x1 + t • v) :=
            continuous_const.add (continuous_id.smul continuous_const)
          simpa using this.tendsto 0
        have hloc' : ∀ᶠ z in 𝓝 x1, V z ≤ V x1 := hloc
        have := ht.eventually hloc'
        show ∀ᶠ t in 𝓝 (0 : ℝ), g t ≤ g 0
        filter_upwards [this] with t ht
        simpa [g] using ht
      exact second_deriv_nonpos hgd hg1 hmaxg
    -- the Laplacian of the mollified function vanishes at `x1`
    set φ : E → ℝ := fun t => ψ (x1 - t) with hφdef
    have hφsupp : ∀ t, φ t ≠ 0 → t ∈ ball x1 δ := by
      intro t ht
      have : x1 - t ∈ Function.support ψ := ht
      rw [hψdef, ρ.support_normed_eq, hρout, mem_ball, dist_zero_right] at this
      rw [mem_ball, dist_eq_norm, norm_sub_rev]
      exact this
    have hφtest : HunterPDE.Shared.IsTestFunction D φ := by
      refine ⟨hψs.comp (contDiff_const.sub contDiff_id), HasCompactSupport.intro
        (isCompact_closedBall x1 δ) (fun t ht => ?_), ?_⟩
      · by_contra h
        exact ht (ball_subset_closedBall (hφsupp t h))
      · refine (closure_minimal (fun t ht => ball_subset_closedBall (hφsupp t ht))
          isClosed_closedBall).trans ((closedBall_subset_closedBall hδr).trans hballx1)
    set ψii : Fin d → E → ℝ := fun i a => fderiv ℝ (fun b => fderiv ℝ ψ b
      (EuclideanSpace.single i 1)) a (EuclideanSpace.single i 1) with hψii
    have hψiic : ∀ i, Continuous (ψii i) := fun i =>
      (contDiff_dir (contDiff_dir hψs _) _).continuous
    have hconv : ∀ i, (W ⋆[L, volume] ψii i) x1 = ∫ t, ψii i (x1 - t) * W t := by
      intro i
      rw [convolution_def]
      simp [L]
    have hint_i : ∀ i ∈ Finset.univ, Integrable (fun t => ψii i (x1 - t) * W t) volume := by
      intro i _
      apply Continuous.integrable_of_hasCompactSupport
      · exact ((hψiic i).comp (continuous_const.sub continuous_id)).mul hWc
      · exact HasCompactSupport.mul_left (f := fun t => ψii i (x1 - t)) hWsupp
    have hsum0 : ∑ i, (W ⋆[L, volume] ψii i) x1 = 0 := by
      rw [Finset.sum_congr rfl (fun i _ => hconv i), ← integral_finsetSum _ hint_i]
      simp_rw [← Finset.sum_mul]
      have hl : ∀ t, ∑ i, ψii i (x1 - t) = lap φ t := fun t => (lap_reflect hψs x1 t).symm
      simp_rw [hl]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) ?_]
      · rw [← hharm φ hφtest]
        apply setIntegral_congr_fun hDopen.measurableSet
        intro t ht
        simp only
        rw [hWD t (subset_closure ht), mul_comm]
      · intro t ht
        rw [lap_reflect hψs x1 t, Finset.sum_mul]
        apply Finset.sum_eq_zero
        intro i _
        by_contra h
        have h1 : ψii i (x1 - t) ≠ 0 := left_ne_zero_of_mul h
        have h2 : x1 - t ∈ tsupport ψ :=
          (tsupport_dir_subset _ _).trans (tsupport_dir_subset ψ _) (subset_tsupport _ h1)
        rw [hψdef, ρ.tsupport_normed_eq, hρout, mem_closedBall, dist_zero_right] at h2
        apply ht
        apply hballx1
        apply closedBall_subset_closedBall hδr
        rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
        exact h2
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hdir i)
    rw [Finset.sum_add_distrib] at this
    have hsum0' : ∑ i, (W ⋆[L, volume] (fun a => fderiv ℝ (fun b => fderiv ℝ ψ b
        (EuclideanSpace.single i 1)) a (EuclideanSpace.single i 1))) x1 = 0 := hsum0
    rw [hsum0'] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      zero_add] at this
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    nlinarith
  · have hx1K : x1 ∉ K := by
      intro hx1K
      apply hint
      rw [mem_interior_iff_mem_nhds]
      exact Filter.mem_of_superset (ball_mem_nhds x1 hr0)
        (ball_subset_closedBall.trans (closedBall_subset_cthickening hx1K r))
    have hW1 : W x1 < M / 2 := by
      simp only [K, mem_ofPred_eq, not_le] at hx1K; exact hx1K
    have hle : V x0 ≤ V x1 := hx1max hx0K'
    simp only [V] at hle
    have c0 := hclose x0
    have c1 := hclose x1
    have e1 := hεR x1 hx1K'
    have e0 : 0 ≤ ε * ‖x0‖ ^ 2 := by positivity
    rw [abs_le] at c0 c1
    linarith

end ChanceStateCtrl.PDE.VWHAux

open ChanceStateCtrl.PDE.VWHAux in
theorem solution {d : ℕ} (hd : 0 < d) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hDopen : IsOpen D) (hDbdd : Bornology.IsBounded D) {y : EuclideanSpace ℝ (Fin d) → ℝ}
    (hyc : ContinuousOn y (closure D)) (hy0 : ∀ x ∈ frontier D, y x = 0)
    (hharm : ∀ φ, HunterPDE.Shared.IsTestFunction D φ →
      ∫ x in D, y x * ∑ i, HunterPDE.Shared.partialDeriv (HunterPDE.Shared.partialDeriv φ i) i x
        = 0) :
    ∀ x ∈ closure D, y x = 0 := by
  have hharm' : ∀ φ, HunterPDE.Shared.IsTestFunction D φ → ∫ x in D, y x * lap φ x = 0 :=
    fun φ hφ => hharm φ hφ
  have h1 := weak_max_principle hd hDopen hDbdd hyc hy0 hharm'
  have h2 := weak_max_principle hd hDopen hDbdd (y := fun x => -y x) hyc.neg
    (fun x hx => by simp [hy0 x hx]) (fun φ hφ => by
      simp only [neg_mul]
      rw [integral_neg, hharm' φ hφ, neg_zero])
  intro x hx
  have a := h1 x hx
  have b := h2 x hx
  linarith
