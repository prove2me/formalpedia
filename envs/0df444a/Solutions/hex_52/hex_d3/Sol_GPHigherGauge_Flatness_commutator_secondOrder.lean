-- Prove2me | solution 1 for GPHigherGauge.Flatness.commutator_secondOrder
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T09:49:36.103209+00:00
-- url     : https://prove2.me/submissions/8ad616b7-c15d-46e1-92a8-8596b56318f1

import Mathlib

open scoped Manifold ContDiff
open VectorField

section ChartHelpers

private lemma gp_contMDiffAt_extChartAt_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    (g₀ : G) {x : E} (hx : x ∈ (extChartAt 𝓘(ℝ, E) g₀).target) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) g₀).symm x :=
  (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (x := g₀) (n := ∞)).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) g₀).mem_nhds hx)

private lemma gp_mfderiv_extChartAt_symm_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] (g₀ : G)
    (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) g₀).symm (extChartAt 𝓘(ℝ, E) g₀ g₀) v = v := by
  let φ := extChartAt 𝓘(ℝ, E) g₀
  have hxs : g₀ ∈ φ.source := mem_extChartAt_source (I := 𝓘(ℝ, E)) g₀
  have hxt : φ g₀ ∈ φ.target := mem_extChartAt_target (I := 𝓘(ℝ, E)) g₀
  have hd_φ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ g₀ :=
    (contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (x := g₀) (n := 1)).mdifferentiableAt one_ne_zero
  have hd_symm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ g₀) :=
    ((gp_contMDiffAt_extChartAt_symm g₀ hxt).of_le (by simp)).mdifferentiableAt one_ne_zero
  have hR_eq : φ ∘ φ.symm =ᶠ[nhds (φ g₀)] id := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) g₀).mem_nhds hxt] with y hy
    exact φ.right_inv hy
  have hcomp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ ∘ φ.symm) (φ g₀) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm (φ g₀))).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ g₀)) := by
    refine mfderiv_comp (φ g₀) ?_ hd_symm
    rw [φ.left_inv hxs]
    exact hd_φ
  have hid : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ ∘ φ.symm) (φ g₀) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (φ g₀)) := by
    rw [Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) hR_eq, mfderiv_id]
  rw [φ.left_inv hxs, hid] at hcomp
  dsimp only [φ] at hcomp
  rw [mfderiv_extChartAt_self (I := 𝓘(ℝ, E)) (x := g₀)] at hcomp
  have h1 := congrArg (fun L => L (v : TangentSpace 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) g₀ g₀))) hcomp
  change v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) g₀).symm (extChartAt 𝓘(ℝ, E) g₀ g₀) v at h1
  exact h1.symm

private lemma gp_mfderiv_extChartAt_symm_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    (g₀ : G) {x : E} (hx : x ∈ (extChartAt 𝓘(ℝ, E) g₀).target) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) g₀).symm x).inverse =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) g₀) ((extChartAt 𝓘(ℝ, E) g₀).symm x) := by
  let φ := extChartAt 𝓘(ℝ, E) g₀
  have hxs : φ.symm x ∈ φ.source := φ.map_target hx
  have hxs_chart : φ.symm x ∈ (chartAt E g₀).source :=
    extChartAt_source (I := 𝓘(ℝ, E)) g₀ ▸ hxs
  have hd_symm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm x :=
    ((gp_contMDiffAt_extChartAt_symm g₀ hx).of_le (by simp)).mdifferentiableAt one_ne_zero
  have hd_φ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm x) :=
    (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (x := g₀) (n := 1) hxs_chart).mdifferentiableAt one_ne_zero
  have hR_eq : φ ∘ φ.symm =ᶠ[nhds x] id := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) g₀).mem_nhds hx] with y hy
    exact φ.right_inv hy
  have hL_eq : φ.symm ∘ φ =ᶠ[nhds (φ.symm x)] id := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) g₀).mem_nhds hxs] with g hg
    exact φ.left_inv hg
  have hcomp1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ ∘ φ.symm) x =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm x) :=
    mfderiv_comp x hd_φ hd_symm
  have hcomp2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.symm ∘ φ) (φ.symm x) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ (φ.symm x))).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm x)) := by
    refine mfderiv_comp (φ.symm x) ?_ hd_φ
    rw [φ.right_inv hx]
    exact hd_symm
  have hid1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ ∘ φ.symm) x =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x) := by
    rw [Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) hR_eq, mfderiv_id]
  have hid2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.symm ∘ φ) (φ.symm x) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (φ.symm x)) := by
    rw [Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) hL_eq, mfderiv_id]
  rw [hid1] at hcomp1
  rw [φ.right_inv hx, hid2] at hcomp2
  exact ContinuousLinearMap.inverse_eq hcomp2.symm hcomp1.symm

private lemma gp_mfderiv_curve_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [One G] [IsManifold 𝓘(ℝ, E) ∞ G]
    (c : ℝ → G) (hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0) (hc0 : c 0 = 1) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 t = fderiv ℝ (fun a => extChartAt 𝓘(ℝ, E) (1 : G) (c a)) 0 t := by
  let φ := extChartAt 𝓘(ℝ, E) (1 : G)
  have hφ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (c 0) := by
    rw [hc0]
    exact (contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (x := (1 : G)) (n := 1)).mdifferentiableAt one_ne_zero
  have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (φ ∘ c) 0 =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (c 0)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0) :=
    mfderiv_comp 0 hφ hc
  rw [hc0] at hcomp
  dsimp only [φ] at hcomp
  rw [mfderiv_extChartAt_self (I := 𝓘(ℝ, E)) (x := (1 : G))] at hcomp
  have he := congrArg (fun L => L t) hcomp
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun a => extChartAt 𝓘(ℝ, E) (1 : G) (c a)) 0 t =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 t at he
  rw [mfderiv_eq_fderiv] at he
  exact he.symm

private lemma deriv_twice_comp_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : E × E → E) (e₀ : E) (hμ : ContDiffAt ℝ ∞ μ (e₀, e₀))
    (hμ_l : (fun x => μ (x, e₀)) =ᶠ[nhds e₀] id)
    (hμ_r : (fun y => μ (e₀, y)) =ᶠ[nhds e₀] id)
    (x y : ℝ → E) (hx : ContDiffAt ℝ ∞ x 0) (hy : ContDiffAt ℝ ∞ y 0)
    (hx0 : x 0 = e₀) (hy0 : y 0 = e₀) :
    deriv (fun a => μ (x a, y a)) 0 = deriv x 0 + deriv y 0 ∧
      deriv (deriv (fun a => μ (x a, y a))) 0 =
        deriv (deriv x) 0 + deriv (deriv y) 0 +
          (2 : ℝ) • fderiv ℝ (fun p : E × E => fderiv ℝ μ p (0, deriv y 0)) (e₀, e₀) (deriv x 0, 0) := by
  let H := fderiv ℝ (fderiv ℝ μ) (e₀, e₀)
  have h2_ne : (2 : ℕ∞ω) ≠ ∞ := by decide
  have h1_le : (1 : ℕ∞ω) + 1 ≤ ∞ := by decide
  have hμ2 : ContDiffAt ℝ 2 μ (e₀, e₀) := hμ.of_le (by decide)
  have hμ_ev : ∀ᶠ p in nhds (e₀, e₀), ContDiffAt ℝ 2 μ p := hμ2.eventually h2_ne
  have hμ_df_ev : ∀ᶠ p in nhds (e₀, e₀), DifferentiableAt ℝ μ p :=
    hμ_ev.mono fun _ hp => hp.differentiableAt (by decide)
  have hμ_fd : ∀ u v : E, fderiv ℝ μ (e₀, e₀) (u, v) = u + v := by
    intro u v
    have hfl : fderiv ℝ (fun z => μ (z, e₀)) e₀ = ContinuousLinearMap.id ℝ E := by
      rw [Filter.EventuallyEq.fderiv_eq hμ_l, fderiv_id]
    have hfr : fderiv ℝ (fun z => μ (e₀, z)) e₀ = ContinuousLinearMap.id ℝ E := by
      rw [Filter.EventuallyEq.fderiv_eq hμ_r, fderiv_id]
    have hdμ : DifferentiableAt ℝ μ (e₀, e₀) := (hμ.of_le (by simp)).differentiableAt one_ne_zero
    have hl : fderiv ℝ μ (e₀, e₀) (u, 0) = u := by
      have hc := hdμ.hasFDerivAt.comp (f := fun z : E => (z, e₀)) e₀
        ((hasFDerivAt_id (𝕜 := ℝ) e₀).prodMk (hasFDerivAt_const e₀ e₀))
      have heq := hc.fderiv
      change fderiv ℝ (fun z => μ (z, e₀)) e₀ = _ at heq
      rw [hfl] at heq
      simpa using (congrArg (fun L : E →L[ℝ] E => L u) heq).symm
    have hr : fderiv ℝ μ (e₀, e₀) (0, v) = v := by
      have hc := hdμ.hasFDerivAt.comp (f := fun z : E => (e₀, z)) e₀
        ((hasFDerivAt_const e₀ e₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) e₀))
      have heq := hc.fderiv
      change fderiv ℝ (fun z => μ (e₀, z)) e₀ = _ at heq
      rw [hfr] at heq
      simpa using (congrArg (fun L : E →L[ℝ] E => L v) heq).symm
    have hsplit : (u, v) = (u, (0 : E)) + ((0 : E), v) := by ext <;> simp
    rw [hsplit, map_add, hl, hr]
  have hH_symm : ∀ a b : E × E, H a b = H b a :=
    (hμ.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; decide)).eq
  have hH_df : DifferentiableAt ℝ (fderiv ℝ μ) (e₀, e₀) :=
    (hμ.fderiv_right (m := 1) h1_le).differentiableAt one_ne_zero
  have hH_l : ∀ u : E, H (u, 0) (u, 0) = 0 := by
    intro u
    have hev_df : ∀ᶠ z in nhds e₀, DifferentiableAt ℝ μ (z, e₀) :=
      (continuousAt_id.prodMk continuousAt_const).eventually hμ_df_ev
    have hev_l : ∀ᶠ z in nhds e₀, ∀ᶠ w in nhds z, μ (w, e₀) = w := hμ_l.eventually_nhds
    have hconst : (fun z => fderiv ℝ μ (z, e₀) (u, 0)) =ᶠ[nhds e₀] fun _ => u := by
      filter_upwards [hev_df, hev_l] with z hz hzw
      have hfz : fderiv ℝ (fun w => μ (w, e₀)) z = ContinuousLinearMap.id ℝ E := by
        rw [Filter.EventuallyEq.fderiv_eq hzw]; exact fderiv_fun_id
      have hc := hz.hasFDerivAt.comp (f := fun w : E => (w, e₀)) z
        ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const e₀ z))
      have heq := hc.fderiv
      change fderiv ℝ (fun w => μ (w, e₀)) z = _ at heq
      rw [hfz] at heq
      simpa using (congrArg (fun L : E →L[ℝ] E => L u) heq).symm
    have h1 := hH_df.hasFDerivAt.clm_apply (hasFDerivAt_const (u, (0 : E)) (e₀, e₀))
    have hder := h1.comp (f := fun z : E => (z, e₀)) e₀
      ((hasFDerivAt_id (𝕜 := ℝ) e₀).prodMk (hasFDerivAt_const e₀ e₀))
    have hzero : fderiv ℝ (fun z => fderiv ℝ μ (z, e₀) (u, 0)) e₀ = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq hconst]; simp
    have hd_eq := hder.fderiv
    change fderiv ℝ (fun z => fderiv ℝ μ (z, e₀) (u, 0)) e₀ = _ at hd_eq
    have heq := congrArg (fun L : E →L[ℝ] E => L u) hd_eq
    rw [hzero] at heq
    simpa [H] using heq.symm
  have hH_r : ∀ v : E, H (0, v) (0, v) = 0 := by
    intro v
    have hev_df : ∀ᶠ z in nhds e₀, DifferentiableAt ℝ μ (e₀, z) :=
      (continuousAt_const.prodMk continuousAt_id).eventually hμ_df_ev
    have hev_r : ∀ᶠ z in nhds e₀, ∀ᶠ w in nhds z, μ (e₀, w) = w := hμ_r.eventually_nhds
    have hconst : (fun z => fderiv ℝ μ (e₀, z) (0, v)) =ᶠ[nhds e₀] fun _ => v := by
      filter_upwards [hev_df, hev_r] with z hz hzw
      have hfz : fderiv ℝ (fun w => μ (e₀, w)) z = ContinuousLinearMap.id ℝ E := by
        rw [Filter.EventuallyEq.fderiv_eq hzw]; exact fderiv_fun_id
      have hc := hz.hasFDerivAt.comp (f := fun w : E => (e₀, w)) z
        ((hasFDerivAt_const e₀ z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z))
      have heq := hc.fderiv
      change fderiv ℝ (fun w => μ (e₀, w)) z = _ at heq
      rw [hfz] at heq
      simpa using (congrArg (fun L : E →L[ℝ] E => L v) heq).symm
    have h1 := hH_df.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : E), v) (e₀, e₀))
    have hder := h1.comp (f := fun z : E => (e₀, z)) e₀
      ((hasFDerivAt_const e₀ e₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) e₀))
    have hzero : fderiv ℝ (fun z => fderiv ℝ μ (e₀, z) (0, v)) e₀ = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq hconst]; simp
    have hd_eq := hder.fderiv
    change fderiv ℝ (fun z => fderiv ℝ μ (e₀, z) (0, v)) e₀ = _ at hd_eq
    have heq := congrArg (fun L : E →L[ℝ] E => L v) hd_eq
    rw [hzero] at heq
    simpa [H] using heq.symm
  have hx2 : ContDiffAt ℝ 2 x 0 := hx.of_le (by decide)
  have hy2 : ContDiffAt ℝ 2 y 0 := hy.of_le (by decide)
  have hx_ev : ∀ᶠ a in nhds 0, DifferentiableAt ℝ x a :=
    (hx2.eventually h2_ne).mono fun _ hp => hp.differentiableAt (by decide)
  have hy_ev : ∀ᶠ a in nhds 0, DifferentiableAt ℝ y a :=
    (hy2.eventually h2_ne).mono fun _ hp => hp.differentiableAt (by decide)
  have hxy_ct : ContinuousAt (fun a => (x a, y a)) 0 := hx.continuousAt.prodMk hy.continuousAt
  have hp_df_ev : ∀ᶠ a in nhds 0, DifferentiableAt ℝ μ (x a, y a) := by
    refine hxy_ct.eventually ?_
    dsimp only; rw [hx0, hy0]
    exact hμ_df_ev
  have hderiv_ev : (fun a => deriv (fun t => μ (x t, y t)) a) =ᶠ[nhds 0]
      (fun a => fderiv ℝ μ (x a, y a) (deriv x a, deriv y a)) := by
    filter_upwards [hx_ev, hy_ev, hp_df_ev] with a hxa hya hma
    have hd : HasDerivAt (fun t => μ (x t, y t))
        (fderiv ℝ μ (x a, y a) (deriv x a, deriv y a)) a := by
      have hp : HasDerivAt (fun t => (x t, y t)) (deriv x a, deriv y a) a :=
        hxa.hasDerivAt.prodMk hya.hasDerivAt
      exact hma.hasFDerivAt.comp_hasDerivAt a hp
    exact hd.deriv
  refine ⟨?_, ?_⟩
  · have h0 := hderiv_ev.self_of_nhds
    dsimp only at h0
    rw [hx0, hy0] at h0
    rw [h0, hμ_fd]
  · rw [Filter.EventuallyEq.deriv_eq hderiv_ev]
    have hx_df : DifferentiableAt ℝ x 0 := (hx.of_le (by simp)).differentiableAt one_ne_zero
    have hy_df : DifferentiableAt ℝ y 0 := (hy.of_le (by simp)).differentiableAt one_ne_zero
    have hx'_df : DifferentiableAt ℝ (deriv x) 0 := by
      have hdf : DifferentiableAt ℝ (fderiv ℝ x) 0 :=
        (hx.fderiv_right (m := 1) h1_le).differentiableAt one_ne_zero
      exact hdf.clm_apply (differentiableAt_const (1 : ℝ))
    have hy'_df : DifferentiableAt ℝ (deriv y) 0 := by
      have hdf : DifferentiableAt ℝ (fderiv ℝ y) 0 :=
        (hy.fderiv_right (m := 1) h1_le).differentiableAt one_ne_zero
      exact hdf.clm_apply (differentiableAt_const (1 : ℝ))
    have hp_hd : HasDerivAt (fun a => (x a, y a)) (deriv x 0, deriv y 0) 0 :=
      hx_df.hasDerivAt.prodMk hy_df.hasDerivAt
    have hH0 : HasDerivAt (fun a => fderiv ℝ μ (x a, y a))
        (H (deriv x 0, deriv y 0)) 0 := by
      have : HasFDerivAt (fderiv ℝ μ) H (x 0, y 0) := by
        rw [hx0, hy0]; exact hH_df.hasFDerivAt
      exact this.comp_hasDerivAt 0 hp_hd
    have hxy'_hd : HasDerivAt (fun a => (deriv x a, deriv y a))
        (deriv (deriv x) 0, deriv (deriv y) 0) 0 :=
      hx'_df.hasDerivAt.prodMk hy'_df.hasDerivAt
    have htot := hH0.clm_apply hxy'_hd
    rw [htot.deriv, hx0, hy0, hμ_fd]
    have hsplit_u : (deriv x 0, deriv y 0) = (deriv x 0, (0 : E)) + ((0 : E), deriv y 0) := by
      ext <;> simp
    have hH_exp : H (deriv x 0, deriv y 0) (deriv x 0, deriv y 0) =
        (2 : ℝ) • H (deriv x 0, 0) (0, deriv y 0) := by
      rw [hsplit_u]
      simp only [map_add, add_apply, hH_l, hH_r,
        hH_symm ((0 : E), deriv y 0) (deriv x 0, (0 : E)), zero_add, add_zero, two_smul]
    have hB_eq : fderiv ℝ (fun p : E × E => fderiv ℝ μ p (0, deriv y 0)) (e₀, e₀) (deriv x 0, 0) =
        H (deriv x 0, 0) (0, deriv y 0) := by
      have hcl := hH_df.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : E), deriv y 0) (e₀, e₀))
      rw [hcl.fderiv, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
    rw [hH_exp, hB_eq]
    abel

private lemma deriv_twice_inv_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : E × E → E) (e₀ : E) (hμ : ContDiffAt ℝ ∞ μ (e₀, e₀))
    (hμ_l : (fun x => μ (x, e₀)) =ᶠ[nhds e₀] id)
    (hμ_r : (fun y => μ (e₀, y)) =ᶠ[nhds e₀] id)
    (x y : ℝ → E) (hx : ContDiffAt ℝ ∞ x 0) (hy : ContDiffAt ℝ ∞ y 0)
    (hx0 : x 0 = e₀) (hy0 : y 0 = e₀)
    (hinv : (fun a => μ (x a, y a)) =ᶠ[nhds 0] fun _ => e₀) :
    deriv y 0 = -deriv x 0 ∧
      deriv (deriv y) 0 = -deriv (deriv x) 0 +
        (2 : ℝ) • fderiv ℝ (fun p : E × E => fderiv ℝ μ p (0, deriv x 0)) (e₀, e₀) (deriv x 0, 0) := by
  obtain ⟨h1, h2⟩ := deriv_twice_comp_prod μ e₀ hμ hμ_l hμ_r x y hx hy hx0 hy0
  have hd1 : deriv (fun a => μ (x a, y a)) 0 = 0 := by
    rw [Filter.EventuallyEq.deriv_eq hinv]; simp
  have hd2 : deriv (deriv (fun a => μ (x a, y a))) 0 = 0 := by
    have hev : deriv (fun a => μ (x a, y a)) =ᶠ[nhds 0] fun _ => 0 := by
      filter_upwards [hinv.eventually_nhds] with a ha
      rw [Filter.EventuallyEq.deriv_eq ha]; simp
    rw [Filter.EventuallyEq.deriv_eq hev]; simp
  have hy1 : deriv y 0 = -deriv x 0 := eq_neg_of_add_eq_zero_right (h1.symm.trans hd1)
  have hB_df : DifferentiableAt ℝ (fderiv ℝ μ) (e₀, e₀) :=
    (hμ.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hB_neg : fderiv ℝ (fun p : E × E => fderiv ℝ μ p (0, -deriv x 0)) (e₀, e₀) (deriv x 0, 0) =
      -fderiv ℝ (fun p : E × E => fderiv ℝ μ p (0, deriv x 0)) (e₀, e₀) (deriv x 0, 0) := by
    have hcl₁ := hB_df.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : E), -deriv x 0) (e₀, e₀))
    have hcl₂ := hB_df.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : E), deriv x 0) (e₀, e₀))
    simp only [hcl₁.fderiv, hcl₂.fderiv, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
    have hneg_pair : ((0 : E), -deriv x 0) = -((0 : E), deriv x 0) := by ext <;> simp
    rw [hneg_pair, map_neg]
  rw [hy1, hB_neg] at h2
  refine ⟨hy1, ?_⟩
  have hsum := h2.symm.trans hd2
  apply eq_add_of_sub_eq
  apply eq_neg_of_add_eq_zero_left
  calc deriv (deriv y) 0 - (2 : ℝ) •
          fderiv ℝ (fun p : E × E => fderiv ℝ μ p (0, deriv x 0)) (e₀, e₀) (deriv x 0, 0) +
          deriv (deriv x) 0
      = deriv (deriv x) 0 + deriv (deriv y) 0 + (2 : ℝ) •
          (-fderiv ℝ (fun p : E × E => fderiv ℝ μ p (0, deriv x 0)) (e₀, e₀) (deriv x 0, 0)) := by
        rw [smul_neg]; abel
    _ = 0 := hsum

end ChartHelpers

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (c₁ c₂ : ℝ → G) (hc₁ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c₁ 0)
    (hc₂ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c₂ 0) (h₁ : c₁ 0 = 1) (h₂ : c₂ 0 = 1) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun a => c₁ a * c₂ a * (c₁ a)⁻¹ * (c₂ a)⁻¹) 0 = 0 ∧
      (1 / 2 : ℝ) • deriv (deriv (fun a =>
          extChartAt 𝓘(ℝ, E) (1 : G) (c₁ a * c₂ a * (c₁ a)⁻¹ * (c₂ a)⁻¹))) 0 =
        mlieBracket 𝓘(ℝ, E)
          (mulInvariantVectorField (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c₁ 0 1 : GroupLieAlgebra 𝓘(ℝ, E) G))
          (mulInvariantVectorField (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c₂ 0 1 : GroupLieAlgebra 𝓘(ℝ, E) G))
          (1 : G) := by
  let φ := extChartAt 𝓘(ℝ, E) (1 : G)
  let e₀ : E := φ 1
  let μ : E × E → E := fun p => φ (φ.symm p.1 * φ.symm p.2)
  let B : E → E → E := fun u v =>
    fderiv ℝ (fun p : E × E => fderiv ℝ μ p (0, v)) (e₀, e₀) (u, 0)
  have hφ_open_src : IsOpen φ.source := isOpen_extChartAt_source (I := 𝓘(ℝ, E)) 1
  have hφ_open_tgt : IsOpen φ.target := isOpen_extChartAt_target (I := 𝓘(ℝ, E)) 1
  have he₀_tgt : e₀ ∈ φ.target := mem_extChartAt_target (I := 𝓘(ℝ, E)) 1
  have h1_src : (1 : G) ∈ φ.source := mem_extChartAt_source (I := 𝓘(ℝ, E)) 1
  have hφsymm_e₀ : φ.symm e₀ = 1 := φ.left_inv h1_src
  have hμ_cd : ContDiffAt ℝ ∞ μ (e₀, e₀) := by
    have hmul : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun p : G × G => p.1 * p.2) (φ.symm e₀, φ.symm e₀) := by
      rw [hφsymm_e₀]
      exact (contMDiff_mul (I := 𝓘(ℝ, E)) (n := ∞)).contMDiffAt
    have hmul1 : φ.symm e₀ * φ.symm e₀ = 1 := by rw [hφsymm_e₀, mul_one]
    have hφ1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ (φ.symm e₀ * φ.symm e₀) := by
      rw [hmul1]
      exact contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (x := (1 : G)) (n := ∞)
    have hsymm : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
        (fun p : E × E => (φ.symm p.1, φ.symm p.2)) (e₀, e₀) :=
      ((gp_contMDiffAt_extChartAt_symm (1 : G) he₀_tgt).comp (e₀, e₀) contMDiff_fst.contMDiffAt).prodMk
        ((gp_contMDiffAt_extChartAt_symm (1 : G) he₀_tgt).comp (e₀, e₀) contMDiff_snd.contMDiffAt)
    have hcm : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ μ (e₀, e₀) :=
      hφ1.comp (e₀, e₀) (hmul.comp (e₀, e₀) hsymm)
    have hcd := (contMDiffAt_iff.mp hcm).2
    have hrng : Set.range (𝓘(ℝ, E).prod 𝓘(ℝ, E)) = Set.univ := by ext p; simp
    rw [hrng] at hcd
    have hcd' : ContDiffWithinAt ℝ ∞ μ Set.univ (e₀, e₀) := by
      simpa [writtenInExtChartAt, chartAt_self_eq, Function.comp_def] using hcd
    exact contDiffWithinAt_univ.mp hcd'
  have hμ_l : (fun x => μ (x, e₀)) =ᶠ[nhds e₀] id := by
    filter_upwards [hφ_open_tgt.mem_nhds he₀_tgt] with x hx
    change φ (φ.symm x * φ.symm e₀) = x
    rw [hφsymm_e₀, mul_one, φ.right_inv hx]
  have hμ_r : (fun y => μ (e₀, y)) =ᶠ[nhds e₀] id := by
    filter_upwards [hφ_open_tgt.mem_nhds he₀_tgt] with y hy
    change φ (φ.symm e₀ * φ.symm y) = y
    rw [hφsymm_e₀, one_mul, φ.right_inv hy]
  have hB_df : DifferentiableAt ℝ (fderiv ℝ μ) (e₀, e₀) :=
    (hμ_cd.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hB_lin_l : ∀ u₁ u₂ v : E, B (u₁ + u₂) v = B u₁ v + B u₂ v := by
    intro u₁ u₂ v
    have hadd : (u₁ + u₂, (0 : E)) = (u₁, (0 : E)) + (u₂, (0 : E)) := by ext <;> simp
    dsimp [B]; rw [hadd, map_add]
  have hB_lin_r : ∀ u v₁ v₂ : E, B u (v₁ + v₂) = B u v₁ + B u v₂ := by
    intro u v₁ v₂
    have hadd : ((0 : E), v₁ + v₂) = ((0 : E), v₁) + ((0 : E), v₂) := by ext <;> simp
    have hcl₁ := hB_df.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : E), v₁ + v₂) (e₀, e₀))
    have hcl_v₁ := hB_df.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : E), v₁) (e₀, e₀))
    have hcl_v₂ := hB_df.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : E), v₂) (e₀, e₀))
    dsimp [B]
    simp only [hcl₁.fderiv, hcl_v₁.fderiv, hcl_v₂.fderiv, ContinuousLinearMap.comp_zero,
      zero_add, ContinuousLinearMap.flip_apply]
    rw [hadd, map_add]
  have hB_neg_r : ∀ u v : E, B u (-v) = -B u v := by
    intro u v
    have heq0 : B u (v + -v) = B u 0 := by simp
    rw [hB_lin_r] at heq0
    have hz : B u 0 = 0 := by
      have hcl := hB_df.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : E), (0 : E)) (e₀, e₀))
      dsimp [B]
      have h0 : ((0 : E), (0 : E)) = (0 : E × E) := rfl
      rw [hcl.fderiv, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
        h0, map_zero]
    rw [hz] at heq0
    exact eq_neg_of_add_eq_zero_right heq0
  let γ₁ : ℝ → E := fun a => φ (c₁ a)
  let γ₂ : ℝ → E := fun a => φ (c₂ a)
  let δ₁ : ℝ → E := fun a => φ ((c₁ a)⁻¹)
  let δ₂ : ℝ → E := fun a => φ ((c₂ a)⁻¹)
  let p₁₂ : ℝ → E := fun a => φ (c₁ a * c₂ a)
  let p₁₂₃ : ℝ → E := fun a => φ (c₁ a * c₂ a * (c₁ a)⁻¹)
  let q : ℝ → E := fun a => φ (c₁ a * c₂ a * (c₁ a)⁻¹ * (c₂ a)⁻¹)
  have hφ1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ 1 :=
    contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (x := (1 : G)) (n := ∞)
  have hγ₁_cd : ContDiffAt ℝ ∞ γ₁ 0 :=
    contMDiffAt_iff_contDiffAt.mp
      ((by rw [h₁]; exact hφ1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ (c₁ 0)).comp 0 hc₁)
  have hγ₂_cd : ContDiffAt ℝ ∞ γ₂ 0 :=
    contMDiffAt_iff_contDiffAt.mp
      ((by rw [h₂]; exact hφ1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ (c₂ 0)).comp 0 hc₂)
  have hc₁_inv : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun a => (c₁ a)⁻¹) 0 := hc₁.inv
  have hc₂_inv : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun a => (c₂ a)⁻¹) 0 := hc₂.inv
  have hδ₁_cd : ContDiffAt ℝ ∞ δ₁ 0 :=
    contMDiffAt_iff_contDiffAt.mp
      ((by rw [h₁, inv_one]; exact hφ1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ ((c₁ 0)⁻¹)).comp 0 hc₁_inv)
  have hδ₂_cd : ContDiffAt ℝ ∞ δ₂ 0 :=
    contMDiffAt_iff_contDiffAt.mp
      ((by rw [h₂, inv_one]; exact hφ1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ ((c₂ 0)⁻¹)).comp 0 hc₂_inv)
  have hc₁₂ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun a => c₁ a * c₂ a) 0 := hc₁.mul hc₂
  have hc₁₂₃ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun a => c₁ a * c₂ a * (c₁ a)⁻¹) 0 :=
    hc₁₂.mul hc₁_inv
  have hq_cmd : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun a => c₁ a * c₂ a * (c₁ a)⁻¹ * (c₂ a)⁻¹) 0 :=
    hc₁₂₃.mul hc₂_inv
  have hp₁₂_cd : ContDiffAt ℝ ∞ p₁₂ 0 :=
    contMDiffAt_iff_contDiffAt.mp
      ((by rw [h₁, h₂, mul_one]; exact hφ1 :
        ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ (c₁ 0 * c₂ 0)).comp 0 hc₁₂)
  have hp₁₂₃_cd : ContDiffAt ℝ ∞ p₁₂₃ 0 :=
    contMDiffAt_iff_contDiffAt.mp
      ((by simp [h₁, h₂]; exact hφ1 :
        ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ (c₁ 0 * c₂ 0 * (c₁ 0)⁻¹)).comp 0 hc₁₂₃)
  have hev_mem : ∀ (c : ℝ → G), ContinuousAt c 0 → c 0 = 1 → ∀ᶠ a in nhds 0, c a ∈ φ.source :=
    fun c hc hc0 => hc.eventually (by rw [hc0]; exact hφ_open_src.mem_nhds h1_src)
  have hc₁_mem := hev_mem c₁ hc₁.continuousAt h₁
  have hc₂_mem := hev_mem c₂ hc₂.continuousAt h₂
  have hc₁i_mem := hev_mem _ hc₁_inv.continuousAt (by simp [h₁])
  have hc₂i_mem := hev_mem _ hc₂_inv.continuousAt (by simp [h₂])
  have hp₁₂_mem := hev_mem _ hc₁₂.continuousAt (by simp [h₁, h₂])
  have hp₁₂₃_mem := hev_mem _ hc₁₂₃.continuousAt (by simp [h₁, h₂])
  have hp₁₂_ev : p₁₂ =ᶠ[nhds 0] (fun a => μ (γ₁ a, γ₂ a)) := by
    filter_upwards [hc₁_mem, hc₂_mem] with a ha₁ ha₂
    change φ (c₁ a * c₂ a) = φ (φ.symm (φ (c₁ a)) * φ.symm (φ (c₂ a)))
    rw [φ.left_inv ha₁, φ.left_inv ha₂]
  have hp₁₂₃_ev : p₁₂₃ =ᶠ[nhds 0] (fun a => μ (p₁₂ a, δ₁ a)) := by
    filter_upwards [hp₁₂_mem, hc₁i_mem] with a ha₁ ha₂
    change φ (c₁ a * c₂ a * (c₁ a)⁻¹) = φ (φ.symm (φ (c₁ a * c₂ a)) * φ.symm (φ (c₁ a)⁻¹))
    rw [φ.left_inv ha₁, φ.left_inv ha₂]
  have hq_ev : q =ᶠ[nhds 0] (fun a => μ (p₁₂₃ a, δ₂ a)) := by
    filter_upwards [hp₁₂₃_mem, hc₂i_mem] with a ha₁ ha₂
    change φ (c₁ a * c₂ a * (c₁ a)⁻¹ * (c₂ a)⁻¹) =
      φ (φ.symm (φ (c₁ a * c₂ a * (c₁ a)⁻¹)) * φ.symm (φ (c₂ a)⁻¹))
    rw [φ.left_inv ha₁, φ.left_inv ha₂]
  have hinv₁_ev : (fun a => μ (γ₁ a, δ₁ a)) =ᶠ[nhds 0] fun _ => e₀ := by
    filter_upwards [hc₁_mem, hc₁i_mem] with a ha₁ ha₂
    change φ (φ.symm (φ (c₁ a)) * φ.symm (φ (c₁ a)⁻¹)) = φ 1
    rw [φ.left_inv ha₁, φ.left_inv ha₂, mul_inv_cancel]
  have hinv₂_ev : (fun a => μ (γ₂ a, δ₂ a)) =ᶠ[nhds 0] fun _ => e₀ := by
    filter_upwards [hc₂_mem, hc₂i_mem] with a ha₁ ha₂
    change φ (φ.symm (φ (c₂ a)) * φ.symm (φ (c₂ a)⁻¹)) = φ 1
    rw [φ.left_inv ha₁, φ.left_inv ha₂, mul_inv_cancel]
  have hγ₁0 : γ₁ 0 = e₀ := by simp [γ₁, h₁, e₀]
  have hγ₂0 : γ₂ 0 = e₀ := by simp [γ₂, h₂, e₀]
  have hδ₁0 : δ₁ 0 = e₀ := by simp [δ₁, h₁, e₀]
  have hδ₂0 : δ₂ 0 = e₀ := by simp [δ₂, h₂, e₀]
  have hp₁₂0 : p₁₂ 0 = e₀ := by simp [p₁₂, h₁, h₂, e₀]
  have hp₁₂₃0 : p₁₂₃ 0 = e₀ := by simp [p₁₂₃, h₁, h₂, e₀]
  let X : E := deriv γ₁ 0
  let Y : E := deriv γ₂ 0
  obtain ⟨hδ₁', hδ₁''⟩ := deriv_twice_inv_chart μ e₀ hμ_cd hμ_l hμ_r γ₁ δ₁ hγ₁_cd hδ₁_cd hγ₁0 hδ₁0 hinv₁_ev
  obtain ⟨hδ₂', hδ₂''⟩ := deriv_twice_inv_chart μ e₀ hμ_cd hμ_l hμ_r γ₂ δ₂ hγ₂_cd hδ₂_cd hγ₂0 hδ₂0 hinv₂_ev
  obtain ⟨hp₁₂', hp₁₂''⟩ := deriv_twice_comp_prod μ e₀ hμ_cd hμ_l hμ_r γ₁ γ₂ hγ₁_cd hγ₂_cd hγ₁0 hγ₂0
  have hp₁₂'_eq : deriv p₁₂ 0 = X + Y := by
    rw [Filter.EventuallyEq.deriv_eq hp₁₂_ev]; exact hp₁₂'
  have hp₁₂''_eq : deriv (deriv p₁₂) 0 = deriv (deriv γ₁) 0 + deriv (deriv γ₂) 0 + (2 : ℝ) • B X Y := by
    have hev : deriv p₁₂ =ᶠ[nhds 0] deriv (fun a => μ (γ₁ a, γ₂ a)) := by
      filter_upwards [hp₁₂_ev.eventually_nhds] with a ha
      exact Filter.EventuallyEq.deriv_eq ha
    rw [Filter.EventuallyEq.deriv_eq hev]; exact hp₁₂''
  obtain ⟨hp₁₂₃', hp₁₂₃''⟩ := deriv_twice_comp_prod μ e₀ hμ_cd hμ_l hμ_r p₁₂ δ₁ hp₁₂_cd hδ₁_cd hp₁₂0 hδ₁0
  have hp₁₂₃'_eq : deriv p₁₂₃ 0 = Y := by
    rw [Filter.EventuallyEq.deriv_eq hp₁₂₃_ev, hp₁₂₃', hp₁₂'_eq, hδ₁']
    abel
  have hp₁₂₃''_eq : deriv (deriv p₁₂₃) 0 =
      deriv (deriv γ₂) 0 + (2 : ℝ) • B X Y - (2 : ℝ) • B Y X := by
    have hev : deriv p₁₂₃ =ᶠ[nhds 0] deriv (fun a => μ (p₁₂ a, δ₁ a)) := by
      filter_upwards [hp₁₂₃_ev.eventually_nhds] with a ha
      exact Filter.EventuallyEq.deriv_eq ha
    rw [Filter.EventuallyEq.deriv_eq hev, hp₁₂₃'', hp₁₂''_eq, hδ₁'', hp₁₂'_eq, hδ₁']
    change deriv (deriv γ₁) 0 + deriv (deriv γ₂) 0 + (2 : ℝ) • B X Y +
        (-deriv (deriv γ₁) 0 + (2 : ℝ) • B X X) + (2 : ℝ) • B (X + Y) (-X) = _
    rw [hB_neg_r, hB_lin_l, smul_neg, smul_add]
    abel
  obtain ⟨hq', hq''⟩ := deriv_twice_comp_prod μ e₀ hμ_cd hμ_l hμ_r p₁₂₃ δ₂ hp₁₂₃_cd hδ₂_cd hp₁₂₃0 hδ₂0
  have hq'_eq : deriv q 0 = 0 := by
    rw [Filter.EventuallyEq.deriv_eq hq_ev, hq', hp₁₂₃'_eq, hδ₂']
    abel
  have hq''_eq : deriv (deriv q) 0 = (2 : ℝ) • (B X Y - B Y X) := by
    have hev : deriv q =ᶠ[nhds 0] deriv (fun a => μ (p₁₂₃ a, δ₂ a)) := by
      filter_upwards [hq_ev.eventually_nhds] with a ha
      exact Filter.EventuallyEq.deriv_eq ha
    rw [Filter.EventuallyEq.deriv_eq hev, hq'', hp₁₂₃''_eq, hδ₂'', hp₁₂₃'_eq, hδ₂']
    change deriv (deriv γ₂) 0 + (2 : ℝ) • B X Y - (2 : ℝ) • B Y X +
        (-deriv (deriv γ₂) 0 + (2 : ℝ) • B Y Y) + (2 : ℝ) • B Y (-Y) = _
    rw [hB_neg_r, smul_neg, smul_sub]
    abel
  have hc₁_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c₁ 0 :=
    (hc₁.of_le (by simp)).mdifferentiableAt one_ne_zero
  have hc₂_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c₂ 0 :=
    (hc₂.of_le (by simp)).mdifferentiableAt one_ne_zero
  have hq_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun a => c₁ a * c₂ a * (c₁ a)⁻¹ * (c₂ a)⁻¹) 0 :=
    (hq_cmd.of_le (by simp)).mdifferentiableAt one_ne_zero
  have hq_c0 : c₁ 0 * c₂ 0 * (c₁ 0)⁻¹ * (c₂ 0)⁻¹ = 1 := by simp [h₁, h₂]
  have hmf_q : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun a => c₁ a * c₂ a * (c₁ a)⁻¹ * (c₂ a)⁻¹) 0 = 0 := by
    refine ContinuousLinearMap.ext fun t => ?_
    rw [gp_mfderiv_curve_eq_fderiv _ hq_md hq_c0 t]
    let t' : ℝ := t
    change fderiv ℝ q 0 t' = 0
    have hsm : t' = t' • (1 : ℝ) := by simp
    rw [hsm, map_smul, show fderiv ℝ q 0 1 = deriv q 0 from rfl, hq'_eq, smul_zero]
  have hX_eq : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c₁ 0 1 : GroupLieAlgebra 𝓘(ℝ, E) G) = X :=
    gp_mfderiv_curve_eq_fderiv c₁ hc₁_md h₁ 1
  have hY_eq : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c₂ 0 1 : GroupLieAlgebra 𝓘(ℝ, E) G) = Y :=
    gp_mfderiv_curve_eq_fderiv c₂ hc₂_md h₂ 1
  have hrange_E : Set.range (𝓘(ℝ, E)) = Set.univ := by ext x; simp
  have hVc_ev : ∀ v : GroupLieAlgebra 𝓘(ℝ, E) G,
      mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (mulInvariantVectorField v) (Set.range 𝓘(ℝ, E)) =ᶠ[nhds e₀]
        (fun x => fderiv ℝ μ (x, e₀) (0, (v : E))) := by
    intro v
    have hμ2 : ContDiffAt ℝ 2 μ (e₀, e₀) := hμ_cd.of_le (by decide)
    have hμ_df_ev : ∀ᶠ p in nhds (e₀, e₀), DifferentiableAt ℝ μ p :=
      (hμ2.eventually (by decide)).mono fun _ hp => hp.differentiableAt (by decide)
    have hev_df : ∀ᶠ x in nhds e₀, DifferentiableAt ℝ μ (x, e₀) :=
      (continuousAt_id.prodMk continuousAt_const).eventually hμ_df_ev
    filter_upwards [hφ_open_tgt.mem_nhds he₀_tgt, hev_df] with x hx hx_df
    rw [hrange_E, mpullbackWithin_univ, mpullback_apply,
      gp_mfderiv_extChartAt_symm_inverse (1 : G) hx]
    have hml_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => φ.symm x * h) 1 :=
      (((contMDiff_mul_left (I := 𝓘(ℝ, E)) (n := ∞) (a := φ.symm x)).contMDiffAt).of_le
        (by simp)).mdifferentiableAt one_ne_zero
    have hxs_chart : φ.symm x ∈ (chartAt E (1 : G)).source := by
      rw [← extChartAt_source (I := 𝓘(ℝ, E)) (1 : G)]
      exact φ.map_target hx
    have hφ_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm x) :=
      (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (x := (1 : G)) (n := 1) hxs_chart).mdifferentiableAt one_ne_zero
    have hsymm_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm e₀ :=
      ((gp_contMDiffAt_extChartAt_symm (1 : G) he₀_tgt).of_le (by simp)).mdifferentiableAt one_ne_zero
    have hinv_apply : (mulInvariantVectorField (I := 𝓘(ℝ, E)) v (φ.symm x)) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => φ.symm x * h) 1 v := rfl
    rw [hinv_apply]
    have hcomp1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => φ (φ.symm x * h)) 1 =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm x * 1)).comp
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => φ.symm x * h) 1) :=
      mfderiv_comp 1 (by simpa using hφ_md) hml_md
    rw [mul_one] at hcomp1
    have hcomp1_v : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm x))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => φ.symm x * h) 1 v) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => φ (φ.symm x * h)) 1 v :=
      (congrArg (fun L => L v) hcomp1).symm
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm x))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => φ.symm x * h) 1 v) = _
    rw [hcomp1_v]
    have hφ_md' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm x * 1) := by simpa using hφ_md
    have hcomp2_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => φ (φ.symm x * h)) 1 :=
      hφ_md'.comp 1 hml_md
    have hcomp2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : E => μ (x, y)) e₀ =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => φ (φ.symm x * h)) (φ.symm e₀)).comp
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm e₀) :=
      mfderiv_comp e₀ (by simpa [hφsymm_e₀] using hcomp2_md) hsymm_md
    have hcomp2_v : ∀ w : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => φ (φ.symm x * h)) 1 w =
        fderiv ℝ (fun y : E => μ (x, y)) e₀ w := fun w => by
      have he1 : fderiv ℝ (fun y : E => μ (x, y)) e₀ w =
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => φ (φ.symm x * h)) (φ.symm e₀))
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm e₀ w) := by
        rw [← mfderiv_eq_fderiv]
        exact congrArg (fun L => L (w : TangentSpace 𝓘(ℝ, E) e₀)) hcomp2
      have hsym : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm e₀ w = w :=
        gp_mfderiv_extChartAt_symm_self (1 : G) w
      have he2 := congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => φ (φ.symm x * h)) (φ.symm e₀)) hsym
      have he3 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => φ (φ.symm x * h)) (φ.symm e₀)) w =
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => φ (φ.symm x * h)) 1) w := by
        rw [hφsymm_e₀]
      exact (he1.trans he2 |>.trans he3).symm
    have hstep2 : ∀ w : E, fderiv ℝ (fun y : E => μ (x, y)) e₀ w = fderiv ℝ μ (x, e₀) (0, w) := fun w => by
      have hchain := hx_df.hasFDerivAt.comp (f := fun y : E => (x, y)) e₀
        ((hasFDerivAt_const x e₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) e₀))
      have hcf := congrArg (fun L : E →L[ℝ] E => L w) hchain.fderiv
      change fderiv ℝ (fun y : E => μ (x, y)) e₀ w = _ at hcf
      simpa [ContinuousLinearMap.coe_comp] using hcf
    exact (hcomp2_v v).trans (hstep2 v)
  have hVc_e₀ : ∀ v : GroupLieAlgebra 𝓘(ℝ, E) G,
      mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (mulInvariantVectorField v) (Set.range 𝓘(ℝ, E)) e₀ = (v : E) := by
    intro v
    rw [(hVc_ev v).self_of_nhds]
    have hstep : ∀ w : E, fderiv ℝ μ (e₀, e₀) (0, w) = w := fun w => by
      have hdμ : DifferentiableAt ℝ μ (e₀, e₀) := (hμ_cd.of_le (by simp)).differentiableAt one_ne_zero
      have hc := hdμ.hasFDerivAt.comp (f := fun z : E => (e₀, z)) e₀
        ((hasFDerivAt_const e₀ e₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) e₀))
      have hfr : fderiv ℝ (fun z => μ (e₀, z)) e₀ = ContinuousLinearMap.id ℝ E := by
        rw [Filter.EventuallyEq.fderiv_eq hμ_r]; exact fderiv_fun_id
      have heq := hc.fderiv
      change fderiv ℝ (fun z => μ (e₀, z)) e₀ = _ at heq
      have heqv := congrArg (fun L : E →L[ℝ] E => L w) heq
      rw [hfr] at heqv
      simpa [ContinuousLinearMap.coe_comp] using heqv.symm
    exact hstep v
  have hVc_fderiv : ∀ u : E, ∀ v : GroupLieAlgebra 𝓘(ℝ, E) G,
      fderiv ℝ (mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (mulInvariantVectorField v)
        (Set.range 𝓘(ℝ, E))) e₀ u = B u (v : E) := by
    intro u v
    rw [Filter.EventuallyEq.fderiv_eq (hVc_ev v)]
    have hstep : ∀ w : E, fderiv ℝ (fun x : E => fderiv ℝ μ (x, e₀) (0, w)) e₀ u = B u w := fun w => by
      have hcl := hB_df.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : E), w) (e₀, e₀))
      have h1 := hcl.comp (f := fun x : E => (x, e₀)) e₀
        ((hasFDerivAt_id (𝕜 := ℝ) e₀).prodMk (hasFDerivAt_const e₀ e₀))
      have hder := h1.fderiv
      change fderiv ℝ (fun x => fderiv ℝ μ (x, e₀) (0, w)) e₀ = _ at hder
      have heq := congrArg (fun L : E →L[ℝ] E => L u) hder
      dsimp [B] at heq ⊢
      rw [hcl.fderiv]
      simpa [ContinuousLinearMap.coe_comp] using heq
    exact hstep v
  refine ⟨hmf_q, ?_⟩
  rw [show (fun a => extChartAt 𝓘(ℝ, E) (1 : G) (c₁ a * c₂ a * (c₁ a)⁻¹ * (c₂ a)⁻¹)) = q from rfl,
    hq''_eq, ← smul_assoc, smul_eq_mul, one_div, inv_mul_cancel₀ two_ne_zero, one_smul]
  let X_lie : GroupLieAlgebra 𝓘(ℝ, E) G := X
  let Y_lie : GroupLieAlgebra 𝓘(ℝ, E) G := Y
  rw [show (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c₁ 0 1 : GroupLieAlgebra 𝓘(ℝ, E) G) = X_lie from hX_eq,
    show (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c₂ 0 1 : GroupLieAlgebra 𝓘(ℝ, E) G) = Y_lie from hY_eq]
  change _ = mlieBracketWithin 𝓘(ℝ, E)
    (mulInvariantVectorField (I := 𝓘(ℝ, E)) X_lie)
    (mulInvariantVectorField (I := 𝓘(ℝ, E)) Y_lie) Set.univ (1 : G)
  rw [mlieBracketWithin_apply]
  have hφ_inv_eq : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (1 : G)) (1 : G)).inverse =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (1 : G)).symm
        (extChartAt 𝓘(ℝ, E) (1 : G) (1 : G)) := by
    have hd1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ 1 :=
      (contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (x := (1 : G)) (n := 1)).mdifferentiableAt one_ne_zero
    have hd2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ 1) :=
      ((gp_contMDiffAt_extChartAt_symm (1 : G) he₀_tgt).of_le (by simp)).mdifferentiableAt one_ne_zero
    have hR : φ ∘ φ.symm =ᶠ[nhds (φ 1)] id := by
      filter_upwards [hφ_open_tgt.mem_nhds he₀_tgt] with y hy; exact φ.right_inv hy
    have hL : φ.symm ∘ φ =ᶠ[nhds (1 : G)] id := by
      filter_upwards [hφ_open_src.mem_nhds h1_src] with g hg; exact φ.left_inv hg
    have hc1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ ∘ φ.symm) (φ 1) =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm (φ 1))).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ 1)) :=
      mfderiv_comp (φ 1) (by rw [φ.left_inv h1_src]; exact hd1) hd2
    have hc2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.symm ∘ φ) 1 =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ 1)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ 1) :=
      mfderiv_comp 1 hd2 hd1
    have hid1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ ∘ φ.symm) (φ 1) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (φ 1)) := by
      rw [Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) hR, mfderiv_id]
    have hid2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.symm ∘ φ) 1 =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (1 : G)) := by
      rw [Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) hL, mfderiv_id]
    rw [hid1, φ.left_inv h1_src] at hc1
    rw [hid2] at hc2
    exact ContinuousLinearMap.inverse_eq hc1.symm hc2.symm
  change B X Y - B Y X =
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (1 : G)) (1 : G)).inverse _
  rw [hφ_inv_eq]
  refine Eq.trans ?_ (gp_mfderiv_extChartAt_symm_self (1 : G) _).symm
  rw [show ((extChartAt 𝓘(ℝ, E) (1 : G)).symm ⁻¹' Set.univ ∩ Set.range (𝓘(ℝ, E))) = Set.univ by simp]
  change B X Y - B Y X = lieBracketWithin ℝ
    (fun x : E => (mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (mulInvariantVectorField X_lie) (Set.range 𝓘(ℝ, E)) x : E))
    (fun x : E => (mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (mulInvariantVectorField Y_lie) (Set.range 𝓘(ℝ, E)) x : E))
    Set.univ e₀
  dsimp [lieBracketWithin]
  let Vx : E → E := fun x =>
    mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (mulInvariantVectorField X_lie) (Set.range 𝓘(ℝ, E)) x
  let Vy : E → E := fun x =>
    mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (mulInvariantVectorField Y_lie) (Set.range 𝓘(ℝ, E)) x
  change B X Y - B Y X =
    (fderivWithin ℝ Vy Set.univ e₀) (Vx e₀) - (fderivWithin ℝ Vx Set.univ e₀) (Vy e₀)
  rw [fderivWithin_univ, fderivWithin_univ]
  change B X Y - B Y X =
    (fderiv ℝ (mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (mulInvariantVectorField Y_lie)
      (Set.range 𝓘(ℝ, E))) e₀)
      (mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (mulInvariantVectorField X_lie)
        (Set.range 𝓘(ℝ, E)) e₀) -
    (fderiv ℝ (mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (mulInvariantVectorField X_lie)
      (Set.range 𝓘(ℝ, E))) e₀)
      (mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (mulInvariantVectorField Y_lie)
        (Set.range 𝓘(ℝ, E)) e₀)
  rw [hVc_e₀ X_lie, hVc_e₀ Y_lie, hVc_fderiv X Y_lie, hVc_fderiv Y X_lie]
