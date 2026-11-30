-- Prove2me | solution 1 for LeblSCV.CR.complexification_real
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T10:10:42.196868+00:00
-- url     : https://prove2.me/submissions/bc405513-31a3-4697-a5c6-839c030917e7

import Mathlib
import Definitions.hex_c6.hex_38.Def_LeblSCV_CR_IsRealAnalyticOn
import Definitions.hex_92.hex_a1.Def_LeblSCV_CR_realEmbed
import Theorems.hex_64.hex_6a.Thm_LeblSCV_CR_eqOn_of_eqOn_real
import Theorems.hex_71.hex_da.Thm_LeblSCV_CR_complexification_local

set_option autoImplicit false

open scoped Topology

namespace LeblSCV.CR.Cx313

lemma dist_realEmbed {n : ℕ} (x y : Fin n → ℝ) :
    dist (LeblSCV.CR.realEmbed x) (LeblSCV.CR.realEmbed y) = dist x y := by
  simp only [dist_pi_def, LeblSCV.CR.realEmbed, Complex.isometry_ofReal.nndist_eq]

lemma dist_conj {n : ℕ} (z : Fin n → ℂ) (x : Fin n → ℝ) :
    dist (fun k => (starRingEnd ℂ) (z k)) (LeblSCV.CR.realEmbed x) =
      dist z (LeblSCV.CR.realEmbed x) := by
  simp only [dist_pi_def]
  congr 1
  refine Finset.sup_congr rfl (fun k _ => ?_)
  apply NNReal.eq
  simp only [coe_nndist, LeblSCV.CR.realEmbed, Complex.dist_eq]
  have : (starRingEnd ℂ) (z k) - (x k : ℂ) = (starRingEnd ℂ) (z k - x k) := by simp
  rw [this, Complex.norm_conj]

/-- the local data at a point of `U`. -/
lemma local_data {n : ℕ} (U : Set (Fin n → ℝ)) (hU : IsOpen U) (f : (Fin n → ℝ) → ℂ)
    (hf : LeblSCV.CR.IsRealAnalyticOn U f) (x : Fin n → ℝ) (hx : x ∈ U) :
    ∃ r > 0, ∃ F : (Fin n → ℂ) → ℂ,
      AnalyticOnNhd ℂ F (Metric.ball (LeblSCV.CR.realEmbed x) r) ∧
      Metric.ball x r ⊆ U ∧
      ∀ y : Fin n → ℝ, dist y x < r → F (LeblSCV.CR.realEmbed y) = f y := by
  obtain ⟨V, F, hVo, -, hxV, hF, hFR⟩ := LeblSCV.CR.complexification_local f x (hf.2 x hx)
  obtain ⟨r₁, hr₁, hr₁V⟩ := Metric.isOpen_iff.mp hVo _ hxV
  obtain ⟨r₂, hr₂, hr₂U⟩ := Metric.isOpen_iff.mp hU x hx
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, F, ?_, ?_, ?_⟩
  · exact fun z hz => hF z (hr₁V (Metric.ball_subset_ball (min_le_left _ _) hz))
  · exact (Metric.ball_subset_ball (min_le_right _ _)).trans hr₂U
  · intro y hy
    apply hFR
    apply hr₁V
    show dist (LeblSCV.CR.realEmbed y) (LeblSCV.CR.realEmbed x) < r₁
    rw [dist_realEmbed]; exact lt_of_lt_of_le hy (min_le_left _ _)

end LeblSCV.CR.Cx313

open LeblSCV.CR LeblSCV.CR.Cx313 in
theorem solution {n : ℕ} (U : Set (Fin n → ℝ)) (hU : IsOpen U)
    (hUc : IsConnected U) (f : (Fin n → ℝ) → ℂ) (hf : IsRealAnalyticOn U f) :
    ∃ V : Set (Fin n → ℂ), IsOpen V ∧ IsConnected V ∧ realEmbed '' U ⊆ V ∧
      ∃ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F V ∧ (∀ x ∈ U, F (realEmbed x) = f x) ∧
        ∀ G : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ G V → (∀ x ∈ U, G (realEmbed x) = f x) →
          Set.EqOn G F V := by
  classical
  have hloc := fun x (hx : x ∈ U) => local_data U hU f hf x hx
  choose r hr Fx hFx hrU hFxR using hloc
  -- the balls
  let B : U → Set (Fin n → ℂ) := fun x => Metric.ball (realEmbed x.1) (r x.1 x.2)
  set V : Set (Fin n → ℂ) := ⋃ x : U, B x with hV
  have hVo : IsOpen V := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hBV : ∀ x : U, B x ⊆ V := fun x => Set.subset_iUnion B x
  have hcenter : ∀ x : U, realEmbed x.1 ∈ B x := fun x => Metric.mem_ball_self (hr x.1 x.2)
  -- real points of the balls lie in `U`
  have hBreal : ∀ (x : U) (y : Fin n → ℝ), realEmbed y ∈ B x → dist y x.1 < r x.1 x.2 := by
    intro x y hy
    have : dist (realEmbed y) (realEmbed x.1) < r x.1 x.2 := hy
    rwa [dist_realEmbed] at this
  -- agreement on overlaps
  have hagree : ∀ (x y : U), Set.EqOn (Fx x.1 x.2) (Fx y.1 y.2) (B x ∩ B y) := by
    intro x y
    by_cases hne : (B x ∩ B y).Nonempty
    · obtain ⟨z, hzx, hzy⟩ := hne
      have hconv : Convex ℝ (B x ∩ B y) := (convex_ball _ _).inter (convex_ball _ _)
      -- the real part of `z` lies in both balls
      let w : Fin n → ℝ := fun k => (z k).re
      have hw : realEmbed w = (1/2 : ℝ) • z + (1/2 : ℝ) • (fun k => (starRingEnd ℂ) (z k)) := by
        ext k; apply Complex.ext <;> simp [realEmbed, w] <;> ring
      have hzc : ∀ c : U, z ∈ B c → (fun k => (starRingEnd ℂ) (z k)) ∈ B c := by
        intro c hc
        show dist _ _ < _
        rw [dist_conj]; exact hc
      have hwB : realEmbed w ∈ B x ∩ B y := by
        rw [hw]
        exact hconv ⟨hzx, hzy⟩ ⟨hzc x hzx, hzc y hzy⟩ (by norm_num) (by norm_num) (by norm_num)
      refine LeblSCV.CR.eqOn_of_eqOn_real (B x ∩ B y)
        (Metric.isOpen_ball.inter Metric.isOpen_ball)
        ⟨⟨_, hwB⟩, hconv.isPreconnected⟩ ⟨_, hwB, w, rfl⟩ _ _
        (fun z hz => (hFx x.1 x.2 z hz.1).differentiableAt.differentiableWithinAt)
        (fun z hz => (hFx y.1 y.2 z hz.2).differentiableAt.differentiableWithinAt) ?_
      rintro _ ⟨⟨h1, h2⟩, v, rfl⟩
      rw [hFxR x.1 x.2 v (hBreal x v h1), hFxR y.1 y.2 v (hBreal y v h2)]
    · intro z hz; exact absurd ⟨z, hz⟩ hne
  -- the glued function
  have hcover : ∀ z ∈ V, ∃ x : U, z ∈ B x := fun z hz => Set.mem_iUnion.mp hz
  let F : (Fin n → ℂ) → ℂ := fun z =>
    if h : z ∈ V then Fx (Classical.choose (hcover z h)).1 (Classical.choose (hcover z h)).2 z
    else 0
  have hFeq : ∀ (x : U), Set.EqOn F (Fx x.1 x.2) (B x) := by
    intro x z hz
    have hzV : z ∈ V := hBV x hz
    simp only [F, dif_pos hzV]
    exact hagree _ x ⟨Classical.choose_spec (hcover z hzV), hz⟩
  have hFd : DifferentiableOn ℂ F V := by
    intro z hz
    obtain ⟨x, hx⟩ := hcover z hz
    have h1 : F =ᶠ[𝓝 z] Fx x.1 x.2 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with w hw using hFeq x hw
    exact (h1.differentiableAt_iff.mpr (hFx x.1 x.2 z hx).differentiableAt).differentiableWithinAt
  -- real points of `V` are exactly the image of `U`
  have hVreal : V ∩ Set.range realEmbed ⊆ realEmbed '' U := by
    rintro _ ⟨hz, y, rfl⟩
    obtain ⟨x, hx⟩ := hcover _ hz
    exact ⟨y, hrU x.1 x.2 (hBreal x y hx), rfl⟩
  have hUV : realEmbed '' U ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact hBV ⟨x, hx⟩ (hcenter ⟨x, hx⟩)
  have hFR : ∀ x ∈ U, F (realEmbed x) = f x := by
    intro x hx
    rw [hFeq ⟨x, hx⟩ (hcenter ⟨x, hx⟩)]
    exact hFxR x hx x (by simpa using hr x hx)
  -- connectedness
  obtain ⟨x₀, hx₀⟩ := hUc.nonempty
  have hSc : IsPreconnected (realEmbed '' U) := by
    refine hUc.isPreconnected.image _ ?_
    exact (continuous_pi fun k => Complex.continuous_ofReal.comp (continuous_apply k)).continuousOn
  have hVc : IsConnected V := by
    refine ⟨⟨realEmbed x₀, hUV ⟨x₀, hx₀, rfl⟩⟩, ?_⟩
    refine isPreconnected_of_forall (realEmbed x₀) (fun z hz => ?_)
    obtain ⟨x, hx⟩ := hcover z hz
    refine ⟨realEmbed '' U ∪ B x, Set.union_subset hUV (hBV x), Or.inl ⟨x₀, hx₀, rfl⟩,
      Or.inr hx, ?_⟩
    exact hSc.union (realEmbed x.1) ⟨x.1, x.2, rfl⟩ (hcenter x) (convex_ball _ _).isPreconnected
  refine ⟨V, hVo, hVc, hUV, F, hFd, hFR, ?_⟩
  intro G hG hGR
  refine LeblSCV.CR.eqOn_of_eqOn_real V hVo hVc ⟨realEmbed x₀, hUV ⟨x₀, hx₀, rfl⟩, x₀, rfl⟩
    G F hG hFd ?_
  intro z hz
  obtain ⟨x, hx, rfl⟩ := hVreal hz
  rw [hGR x hx, hFR x hx]
