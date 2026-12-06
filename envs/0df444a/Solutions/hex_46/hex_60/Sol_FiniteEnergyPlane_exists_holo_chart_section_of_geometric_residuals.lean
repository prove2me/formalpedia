-- Prove2me | solution 1 for FiniteEnergyPlane.exists_holo_chart_section_of_geometric_residuals
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T23:38:34.547606+00:00
-- url     : https://prove2.me/submissions/79efa505-90aa-41d5-bc85-e599e03539cd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
import Theorems.hex_78.hex_1d.Thm_FiniteEnergyPlane_contDiffOn_closedBall_of_totallyReal_boundary
import Theorems.hex_f2.hex_1e.Thm_FiniteEnergyPlane_exists_norm_le_sobolevNorm_closedBall
import Theorems.hex_c8.hex_dc.Thm_FiniteEnergyPlane_exists_limit_contDiffOn_one_closedBall_of_geometric
import Theorems.hex_75.hex_46.Thm_FiniteEnergyPlane_contDiffOn_closedBall_of_contDiffOn_comp_graph
import Theorems.hex_5a.hex_b8.Thm_FiniteEnergyPlane_exists_chart_margin_of_isEmbeddedHoloDisk
import Theorems.hex_fb.hex_92.Thm_FiniteEnergyPlane_isCompl_range_fderiv_map_jtilde
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Mathlib.Analysis.SpecialFunctions.Complex.Arg



/-! C `exists_holo_chart_section_of_geometric_residuals` 46605ae6: glue. -/

set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem c46_le_infty (n : ℕ) : ((n : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)

theorem c46_norm_ccwLoop (t : ℝ) : ‖ccwLoop 1 t‖ = 1 := by
  unfold ccwLoop
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
  simp

theorem c46_exists_ccwLoop (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : ∃ t : ℝ, z = ccwLoop 1 t := by
  refine ⟨Complex.arg z / (2 * π), ?_⟩
  have hz1 : ‖z‖ = 1 := by simpa using hz
  have h2 : 2 * π * (Complex.arg z / (2 * π)) = Complex.arg z := by
    field_simp
  unfold ccwLoop
  rw [h2]
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [hz1]

theorem c46_ennreal_eq (a : ℝ≥0) (n : ℕ) :
    (a : ℝ≥0∞) * 2⁻¹ ^ n = ENNReal.ofReal ((a : ℝ) * 2⁻¹ ^ n) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_coe_nnreal]
  simp

theorem c46_real_of_ennreal (x C : ℝ) (hC : 0 ≤ C) (s : ℝ≥0∞) (a : ℝ≥0) (n : ℕ)
    (h1 : ENNReal.ofReal x ≤ ENNReal.ofReal C * s) (h2 : s ≤ (a : ℝ≥0∞) * 2⁻¹ ^ n) :
    x ≤ C * a * 2⁻¹ ^ n := by
  rw [c46_ennreal_eq] at h2
  have h3 : ENNReal.ofReal x ≤ ENNReal.ofReal (C * (a * 2⁻¹ ^ n)) := by
    rw [ENNReal.ofReal_mul hC]
    exact h1.trans (mul_le_mul' le_rfl h2)
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  linarith [this]

theorem c46_sobolev_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ≥0∞)
    (U : Set ℂ) (g : ℂ → E) :
    DbarRegularity.sobolevNorm 1 p U g ≤ DbarRegularity.sobolevNorm 2 p U g := by
  unfold DbarRegularity.sobolevNorm
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by norm_num))

theorem c46_uniqueDiffOn : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
  uniqueDiffOn_convex (convex_closedBall 0 1)
    (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩)

theorem c46_tendsto_apply {X F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {l : Filter X} {A : X → F →L[ℝ] G} {A₀ : F →L[ℝ] G}
    {x : X → F} {x₀ : F} (hA : Tendsto A l (𝓝 A₀)) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun n => A n (x n)) l (𝓝 (A₀ x₀)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F) (F := G)).continuous.tendsto (A₀, x₀)).comp
    (hA.prodMk_nhds hx)

/-- Pointwise convergence of `∂̄_J (z ↦ Φ (z, ξₙ z))` at an interior point. -/
theorem c46_dbar_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (Φ : ℂ × E → E) (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : E) r))
    (J : E → E →L[ℝ] E) (ξ : ℕ → ℂ → E) (ξ' : ℂ → E) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1)
    (hξ : ∀ n, DifferentiableAt ℝ (ξ n) z) (hξ' : DifferentiableAt ℝ ξ' z)
    (hv : Tendsto (fun n => ξ n z) atTop (𝓝 (ξ' z))) (hr' : ξ' z ∈ ball (0 : E) r)
    (hL : Tendsto (fun n => fderiv ℝ (ξ n) z) atTop (𝓝 (fderiv ℝ ξ' z)))
    (hJ : ContinuousAt J (Φ (z, ξ' z))) :
    Tendsto (fun n => JHolomorphic.dbarJ J (fun w => Φ (w, ξ n w)) z) atTop
      (𝓝 (JHolomorphic.dbarJ J (fun w => Φ (w, ξ' w)) z)) := by
  set S' : Set (ℂ × E) := ball (0 : ℂ) 1 ×ˢ ball (0 : E) r
  have hS'o : IsOpen S' := isOpen_ball.prod isOpen_ball
  have hΦ' : ContDiffOn ℝ ∞ Φ S' :=
    hΦ.mono (Set.prod_mono ball_subset_closedBall le_rfl)
  have hdiff : ∀ q ∈ S', DifferentiableAt ℝ Φ q := fun q hq =>
    ((hΦ'.differentiableOn (by simp)) q hq).differentiableAt (hS'o.mem_nhds hq)
  have hcont : ContinuousOn (fderiv ℝ Φ) S' :=
    hΦ'.continuousOn_fderiv_of_isOpen hS'o (by exact_mod_cast c46_le_infty 1)
  -- formula for the derivative of the composite
  have hform : ∀ (η : ℂ → E), DifferentiableAt ℝ η z → (z, η z) ∈ S' →
      JHolomorphic.dbarJ J (fun w => Φ (w, η w)) z =
        fderiv ℝ Φ (z, η z) ((1 : ℂ), fderiv ℝ η z 1) +
          J (Φ (z, η z)) (fderiv ℝ Φ (z, η z) (Complex.I, fderiv ℝ η z Complex.I)) := by
    intro η hη hq
    have hd : HasFDerivAt (fun w => Φ (w, η w))
        ((fderiv ℝ Φ (z, η z)).comp ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ η z))) z :=
      (hdiff _ hq).hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk hη.hasFDerivAt)
    unfold JHolomorphic.dbarJ
    rw [hd.fderiv]
    rfl
  have hq' : (z, ξ' z) ∈ S' := ⟨hz, hr'⟩
  have hev : ∀ᶠ n in atTop, (z, ξ n z) ∈ S' := by
    filter_upwards [hv.eventually (isOpen_ball.mem_nhds hr')] with n hn
    exact ⟨hz, hn⟩
  rw [hform ξ' hξ' hq']
  refine Tendsto.congr' (hev.mono fun n hn => (hform (ξ n) (hξ n) hn).symm) ?_
  have hpair : Tendsto (fun n => ((z, ξ n z) : ℂ × E)) atTop (𝓝 (z, ξ' z)) :=
    tendsto_const_nhds.prodMk_nhds hv
  have hD : Tendsto (fun n => fderiv ℝ Φ (z, ξ n z)) atTop (𝓝 (fderiv ℝ Φ (z, ξ' z))) :=
    ((hcont.continuousAt (hS'o.mem_nhds hq')).tendsto).comp hpair
  have hPhi : Tendsto (fun n => Φ (z, ξ n z)) atTop (𝓝 (Φ (z, ξ' z))) :=
    ((hdiff _ hq').continuousAt.tendsto).comp hpair
  have h1 : Tendsto (fun n => ((1 : ℂ), fderiv ℝ (ξ n) z 1)) atTop
      (𝓝 ((1 : ℂ), fderiv ℝ ξ' z 1)) :=
    tendsto_const_nhds.prodMk_nhds (c46_tendsto_apply hL tendsto_const_nhds)
  have hI : Tendsto (fun n => (Complex.I, fderiv ℝ (ξ n) z Complex.I)) atTop
      (𝓝 (Complex.I, fderiv ℝ ξ' z Complex.I)) :=
    tendsto_const_nhds.prodMk_nhds (c46_tendsto_apply hL tendsto_const_nhds)
  exact (c46_tendsto_apply hD h1).add
    (c46_tendsto_apply ((hJ.tendsto).comp hPhi) (c46_tendsto_apply hD hI))

theorem exists_holo_chart_section_of_geometric_residuals_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (r : ℝ) (hr : 0 < r) (Φ : ℂ × V 1 → V 1)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1))
    (hΦbd : ∀ t, ∀ v ∈ Set.range (fderiv ℝ e (c₀ t)), ‖v‖ < r →
      Φ (ccwLoop 1 t, v) ∈ e '' ball 0 1)
    (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ (M : ℝ) (a₀ : ℝ≥0), 0 < a₀ ∧ ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J →
      ∀ (ξ : ℕ → ℂ → V 1) (a : ℝ≥0), a ≤ a₀ → ξ 0 = 0 →
        (∀ n, ContDiffOn ℝ ∞ (ξ n) (closedBall 0 1)) →
        (∀ n t, ξ n (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) →
        (∀ n, DbarRegularity.sobolevNorm 2 p (ball 0 1) (ξ (n + 1) - ξ n) ≤ a * 2⁻¹ ^ n) →
        (∀ n, ∃ g : ℂ → V 1, ContDiffOn ℝ ∞ g (closedBall 0 1) ∧
          (∀ z ∈ ball (0 : ℂ) 1,
            g z + JHolomorphic.dbarJ (Jtilde H J) (fun w => Φ (w, ξ n w)) z = 0) ∧
          DbarRegularity.sobolevNorm 1 p (ball 0 1) g ≤ a * 2⁻¹ ^ n) →
        ∃ ξ' : ℂ → V 1, ContDiffOn ℝ ∞ ξ' (closedBall 0 1) ∧
          (∀ t, ξ' (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
          (∀ z ∈ closedBall (0 : ℂ) 1, ‖ξ' z‖ ≤ M * a ∧
            ‖fderivWithin ℝ ξ' (closedBall 0 1) z‖ ≤ M * a) ∧
          JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) (fun w => Φ (w, ξ' w)) := by
  obtain ⟨CM, hCM0, hMOR⟩ := exists_norm_le_sobolevNorm_closedBall (E := V 1) p hp hp'
  obtain ⟨δ, hδ, hδr, K, hK, hKρ, hz₀K, hloc, hbd⟩ :=
    exists_chart_margin_of_isEmbeddedHoloDisk H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ r hr Φ hΦ
      hΦ0 hΦbd
  set D : Set ℂ := closedBall (0 : ℂ) 1 with hDdef
  have hden : 0 < 2 * CM + 1 := by linarith
  refine ⟨2 * CM, ⟨δ / (2 * CM + 1), (div_pos hδ hden).le⟩, ?_, ?_⟩
  · exact NNReal.coe_pos.1 (show (0 : ℝ) < δ / (2 * CM + 1) from div_pos hδ hden)
  intro J hJ ξ a ha hξ0 hξs hξb hW hg
  have haR : (a : ℝ) ≤ δ / (2 * CM + 1) := by exact_mod_cast ha
  have ha0 : (0 : ℝ) ≤ a := a.2
  have haδ : 2 * CM * a ≤ δ := by
    rw [le_div_iff₀ hden] at haR
    nlinarith
  have hUD := c46_uniqueDiffOn
  have hdiffξ : ∀ n, ∀ z ∈ D, DifferentiableWithinAt ℝ (ξ n) D z := fun n z hz =>
    ((hξs n).differentiableOn (by simp)) z hz
  -- geometric increments in C¹
  have hinc : ∀ n, ∀ z ∈ D, ‖ξ (n + 1) z - ξ n z‖ ≤ CM * a * 2⁻¹ ^ n ∧
      ‖fderivWithin ℝ (ξ (n + 1)) D z - fderivWithin ℝ (ξ n) D z‖ ≤ CM * a * 2⁻¹ ^ n := by
    intro n z hz
    have hsm : ContDiffOn ℝ 2 (ξ (n + 1) - ξ n) D :=
      ((hξs (n + 1)).sub (hξs n)).of_le (by norm_cast)
    obtain ⟨h1, h2⟩ := hMOR _ hsm z hz
    constructor
    · have := c46_real_of_ennreal _ CM hCM0 _ a n h1 ((c46_sobolev_mono _ _ _).trans (hW n))
      simpa using this
    · rw [fderivWithin_sub (hUD z hz) (hdiffξ (n + 1) z hz) (hdiffξ n z hz)] at h2
      exact c46_real_of_ennreal _ CM hCM0 _ a n h2 (hW n)
  obtain ⟨ξ', hξ'1, hconv, hdconv, hbound⟩ :=
    exists_limit_contDiffOn_one_closedBall_of_geometric ξ
      (fun n => (hξs n).of_le (by exact_mod_cast c46_le_infty 1)) (CM * a) hinc
  have hbound' : ∀ z ∈ D, ‖ξ' z‖ ≤ 2 * CM * a ∧
      ‖fderivWithin ℝ ξ' D z‖ ≤ 2 * CM * a := by
    intro z hz
    obtain ⟨h1, h2⟩ := hbound z hz
    have hz0 : fderivWithin ℝ (ξ 0) D z = 0 := by
      rw [hξ0]
      exact fderivWithin_const_apply _
    have h1' : ‖ξ' z‖ ≤ 2 * (CM * a) := by simpa [hξ0] using h1
    have h2' : ‖fderivWithin ℝ ξ' D z‖ ≤ 2 * (CM * a) := by
      rw [hz0, sub_zero] at h2; exact h2
    exact ⟨by linarith, by linarith⟩
  have hξ'δ : ∀ z ∈ D, ‖ξ' z‖ ≤ δ := fun z hz => (hbound' z hz).1.trans haδ
  have hξ'r : ∀ z ∈ D, ξ' z ∈ ball (0 : V 1) r := fun z hz => by
    rw [mem_ball_zero_iff]
    exact (hξ'δ z hz).trans_lt hδr
  -- boundary condition passes to the limit
  have hbdry : ∀ t, ξ' (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t)) := by
    intro t
    have hzD : ccwLoop 1 t ∈ D := by
      rw [hDdef, mem_closedBall_zero_iff, c46_norm_ccwLoop]
    have hcl : IsClosed (Set.range (fderiv ℝ e (c₀ t))) := by
      rw [show Set.range (fderiv ℝ e (c₀ t)) =
          ((LinearMap.range ((fderiv ℝ e (c₀ t)) : ℂ →ₗ[ℝ] V 1)) : Set (V 1)) from by
        ext; simp]
      exact (LinearMap.range ((fderiv ℝ e (c₀ t)) : ℂ →ₗ[ℝ] V 1)).closed_of_finiteDimensional
    exact hcl.mem_of_tendsto (hconv.tendsto_at hzD) (Eventually.of_forall fun n => hξb n t)
  -- the composite is C¹ on the closed disk
  have hmapsS : Set.MapsTo (fun z => ((z, ξ' z) : ℂ × V 1)) D
      (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r) := fun z hz => ⟨hz, hξ'r z hz⟩
  have hu1 : ContDiffOn ℝ 1 (fun w => Φ (w, ξ' w)) D :=
    (hΦ.of_le (by exact_mod_cast c46_le_infty 1)).comp (contDiffOn_id.prodMk hξ'1) hmapsS
  -- J̃-holomorphy on the open disk
  have hJt := jtilde_isAlmostComplexOn H hH J hJ
  have hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) (fun w => Φ (w, ξ' w)) := by
    intro z hz
    have hzD : z ∈ D := ball_subset_closedBall hz
    have hDn : D ∈ 𝓝 z := Filter.mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
    refine ⟨((hu1.differentiableOn (by simp)) z hzD).differentiableAt hDn, ?_⟩
    have hξd : ∀ n, DifferentiableAt ℝ (ξ n) z := fun n =>
      (hdiffξ n z hzD).differentiableAt hDn
    have hξ'd : DifferentiableAt ℝ ξ' z :=
      ((hξ'1.differentiableOn (by simp)) z hzD).differentiableAt hDn
    have hL : Tendsto (fun n => fderiv ℝ (ξ n) z) atTop (𝓝 (fderiv ℝ ξ' z)) := by
      have h := hdconv.tendsto_at hzD
      have e1 : ∀ n, fderivWithin ℝ (ξ n) (closedBall 0 1) z = fderiv ℝ (ξ n) z := fun n =>
        fderivWithin_of_mem_nhds hDn
      have e2 : fderivWithin ℝ ξ' (closedBall 0 1) z = fderiv ℝ ξ' z :=
        fderivWithin_of_mem_nhds hDn
      simp only [e1, e2] at h
      exact h
    have hne : Φ (z, ξ' z) ≠ 0 := (hloc z hzD (ξ' z) (hξ'δ z hzD)).1
    have hJc : ContinuousAt (Jtilde H J) (Φ (z, ξ' z)) :=
      (hJt.1.2.1.continuousOn).continuousAt (hJt.1.1.mem_nhds hne)
    have hT := c46_dbar_tendsto r Φ hΦ (Jtilde H J) ξ ξ' z hz hξd hξ'd
      (hconv.tendsto_at hzD) (hξ'r z hzD) hL hJc
    have hT0 : Tendsto (fun n => JHolomorphic.dbarJ (Jtilde H J) (fun w => Φ (w, ξ n w)) z)
        atTop (𝓝 0) := by
      have hgn : ∀ n, ∃ g : ℂ → V 1, ‖g z‖ ≤ CM * a * 2⁻¹ ^ n ∧
          JHolomorphic.dbarJ (Jtilde H J) (fun w => Φ (w, ξ n w)) z = -g z := by
        intro n
        obtain ⟨g, hgs, hgeq, hgW⟩ := hg n
        refine ⟨g, ?_, ?_⟩
        · have hsm : ContDiffOn ℝ 2 g D := hgs.of_le (by norm_cast)
          exact c46_real_of_ennreal _ CM hCM0 _ a n (hMOR g hsm z hzD).1 hgW
        · exact eq_neg_of_add_eq_zero_right (hgeq z hz)
      have hgeo : Tendsto (fun n : ℕ => CM * a * (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
          (by norm_num)).const_mul (CM * a)
      refine squeeze_zero_norm (fun n => ?_) hgeo
      obtain ⟨g, hgb, hgeq⟩ := hgn n
      rw [hgeq, norm_neg]
      exact hgb
    exact tendsto_nhds_unique hT hT0
  -- regularity up to the boundary
  have hureg : ContDiffOn ℝ ∞ (fun w => Φ (w, ξ' w)) D := by
    refine contDiffOn_closedBall_of_totallyReal_boundary (Jtilde H J) {y | y ≠ 0} hJt.1 e
      (ball 0 ρ) isOpen_ball he.1.contDiffOn he.2.2.2.1 he.2.2.2.2 K hK hKρ ?_ _ hu1 hhol ?_ ?_
    · intro y hy
      refine isCompl_range_fderiv_map_jtilde H hH J hJ e ρ he y (hKρ hy) ?_
      intro h0
      have : y = z₀ := (hz₀.2.1 y (hKρ hy)).1 h0
      exact hz₀K (this ▸ hy)
    · intro z hz
      exact (hloc z hz (ξ' z) (hξ'δ z hz)).1
    · intro z hz
      obtain ⟨t, rfl⟩ := c46_exists_ccwLoop z hz
      have hzD : ccwLoop 1 t ∈ D := by
        rw [hDdef, mem_closedBall_zero_iff, c46_norm_ccwLoop]
      exact hbd t _ (hbdry t) (hξ'δ _ hzD)
  have hξ'sm : ContDiffOn ℝ ∞ ξ' D :=
    contDiffOn_closedBall_of_contDiffOn_comp_graph r Φ hΦ ξ' hξ'1 (fun z hz => hξ'r z hz)
      (fun z hz => (hloc z hz (ξ' z) (hξ'δ z hz)).2) hureg
  refine ⟨ξ', hξ'sm, hbdry, fun z hz => ?_, hhol⟩
  obtain ⟨h1, h2⟩ := hbound' z hz
  exact ⟨by linarith, by linarith⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (r : ℝ) (hr : 0 < r) (Φ : ℂ × V 1 → V 1)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1))
    (hΦbd : ∀ t, ∀ v ∈ Set.range (fderiv ℝ e (c₀ t)), ‖v‖ < r →
      Φ (ccwLoop 1 t, v) ∈ e '' ball 0 1)
    (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ (M : ℝ) (a₀ : ℝ≥0), 0 < a₀ ∧ ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J →
      ∀ (ξ : ℕ → ℂ → V 1) (a : ℝ≥0), a ≤ a₀ → ξ 0 = 0 →
        (∀ n, ContDiffOn ℝ ∞ (ξ n) (closedBall 0 1)) →
        (∀ n t, ξ n (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) →
        (∀ n, DbarRegularity.sobolevNorm 2 p (ball 0 1) (ξ (n + 1) - ξ n) ≤ a * 2⁻¹ ^ n) →
        (∀ n, ∃ g : ℂ → V 1, ContDiffOn ℝ ∞ g (closedBall 0 1) ∧
          (∀ z ∈ ball (0 : ℂ) 1,
            g z + JHolomorphic.dbarJ (Jtilde H J) (fun w => Φ (w, ξ n w)) z = 0) ∧
          DbarRegularity.sobolevNorm 1 p (ball 0 1) g ≤ a * 2⁻¹ ^ n) →
        ∃ ξ' : ℂ → V 1, ContDiffOn ℝ ∞ ξ' (closedBall 0 1) ∧
          (∀ t, ξ' (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
          (∀ z ∈ closedBall (0 : ℂ) 1, ‖ξ' z‖ ≤ M * a ∧
            ‖fderivWithin ℝ ξ' (closedBall 0 1) z‖ ≤ M * a) ∧
          JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) (fun w => Φ (w, ξ' w)) :=
  exists_holo_chart_section_of_geometric_residuals_aux H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ r hr Φ hΦ hΦ0 hΦbd p hp hp'
