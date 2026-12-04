-- Prove2me | solution 2 for FiniteEnergyPlane.exists_tendsto_boundary_puncture
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T13:20:07.72858+00:00
-- url     : https://prove2.me/submissions/4657aa41-e03d-41c1-a7be-008516c70715
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_53.hex_81.Thm_FiniteEnergyPlane_tendsto_norm_sub_one_mul_fderiv_boundary_puncture
import Theorems.hex_71.hex_f2.Thm_FiniteEnergyPlane_exists_lintegral_norm_fderiv_sq_lt_top_boundary_puncture
import Theorems.hex_5e.hex_89.Thm_FiniteEnergyPlane_energy_ge_of_mapsTo_ball_of_boundary_mem_of_not_subset
import Theorems.hex_e5.hex_1e.Thm_FiniteEnergyPlane_norm_sub_le_on_arc_of_norm_sub_one_mul_fderiv_le
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem exists_mem_sphere_norm_sub_one_eq_aux (t : ℝ) (ht : 0 ≤ t) (ht2 : t ≤ 2) :
    ∃ w ∈ sphere (0 : ℂ) 1, ‖w - 1‖ = t := by
  set c := Real.sqrt (1 - t ^ 2 / 4) with hc
  have hc2 : c ^ 2 = 1 - t ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
  refine ⟨⟨1 - t ^ 2 / 2, t * c⟩, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm]
    have h : ‖(⟨1 - t ^ 2 / 2, t * c⟩ : ℂ)‖ ^ 2 = 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only
      nlinarith [hc2]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp h
  · have h : ‖(⟨1 - t ^ 2 / 2, t * c⟩ : ℂ) - 1‖ ^ 2 = t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      nlinarith [hc2]
    exact (pow_left_inj₀ (norm_nonneg _) ht two_ne_zero).mp h

/-- Limit at a boundary puncture. -/
theorem exists_tendsto_boundary_puncture_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (u : ℂ → V 1) (hu : ContDiffOn ℝ ∞ u (closedBall 0 1 \ {1}))
    (hu₀ : ∀ z ∈ closedBall (0 : ℂ) 1 \ {1}, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u)
    (hE : energy H (ball 0 1) u < ⊤) (hb : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 1 → u z ∈ e '' K)
    (hG : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < r →
      ‖z - 1‖ * gradNorm H u z ≤ C) :
    ∃ x₀ ∈ e '' K, Tendsto u (𝓝[closedBall 0 1 \ {1}] 1) (𝓝 x₀) := by
  set D' : Set ℂ := closedBall 0 1 \ {1} with hD'
  have hcont : ContinuousOn u D' := hu.continuousOn
  have heK : IsCompact (e '' K) := hK.image he.1.continuous
  have hdec := tendsto_norm_sub_one_mul_fderiv_boundary_puncture H hH J hJ e ρ he K hK hKρ hK₀
    u hu hu₀ hhol hE hb hG
  obtain ⟨sQ, hsQ, hQ⟩ := exists_lintegral_norm_fderiv_sq_lt_top_boundary_puncture H hH J hJ e ρ
    he K hK hKρ hK₀ u hu hu₀ hhol hE hb hG
  obtain ⟨r₀, hr₀, c, hc, hmono⟩ :=
    energy_ge_of_mapsTo_ball_of_boundary_mem_of_not_subset H hH J hJ e ρ he K hK hKρ hK₀
  have hball1 : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 1 := by
    intro z hz h; subst h; simp at hz
  have hballD : ball (0 : ℂ) 1 ⊆ D' := fun z hz => ⟨ball_subset_closedBall hz, hball1 z hz⟩
  have hpos : ∀ z ∈ D', 0 < ‖z - 1‖ := fun z hz => norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)
  -- oscillation on arcs
  have harc : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ z ∈ D', ∀ w ∈ D', ‖z - 1‖ < δ →
      ‖w - 1‖ = ‖z - 1‖ → ‖u z - u w‖ ≤ π * η := by
    intro η hη
    have h := hdec.eventually (ge_mem_nhds hη)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
    obtain ⟨ε, hε, hε'⟩ := h
    refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, ?_⟩
    intro z hz w hw hzδ hzw
    have ht := hpos z hz
    refine norm_sub_le_on_arc_of_norm_sub_one_mul_fderiv_le u ‖z - 1‖ η ht hη.le
      (hcont.mono fun y hy => ⟨hy.2, fun h1 => ?_⟩) (fun y hy => ⟨(hhol y hy.2).1, ?_⟩)
      z ⟨by simp [dist_eq_norm], hz.1⟩ w ⟨by simp [dist_eq_norm, hzw], hw.1⟩
    · have hy1 : ‖y - 1‖ = ‖z - 1‖ := by simpa [dist_eq_norm] using hy.1
      rw [h1, sub_self, norm_zero] at hy1
      linarith
    · have hy1 : ‖y - 1‖ = ‖z - 1‖ := by simpa [dist_eq_norm] using hy.1
      have hlt : dist y 1 < ε := by
        rw [dist_eq_norm, hy1]; exact hzδ.trans_le (min_le_left _ _)
      exact hε' hlt hy.2
  -- every point near `1` is near a boundary point
  have hnearK : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ z ∈ D', ‖z - 1‖ < δ →
      ∃ w ∈ sphere (0 : ℂ) 1, w ≠ 1 ∧ ‖w - 1‖ = ‖z - 1‖ ∧ ‖u z - u w‖ ≤ π * η := by
    intro η hη
    obtain ⟨δ, hδ, hδ1, hδ'⟩ := harc η hη
    refine ⟨δ, hδ, hδ1, fun z hz hzδ => ?_⟩
    obtain ⟨w, hw, hw1⟩ := exists_mem_sphere_norm_sub_one_eq_aux ‖z - 1‖ (norm_nonneg _)
      (by linarith)
    have hw1' : w ≠ 1 := by
      intro h; rw [h, sub_self, norm_zero] at hw1; linarith [hpos z hz]
    exact ⟨w, hw, hw1', hw1, hδ' z hz w ⟨sphere_subset_closedBall hw, hw1'⟩ hzδ hw1⟩
  have hevK : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝[D'] (1 : ℂ), u z ∈ cthickening ε (e '' K) := by
    intro ε hε
    obtain ⟨δ, hδ, -, hδ'⟩ := hnearK (ε / π) (by positivity)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (1 : ℂ) hδ)] with z hz hzδ
    obtain ⟨w, hw, hw1, -, hwu⟩ := hδ' z hz (by simpa [dist_eq_norm] using hzδ)
    refine mem_cthickening_of_dist_le (u z) (u w) ε (e '' K) (hb w hw hw1) ?_
    rw [dist_eq_norm]
    calc ‖u z - u w‖ ≤ π * (ε / π) := hwu
      _ = ε := by field_simp
  haveI hF : (𝓝[D'] (1 : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have : (1 : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero]; simp
    exact closure_mono hballD this
  have hKc : IsCompact (cthickening 1 (e '' K)) := heK.cthickening
  have hev := hevK 1 one_pos
  obtain ⟨x₀, -, hx₀⟩ := hKc.exists_mapClusterPt (f := 𝓝[D'] (1 : ℂ)) (u := u)
    (Filter.le_principal_iff.mpr hev)
  have hx₀K : x₀ ∈ e '' K := by
    rw [← heK.isClosed.closure_eq, closure_eq_iInter_cthickening]
    simp only [Set.mem_iInter]
    intro ε hε
    have hcl : x₀ ∈ closure (cthickening ε (e '' K)) := mem_closure_iff_clusterPt.mpr
      ((show ClusterPt x₀ (Filter.map u (𝓝[D'] (1 : ℂ))) from hx₀).mono
        (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (hevK ε hε))))
    rwa [isClosed_cthickening.closure_eq] at hcl
  refine ⟨x₀, hx₀K, hKc.tendsto_nhds_of_unique_mapClusterPt hev ?_⟩
  intro p _ hp
  by_contra hne
  set q := x₀
  set d := ‖p - q‖ with hd
  have hd0 : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  set r := min r₀ (d / 8) with hr
  have hr0 : 0 < r := lt_min hr₀ (by positivity)
  have hrr₀ : r ≤ r₀ := min_le_left _ _
  have hrd : 8 * r ≤ d := by have := min_le_right r₀ (d / 8); linarith
  set g : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) with hg
  set T : Set ℂ := ball 0 1 ∩ ball 1 sQ with hT
  -- small energy near the puncture
  have hsmall : ∃ s₁ : ℝ, 0 < s₁ ∧
      ∫⁻ z in ball 1 s₁ ∩ T, g z < ENNReal.ofReal (c * r ^ 2) := by
    have hfin : ∫⁻ z, g z ∂(volume.restrict T) ≠ ⊤ := hQ.ne
    have hvol : Tendsto ((volume.restrict T) ∘ fun s : ℝ => ball (1 : ℂ) s) (𝓝[>] 0)
        (𝓝 0) := by
      have hup : Tendsto (fun s : ℝ => ENNReal.ofReal s ^ 2 * (NNReal.pi : ℝ≥0∞)) (𝓝[>] 0)
          (𝓝 0) := by
        have h1 : Tendsto (fun s : ℝ => ENNReal.ofReal s) (𝓝[>] 0) (𝓝 0) := by
          have := (ENNReal.continuous_ofReal.tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          simpa using this
        have h2 : Tendsto (fun s : ℝ => ENNReal.ofReal s ^ 2) (𝓝[>] 0) (𝓝 0) := by
          have := ((ENNReal.continuous_pow 2).tendsto 0).comp h1
          simpa [Function.comp_def] using this
        have h3 := ENNReal.Tendsto.mul_const h2 (Or.inr ENNReal.coe_ne_top)
          (b := (NNReal.pi : ℝ≥0∞))
        simpa using h3
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun _ => bot_le) (fun s => ?_)
      simp only [Function.comp_apply]
      rw [← Complex.volume_ball (1 : ℂ) s]
      exact Measure.restrict_apply_le _ _
    have h := tendsto_setLIntegral_zero hfin hvol
    have hpos' : (0 : ℝ≥0∞) < ENNReal.ofReal (c * r ^ 2) := by
      rw [ENNReal.ofReal_pos]; positivity
    obtain ⟨s₁, hs₁, hs₁'⟩ := ((h.eventually (gt_mem_nhds hpos')).and
      self_mem_nhdsWithin).exists
    refine ⟨s₁, hs₁', ?_⟩
    rw [Measure.restrict_restrict measurableSet_ball] at hs₁
    exact hs₁
  obtain ⟨s₁, hs₁, hs₁E⟩ := hsmall
  obtain ⟨δ, hδ, hδ1, hosc'⟩ := harc (r / 8) (by positivity)
  have hπ : π * (r / 8) ≤ r / 2 := by nlinarith [Real.pi_le_four]
  set ρ₁ := min s₁ (min sQ δ) with hρ₁
  have hρ₁0 : 0 < ρ₁ := lt_min hs₁ (lt_min hsQ hδ)
  have hρs₁ : ρ₁ ≤ s₁ := min_le_left _ _
  have hρsQ : ρ₁ ≤ sQ := (min_le_right _ _).trans (min_le_left _ _)
  have hρδ : ρ₁ ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have hosc : ∀ z ∈ D', ∀ w ∈ D', ‖z - 1‖ < ρ₁ → ‖w - 1‖ = ‖z - 1‖ → ‖u z - u w‖ ≤ r / 2 :=
    fun z hz w hw hzρ hzw => (hosc' z hz w hw (hzρ.trans_le hρδ) hzw).trans hπ
  -- points near a cluster point
  have hnear : ∀ y : V 1, MapClusterPt y (𝓝[D'] (1 : ℂ)) u → ∀ ρ' : ℝ, 0 < ρ' →
      ∃ z ∈ D', ‖z - 1‖ < ρ' ∧ ‖u z - y‖ < r := by
    intro y hy ρ' hρ'
    have hf := (mapClusterPt_iff_frequently.mp hy) (ball y r) (ball_mem_nhds y hr0)
    have he' : ∀ᶠ z in 𝓝[D'] (1 : ℂ), z ∈ D' ∧ ‖z - 1‖ < ρ' := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (1 : ℂ) hρ')] with z hz hzρ
      exact ⟨hz, by simpa [dist_eq_norm] using hzρ⟩
    obtain ⟨z, hz, hz'⟩ := (hf.and_eventually he').exists
    exact ⟨z, hz'.1, hz'.2, by simpa [dist_eq_norm] using hz⟩
  obtain ⟨z₀, hz₀, hz₀ρ, hz₀q⟩ := hnear q hx₀ ρ₁ hρ₁0
  obtain ⟨z₁, hz₁, hz₁ρ, hz₁p⟩ := hnear p hp ‖z₀ - 1‖ (hpos z₀ hz₀)
  obtain ⟨z₂, hz₂, hz₂ρ, hz₂q⟩ := hnear q hx₀ ‖z₁ - 1‖ (hpos z₁ hz₁)
  set a := ‖z₂ - 1‖ with ha
  set b := ‖z₀ - 1‖ with hbdef
  have ha0 : 0 < a := hpos z₂ hz₂
  have hz₁ρ₁ : ‖z₁ - 1‖ < ρ₁ := hz₁ρ.trans hz₀ρ
  -- move `z₁` to the boundary along its arc
  obtain ⟨w₁, hw₁, hw₁1⟩ := exists_mem_sphere_norm_sub_one_eq_aux ‖z₁ - 1‖ (norm_nonneg _)
    (by linarith [hρδ, hδ1])
  have hw₁ne : w₁ ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hw₁1; linarith [hpos z₁ hz₁]
  have hw₁D : w₁ ∈ D' := ⟨sphere_subset_closedBall hw₁, hw₁ne⟩
  set x := u w₁ with hx
  have hxK : x ∈ e '' K := hb w₁ hw₁ hw₁ne
  have hxp : ‖x - p‖ < 2 * r := by
    have h1 := hosc z₁ hz₁ w₁ hw₁D hz₁ρ₁ hw₁1
    calc ‖x - p‖ ≤ ‖u z₁ - x‖ + ‖u z₁ - p‖ := by
          rw [norm_sub_rev (u z₁) x]
          exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_eq (by rw [norm_sub_rev])
      _ < 2 * r := by linarith
  -- the boundary arcs stay away from `x`
  have hfar : ∀ z ∈ D', (‖z - 1‖ = a ∨ ‖z - 1‖ = b) → r ≤ ‖u z - x‖ := by
    intro z hz hzab
    have hzq : ‖u z - q‖ < 2 * r := by
      rcases hzab with h | h
      · have h1 := hosc z₂ hz₂ z hz (hz₂ρ.trans hz₁ρ₁) h
        calc ‖u z - q‖ ≤ ‖u z₂ - u z‖ + ‖u z₂ - q‖ := by
              rw [norm_sub_rev (u z₂) (u z)]
              exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_eq (by rw [norm_sub_rev])
          _ < 2 * r := by linarith
      · have h1 := hosc z₀ hz₀ z hz hz₀ρ h
        calc ‖u z - q‖ ≤ ‖u z₀ - u z‖ + ‖u z₀ - q‖ := by
              rw [norm_sub_rev (u z₀) (u z)]
              exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_eq (by rw [norm_sub_rev])
          _ < 2 * r := by linarith
    have htri : d ≤ ‖u z - x‖ + ‖u z - q‖ + ‖x - p‖ := by
      have : p - q = (u z - q) - (u z - x) - (x - p) := by abel
      rw [hd, this]
      calc ‖(u z - q) - (u z - x) - (x - p)‖ ≤ ‖(u z - q) - (u z - x)‖ + ‖x - p‖ :=
            norm_sub_le _ _
        _ ≤ ‖u z - q‖ + ‖u z - x‖ + ‖x - p‖ := by gcongr; exact norm_sub_le _ _
        _ = _ := by ring
    linarith
  -- the domain
  set A : Set ℂ := {z | a < ‖z - 1‖ ∧ ‖z - 1‖ < b} with hA
  have hcn : Continuous fun z : ℂ => ‖z - 1‖ := by fun_prop
  have hAo : IsOpen A :=
    (isOpen_lt continuous_const hcn).inter (isOpen_lt hcn continuous_const)
  obtain ⟨W, hWo, hW⟩ := continuousOn_iff'.mp hcont (ball x r) isOpen_ball
  set U : Set ℂ := A ∩ W with hU
  have hUo : IsOpen U := hAo.inter hWo
  have hUD : U ∩ closedBall 0 1 ⊆ D' := fun z hz => ⟨hz.2, fun h1 => by
    have := hz.1.1.1; rw [h1, sub_self, norm_zero] at this; linarith⟩
  have hUmaps : Set.MapsTo u (U ∩ closedBall 0 1) (ball x r) := by
    intro z hz
    have hzW : z ∈ W ∩ D' := ⟨hz.1.2, hUD hz⟩
    rw [← hW] at hzW
    exact hzW.1
  set Cl : Set ℂ := {z | a ≤ ‖z - 1‖ ∧ ‖z - 1‖ ≤ b} ∩ closedBall 0 1 with hCl
  have hClD : Cl ⊆ D' := fun z hz => ⟨hz.2, fun h1 => by
    have := hz.1.1; rw [h1, sub_self, norm_zero] at this; linarith⟩
  have hClc : IsCompact Cl := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ Set.inter_subset_right
    exact ((isClosed_le continuous_const hcn).inter (isClosed_le hcn continuous_const)).inter
      isClosed_closedBall
  have hproper : ∀ L : Set (V 1), IsCompact L → L ⊆ ball x r →
      IsCompact (U ∩ closedBall 0 1 ∩ u ⁻¹' L) := by
    intro L hL hLb
    have heq : U ∩ closedBall 0 1 ∩ u ⁻¹' L = Cl ∩ u ⁻¹' L := by
      ext z
      constructor
      · rintro ⟨⟨⟨hzA, -⟩, hzc⟩, hzL⟩
        exact ⟨⟨⟨hzA.1.le, hzA.2.le⟩, hzc⟩, hzL⟩
      · rintro ⟨hzC, hzL⟩
        have hzb := hLb hzL
        rw [mem_ball, dist_eq_norm] at hzb
        have hzD := hClD hzC
        have h1 : a < ‖z - 1‖ := lt_of_le_of_ne hzC.1.1 (fun h => by
          have := hfar z hzD (Or.inl h.symm); linarith)
        have h2 : ‖z - 1‖ < b := lt_of_le_of_ne hzC.1.2 (fun h => by
          have := hfar z hzD (Or.inr h); linarith)
        have hzW : z ∈ u ⁻¹' ball x r ∩ D' :=
          ⟨(by rw [Set.mem_preimage, mem_ball, dist_eq_norm]; exact hzb), hzD⟩
        rw [hW] at hzW
        exact ⟨⟨⟨⟨h1, h2⟩, hzW.1⟩, hzC.2⟩, hzL⟩
    rw [heq]
    exact hClc.of_isClosed_subset
      ((hcont.mono hClD).preimage_isClosed_of_isClosed hClc.isClosed hL.isClosed)
      Set.inter_subset_left
  have hw₁U : w₁ ∈ U ∩ closedBall 0 1 := by
    have hwW : w₁ ∈ u ⁻¹' ball x r ∩ D' := ⟨mem_ball_self hr0, hw₁D⟩
    rw [hW] at hwW
    exact ⟨⟨⟨by rw [hw₁1]; exact hz₂ρ, by rw [hw₁1]; exact hz₁ρ⟩, hwW.1⟩,
      sphere_subset_closedBall hw₁⟩
  have hUnot : ¬ closedBall (0 : ℂ) 1 ⊆ U := fun hsub => by
    have h1 := (hsub (by simp : (1 : ℂ) ∈ closedBall (0 : ℂ) 1)).1.1
    rw [sub_self, norm_zero] at h1; linarith
  have hlow := hmono x hxK r hr0 hrr₀ U hUo hUnot u (hu.mono hUD)
    (fun z hz => hhol z hz.2)
    (fun z hz => hb z hz.2 (hUD ⟨hz.1, sphere_subset_closedBall hz.2⟩).2)
    hUmaps hproper ⟨w₁, hw₁U, rfl⟩
  have hUsub : U ∩ ball 0 1 ⊆ ball 1 s₁ ∩ T := by
    intro z hz
    have hzb : ‖z - 1‖ < ρ₁ := hz.1.1.2.trans hz₀ρ
    refine ⟨?_, hz.2, ?_⟩
    · rw [mem_ball, dist_eq_norm]; exact hzb.trans_le hρs₁
    · rw [mem_ball, dist_eq_norm]; exact hzb.trans_le hρsQ
  have hup : ∫⁻ z in U ∩ ball 0 1, g z ≤ ∫⁻ z in ball 1 s₁ ∩ T, g z := lintegral_mono_set hUsub
  exact absurd (hlow.trans hup) (not_le.mpr hs₁E)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (u : ℂ → V 1) (hu : ContDiffOn ℝ ∞ u (closedBall 0 1 \ {1}))
    (hu₀ : ∀ z ∈ closedBall (0 : ℂ) 1 \ {1}, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u)
    (hE : energy H (ball 0 1) u < ⊤) (hb : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 1 → u z ∈ e '' K)
    (hG : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < r →
      ‖z - 1‖ * gradNorm H u z ≤ C) :
    ∃ x₀ ∈ e '' K, Tendsto u (𝓝[closedBall 0 1 \ {1}] 1) (𝓝 x₀) :=
  exists_tendsto_boundary_puncture_aux H hH J hJ e ρ he K hK hKρ hK₀ u hu hu₀ hhol hE hb hG
