-- Prove2me | solution 1 for FiniteEnergyPlane.disk_riemannHilbert_exists_angularDeriv_of_tendstoUniformlyOn
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-29T22:05:25.552281+00:00
-- url     : https://prove2.me/submissions/ff188836-c204-4117-948a-0cc5f2c9f943

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_b5.hex_eb.Thm_FiniteEnergyPlane_contDiffOn_rotate_sub_div_and_boundary
import Theorems.hex_64.hex_b7.Thm_FiniteEnergyPlane_disk_riemannHilbert_estimate_zpow_zeroOrder
import Theorems.hex_53.hex_1a.Thm_FiniteEnergyPlane_eLpNorm_rotate_sub_div_le
import Theorems.hex_36.hex_a4.Thm_FiniteEnergyPlane_tendsto_eLpNorm_residual_rotate_sub_div
import Theorems.hex_3d.hex_f8.Thm_FiniteEnergyPlane_hasDerivAt_rotate_of_tendstoUniformlyOn
import Theorems.hex_3c.hex_3c.Thm_FiniteEnergyPlane_exists_subseq_tendstoUniformlyOn_closedBall



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- `L^p` norm on the open disk of a function bounded there. -/
theorem REG_TAN_eLpNorm_le_of_bound (p : ℝ) (g : ℂ → ℂ) (C : ℝ)
    (h : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ C) :
    eLpNorm g (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
      (volume.restrict (ball (0 : ℂ) 1)) Set.univ ^ (ENNReal.ofReal p).toReal⁻¹ *
        ENNReal.ofReal C :=
  eLpNorm_le_of_ae_bound ((ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall h))

theorem REG_TAN_vol_ne_top (p : ℝ) (hp : 0 < p) :
    (volume.restrict (ball (0 : ℂ) 1)) Set.univ ^ (ENNReal.ofReal p).toReal⁻¹ ≠ ⊤ := by
  have h1 : (volume.restrict (ball (0 : ℂ) 1)) Set.univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top.ne
  have h2 : 0 ≤ (ENNReal.ofReal p).toReal⁻¹ := by positivity
  exact ENNReal.rpow_ne_top_of_nonneg h2 h1

theorem REG_TAN_norm_rot (α : ℝ) (z : ℂ) : ‖Complex.exp ((α : ℂ) * Complex.I) * z‖ = ‖z‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem REG_TAN_norm_twist (k : ℤ) (α : ℝ) : ‖Complex.exp (-((k : ℂ) * α) * Complex.I)‖ = 1 := by
  have : -((k : ℂ) * α) = ((-(k * α) : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem disk_riemannHilbert_exists_angularDeriv_of_tendstoUniformlyOn_aux (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (k : ℤ) (p : ℝ) (hp : 2 < p) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ 1 f (closedBall 0 1)) (hf' : ContDiffOn ℝ ∞ f (ball 0 1))
    (w : ℕ → ℂ → ℂ) (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (closedBall 0 1))
    (hbd : ∀ n t, ∃ s : ℝ, w n (ccwLoop 1 t) = s • ccwLoop 1 t ^ k)
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0))
    (v : ℂ → ℂ) (hv : TendstoUniformlyOn w v atTop (closedBall 0 1)) :
    ∃ u : ℂ → ℂ, ContinuousOn u (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, HasDerivAt
        (fun α : ℝ => Complex.exp (-((k : ℂ) * α) * Complex.I) *
          v (Complex.exp ((α : ℂ) * Complex.I) * z)) (u z) 0) ∧
      ∃ w' : ℕ → ℂ → ℂ, (∀ j, ContDiffOn ℝ ∞ (w' j) (closedBall 0 1)) ∧
        (∀ j t, ∃ s : ℝ, w' j (ccwLoop 1 t) = s • ccwLoop 1 t ^ k) ∧
        Tendsto (fun j => eLpNorm
          (fun ζ => ds (w' j) ζ + Complex.I * dt (w' j) ζ + A ζ (w' j ζ) -
            (fderivWithin ℝ f (closedBall 0 1) ζ (Complex.I * ζ) -
              Complex.I * ((k : ℂ) + 1) * (f ζ - A ζ (v ζ)) -
              fderivWithin ℝ A (closedBall 0 1) ζ (Complex.I * ζ) (v ζ) -
              A ζ (Complex.I * (k : ℂ) * v ζ))) (ENNReal.ofReal p)
            (volume.restrict (ball 0 1))) atTop (𝓝 0) ∧
        TendstoUniformlyOn w' u atTop (closedBall 0 1) := by
  set D : Set ℂ := closedBall 0 1 with hDdef
  set μ := volume.restrict (ball (0 : ℂ) 1)
  set P := ENNReal.ofReal p
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  set V := μ Set.univ ^ P.toReal⁻¹ with hVdef
  have hV : V ≠ ⊤ := REG_TAN_vol_ne_top p hp0
  have hDc : IsCompact D := isCompact_closedBall 0 1
  have hball : ball (0 : ℂ) 1 ⊆ D := ball_subset_closedBall
  have hrotD : ∀ (a : ℝ) z, z ∈ D → Complex.exp ((a : ℂ) * Complex.I) * z ∈ D := by
    intro a z hz
    simpa [hDdef, mem_closedBall, dist_zero_right, REG_TAN_norm_rot] using hz
  have hA1 : ContDiffOn ℝ 1 A D := hA.of_le (by exact_mod_cast le_top)
  have hw1 : ∀ n, ContDiffOn ℝ 1 (w n) D := fun n => (hw n).of_le (by exact_mod_cast le_top)
  -- continuity and bound of `v`
  have hvc : ContinuousOn v D :=
    hv.continuousOn (Filter.Frequently.of_forall fun n => (hw n).continuousOn)
  obtain ⟨M, hM⟩ := hDc.exists_bound_of_continuousOn hvc
  obtain ⟨Mf, hMf⟩ := hDc.exists_bound_of_continuousOn hf.continuousOn
  -- the step sizes
  set α : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) with hαdef
  have hαpos : ∀ j, 0 < α j := fun j => by simp only [hαdef]; positivity
  have hα0 : ∀ j, α j ≠ 0 := fun j => (hαpos j).ne'
  have hαle : ∀ j, α j ≤ 1 := fun j => by
    simp only [hαdef]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hα : Tendsto α atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- choice of the indices
  have hev : ∀ j, ∀ᶠ n in atTop,
      eLpNorm (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) P μ ≤
          ENNReal.ofReal (α j ^ 2) ∧ ∀ z ∈ D, dist (v z) (w n z) < α j ^ 2 := by
    intro j
    have h2 : 0 < α j ^ 2 := by have := hαpos j; positivity
    refine ((hres.eventually (ge_mem_nhds ?_))).and (Metric.tendstoUniformlyOn_iff.1 hv _ h2)
    simpa using h2
  choose N hN using fun j => (hev j).exists
  set W : ℕ → ℂ → ℂ := fun j => w (N j) with hWdef
  set q : ℕ → ℂ → ℂ := fun j z => (Complex.exp (-((k : ℂ) * α j) * Complex.I) *
      W j (Complex.exp ((α j : ℂ) * Complex.I) * z) - W j z) / (α j : ℂ) with hqdef
  set qv : ℕ → ℂ → ℂ := fun j z => (Complex.exp (-((k : ℂ) * α j) * Complex.I) *
      v (Complex.exp ((α j : ℂ) * Complex.I) * z) - v z) / (α j : ℂ) with hqvdef
  have hqB : ∀ j, ContDiffOn ℝ ∞ (q j) D ∧
      ∀ t, ∃ s : ℝ, q j (ccwLoop 1 t) = s • ccwLoop 1 t ^ k := fun j =>
    contDiffOn_rotate_sub_div_and_boundary k (α j) (W j) (hw (N j)) (hbd (N j))
  have hq1 : ∀ j, ContDiffOn ℝ 1 (q j) D := fun j => (hqB j).1.of_le (by exact_mod_cast le_top)
  -- `W j → v` uniformly
  have hWv : TendstoUniformlyOn W v atTop D := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 : Tendsto (fun j => α j ^ 2) atTop (𝓝 0) := by simpa using hα.pow 2
    filter_upwards [h1.eventually (gt_mem_nhds hε)] with j hj z hz
    exact ((hN j).2 z hz).trans hj
  -- bound on `W j` on `D`
  have hWM : ∀ j, ∀ z ∈ D, ‖W j z‖ ≤ M + 1 := by
    intro j z hz
    have h1 := (hN j).2 z hz
    have h2 : α j ^ 2 ≤ 1 := by
      have := hαle j; have := hαpos j; nlinarith
    rw [dist_eq_norm] at h1
    have := norm_sub_norm_le (W j z) (v z)
    have h3 : ‖W j z - v z‖ < α j ^ 2 := by rw [norm_sub_rev]; exact h1
    linarith [hM z hz]
  -- `L^p` bounds
  obtain ⟨CE, hCE⟩ := disk_riemannHilbert_estimate_zpow_zeroOrder A hA1.continuousOn k p hp1
  have hfm : AEStronglyMeasurable f μ := (hf.continuousOn.mono hball).aestronglyMeasurable measurableSet_ball
  have hWp : ∀ j, eLpNorm (W j) P μ ≤ V * ENNReal.ofReal (M + 1) := fun j =>
    REG_TAN_eLpNorm_le_of_bound p (W j) (M + 1) fun z hz => hWM j z (hball hz)
  have hfp : eLpNorm f P μ ≤ V * ENNReal.ofReal Mf :=
    REG_TAN_eLpNorm_le_of_bound p f Mf fun z hz => hMf z (hball hz)
  have hresle : ∀ j,
      eLpNorm (fun ζ => ds (W j) ζ + Complex.I * dt (W j) ζ + A ζ (W j ζ) - f ζ) P μ ≤ 1 := by
    intro j
    refine (hN j).1.trans (ENNReal.ofReal_le_one.2 ?_)
    have := hαle j; have := hαpos j; nlinarith
  set B1 : ℝ≥0∞ := CE * (1 + V * ENNReal.ofReal Mf + V * ENNReal.ofReal (M + 1)) +
    (‖(k : ℂ)‖₊ : ℝ≥0∞) * (V * ENNReal.ofReal (M + 1)) with hB1def
  have hB1 : B1 ≠ ⊤ := by
    simp only [hB1def]
    have := ENNReal.mul_ne_top hV (ENNReal.ofReal_ne_top (r := M + 1))
    have := ENNReal.mul_ne_top hV (ENNReal.ofReal_ne_top (r := Mf))
    finiteness
  have hqp : ∀ j, eLpNorm (q j) P μ ≤ B1 := by
    intro j
    refine (eLpNorm_rotate_sub_div_le k p hp1.le (W j) (hw1 (N j)) (α j) (hα0 j)).trans ?_
    refine add_le_add ?_ (mul_le_mul' le_rfl (hWp j))
    exact (hCE (W j) (hw1 (N j)) (hbd (N j)) f hfm).trans
      (mul_le_mul' le_rfl (add_le_add (add_le_add (hresle j) hfp) (hWp j)))
  -- the residuals of `q j`
  have hres' : Tendsto (fun j => eLpNorm
      (fun ζ => ds (W j) ζ + Complex.I * dt (W j) ζ + A ζ (W j ζ) - f ζ) P μ /
        ENNReal.ofReal |α j|) atTop (𝓝 0) := by
    have hup : Tendsto (fun j => ENNReal.ofReal (α j)) atTop (𝓝 0) := by
      simpa using (ENNReal.tendsto_ofReal hα)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ => bot_le) ?_
    intro j
    dsimp only
    rw [abs_of_pos (hαpos j)]
    refine ENNReal.div_le_of_le_mul ?_
    rw [← ENNReal.ofReal_mul (hαpos j).le, ← pow_two]
    exact (hN j).1
  set F : ℂ → ℂ := fun ζ => fderivWithin ℝ f D ζ (Complex.I * ζ) -
      Complex.I * ((k : ℂ) + 1) * (f ζ - A ζ (v ζ)) -
      fderivWithin ℝ A D ζ (Complex.I * ζ) (v ζ) - A ζ (Complex.I * (k : ℂ) * v ζ) with hFdef
  have hRES := tendsto_eLpNorm_residual_rotate_sub_div A hA1 k p hp1.le f hf v hvc W (fun j => hw1 (N j))
    hWv α hα0 hα hres' B1.toNNReal (fun j => by rw [ENNReal.coe_toNNReal hB1]; exact hqp j)
  have hRES' : Tendsto (fun j => eLpNorm
      (fun ζ => ds (q j) ζ + Complex.I * dt (q j) ζ + A ζ (q j ζ) - F ζ) P μ) atTop (𝓝 0) := hRES
  -- continuity and bound of `F`
  have hDu : UniqueDiffOn ℝ D := uniqueDiffOn_convex (convex_closedBall 0 1)
    ⟨0, by rw [interior_closedBall (0 : ℂ) one_ne_zero]; exact mem_ball_self one_pos⟩
  have hFc : ContinuousOn F D := by
    have hId : ContinuousOn (fun ζ : ℂ => Complex.I * ζ) D := (continuous_const.mul continuous_id).continuousOn
    have h1 := (hf.continuousOn_fderivWithin hDu le_rfl).clm_apply hId
    have h2 := ((hA1.continuousOn_fderivWithin hDu le_rfl).clm_apply hId).clm_apply hvc
    have h3 := hA1.continuousOn.clm_apply hvc
    have h4 := hA1.continuousOn.clm_apply ((continuousOn_const (c := Complex.I * (k : ℂ))).mul hvc)
    exact ((h1.sub (continuousOn_const.mul (hf.continuousOn.sub h3))).sub h2).sub h4
  obtain ⟨MF, hMF⟩ := hDc.exists_bound_of_continuousOn hFc
  have hFm : AEStronglyMeasurable F μ := (hFc.mono hball).aestronglyMeasurable measurableSet_ball
  have hFp : eLpNorm F P μ ≤ V * ENNReal.ofReal MF :=
    REG_TAN_eLpNorm_le_of_bound p F MF fun z hz => hMF z (hball hz)
  -- eventually the residual is at most one
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hRES'.eventually (ge_mem_nhds (zero_lt_one' ℝ≥0∞)))
  set B2 : ℝ≥0∞ := CE * (1 + V * ENNReal.ofReal MF + B1) ⊔ B1 with hB2def
  have hB2 : B2 ≠ ⊤ := by
    simp only [hB2def]
    have := ENNReal.mul_ne_top hV (ENNReal.ofReal_ne_top (r := MF))
    have h1 : CE * (1 + V * ENNReal.ofReal MF + B1) ≠ ⊤ := by finiteness
    exact (max_lt h1.lt_top hB1.lt_top).ne
  have hK := exists_subseq_tendstoUniformlyOn_closedBall p hp (fun i => q (i + J))
    (fun i => hq1 (i + J)) B2.toNNReal
    (fun i => by
      rw [ENNReal.coe_toNNReal hB2]; exact (hqp (i + J)).trans le_sup_right)
    (fun i => by
      rw [ENNReal.coe_toNNReal hB2]
      refine le_sup_of_le_left ((hCE (q (i + J)) (hq1 (i + J)) (hqB (i + J)).2 F hFm).trans ?_)
      exact mul_le_mul' le_rfl (add_le_add (add_le_add (hJ (i + J) (Nat.le_add_left J i)) hFp)
        (hqp (i + J))))
  obtain ⟨ψ, hψ, u, hu⟩ := hK
  set φ : ℕ → ℕ := fun i => ψ i + J with hφdef
  have hφ : Tendsto φ atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun i hi => (hi.trans (hψ.id_le i)).trans (Nat.le_add_right _ _)⟩
  have huc : ContinuousOn u D :=
    hu.continuousOn (Filter.Frequently.of_forall fun i => (hq1 (ψ i + J)).continuousOn)
  -- the quotients of `v` converge to `u`
  have hqv : TendstoUniformlyOn (fun i => qv (φ i)) u atTop D := by
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    have h2 : Tendsto (fun i => 2 * α (φ i)) atTop (𝓝 0) := by
      simpa using ((hα.comp hφ).const_mul 2)
    filter_upwards [hu (ε / 2) (by positivity), h2.eventually (gt_mem_nhds (half_pos hε))]
      with i hi hi2 z hz
    have hz' := hrotD (α (φ i)) z hz
    have e1 : ‖q (φ i) z - qv (φ i) z‖ ≤ 2 * α (φ i) := by
      have hap := hαpos (φ i)
      have hd : q (φ i) z - qv (φ i) z =
          (Complex.exp (-((k : ℂ) * α (φ i)) * Complex.I) *
            (W (φ i) (Complex.exp ((α (φ i) : ℂ) * Complex.I) * z) -
              v (Complex.exp ((α (φ i) : ℂ) * Complex.I) * z)) -
            (W (φ i) z - v z)) / (α (φ i) : ℂ) := by
        simp only [hqdef, hqvdef]; ring
      rw [hd, norm_div, Complex.norm_real, Real.norm_of_nonneg hap.le, div_le_iff₀ hap]
      have a1 : ‖W (φ i) (Complex.exp ((α (φ i) : ℂ) * Complex.I) * z) -
          v (Complex.exp ((α (φ i) : ℂ) * Complex.I) * z)‖ ≤ α (φ i) ^ 2 := by
        rw [← dist_eq_norm, dist_comm]; exact ((hN (φ i)).2 _ hz').le
      have a2 : ‖W (φ i) z - v z‖ ≤ α (φ i) ^ 2 := by
        rw [← dist_eq_norm, dist_comm]; exact ((hN (φ i)).2 _ hz).le
      calc _ ≤ ‖Complex.exp (-((k : ℂ) * α (φ i)) * Complex.I) *
            (W (φ i) (Complex.exp ((α (φ i) : ℂ) * Complex.I) * z) -
              v (Complex.exp ((α (φ i) : ℂ) * Complex.I) * z))‖ + ‖W (φ i) z - v z‖ :=
            norm_sub_le _ _
        _ ≤ α (φ i) ^ 2 + α (φ i) ^ 2 := by
            rw [norm_mul, REG_TAN_norm_twist, one_mul]; exact add_le_add a1 a2
        _ = 2 * α (φ i) * α (φ i) := by ring
    calc dist (u z) (qv (φ i) z) ≤ dist (u z) (q (φ i) z) + dist (q (φ i) z) (qv (φ i) z) :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
          refine add_lt_add_of_lt_of_le (hi z hz) ?_
          rw [dist_eq_norm]; exact e1.trans hi2.le
      _ = ε := by ring
  have hder := hasDerivAt_rotate_of_tendstoUniformlyOn k v u hvc huc (fun i => α (φ i))
    (fun i => hα0 (φ i)) (hα.comp hφ) hqv
  refine ⟨u, huc, hder, fun i => q (φ i), fun i => (hqB (φ i)).1, fun i => (hqB (φ i)).2,
    hRES'.comp hφ, hu⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (k : ℤ) (p : ℝ) (hp : 2 < p) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ 1 f (closedBall 0 1)) (hf' : ContDiffOn ℝ ∞ f (ball 0 1))
    (w : ℕ → ℂ → ℂ) (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (closedBall 0 1))
    (hbd : ∀ n t, ∃ s : ℝ, w n (ccwLoop 1 t) = s • ccwLoop 1 t ^ k)
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0))
    (v : ℂ → ℂ) (hv : TendstoUniformlyOn w v atTop (closedBall 0 1)) :
    ∃ u : ℂ → ℂ, ContinuousOn u (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, HasDerivAt
        (fun α : ℝ => Complex.exp (-((k : ℂ) * α) * Complex.I) *
          v (Complex.exp ((α : ℂ) * Complex.I) * z)) (u z) 0) ∧
      ∃ w' : ℕ → ℂ → ℂ, (∀ j, ContDiffOn ℝ ∞ (w' j) (closedBall 0 1)) ∧
        (∀ j t, ∃ s : ℝ, w' j (ccwLoop 1 t) = s • ccwLoop 1 t ^ k) ∧
        Tendsto (fun j => eLpNorm
          (fun ζ => ds (w' j) ζ + Complex.I * dt (w' j) ζ + A ζ (w' j ζ) -
            (fderivWithin ℝ f (closedBall 0 1) ζ (Complex.I * ζ) -
              Complex.I * ((k : ℂ) + 1) * (f ζ - A ζ (v ζ)) -
              fderivWithin ℝ A (closedBall 0 1) ζ (Complex.I * ζ) (v ζ) -
              A ζ (Complex.I * (k : ℂ) * v ζ))) (ENNReal.ofReal p)
            (volume.restrict (ball 0 1))) atTop (𝓝 0) ∧
        TendstoUniformlyOn w' u atTop (closedBall 0 1) :=
  disk_riemannHilbert_exists_angularDeriv_of_tendstoUniformlyOn_aux A hA k p hp f hf hf' w hw hbd hres v hv
