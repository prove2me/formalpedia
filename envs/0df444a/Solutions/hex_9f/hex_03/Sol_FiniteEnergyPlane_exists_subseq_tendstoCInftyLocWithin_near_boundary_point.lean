-- Prove2me | solution 1 for FiniteEnergyPlane.exists_subseq_tendstoCInftyLocWithin_near_boundary_point
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T10:27:21.254794+00:00
-- url     : https://prove2.me/submissions/d86e6a29-665c-47d3-808c-2a7724bbf477
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_d2.hex_d7.Thm_FiniteEnergyPlane_exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin_inter_open
import Theorems.hex_60.hex_a9.Thm_FiniteEnergyPlane_exists_isCompact_mapsTo_near_boundary_point_of_gradNorm_le
import Theorems.hex_ff.hex_fc.Thm_FiniteEnergyPlane_exists_bound_iteratedFDerivWithin_disk_inter_open_of_gradNorm_le
import Theorems.hex_78.hex_4e.Thm_FiniteEnergyPlane_energy_le_diskArea
import Theorems.hex_d0.hex_43.Thm_FiniteEnergyPlane_diskArea_lt_top
import Theorems.hex_3d.hex_ed.Thm_FiniteEnergyPlane_lintegral_energyDensity_le_liminf
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn



namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem exists_subseq_tendstoCInftyLocWithin_near_boundary_point_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ k, IsEmbeddedHoloDisk H J e z₀ K (u k))
    (hc : ∀ k, HasDiskBoundary e z₀ K (u k) (c k)) (t₀ r : ℝ) (hr : 0 < r)
    (hbd : ∀ Kc : Set ℂ, IsCompact Kc →
      Kc ⊆ (closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀} →
      ∃ M : ℝ, ∀ k, ∀ z ∈ Kc ∩ ball (0 : ℂ) 1, gradNorm H (u k) z ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ℂ → V 1,
      ContDiffOn ℝ ∞ v ((closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀}) ∧
      (∀ z ∈ (closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀}, v z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ ball (ccwLoop 1 t₀) r) v ∧
      energy H (ball 0 1 ∩ ball (ccwLoop 1 t₀) r) v < ⊤ ∧
      (∀ z ∈ sphere (0 : ℂ) 1 ∩ ball (ccwLoop 1 t₀) r, z ≠ ccwLoop 1 t₀ → v z ∈ e '' K) ∧
      TendstoCInftyLocWithin (fun k => u (φ k)) v (closedBall 0 1)
        ((ball (ccwLoop 1 t₀) r)ᶜ ∪ {ccwLoop 1 t₀}) := by
  set zs := ccwLoop 1 t₀ with hzs
  -- the point z* lies on the unit circle
  have hzs1 : ‖zs‖ = 1 := by
    rw [hzs, ccwLoop, Complex.ofReal_one, one_mul, Complex.norm_exp_ofReal_mul_I]
  have hsph : ∀ z ∈ sphere (0 : ℂ) 1, ∃ t : ℝ, ccwLoop 1 t = z := by
    intro z hz
    refine ⟨Complex.arg z / (2 * π), ?_⟩
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_mul] at h
    conv_rhs => rw [← h]
    simp only [ccwLoop, Complex.ofReal_one, one_mul]
    congr 1; push_cast; field_simp
  -- the spanning disk
  obtain ⟨ρ, hρe, hρell⟩ := he.1
  have hKρ : K ⊆ ball 0 ρ := fun z hz => by
    have h1 : ‖z‖ ≤ 1 := by simpa using hK₁ hz
    have : ‖z‖ < ρ := lt_of_le_of_lt h1 hρe.2.1
    simpa using this
  have heK : IsCompact (e '' K) := hK.image hρe.1.continuous
  have heS : ∀ x ∈ e '' K, x ∈ energySurface H := by
    rintro _ ⟨z, hz, rfl⟩
    exact hρe.2.2.1 (hKρ hz)
  -- data of each disk
  have hsm : ∀ k, ContDiffOn ℝ ∞ (u k) (closedBall 0 1) := fun k => by
    simpa using (hu k).1.2.1
  have hnz : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, u k z ≠ 0 := fun k z hz =>
    (hu k).1.2.2.1 z (by simpa using hz)
  have hhol0 : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) (u k) := fun k => by
    simpa using (hu k).1.2.2.2.1
  have hbK : ∀ k, ∀ z ∈ sphere (0 : ℂ) 1, u k z ∈ e '' K := by
    intro k z hz
    obtain ⟨t, rfl⟩ := hsph z hz
    exact ⟨c k t, ((hc k).1 t).1, ((hc k).1 t).2.symm⟩
  -- the open set U = B_r(z*) \ {z*}
  set U : Set ℂ := ball zs r \ {zs} with hUdef
  have hUo : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hW : closedBall (0 : ℂ) 1 ∩ U = (closedBall 0 1 ∩ ball zs r) \ {zs} :=
    (Set.inter_diff_assoc _ _ _).symm
  -- compact images
  have himg := exists_isCompact_mapsTo_near_boundary_point_of_gradNorm_le H hH zs hzs1 r u
    (fun k => ((hsm k).of_le (by simp)).mono fun z hz => hz.1.1)
    (fun k z hz => hnz k z hz.1.1) (fun k z hz _ => heS _ (hbK k z hz.1)) hbd
  -- uniform bounds
  have hbnd := exists_bound_iteratedFDerivWithin_disk_inter_open_of_gradNorm_le H hH J hJ e ρ hρe
    K hK hKρ (fun z hz h0 => hK₀ (((hρell.2.1 z (hKρ hz)).1 h0) ▸ hz))
    U hUo u (fun k => (hsm k).mono inter_subset_left) (fun k z hz => hhol0 k z hz.1)
    (fun k z hz => hbK k z hz.1) (fun Q hQ hQs => himg Q hQ (hW ▸ hQs))
    (fun Q hQ hQs => hbd Q hQ (hW ▸ hQs))
  -- extraction
  have hint : (interior (closedBall (0 : ℂ) 1)).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds 0 one_pos)⟩
  obtain ⟨φ, hφ, v, hvsm, hconv⟩ :=
    exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin_inter_open (convex_closedBall 0 1) hint U
      hUo u (fun k => (hsm k).mono inter_subset_left)
      (fun Kc hKs hKc m => hbnd Kc hKc hKs m)
  -- pointwise convergence of values
  have hpt : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ U,
      Tendsto (fun k => u (φ k) z) atTop (𝓝 (v z)) := by
    intro z hz
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1
      (hconv {z} (singleton_subset_iff.2 hz) isCompact_singleton 0) ε hε] with k hk
    have h := hk z (mem_singleton z)
    rwa [dist_iteratedFDerivWithin_zero, dist_comm] at h
  -- pointwise convergence of first derivatives at interior points
  have hnhds : ∀ z ∈ ball (0 : ℂ) 1 ∩ U, closedBall (0 : ℂ) 1 ∩ U ∈ 𝓝 z := fun z hz =>
    Filter.inter_mem (closedBall_mem_nhds_of_mem hz.1) (hUo.mem_nhds hz.2)
  have hcl : ∀ z ∈ ball (0 : ℂ) 1, closedBall (0 : ℂ) 1 ∈ 𝓝 z := fun z hz =>
    closedBall_mem_nhds_of_mem hz
  have hfd : ∀ z ∈ ball (0 : ℂ) 1 ∩ U,
      Tendsto (fun k => fderiv ℝ (u (φ k)) z) atTop (𝓝 (fderiv ℝ v z)) := by
    intro z hz
    have hzc : z ∈ closedBall (0 : ℂ) 1 ∩ U := ⟨ball_subset_closedBall hz.1, hz.2⟩
    have hud : UniqueDiffWithinAt ℝ (closedBall (0 : ℂ) 1) z :=
      uniqueDiffOn_convex (convex_closedBall 0 1) hint z hzc.1
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1
      (hconv {z} (singleton_subset_iff.2 hzc) isCompact_singleton 1) ε hε] with k hk
    have h := hk z (mem_singleton z)
    rwa [dist_iteratedFDerivWithin_one _ _ hud hud, dist_comm,
      fderivWithin_of_mem_nhds (hcl z hz.1), fderivWithin_of_mem_nhds (hcl z hz.1)] at h
  -- nonvanishing limit
  have hv0 : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ U, v z ≠ 0 := by
    intro z hz
    obtain ⟨K', hK'c, hK'0, hK'⟩ := himg {z} isCompact_singleton
      (singleton_subset_iff.2 (hW ▸ hz))
    have : v z ∈ K' := hK'c.isClosed.mem_of_tendsto (hpt z hz)
      (Eventually.of_forall fun k => hK' (φ k) z (mem_singleton z))
    exact fun h => hK'0 (h ▸ this)
  -- the interior part
  have hballU : ball (0 : ℂ) 1 ∩ ball zs r ⊆ ball 0 1 ∩ U := by
    intro z hz
    refine ⟨hz.1, hz.2, fun h => ?_⟩
    have h1 : ‖z‖ < 1 := by simpa using hz.1
    rw [mem_singleton_iff.1 h, hzs1] at h1
    exact lt_irrefl _ h1
  have hJt := jtilde_isAlmostComplexOn H hH J hJ
  have hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ ball zs r) v := by
    intro z hz
    have hzU := hballU hz
    have hzc : z ∈ closedBall (0 : ℂ) 1 ∩ U := ⟨ball_subset_closedBall hzU.1, hzU.2⟩
    have hdiff : DifferentiableAt ℝ v z :=
      ((hvsm.differentiableOn (by simp)) z hzc).differentiableAt (hnhds z hzU)
    refine ⟨hdiff, ?_⟩
    have hJc : ContinuousAt (Jtilde H J) (v z) :=
      hJt.1.2.1.continuousOn.continuousAt (hJt.1.1.mem_nhds (hv0 z hzc))
    have hJlim : Tendsto (fun k => Jtilde H J (u (φ k) z)) atTop (𝓝 (Jtilde H J (v z))) :=
      hJc.tendsto.comp (hpt z hzc)
    have hlim : Tendsto (fun k => JHolomorphic.dbarJ (Jtilde H J) (u (φ k)) z) atTop
        (𝓝 (JHolomorphic.dbarJ (Jtilde H J) v z)) := by
      have hA := ((ContinuousLinearMap.apply ℝ (V 1) (1 : ℂ)).continuous.tendsto _).comp
        (hfd z hzU)
      have hB := ((ContinuousLinearMap.apply ℝ (V 1) Complex.I).continuous.tendsto _).comp
        (hfd z hzU)
      have hC := (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hJlim.prodMk_nhds hB)
      unfold JHolomorphic.dbarJ
      simpa [Function.comp_def] using hA.add hC
    have hzero : ∀ k, JHolomorphic.dbarJ (Jtilde H J) (u (φ k)) z = 0 := fun k =>
      (hhol0 (φ k) z hzU.1).2
    simp only [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  -- finite energy
  have hWo : IsOpen (ball (0 : ℂ) 1 ∩ ball zs r) := isOpen_ball.inter isOpen_ball
  have hdisk : ∀ k, energy H (ball 0 1) (u k) ≤ diskArea e := by
    intro k
    have h := (hu k).1
    have hdc : IsDiskCurve H J e z₀ (closedBall 0 1) ∅ (u k) := by
      obtain ⟨c', hc'⟩ := h.2.2.2.2.2
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, c',
        fun t => ⟨hK₁ (hc'.1 t).1, (hc'.1 t).2⟩, hc'.2⟩
    simpa using energy_le_diskArea H hH J hJ P e z₀ he ∅ (u k) hdc (by simp)
  have hE : energy H (ball 0 1 ∩ ball zs r) v ≤ diskArea e := by
    refine iSup₂_le fun ψ hψ => ?_
    have hF := lintegral_energyDensity_le_liminf H hH J hJ _ hWo (fun k => u (φ k)) v
      (Eventually.of_forall fun k =>
        ⟨((hsm _).of_le (by simp)).mono fun z hz => ball_subset_closedBall hz.1,
          fun z hz => hnz _ z (ball_subset_closedBall hz.1)⟩)
      ((hvsm.of_le (by simp)).mono fun z hz =>
        ⟨ball_subset_closedBall (hballU hz).1, (hballU hz).2⟩)
      (fun z hz => hv0 z ⟨ball_subset_closedBall (hballU hz).1, (hballU hz).2⟩)
      (fun z hz => ⟨hpt z ⟨ball_subset_closedBall (hballU hz).1, (hballU hz).2⟩,
        hfd z (hballU hz)⟩) ψ (hψ.1.of_le (by simp))
    refine hF.trans (liminf_le_of_frequently_le (Eventually.frequently
      (Eventually.of_forall fun k => ?_)))
    calc ∫⁻ z in ball (0 : ℂ) 1 ∩ ball zs r, ENNReal.ofReal (energyDensity H ψ (u (φ k)) z)
        ≤ ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (energyDensity H ψ (u (φ k)) z) :=
          lintegral_mono_set inter_subset_left
      _ ≤ energy H (ball 0 1) (u (φ k)) :=
          le_iSup₂ (f := fun (ψ : ℝ → ℝ) (_ : Admissible ψ) =>
            ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (energyDensity H ψ (u (φ k)) z)) ψ hψ
      _ ≤ diskArea e := hdisk _
  refine ⟨φ, hφ, v, hW ▸ hvsm, fun z hz => hv0 z (hW ▸ hz), hhol,
    lt_of_le_of_lt hE (diskArea_lt_top e (hρe.1.of_le (by simp))), ?_, ?_⟩
  · intro z hz hne
    have hzc : z ∈ closedBall (0 : ℂ) 1 ∩ U :=
      ⟨sphere_subset_closedBall hz.1, hz.2, hne⟩
    exact heK.isClosed.mem_of_tendsto (hpt z hzc)
      (Eventually.of_forall fun k => hbK (φ k) z hz.1)
  · intro Kc hKc hKcc m
    refine hconv Kc (fun z hz => ?_) hKcc m
    obtain ⟨hz1, hz2⟩ := hKc hz
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hz2
    exact ⟨hz1, hz2.1, hz2.2⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ k, IsEmbeddedHoloDisk H J e z₀ K (u k))
    (hc : ∀ k, HasDiskBoundary e z₀ K (u k) (c k)) (t₀ r : ℝ) (hr : 0 < r)
    (hbd : ∀ Kc : Set ℂ, IsCompact Kc →
      Kc ⊆ (closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀} →
      ∃ M : ℝ, ∀ k, ∀ z ∈ Kc ∩ ball (0 : ℂ) 1, gradNorm H (u k) z ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ℂ → V 1,
      ContDiffOn ℝ ∞ v ((closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀}) ∧
      (∀ z ∈ (closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀}, v z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ ball (ccwLoop 1 t₀) r) v ∧
      energy H (ball 0 1 ∩ ball (ccwLoop 1 t₀) r) v < ⊤ ∧
      (∀ z ∈ sphere (0 : ℂ) 1 ∩ ball (ccwLoop 1 t₀) r, z ≠ ccwLoop 1 t₀ → v z ∈ e '' K) ∧
      TendstoCInftyLocWithin (fun k => u (φ k)) v (closedBall 0 1)
        ((ball (ccwLoop 1 t₀) r)ᶜ ∪ {ccwLoop 1 t₀}) :=
  exists_subseq_tendstoCInftyLocWithin_near_boundary_point_aux H hH J hJ P e z₀ he K hK hK₁ hK₀ u c hu hc t₀ r hr hbd
