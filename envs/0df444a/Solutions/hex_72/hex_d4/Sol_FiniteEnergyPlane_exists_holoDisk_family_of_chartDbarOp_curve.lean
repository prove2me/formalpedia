-- Prove2me | solution 1 for FiniteEnergyPlane.exists_holoDisk_family_of_chartDbarOp_curve
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-08T16:52:16.766146+00:00
-- url     : https://prove2.me/submissions/49ebb34a-90b7-409f-810d-1de2a3f215e7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets
import Theorems.hex_ac.hex_ff.Thm_FiniteEnergyPlane_exists_clm_rep_of_diskW2p
import Theorems.hex_56.hex_bb.Thm_FiniteEnergyPlane_exists_chartDbarMap_mem_diskW1p
import Theorems.hex_50.hex_1e.Thm_FiniteEnergyPlane_isJHolomorphicOn_of_chartDbarMap_fst_eq_zero
import Theorems.hex_d0.hex_32.Thm_FiniteEnergyPlane_contDiffOn_family_of_isJHolomorphicOn_totallyReal
import Theorems.hex_78.hex_1d.Thm_FiniteEnergyPlane_contDiffOn_closedBall_of_totallyReal_boundary
import Theorems.hex_5a.hex_b8.Thm_FiniteEnergyPlane_exists_chart_margin_of_isEmbeddedHoloDisk
import Theorems.hex_fb.hex_92.Thm_FiniteEnergyPlane_isCompl_range_fderiv_map_jtilde
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_f6.hex_0d.Thm_FiniteEnergyPlane_memLp_four_diskMeasure_of_continuousOn
import Theorems.hex_1a.hex_6a.Thm_FiniteEnergyPlane_eqOn_closedBall_of_ae_eq_diskMeasure
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.Deriv.Prod



/-! D-R `exists_holoDisk_family_of_chartDbarOp_curve` 72d4a527: glue over REP, MEM, HOL, JNT. -/

set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem drf_norm_ccwLoop (t : ℝ) : ‖ccwLoop 1 t‖ = 1 := by
  unfold ccwLoop
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
  simp

theorem drf_continuous_ccwLoop : Continuous (ccwLoop 1) := by
  unfold ccwLoop
  fun_prop

theorem drf_exists_ccwLoop (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : ∃ t : ℝ, z = ccwLoop 1 t := by
  refine ⟨Complex.arg z / (2 * π), ?_⟩
  have hz1 : ‖z‖ = 1 := by simpa using hz
  have h2 : 2 * π * (Complex.arg z / (2 * π)) = Complex.arg z := by
    field_simp
  unfold ccwLoop
  rw [h2]
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [hz1]

set_option maxHeartbeats 1000000 in
theorem exists_holoDisk_family_of_chartDbarOp_curve_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (Φ : ℂ × V 1 → V 1) (γS : ℝ → V 1 → ℂ)
    (r K : ℝ) (hr : 0 < r) (hK : 0 ≤ K)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1))
    (hγS : Continuous (fun q : ℝ × V 1 => γS q.1 q.2))
    (hγSK : ∀ t v, ‖γS t v - c₀ t‖ ≤ K * ‖v‖)
    (hγSb : ∀ t, ∀ v ∈ Set.range (fderiv ℝ e (c₀ t)), ‖v‖ < r →
        γS t v ∈ ball (0 : ℂ) 1 ∧ Φ (ccwLoop 1 t, v) = e (γS t v))
    (ξ : ℂ → V 1) (hξ : ξ ∈ diskTangentSections e c₀) (hmem : diskJet2 ξ ∈ diskW2p e c₀)
    (l : ℕ) :
    ∃ δ > 0, ∀ (s : ℝ) (γ : ℝ → diskW2p e c₀), 0 < s → ContDiffOn ℝ ∞ γ (Set.Ioo (-s) s) →
      γ 0 = 0 → HasDerivAt γ ⟨_, hmem⟩ 0 →
      (∀ t ∈ Set.Ioo (-s) s, γ t ∈ ball 0 δ ∧ chartDbarOp e c₀ Φ (Jtilde H J₀) (γ t) = 0) →
      ∃ ε > 0, ∃ Ψ : ℝ × ℂ → V 1,
        ContDiffOn ℝ l Ψ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, Ψ (0, z) = u₀ z) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1,
          fderivWithin ℝ Ψ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) (0, z) (1, 0) = ξ z) ∧
        ∀ τ ∈ Set.Ioo (-ε) ε, ∃ c : ℝ → ℂ,
          ContDiffOn ℝ ∞ (fun z => Ψ (τ, z)) (closedBall 0 1) ∧
          JHolomorphic.IsJHolomorphicOn (Jtilde H J₀) (ball 0 1) (fun z => Ψ (τ, z)) ∧
          Continuous c ∧ ∀ t, c t ∈ ball (0 : ℂ) 1 ∧ Ψ (τ, ccwLoop 1 t) = e (c t) := by
  classical
  obtain ⟨C, hC0, ev, dev, hevC, hev⟩ := exists_clm_rep_of_diskW2p e c₀
  have hJA : JHolomorphic.IsAlmostComplexOn (Jtilde H J₀) {y | y ≠ 0} :=
    (jtilde_isAlmostComplexOn H hH J₀ hJ₀).1
  have hΦbd : ∀ t, ∀ v ∈ Set.range (fderiv ℝ e (c₀ t)), ‖v‖ < r →
      Φ (ccwLoop 1 t, v) ∈ e '' ball 0 1 := fun t v hv hvr =>
    ⟨γS t v, (hγSb t v hv hvr).1, (hγSb t v hv hvr).2.symm⟩
  obtain ⟨δs, hδs0, hδsr, Kc, hKc, hKcρ, hz₀K, hmar, hbdK⟩ :=
    exists_chart_margin_of_isEmbeddedHoloDisk H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ r hr Φ hΦ
      hΦ0 hΦbd
  have hΦO : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) ∈ {y : V 1 | y ≠ 0} := fun z hz =>
    (hmar z hz 0 (by simp; linarith)).1
  obtain ⟨δM, hδM0, hmemM⟩ := exists_chartDbarMap_mem_diskW1p e c₀ Φ r hr hΦ (Jtilde H J₀)
    {y | y ≠ 0} hJA.1 hJA.2.1 hΦO
  have htr : ∀ y ∈ Kc, IsCompl (LinearMap.range (fderiv ℝ e y : ℂ →ₗ[ℝ] V 1))
      ((LinearMap.range (fderiv ℝ e y : ℂ →ₗ[ℝ] V 1)).map (Jtilde H J₀ (e y) : V 1 →ₗ[ℝ] V 1)) := by
    intro y hy
    refine isCompl_range_fderiv_map_jtilde H hH J₀ hJ₀ e ρ he y (hKcρ hy) ?_
    intro h0
    have : y = z₀ := (hz₀.2.1 y (hKcρ hy)).1 h0
    exact hz₀K (this ▸ hy)
  refine ⟨min δM (δs / (C + 1)), lt_min hδM0 (by positivity), ?_⟩
  intro s γ hs hγ hγ0 hγd hγz
  have hsmall : ∀ τ ∈ Set.Ioo (-s) s, ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖ev z (γ τ)‖ ≤ δs ∧ ‖ev z (γ τ)‖ < r := by
    intro τ hτ z hz
    have h1 := (ev z).le_opNorm (γ τ)
    have h2 : ‖γ τ‖ < δs / (C + 1) := by
      have := (hγz τ hτ).1
      rw [mem_ball_zero_iff] at this
      exact this.trans_le (min_le_right _ _)
    have h3 : ‖ev z‖ * ‖γ τ‖ ≤ C * ‖γ τ‖ :=
      mul_le_mul_of_nonneg_right (hevC z hz).1 (norm_nonneg _)
    have h5 : (C + 1) * ‖γ τ‖ < δs := by
      rw [lt_div_iff₀ (by linarith)] at h2
      linarith
    have h4 : C * ‖γ τ‖ ≤ (C + 1) * ‖γ τ‖ := by nlinarith [norm_nonneg (γ τ)]
    exact ⟨by linarith, by linarith⟩
  have hhol : ∀ τ ∈ Set.Ioo (-s) s,
      JHolomorphic.IsJHolomorphicOn (Jtilde H J₀) (ball 0 1) (fun z => Φ (z, ev z (γ τ))) := by
    intro τ hτ
    have hn : ‖γ τ‖ < δM := by
      have := (hγz τ hτ).1
      rw [mem_ball_zero_iff] at this
      exact this.trans_le (min_le_left _ _)
    have hm := hmemM (γ τ) hn
    have h0 : chartDbarMap Φ (Jtilde H J₀) ((γ τ : diskW2p e c₀) : DiskJet2) = 0 := by
      have h := (hγz τ hτ).2
      unfold chartDbarOp at h
      rw [dif_pos hm] at h
      have := congrArg Subtype.val h
      simpa using this
    obtain ⟨hc1, -, hae0, hae1, -⟩ := hev (γ τ)
    refine isJHolomorphicOn_of_chartDbarMap_fst_eq_zero Φ r hΦ (Jtilde H J₀) {y | y ≠ 0} hJA.1
      hJA.2.1.continuousOn _ _ hc1 hae0 hae1
      (fun z hz => mem_ball_zero_iff.2 (hsmall τ hτ z hz).2)
      (fun z hz => (hmar z hz _ (hsmall τ hτ z hz).1).1) ?_
    rw [h0]
    rfl
  have hc1u : ∀ τ ∈ Set.Ioo (-s) s,
      ContDiffOn ℝ 1 (fun z => Φ (z, ev z (γ τ))) (closedBall 0 1) := by
    intro τ hτ
    have hp : ContDiffOn ℝ 1 (fun z => (z, ev z (γ τ))) (closedBall 0 1) :=
      contDiffOn_id.prodMk (hev (γ τ)).1
    exact (hΦ.of_le (by exact_mod_cast le_top)).comp hp
      (fun z hz => ⟨hz, mem_ball_zero_iff.2 (hsmall τ hτ z hz).2⟩)
  have hbdK' : ∀ τ ∈ Set.Ioo (-s) s, ∀ z ∈ sphere (0 : ℂ) 1, Φ (z, ev z (γ τ)) ∈ e '' Kc := by
    intro τ hτ z hz
    obtain ⟨t, rfl⟩ := drf_exists_ccwLoop z hz
    have hzD : ccwLoop 1 t ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, drf_norm_ccwLoop]
    exact hbdK t _ ((hev (γ τ)).2.2.2.2 t) (hsmall τ hτ _ hzD).1
  have hsm : ∀ τ ∈ Set.Ioo (-s) s,
      ContDiffOn ℝ ∞ (fun z => Φ (z, ev z (γ τ))) (closedBall 0 1) := fun τ hτ =>
    contDiffOn_closedBall_of_totallyReal_boundary (Jtilde H J₀) {y | y ≠ 0} hJA e (ball 0 ρ)
      isOpen_ball he.1.contDiffOn he.2.2.2.1 he.2.2.2.2 Kc hKc hKcρ htr _ (hc1u τ hτ) (hhol τ hτ)
      (fun z hz => (hmar z hz _ (hsmall τ hτ z hz).1).1) (hbdK' τ hτ)
  have hjoint : ContDiffOn ℝ ((max l 1 : ℕ) : WithTop ℕ∞)
      (fun p : ℝ × ℂ => Φ (p.2, ev p.2 (γ p.1))) (Set.Ioo (-s) s ×ˢ closedBall 0 1) :=
    contDiffOn_family_of_isJHolomorphicOn_totallyReal (Jtilde H J₀) {y | y ≠ 0} hJA e (ball 0 ρ)
      isOpen_ball he.1.contDiffOn he.2.2.2.1 he.2.2.2.2 Kc hKc hKcρ htr Φ (ball 0 r) isOpen_ball hΦ
      ev dev C (fun y => ⟨(hev y).1, (hev y).2.1⟩) hevC (Set.Ioo (-s) s) isOpen_Ioo γ hγ
      (fun τ hτ z hz => ⟨mem_ball_zero_iff.2 (hsmall τ hτ z hz).2,
        (hmar z hz _ (hsmall τ hτ z hz).1).1⟩) hhol hbdK' (max l 1)
  refine ⟨s, hs, fun p : ℝ × ℂ => Φ (p.2, ev p.2 (γ p.1)), ?_, ?_, ?_, ?_⟩
  · exact hjoint.of_le (by exact_mod_cast le_max_left l 1)
  · intro z hz
    show Φ (z, ev z (γ 0)) = u₀ z
    rw [hγ0, map_zero]
    exact (hΦ0 z hz).1
  · intro z hz
    have h0mem : ((0 : ℝ), z) ∈ Set.Ioo (-s) s ×ˢ closedBall (0 : ℂ) 1 :=
      ⟨⟨by linarith, hs⟩, hz⟩
    have hdiff := (hjoint.differentiableOn (by simp)) _ h0mem
    have hpath : HasDerivWithinAt (fun τ : ℝ => (τ, z)) ((1 : ℝ), (0 : ℂ)) (Set.Ioo (-s) s) 0 :=
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z)).hasDerivWithinAt
    have hcomp := hdiff.hasFDerivWithinAt.comp_hasDerivWithinAt (0 : ℝ) hpath
      (fun τ hτ => (Set.mk_mem_prod hτ hz : (τ, z) ∈ Set.Ioo (-s) s ×ˢ closedBall (0 : ℂ) 1))
    have hcomp' : HasDerivAt (fun τ : ℝ => Φ (z, ev z (γ τ)))
        (fderivWithin ℝ (fun p : ℝ × ℂ => Φ (p.2, ev p.2 (γ p.1)))
          (Set.Ioo (-s) s ×ˢ closedBall 0 1) (0, z) (1, 0)) 0 :=
      hcomp.hasDerivAt (Ioo_mem_nhds (by linarith) hs)
    have hevd : HasDerivAt (fun τ => ev z (γ τ)) (ev z ⟨diskJet2 ξ, hmem⟩) 0 :=
      (ev z).hasFDerivAt.comp_hasDerivAt 0 hγd
    have hΦd : HasFDerivAt (fun w => Φ (z, w)) (ContinuousLinearMap.id ℝ (V 1)) (ev z (γ 0)) := by
      rw [hγ0, map_zero, ← (hΦ0 z hz).2]
      have hsl : ContDiffOn ℝ ∞ (fun w => Φ (z, w)) (ball 0 r) :=
        hΦ.comp (contDiffOn_const.prodMk contDiffOn_id) (fun w hw => ⟨hz, hw⟩)
      exact ((hsl.contDiffAt (ball_mem_nhds 0 hr)).differentiableAt
        (by simp)).hasFDerivAt
    have hd := hΦd.comp_hasDerivAt (0 : ℝ) hevd
    have hrep : ev z ⟨diskJet2 ξ, hmem⟩ = ξ z := by
      have hξc : ContinuousOn ξ (closedBall 0 1) := hξ.1.continuousOn
      have hae : (fun z => ev z ⟨diskJet2 ξ, hmem⟩) =ᵐ[diskMeasure] ξ := by
        have h1 := (hev ⟨diskJet2 ξ, hmem⟩).2.2.1
        have h2 : ((diskJet2 ξ).1 : ℂ → V 1) =ᵐ[diskMeasure] ξ := by
          show ((diskLpOrZero ξ : DiskLp (V 1)) : ℂ → V 1) =ᵐ[diskMeasure] ξ
          unfold diskLpOrZero
          rw [dif_pos (memLp_four_diskMeasure_of_continuousOn ξ hξc)]
          exact MemLp.coeFn_toLp _
        exact h1.symm.trans h2
      exact eqOn_closedBall_of_ae_eq_diskMeasure _ _ (hev _).1.continuousOn hξc hae hz
    rw [hcomp'.unique hd, ContinuousLinearMap.id_apply, hrep]
  · intro τ hτ
    refine ⟨fun t => γS t (ev (ccwLoop 1 t) (γ τ)), hsm τ hτ, hhol τ hτ, ?_, ?_⟩
    · have hcont : Continuous (fun t => ev (ccwLoop 1 t) (γ τ)) :=
        (hev (γ τ)).1.continuousOn.comp_continuous drf_continuous_ccwLoop
          (fun t => by rw [mem_closedBall_zero_iff, drf_norm_ccwLoop])
      exact hγS.comp (continuous_id.prodMk hcont)
    · intro t
      have hzD : ccwLoop 1 t ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, drf_norm_ccwLoop]
      exact hγSb t _ ((hev (γ τ)).2.2.2.2 t) (hsmall τ hτ _ hzD).2

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (Φ : ℂ × V 1 → V 1) (γS : ℝ → V 1 → ℂ)
    (r K : ℝ) (hr : 0 < r) (hK : 0 ≤ K)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1))
    (hγS : Continuous (fun q : ℝ × V 1 => γS q.1 q.2))
    (hγSK : ∀ t v, ‖γS t v - c₀ t‖ ≤ K * ‖v‖)
    (hγSb : ∀ t, ∀ v ∈ Set.range (fderiv ℝ e (c₀ t)), ‖v‖ < r →
        γS t v ∈ ball (0 : ℂ) 1 ∧ Φ (ccwLoop 1 t, v) = e (γS t v))
    (ξ : ℂ → V 1) (hξ : ξ ∈ diskTangentSections e c₀) (hmem : diskJet2 ξ ∈ diskW2p e c₀)
    (l : ℕ) :
    ∃ δ > 0, ∀ (s : ℝ) (γ : ℝ → diskW2p e c₀), 0 < s → ContDiffOn ℝ ∞ γ (Set.Ioo (-s) s) →
      γ 0 = 0 → HasDerivAt γ ⟨_, hmem⟩ 0 →
      (∀ t ∈ Set.Ioo (-s) s, γ t ∈ ball 0 δ ∧ chartDbarOp e c₀ Φ (Jtilde H J₀) (γ t) = 0) →
      ∃ ε > 0, ∃ Ψ : ℝ × ℂ → V 1,
        ContDiffOn ℝ l Ψ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, Ψ (0, z) = u₀ z) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1,
          fderivWithin ℝ Ψ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) (0, z) (1, 0) = ξ z) ∧
        ∀ τ ∈ Set.Ioo (-ε) ε, ∃ c : ℝ → ℂ,
          ContDiffOn ℝ ∞ (fun z => Ψ (τ, z)) (closedBall 0 1) ∧
          JHolomorphic.IsJHolomorphicOn (Jtilde H J₀) (ball 0 1) (fun z => Ψ (τ, z)) ∧
          Continuous c ∧ ∀ t, c t ∈ ball (0 : ℂ) 1 ∧ Ψ (τ, ccwLoop 1 t) = e (c t) :=
  exists_holoDisk_family_of_chartDbarOp_curve_aux H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ Φ γS r K hr hK hΦ hΦ0 hγS hγSK hγSb ξ hξ hmem l
