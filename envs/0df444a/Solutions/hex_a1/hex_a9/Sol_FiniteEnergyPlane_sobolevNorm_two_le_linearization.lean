-- Prove2me | solution 1 for FiniteEnergyPlane.sobolevNorm_two_le_linearization
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T22:08:03.881773+00:00
-- url     : https://prove2.me/submissions/d78fb730-f64d-45ca-b4e6-6189ebc7a4d8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
import Mathlib
import Theorems.hex_68.hex_e4.Thm_FiniteEnergyPlane_fderivWithin_ccwLoop_mem_range_fderiv
import Theorems.hex_b7.hex_f1.Thm_FiniteEnergyPlane_exists_normalFrame_of_isEmbeddedHoloDisk
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_e0.hex_7a.Thm_FiniteEnergyPlane_deriv_dbarJ_add_smul_frame
import Theorems.hex_66.hex_c9.Thm_FiniteEnergyPlane_exists_real_smul_of_add_mem_range
import Theorems.hex_27.hex_02.Thm_FiniteEnergyPlane_disk_riemannHilbert_estimate
import Theorems.hex_da.hex_f5.Thm_DbarRegularity_sobolevNorm_add_le
import Theorems.hex_5a.hex_be.Thm_DbarRegularity_sobolevNorm_le_of_eq_clm_apply
import Theorems.hex_35.hex_fc.Thm_FiniteEnergyPlane_disk_sobolevNorm_two_le_dbar



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem krc_eLpNorm_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (p : ℝ≥0∞) (C : ℝ≥0) (f : ℂ → E) (g : ℂ → F)
    (h : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C * ‖g z‖) :
    eLpNorm f p (volume.restrict (ball 0 1)) ≤ C * eLpNorm g p (volume.restrict (ball 0 1)) := by
  have h' := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (ae_restrict_of_forall_mem (μ := volume) measurableSet_ball h) p
  simpa using h'

theorem krc_bound {E : Type*} [NormedAddCommGroup E] (T : ℂ → E)
    (hT : ContinuousOn T (closedBall 0 1)) : ∃ C : ℝ≥0, ∀ z ∈ closedBall (0 : ℂ) 1, ‖T z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hT
  exact ⟨C.toNNReal, fun z hz => (hC z hz).trans (Real.le_coe_toNNReal C)⟩

theorem krc_eLpNorm_add_le {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    (p : ℝ≥0∞) (hp : 1 ≤ p) (f₁ f₂ : ℂ → E)
    (h₁ : ContinuousOn f₁ (ball 0 1)) (h₂ : ContinuousOn f₂ (ball 0 1)) :
    eLpNorm (fun z => f₁ z + f₂ z) p (volume.restrict (ball 0 1)) ≤
      eLpNorm f₁ p (volume.restrict (ball 0 1)) + eLpNorm f₂ p (volume.restrict (ball 0 1)) :=
  eLpNorm_add_le (h₁.aestronglyMeasurable measurableSet_ball)
    (h₂.aestronglyMeasurable measurableSet_ball) hp

theorem krc_eLpNorm_congr {E : Type*} [NormedAddCommGroup E] (p : ℝ≥0∞) (f g : ℂ → E)
    (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) :
    eLpNorm f p (volume.restrict (ball 0 1)) = eLpNorm g p (volume.restrict (ball 0 1)) :=
  eLpNorm_congr_ae (ae_restrict_of_forall_mem measurableSet_ball h)


end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem e_cd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {s : Set E} (n : ℕ) (h : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ n f s :=
  h.of_le (by exact_mod_cast le_top)

theorem e_add_le {u v Z : ℝ≥0∞} {c d : ℝ≥0} (hu : u ≤ c * Z) (hv : v ≤ d * Z) :
    u + v ≤ ((c + d : ℝ≥0) : ℝ≥0∞) * Z := by
  rw [ENNReal.coe_add, add_mul]; exact add_le_add hu hv

theorem e_mul_le {u Z : ℝ≥0∞} {c : ℝ≥0} (k : ℝ≥0) (hu : u ≤ c * Z) :
    (k : ℝ≥0∞) * u ≤ ((k * c : ℝ≥0) : ℝ≥0∞) * Z := by
  rw [ENNReal.coe_mul, mul_assoc]; gcongr

theorem e_sobolevNorm_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ≥0∞)
    (U : Set ℂ) (f : ℂ → E) :
    DbarRegularity.sobolevNorm 1 p U f =
      eLpNorm f p (volume.restrict U) + eLpNorm (fun z => fderiv ℝ f z) p (volume.restrict U) := by
  unfold DbarRegularity.sobolevNorm
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  congr 1
  · exact eLpNorm_congr_norm_ae (Eventually.of_forall fun z => norm_iteratedFDeriv_zero)
  · exact eLpNorm_congr_norm_ae (Eventually.of_forall fun z => norm_iteratedFDeriv_one _)

theorem e_eLpNorm_le_sobolevNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (p : ℝ≥0∞) (U : Set ℂ) (f : ℂ → E) :
    eLpNorm f p (volume.restrict U) ≤ DbarRegularity.sobolevNorm k p U f := by
  unfold DbarRegularity.sobolevNorm
  calc eLpNorm f p (volume.restrict U)
      = eLpNorm (iteratedFDeriv ℝ 0 f) p (volume.restrict U) :=
        (eLpNorm_congr_norm_ae (Eventually.of_forall fun z => norm_iteratedFDeriv_zero)).symm
    _ ≤ _ := Finset.single_le_sum (f := fun j => eLpNorm (iteratedFDeriv ℝ j f) p (volume.restrict U))
        (fun _ _ => zero_le') (Finset.mem_range.2 (Nat.succ_pos k))

theorem e_sobolevNorm_one_le_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ≥0∞) (U : Set ℂ) (f : ℂ → E) :
    DbarRegularity.sobolevNorm 1 p U f ≤ DbarRegularity.sobolevNorm 2 p U f := by
  unfold DbarRegularity.sobolevNorm
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by norm_num))

theorem e_dbar_contDiffOn (w : ℂ → ℂ) (hw : ContDiffOn ℝ ∞ w (closedBall 0 1)) :
    ContDiffOn ℝ ∞ (fun z => ds w z + Complex.I * dt w z) (ball 0 1) := by
  have hf : ContDiffOn ℝ ∞ (fderiv ℝ w) (ball 0 1) :=
    (hw.mono ball_subset_closedBall).fderiv_of_isOpen isOpen_ball (by simp)
  exact (hf.clm_apply contDiffOn_const).add (contDiffOn_const.mul (hf.clm_apply contDiffOn_const))

theorem e_hasLoopWind_const (c : ℂ) (hc : c ≠ 0) : HasLoopWind (fun _ => c) ((0 : ℕ) : ℤ) := by
  refine ⟨continuous_const, fun _ => rfl, fun _ => hc, fun _ => Complex.arg c, continuous_const,
    fun _ => ?_, by simp⟩
  exact (Complex.norm_mul_exp_arg_mul_I c).symm

theorem e_uniqueDiffOn : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
  uniqueDiffOn_convex (convex_closedBall 0 1) (by
    rw [interior_closedBall (0 : ℂ) one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)

theorem e_norm_ccwLoop (t : ℝ) : ‖ccwLoop 1 t‖ = 1 := by
  unfold ccwLoop
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; simp

theorem e_ccwLoop_mem (t : ℝ) : ccwLoop 1 t ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall, dist_zero_right, e_norm_ccwLoop]

theorem e_ccwLoop_ne (t : ℝ) : ccwLoop 1 t ≠ 0 := by
  intro h; have := e_norm_ccwLoop t; rw [h, norm_zero] at this; exact zero_ne_one this

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem sobolevNorm_two_le_linearization_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ ξ g : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) →
      (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) →
      (∀ z ∈ ball (0 : ℂ) 1,
        deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = g z) →
      DbarRegularity.sobolevNorm 2 p (ball 0 1) ξ ≤
        C * (DbarRegularity.sobolevNorm 1 p (ball 0 1) g + eLpNorm ξ p (volume.restrict (ball 0 1))) := by
  classical
  set D : Set ℂ := closedBall 0 1 with hD
  set J := Jtilde H J₀ with hJdef
  set μ : Measure ℂ := volume.restrict (ball (0 : ℂ) 1) with hμ
  have hp1 : (1 : ℝ≥0∞) ≤ p := one_le_two.trans hp.le
  have hp1' : (1 : ℝ≥0∞) < p := lt_of_lt_of_le (by norm_num) hp.le
  have hpeq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp'.ne
  have hpr : (1 : ℝ) < p.toReal := by
    have h := ENNReal.toReal_strict_mono hp'.ne hp1'
    simpa using h
  obtain ⟨N, hN, hNJ, hNinj, hNb⟩ :=
    exists_normalFrame_of_isEmbeddedHoloDisk H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀
  have hu₀' := hu₀
  obtain ⟨⟨-, hu, hu0, -, -, -⟩, -⟩ := hu₀'
  simp only [Finset.coe_empty, Set.diff_empty] at hu hu0
  have hDU : UniqueDiffOn ℝ D := e_uniqueDiffOn
  have hBD : ball (0 : ℂ) 1 ⊆ D := ball_subset_closedBall
  have hnD : ∀ w ∈ ball (0 : ℂ) 1, D ∈ 𝓝 w := fun w hw =>
    mem_of_superset (isOpen_ball.mem_nhds hw) hBD
  obtain ⟨hOo, hJc, -⟩ := (jtilde_isAlmostComplexOn H hH J₀ hJ₀).1
  have huO : Set.MapsTo u₀ D {y : V 1 | y ≠ 0} := fun z hz => hu0 z hz
  -- the frame `Ψ z (a, b) = Du₀(z) a + N z b`
  set Du : ℂ → ℂ →L[ℝ] V 1 := fun z => fderivWithin ℝ u₀ D z with hDudef
  have hDus : ContDiffOn ℝ ∞ Du D := hu.fderivWithin hDU (by simp)
  set Ψ : ℂ → ℂ × ℂ →L[ℝ] V 1 := fun z =>
    (Du z).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) + (N z).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
    with hΨdef
  have hΨapp : ∀ z p, Ψ z p = Du z p.1 + N z p.2 := fun z p => rfl
  have hΨs : ContDiffOn ℝ ∞ Ψ D :=
    (hDus.clm_comp contDiffOn_const).add (hN.clm_comp contDiffOn_const)
  have hΨbij : ∀ z ∈ D, Function.Bijective (Ψ z) := by
    intro z hz
    have hinj : Function.Injective (Ψ z) := by
      intro p q hpq
      rw [hΨapp, hΨapp] at hpq
      have h0 : Du z (p.1 - q.1) + N z (p.2 - q.2) = 0 := by
        rw [map_sub, map_sub, ← sub_eq_zero.mpr hpq]; abel
      obtain ⟨h1, h2⟩ := hNinj z hz _ _ h0
      exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
    refine ⟨hinj, ?_⟩
    have hrank : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ (V 1) := by
      simp [Module.finrank_prod, Complex.finrank_real_complex]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
      (f := (Ψ z : ℂ × ℂ →ₗ[ℝ] V 1))).mp hinj
  have hEq : ∀ z ∈ D, ∃ E : (ℂ × ℂ) ≃L[ℝ] V 1, (E : ℂ × ℂ →L[ℝ] V 1) = Ψ z := by
    intro z hz
    exact ⟨(LinearEquiv.ofBijective (Ψ z : ℂ × ℂ →ₗ[ℝ] V 1) (hΨbij z hz)).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun x => rfl⟩
  have hΨinvs : ContDiffOn ℝ ∞ (fun z => (Ψ z).inverse) D := by
    intro z hz
    obtain ⟨E, hE⟩ := hEq z hz
    have h := contDiffAt_map_inverse (n := ∞) E
    rw [hE] at h
    exact h.comp_contDiffWithinAt z (hΨs z hz)
  have hΨright : ∀ z ∈ D, ∀ y, Ψ z ((Ψ z).inverse y) = y := by
    intro z hz y
    obtain ⟨E, hE⟩ := hEq z hz
    rw [← hE, ContinuousLinearMap.inverse_equiv]
    simp
  have hΨleft : ∀ z ∈ D, ∀ v, (Ψ z).inverse (Ψ z v) = v := by
    intro z hz v
    obtain ⟨E, hE⟩ := hEq z hz
    rw [← hE, ContinuousLinearMap.inverse_equiv]
    simp
  -- the zeroth-order term on the normal part
  set dN : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] V 1 := fun z => fderivWithin ℝ N D z with hdNdef
  have hdNs : ContDiffOn ℝ ∞ dN D := hN.fderivWithin hDU (by simp)
  set Kw : ℂ → ℂ →L[ℝ] V 1 := fun z => dN z 1 + (J (u₀ z)).comp (dN z Complex.I) +
      ((fderiv ℝ J (u₀ z)).flip (Du z Complex.I)).comp (N z) with hKwdef
  have hJu : ContDiffOn ℝ ∞ (fun z => J (u₀ z)) D := hJc.comp hu huO
  have hdJ : ContDiffOn ℝ ∞ (fderiv ℝ J) {y : V 1 | y ≠ 0} := hJc.fderiv_of_isOpen hOo (by simp)
  have hdJu : ContDiffOn ℝ ∞ (fun z => fderiv ℝ J (u₀ z)) D := hdJ.comp hu huO
  have hKs : ContDiffOn ℝ ∞ Kw D := by
    have h1 : ContDiffOn ℝ ∞ (fun z => dN z 1) D := hdNs.clm_apply contDiffOn_const
    have h2 : ContDiffOn ℝ ∞ (fun z => dN z Complex.I) D := hdNs.clm_apply contDiffOn_const
    have h3 : ContDiffOn ℝ ∞ (fun z => Du z Complex.I) D := hDus.clm_apply contDiffOn_const
    have h4 : ContDiffOn ℝ ∞ (fun z => (fderiv ℝ J (u₀ z)).flip (Du z Complex.I)) D := by
      have := ((ContinuousLinearMap.flipₗᵢ ℝ (V 1) (V 1) (V 1)).contDiff.comp_contDiffOn
        hdJu).clm_apply h3
      simpa using this
    exact (h1.add (hJu.clm_comp h2)).add (h4.clm_comp hN)
  set M : ℂ → ℂ →L[ℝ] ℂ × ℂ := fun z => ((Ψ z).inverse).comp (Kw z) with hMdef
  have hMs : ContDiffOn ℝ ∞ M D := hΨinvs.clm_comp hKs
  set A₁ : ℂ → ℂ →L[ℝ] ℂ := fun z => (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (M z) with hA₁def
  set A₂ : ℂ → ℂ →L[ℝ] ℂ := fun z => (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (M z) with hA₂def
  have hA₁s : ContDiffOn ℝ ∞ A₁ D := contDiffOn_const.clm_comp hMs
  have hA₂s : ContDiffOn ℝ ∞ A₂ D := contDiffOn_const.clm_comp hMs
  have hKsplit : ∀ z ∈ D, ∀ x, Kw z x = Du z (A₁ z x) + N z (A₂ z x) := by
    intro z hz x
    rw [← hΨright z hz (Kw z x), hΨapp]; rfl
  -- the frame identity
  have hFI : ∀ a b : ℂ → ℂ, ContDiffOn ℝ ∞ a D → ContDiffOn ℝ ∞ b D → ∀ z ∈ ball (0 : ℂ) 1,
      deriv (fun τ : ℝ => JHolomorphic.dbarJ J (u₀ + τ • fun w => Du w (a w) + N w (b w)) z) 0 =
        Ψ z (ds a z + Complex.I * dt a z + A₁ z (b z), ds b z + Complex.I * dt b z + A₂ z (b z)) := by
    intro a b has hbs z hz
    have h := deriv_dbarJ_add_smul_frame H hH e z₀ J₀ hJ₀ u₀ hu₀ N hN hNJ a b has hbs z hz
    rw [h, hΨapp]
    have hk := hKsplit z (hBD hz) (b z)
    simp only [hKwdef, hdNdef, hDudef] at hk
    rw [hk]
    simp only [map_add]
    abel
  -- the germ of the variation
  have hgerm : ∀ ξ₁ ξ₂ : ℂ → V 1, ∀ z ∈ ball (0 : ℂ) 1, (∀ w ∈ D, ξ₁ w = ξ₂ w) →
      deriv (fun τ : ℝ => JHolomorphic.dbarJ J (u₀ + τ • ξ₁) z) 0 =
        deriv (fun τ : ℝ => JHolomorphic.dbarJ J (u₀ + τ • ξ₂) z) 0 := by
    intro ξ₁ ξ₂ z hz h12
    congr 1
    funext τ
    have hev : (u₀ + τ • ξ₁) =ᶠ[𝓝 z] (u₀ + τ • ξ₂) := by
      filter_upwards [hnD z hz] with w hw
      simp only [Pi.add_apply, Pi.smul_apply, h12 w hw]
    unfold JHolomorphic.dbarJ
    rw [hev.fderiv_eq, hev.eq_of_nhds]
  -- boundary data
  have hc0c : Continuous c₀ := by
    have : Continuous fun t => (c₀ t - z₀) + z₀ := hc₀.2.1.add continuous_const
    simpa using this
  have hinjDe : ∀ t, Function.Injective (fderiv ℝ e (c₀ t)) := fun t =>
    he.2.2.2.2 (c₀ t) (ball_subset_ball he.2.1.le (hc₀.1 t).1)
  have hDuB : ∀ t, Du (ccwLoop 1 t) (Complex.I * ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t)) :=
    fun t => fderivWithin_ccwLoop_mem_range_fderiv e (he.1.of_le (by simp)) c₀ hc0c hinjDe
      u₀ (hu.of_le (by simp)) (fun t => (hc₀.1 t).2) t
  have hbdec : ∀ t, ∀ x y : ℂ, Du (ccwLoop 1 t) x + N (ccwLoop 1 t) y ∈
      Set.range (fderiv ℝ e (c₀ t)) →
      ∃ r s : ℝ, x = r • (Complex.I * ccwLoop 1 t) ∧ y = s • (1 : ℂ) := fun t x y hxy =>
    exists_real_smul_of_add_mem_range (fderiv ℝ e (c₀ t)) (Du (ccwLoop 1 t)) (N (ccwLoop 1 t)) (hinjDe t)
      (ccwLoop 1 t) (e_ccwLoop_ne t) (hNinj _ (e_ccwLoop_mem t)) (hDuB t) (hNb t) x y hxy
  -- constants
  obtain ⟨Ci, hCi⟩ := krc_bound _ hΨinvs.continuousOn
  obtain ⟨CA2, hCA2⟩ := krc_bound _ hA₂s.continuousOn
  have hinvle : ∀ z ∈ D, ∀ v, ‖(Ψ z).inverse v‖ ≤ Ci * ‖v‖ := fun z hz v =>
    ((Ψ z).inverse.le_opNorm v).trans (by gcongr; exact hCi z hz)
  obtain ⟨C3, hC3⟩ := DbarRegularity.sobolevNorm_le_of_eq_clm_apply 1 p hp1
    (fun z => (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (Ψ z).inverse)
    (e_cd 1 (contDiffOn_const.clm_comp hΨinvs))
  obtain ⟨C4, hC4⟩ := DbarRegularity.sobolevNorm_le_of_eq_clm_apply 1 p hp1
    (fun z => (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (Ψ z).inverse)
    (e_cd 1 (contDiffOn_const.clm_comp hΨinvs))
  obtain ⟨C5, hC5⟩ := DbarRegularity.sobolevNorm_le_of_eq_clm_apply 1 p hp1 (fun z => -A₁ z) (e_cd 1 hA₁s.neg)
  obtain ⟨C6, hC6⟩ := DbarRegularity.sobolevNorm_le_of_eq_clm_apply 1 p hp1 (fun z => -A₂ z) (e_cd 1 hA₂s.neg)
  obtain ⟨CΨ, hCΨ⟩ := DbarRegularity.sobolevNorm_le_of_eq_clm_apply 2 p hp1 Ψ (e_cd 2 hΨs)
  obtain ⟨Cl, hCl⟩ := DbarRegularity.sobolevNorm_le_of_eq_clm_apply 2 p hp1
    (fun _ => ContinuousLinearMap.inl ℝ ℂ ℂ) contDiffOn_const
  obtain ⟨Cr, hCr⟩ := DbarRegularity.sobolevNorm_le_of_eq_clm_apply 2 p hp1
    (fun _ => ContinuousLinearMap.inr ℝ ℂ ℂ) contDiffOn_const
  obtain ⟨Ca, hCa⟩ := disk_sobolevNorm_two_le_dbar Complex.I Complex.I_ne_zero 1 p hp1' hp'
  obtain ⟨Cb, hCb⟩ := disk_sobolevNorm_two_le_dbar 1 one_ne_zero 0 p hp1' hp'
  obtain ⟨P, hP⟩ := disk_riemannHilbert_estimate p.toReal hpr (fun _ => (1 : ℂ)) contDiff_const 0
    (by simpa using e_hasLoopWind_const 1 one_ne_zero)
  set β1 : ℝ≥0 := Ci + P * ((C3 + CA2 * Ci) + Ci) with hβ1
  set βb : ℝ≥0 := Cb * ((C3 + C6 * β1) + Ci) with hβb
  set αa : ℝ≥0 := Ca * ((C4 + C5 * β1) + Ci) with hαa
  refine ⟨CΨ * (Cl * αa + Cr * βb), fun ξ g hξ hξb hL => ?_⟩
  set Z : ℝ≥0∞ := DbarRegularity.sobolevNorm 1 p (ball 0 1) g + eLpNorm ξ p μ with hZ
  have hX : DbarRegularity.sobolevNorm 1 p (ball 0 1) g ≤ ((1 : ℝ≥0) : ℝ≥0∞) * Z := by
    rw [ENNReal.coe_one, one_mul]; exact le_self_add
  have hY : eLpNorm ξ p μ ≤ ((1 : ℝ≥0) : ℝ≥0∞) * Z := by
    rw [ENNReal.coe_one, one_mul]; exact le_add_self
  -- components of `ξ`
  set a : ℂ → ℂ := fun z => ((Ψ z).inverse (ξ z)).1 with hadef
  set b : ℂ → ℂ := fun z => ((Ψ z).inverse (ξ z)).2 with hbdef
  have has : ContDiffOn ℝ ∞ a D := contDiff_fst.comp_contDiffOn (hΨinvs.clm_apply hξ)
  have hbs : ContDiffOn ℝ ∞ b D := contDiff_snd.comp_contDiffOn (hΨinvs.clm_apply hξ)
  have hξrep : ∀ z ∈ D, ξ z = Du z (a z) + N z (b z) := by
    intro z hz
    rw [← hΨapp z ((Ψ z).inverse (ξ z)), hΨright z hz]
  have hab : ∀ t, (∃ r : ℝ, a (ccwLoop 1 t) = r • (Complex.I * ccwLoop 1 t)) ∧
      ∃ s : ℝ, b (ccwLoop 1 t) = s • (1 : ℂ) := by
    intro t
    have h := hξb t
    rw [hξrep _ (e_ccwLoop_mem t)] at h
    obtain ⟨r, s, hr, hs⟩ := hbdec t _ _ h
    exact ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
  -- `L ξ` in the frame
  have hLrep : ∀ z ∈ ball (0 : ℂ) 1, g z = Ψ z (ds a z + Complex.I * dt a z +
      A₁ z (b z), ds b z + Complex.I * dt b z + A₂ z (b z)) := by
    intro z hz
    rw [← hL z hz, hgerm _ (fun w => Du w (a w) + N w (b w)) z hz hξrep,
      hFI _ _ has hbs z hz]
  have hres : ∀ z ∈ ball (0 : ℂ) 1, (Ψ z).inverse (g z) = (ds a z +
      Complex.I * dt a z + A₁ z (b z), ds b z + Complex.I * dt b z + A₂ z (b z)) := by
    intro z hz
    rw [hLrep z hz, hΨleft z (hBD hz)]
  -- smoothness on the open disk
  have hda := e_dbar_contDiffOn a has
  have hdb := e_dbar_contDiffOn b hbs
  have hA1b : ContDiffOn ℝ ∞ (fun z => A₁ z (b z)) (ball 0 1) :=
    (hA₁s.clm_apply hbs).mono hBD
  have hA2b : ContDiffOn ℝ ∞ (fun z => A₂ z (b z)) (ball 0 1) :=
    (hA₂s.clm_apply hbs).mono hBD
  have hgs : ContDiffOn ℝ ∞ g (ball 0 1) := by
    refine ContDiffOn.congr ?_ hLrep
    exact (hΨs.mono hBD).clm_apply ((hda.add hA1b).prodMk (hdb.add hA2b))
  -- the normal part
  have hbL : eLpNorm b p μ ≤ (Ci : ℝ≥0∞) * Z := by
    refine (krc_eLpNorm_le p Ci b ξ fun z hz => ?_).trans ?_
    · exact (norm_snd_le _).trans (hinvle z (hBD hz) _)
    · gcongr; exact le_add_self
  have haL : eLpNorm a p μ ≤ (Ci : ℝ≥0∞) * Z := by
    refine (krc_eLpNorm_le p Ci a ξ fun z hz => ?_).trans ?_
    · exact (norm_fst_le _).trans (hinvle z (hBD hz) _)
    · gcongr; exact le_add_self
  have hhb : DbarRegularity.sobolevNorm 1 p (ball 0 1)
      (fun z => ds b z + Complex.I * dt b z + A₂ z (b z)) ≤ (C3 : ℝ≥0∞) * Z := by
    refine (hC3 g _ (e_cd 1 hgs) fun z hz => ?_).trans ?_
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd']
      rw [hres z hz]
    · gcongr; exact le_self_add
  have hA2L : eLpNorm (fun z => -(A₂ z (b z))) p μ ≤ ((CA2 * Ci : ℝ≥0) : ℝ≥0∞) * Z := by
    refine (krc_eLpNorm_le p CA2 _ b fun z hz => ?_).trans (e_mul_le CA2 hbL)
    rw [norm_neg]
    exact ((A₂ z).le_opNorm _).trans (by gcongr; exact hCA2 z (hBD hz))
  have hsplitb : (fun z => ds b z + Complex.I * dt b z) =
      (fun z => ds b z + Complex.I * dt b z + A₂ z (b z)) + fun z => -(A₂ z (b z)) := by
    funext z; simp only [Pi.add_apply]; abel
  have hdbL : eLpNorm (fun z => ds b z + Complex.I * dt b z) p μ ≤
      ((C3 + CA2 * Ci : ℝ≥0) : ℝ≥0∞) * Z := by
    rw [hsplitb]
    refine (eLpNorm_add_le ((hdb.add hA2b).continuousOn.aestronglyMeasurable measurableSet_ball)
      (hA2b.continuousOn.neg.aestronglyMeasurable measurableSet_ball) hp1).trans ?_
    exact e_add_le ((e_eLpNorm_le_sobolevNorm 1 p _ _).trans hhb) hA2L
  have hDbL : eLpNorm (fun z => fderiv ℝ b z) p μ ≤
      ((P * ((C3 + CA2 * Ci) + Ci) : ℝ≥0) : ℝ≥0∞) * Z := by
    have h := hP b (e_cd 1 hbs) (fun t => by
      obtain ⟨s, hs⟩ := (hab t).2
      exact ⟨s, hs⟩)
    rw [hpeq] at h
    exact h.trans (e_mul_le P (e_add_le hdbL hbL))
  have hb1 : DbarRegularity.sobolevNorm 1 p (ball 0 1) b ≤ (β1 : ℝ≥0∞) * Z := by
    rw [e_sobolevNorm_one]
    exact e_add_le hbL hDbL
  have hdbS : DbarRegularity.sobolevNorm 1 p (ball 0 1) (fun z => ds b z + Complex.I * dt b z) ≤
      ((C3 + C6 * β1 : ℝ≥0) : ℝ≥0∞) * Z := by
    rw [hsplitb]
    refine (DbarRegularity.sobolevNorm_add_le 1 p hp1 _ isOpen_ball _ _
      (e_cd 1 (hdb.add hA2b)) (e_cd 1 hA2b.neg)).trans (e_add_le hhb ?_)
    exact (hC6 b _ (e_cd 1 (hbs.mono hBD)) fun z _ => rfl).trans (e_mul_le C6 hb1)
  have hb2 : DbarRegularity.sobolevNorm 2 p (ball 0 1) b ≤ (βb : ℝ≥0∞) * Z := by
    refine (hCb b hbs fun t => ?_).trans (e_mul_le Cb (e_add_le hdbS hbL))
    obtain ⟨s, hs⟩ := (hab t).2
    exact ⟨s, by rw [hs]; simp⟩
  -- the tangential part
  have hha : DbarRegularity.sobolevNorm 1 p (ball 0 1)
      (fun z => ds a z + Complex.I * dt a z + A₁ z (b z)) ≤ (C4 : ℝ≥0∞) * Z := by
    refine (hC4 g _ (e_cd 1 hgs) fun z hz => ?_).trans ?_
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst']
      rw [hres z hz]
    · gcongr; exact le_self_add
  have hsplita : (fun z => ds a z + Complex.I * dt a z) =
      (fun z => ds a z + Complex.I * dt a z + A₁ z (b z)) + fun z => -(A₁ z (b z)) := by
    funext z; simp only [Pi.add_apply]; abel
  have hdaS : DbarRegularity.sobolevNorm 1 p (ball 0 1) (fun z => ds a z + Complex.I * dt a z) ≤
      ((C4 + C5 * β1 : ℝ≥0) : ℝ≥0∞) * Z := by
    rw [hsplita]
    refine (DbarRegularity.sobolevNorm_add_le 1 p hp1 _ isOpen_ball _ _
      (e_cd 1 (hda.add hA1b)) (e_cd 1 hA1b.neg)).trans (e_add_le hha ?_)
    exact (hC5 b _ (e_cd 1 (hbs.mono hBD)) fun z _ => rfl).trans (e_mul_le C5 hb1)
  have ha2 : DbarRegularity.sobolevNorm 2 p (ball 0 1) a ≤ (αa : ℝ≥0∞) * Z := by
    refine (hCa a has fun t => ?_).trans (e_mul_le Ca (e_add_le hdaS haL))
    obtain ⟨r, hr⟩ := (hab t).1
    exact ⟨r, by rw [hr]; simp⟩
  -- reassembly
  have hpair : DbarRegularity.sobolevNorm 2 p (ball 0 1) (fun z => (a z, b z)) ≤
      ((Cl * αa + Cr * βb : ℝ≥0) : ℝ≥0∞) * Z := by
    have hsplit : (fun z => (a z, b z)) = (fun z => (a z, (0 : ℂ))) + fun z => ((0 : ℂ), b z) := by
      funext z; simp
    rw [hsplit]
    refine (DbarRegularity.sobolevNorm_add_le 2 p hp1 _ isOpen_ball _ _
      (e_cd 2 ((has.mono hBD).prodMk contDiffOn_const))
      (e_cd 2 (contDiffOn_const.prodMk (hbs.mono hBD)))).trans (e_add_le ?_ ?_)
    · exact (hCl a _ (e_cd 2 (has.mono hBD)) fun z _ => rfl).trans (e_mul_le Cl ha2)
    · exact (hCr b _ (e_cd 2 (hbs.mono hBD)) fun z _ => rfl).trans (e_mul_le Cr hb2)
  refine (hCΨ _ ξ (e_cd 2 ((has.mono hBD).prodMk (hbs.mono hBD))) fun z hz => ?_).trans
    (e_mul_le CΨ hpair)
  exact (hΨright z (hBD hz) (ξ z)).symm

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ ξ g : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) →
      (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) →
      (∀ z ∈ ball (0 : ℂ) 1,
        deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = g z) →
      DbarRegularity.sobolevNorm 2 p (ball 0 1) ξ ≤
        C * (DbarRegularity.sobolevNorm 1 p (ball 0 1) g + eLpNorm ξ p (volume.restrict (ball 0 1))) :=
  sobolevNorm_two_le_linearization_aux H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ p hp hp'
