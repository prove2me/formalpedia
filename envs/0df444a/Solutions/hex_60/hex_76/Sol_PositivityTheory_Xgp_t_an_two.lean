-- Prove2me | solution 1 for PositivityTheory.Xgp.t_an_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:50:19.431413+00:00
-- url     : https://prove2.me/submissions/96d82b59-06ec-4995-b39b-b66e44b548c4

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_fa.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingularWeightMonotoneRegularization
import Definitions.hex_53.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityProperties
import Definitions.hex_1b.hex_8a.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XAnTwo
import Theorems.hex_19.hex_d4.Thm_PositivityTheory_Xgp_an_two_locUnif
import Theorems.hex_7e.hex_8d.Thm_PositivityTheory_Xgp_an_two_mInt_zero
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_0a.hex_18.Thm_ReciprocityTheory_AnForm_M_projLine_continuous_of_smooth
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_5c.hex_21.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_isClosed_bdry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
namespace PositivityTheory.Xgp
theorem _root_.solution : ConvergenceSignedStatement → ∀ (e : ℕ) (σ : Type) (S : AnSys e (σ ⊕ σ)) (d : σ → S.X → ℝ), (∀ a, S.A.Smooth (d a)) → (∀ a, ∀ y ∈ S.open', S.ph (Sum.inl a) y = S.ph (Sum.inr a) y + d a y) → ∀ (a : σ) (w : Fin e → σ ⊕ σ), Tendsto (fun t => mInt S.A (fun i => S.potT (w i) t) (fun x => S.phT (Sum.inl a) t x - S.phT (Sum.inr a) t x - d a x)) (𝓝[>] 0) (𝓝 0) := by
  intro hC e σ S d hd hdiff a w
  letI : MeasurableSpace S.X := borel S.X
  haveI : BorelSpace S.X := ⟨rfl⟩
  have ht0 : 0 < S.t₀ := (S.reg (Sum.inl a)).1
  let f : ℝ → S.X → ℝ := fun t x => S.phT (Sum.inl a) t x - S.phT (Sum.inr a) t x - d a x
  let gT : ℝ → S.X → ℝ := fun t => if 0 < t ∧ t ≤ S.t₀ then f t else 0
  obtain ⟨M, hM⟩ := (isCompact_univ (X := S.X)).exists_bound_of_continuousOn
    (projLine_continuous_of_smooth S.A (hd a)).continuousOn
  set L : S.X → ℝ := fun y => Real.log (rW S.L S.s y) with hL
  have hL1 : ∀ y, 1 ≤ L y := by
    intro y
    have h1 : Real.exp 1 ≤ rW S.L S.s y := by
      have := S.norm_le y
      simp only [rW]
      linarith
    exact (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le h1)).mpr h1
  have hphT : ∀ b, ∀ t, 0 < t → t ≤ S.t₀ → ∀ y ∉ bdry S.s,
      |S.phT b t y| ≤ |S.C| + |S.C₅| * L y := by
    intro b t ht ht' y hy
    obtain ⟨-, -, hr⟩ := S.reg b
    obtain ⟨-, hup, hlow, -⟩ := hr t ht ht'
    obtain ⟨-, -, -, hsw⟩ := S.sing b
    have h1 := (hsw y hy).1
    have h2 := hlow y hy
    have h3 := hup y
    have hL0 : 0 ≤ L y := zero_le_one.trans (hL1 y)
    have h4 : -(|S.C₅| * L y) ≤ -S.C₅ * L y := by
      rw [neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (le_abs_self _) hL0)
    rw [abs_le]
    constructor
    · have := abs_nonneg S.C
      show -(|S.C| + |S.C₅| * L y) ≤ S.phT b t y
      linarith
    · have := le_abs_self S.C
      have := mul_nonneg (abs_nonneg S.C₅) hL0
      linarith
  set C₆ := 2 * |S.C| + 2 * |S.C₅| + |M| with hC₆
  have hcont : ∀ t, ContinuousOn (gT t) (bdry S.s)ᶜ := by
    intro t
    by_cases hp : 0 < t ∧ t ≤ S.t₀
    · have e1 : gT t = f t := if_pos hp
      rw [e1]
      have c1 := projLine_continuous_of_smooth S.A ((S.reg (Sum.inl a)).2.2 t hp.1 hp.2).1
      have c2 := projLine_continuous_of_smooth S.A ((S.reg (Sum.inr a)).2.2 t hp.1 hp.2).1
      have c3 := projLine_continuous_of_smooth S.A (hd a)
      exact ((c1.sub c2).sub c3).continuousOn
    · have e1 : gT t = 0 := if_neg hp
      rw [e1]
      exact continuousOn_const
  have hbound : ∀ t, ∀ y ∉ bdry S.s, |gT t y| ≤ C₆ * Real.log (rW S.L S.s y) := by
    intro t y hy
    have hLy := hL1 y
    have hC6 : 0 ≤ C₆ := by positivity
    show |gT t y| ≤ C₆ * L y
    by_cases hp : 0 < t ∧ t ≤ S.t₀
    · have e1 : gT t = f t := if_pos hp
      rw [e1]
      obtain ⟨l1, u1⟩ := abs_le.mp (hphT (Sum.inl a) t hp.1 hp.2 y hy)
      obtain ⟨l2, u2⟩ := abs_le.mp (hphT (Sum.inr a) t hp.1 hp.2 y hy)
      have a3 : |d a y| ≤ |M| := by
        have := hM y trivial
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_abs_self M)
      obtain ⟨l3, u3⟩ := abs_le.mp a3
      have m1 : |S.C| ≤ |S.C| * L y := le_mul_of_one_le_right (abs_nonneg _) hLy
      have m2 : |M| ≤ |M| * L y := le_mul_of_one_le_right (abs_nonneg _) hLy
      have hexp : C₆ * L y = 2 * (|S.C| * L y) + 2 * (|S.C₅| * L y) + |M| * L y := by
        rw [hC₆]
        ring
      rw [hexp, abs_le]
      constructor
      · show -(2 * (|S.C| * L y) + 2 * (|S.C₅| * L y) + |M| * L y) ≤
          S.phT (Sum.inl a) t y - S.phT (Sum.inr a) t y - d a y
        linarith
      · show S.phT (Sum.inl a) t y - S.phT (Sum.inr a) t y - d a y ≤
          2 * (|S.C| * L y) + 2 * (|S.C₅| * L y) + |M| * L y
        linarith
    · have e1 : gT t = 0 := if_neg hp
      rw [e1, Pi.zero_apply, abs_zero]
      exact mul_nonneg hC6 (zero_le_one.trans hLy)
  have hO : IsOpen (bdry S.s)ᶜ := (ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology.isClosed_bdry S.sec).isOpen_compl
  have hlim : TendstoLocallyUniformlyOn gT 0 (𝓝[>] 0) (bdry S.s)ᶜ := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    obtain ⟨t1, ht1, ev1⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp
      (PositivityTheory.Xgp.an_two.locUnif S.A S.s hO _ _ (S.c2 (Sum.inl a))) (ε / 2) (half_pos hε) x hx
    obtain ⟨t2, ht2, ev2⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp
      (PositivityTheory.Xgp.an_two.locUnif S.A S.s hO _ _ (S.c2 (Sum.inr a))) (ε / 2) (half_pos hε) x hx
    refine ⟨t1 ∩ t2 ∩ (bdry S.s)ᶜ, Filter.inter_mem (Filter.inter_mem ht1 ht2) self_mem_nhdsWithin, ?_⟩
    filter_upwards [ev1, ev2, Ioo_mem_nhdsGT ht0] with t e1 e2 htt y hy
    have e3 : gT t = f t := if_pos ⟨htt.1, htt.2.le⟩
    have hdy := hdiff a y hy.2
    have d1 := e1 y hy.1.1
    have d2 := e2 y hy.1.2
    rw [Real.dist_eq] at d1 d2
    rw [e3, Pi.zero_apply, Real.dist_eq]
    obtain ⟨p1, q1⟩ := abs_lt.mp d1
    obtain ⟨p2, q2⟩ := abs_lt.mp d2
    rw [abs_lt]
    constructor
    · show -ε < 0 - (S.phT (Sum.inl a) t y - S.phT (Sum.inr a) t y - d a y)
      linarith
    · show 0 - (S.phT (Sum.inl a) t y - S.phT (Sum.inr a) t y - d a y) < ε
      linarith
  have key := (hC S.A S.Θ S.L S.s S.m S.W S.potΘ S.posΘ S.potL S.sec S.snc S.norm_le
    (fun i => S.th (w i)) (fun i => S.ph (w i)) (fun i => S.phT (w i)) S.C₅ S.C S.t₀
    (fun i => S.sing (w i)) (fun i => S.reg (w i)) (fun i => S.c2 (w i)) 0 gT C₆ hcont hbound hlim).2
  have hz : mInt S.A (fun i => S.th (w i) + LocPot.ofFun (S.ph (w i))) 0 = 0 :=
    PositivityTheory.Xgp.an_two.mInt_zero _ _
  rw [hz] at key
  refine key.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht0] with t ht
  have e1 : gT t = f t := if_pos ⟨ht.1, ht.2.le⟩
  rw [e1]
  rfl
end PositivityTheory.Xgp
