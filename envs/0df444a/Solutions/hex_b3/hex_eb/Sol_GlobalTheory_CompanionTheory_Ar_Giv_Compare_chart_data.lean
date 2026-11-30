-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.Compare.chart_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:51:51.25931+00:00
-- url     : https://prove2.me/submissions/5d88d519-3b88-4b7a-a9af-53eeb1fd1edd

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_75.hex_85.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GluedLocalRegularizationsOnAtlas
import Theorems.hex_74.hex_4a.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Compare_isClosed_coordDiv
import Theorems.hex_7b.hex_23.Thm_ReciprocityTheory_AnForm_A_isPsh_iff_isLeviPsh_thm
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d7.hex_76.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_norm_coord_le_of_ball
import Theorems.hex_08.hex_6d.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_rLoc_ge
import Theorems.hex_c4.hex_d7.Thm_ReciprocityTheory_AnForm_P_rW_ge
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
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
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GlobalTheory.CompanionTheory.Ar.Giv.Compare
open ReciprocityTheory.AnForm.P.RegularChartScaling
namespace GlobalTheory.CompanionTheory.Ar.Giv.Compare
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] (A B : FinHolAtlas e X)
    (L th : LocPot X) (s : X → X → ℂ) (ph : X → ℝ) (C₅ M : ℝ) (j : Fin B.n) (xj : X)
    (S : Finset (Fin e)) (m : Fin e → ℕ) (hAB : A.Compatible B)
    (h2 : closedBall (0 : Fin e → ℂ) 2 ⊆ (B.chart j).target)
    (hU : (B.chart j).source ⊆ th.U xj) (hle : ∀ y, logNormSec L s y ≤ 0)
    (hcl : IsClosed (bdry s))
    (hS : ∀ y ∈ (B.chart j).target, ((B.chart j).symm y ∈ bdry s ↔ ∃ i ∈ S, y i = 0))
    (hM : ∀ y ∈ closedBall (0 : Fin e → ℂ) 2, (B.chart j).symm y ∉ bdry s →
      |rW L s ((B.chart j).symm y) - rLoc S m y| ≤ M)
    (hW : IsSingWeight A L s th ph C₅) :
    ContinuousOn (fun z => th.φ xj ((B.chart j).symm z) + ph ((B.chart j).symm z))
        (ball 0 2 \ ReciprocityTheory.AnForm.A.coordDiv S) ∧
      ReciprocityTheory.AnForm.A.IsPsh (ball 0 2 \ ReciprocityTheory.AnForm.A.coordDiv S)
        (fun z => th.φ xj ((B.chart j).symm z) + ph ((B.chart j).symm z)) ∧
      ∃ C : ℝ, ∀ z ∈ ball (0 : Fin e → ℂ) 2 \ ReciprocityTheory.AnForm.A.coordDiv S,
        -C * Real.log (rLoc S m z) ≤ th.φ xj ((B.chart j).symm z) + ph ((B.chart j).symm z) ∧
        th.φ xj ((B.chart j).symm z) + ph ((B.chart j).symm z) ≤ C := by
  set V := ball (0 : Fin e → ℂ) 2 \ ReciprocityTheory.AnForm.A.coordDiv S with hV
  have hVo : IsOpen V := isOpen_ball.sdiff (isClosed_coordDiv S)
  have hVt : ∀ z ∈ V, z ∈ (B.chart j).target := fun z hz => h2 (ball_subset_closedBall hz.1)
  have hVb : ∀ z ∈ V, (B.chart j).symm z ∉ bdry s := fun z hz hb =>
    hz.2 ((hS z (hVt z hz)).1 hb)
  have hVU : ∀ z ∈ (B.chart j).target, (B.chart j).symm z ∈ th.U xj := fun z hz =>
    hU ((B.chart j).map_target hz)
  have hBth : B.SmoothOn (th.U xj) (th.φ xj) :=
    smoothOn_of_compatible hAB (th.isOpen_U xj) (hW.1.1 xj)
  have hBph : B.SmoothOn (bdry s)ᶜ ph :=
    smoothOn_of_compatible hAB hcl.isOpen_compl hW.2.1
  have hq : ContDiffOn ℝ ∞ (fun z => th.φ xj ((B.chart j).symm z)) (B.chart j).target :=
    (hBth j).mono fun z hz => ⟨hz, hVU z hz⟩
  have hu : ContDiffOn ℝ ∞ (fun z => th.φ xj ((B.chart j).symm z) + ph ((B.chart j).symm z)) V :=
    (hq.mono hVt).add ((hBph j).mono fun z hz => ⟨hVt z hz, hVb z hz⟩)
  have hu2 : ContDiffOn ℝ 2 (fun z => th.φ xj ((B.chart j).symm z) + ph ((B.chart j).symm z)) V :=
    hu.of_le (by norm_cast)
  refine ⟨hu.continuousOn, ?_, ?_⟩
  · refine (ReciprocityTheory.AnForm.A.isPsh_iff_isLeviPsh_thm e V _ hVo hu2).2 ⟨hu2, fun z hz w => ?_⟩
    obtain ⟨k, ha, ht, hl, hf⟩ := compat_local hAB j (hVt z hz)
    set f : X → ℝ := (th + LocPot.ofFun ph).φ xj with hfdef
    set τ := A.chart k ∘ (B.chart j).symm with hτ
    have hO : IsOpen ((A.chart k).target ∩ (A.chart k).symm ⁻¹' (th.U xj ∩ (bdry s)ᶜ)) :=
      (A.chart k).isOpen_inter_preimage_symm ((th.isOpen_U xj).inter hcl.isOpen_compl)
    have hmem : τ z ∈ (A.chart k).target ∩ (A.chart k).symm ⁻¹' (th.U xj ∩ (bdry s)ᶜ) := by
      refine ⟨ht, ?_⟩
      show (A.chart k).symm (A.chart k ((B.chart j).symm z)) ∈ th.U xj ∩ (bdry s)ᶜ
      rw [hl]
      exact ⟨hVU z (hVt z hz), hVb z hz⟩
    have hsm : ContDiffOn ℝ ∞ (f ∘ (A.chart k).symm)
        ((A.chart k).target ∩ (A.chart k).symm ⁻¹' (th.U xj ∩ (bdry s)ᶜ)) :=
      ((hW.1.1 xj k).mono fun y hy => ⟨hy.1, hy.2.1⟩).add
        ((hW.2.1 k).mono fun y hy => ⟨hy.1, hy.2.2⟩)
    have hφ : ContDiffAt ℝ 2 (f ∘ (A.chart k).symm) (τ z) :=
      (hsm.contDiffAt (hO.mem_nhds hmem)).of_le (by norm_cast)
    have e1 : levi (fun z => th.φ xj ((B.chart j).symm z) + ph ((B.chart j).symm z)) z w =
        levi (f ∘ (A.chart k).symm) (τ z) (fderiv ℂ τ z w) := by
      rw [← levi_comp w ha hφ]
      exact levi_congr (hf f) w
    rw [e1]
    exact hW.2.2.1 xj k (τ z) ⟨hmem.1, ⟨hmem.2.1, trivial⟩, hmem.2.2⟩ _
  · obtain ⟨Q, hQ⟩ := (isCompact_closedBall (0 : Fin e → ℂ) 2).exists_bound_of_continuousOn
      (hq.continuousOn.mono h2)
    set Λ := Real.log (1 + |M|) with hΛ
    have hΛ0 : 0 ≤ Λ := Real.log_nonneg (by linarith [abs_nonneg M])
    refine ⟨|Q| + |C₅| * (1 + Λ) + |C₅|, fun z hz => ?_⟩
    set p := (B.chart j).symm z with hp
    have hzc : z ∈ closedBall (0 : Fin e → ℂ) 2 := ball_subset_closedBall hz.1
    have hq1 : |th.φ xj p| ≤ Q := by simpa [Real.norm_eq_abs] using hQ z hzc
    have hb := hM z hzc (hVb z hz)
    obtain ⟨hlo, hup⟩ := hW.2.2.2 p (hVb z hz)
    have hr1 : Real.exp 1 ≤ rLoc S m z := rLoc_ge S m (norm_coord_le_of_ball le_rfl hz.1)
    have hr2 : Real.exp 1 ≤ rW L s p := rW_ge L s hle p
    have hr0 : 0 < rLoc S m z := (Real.exp_pos 1).trans_le hr1
    have hw0 : 0 < rW L s p := (Real.exp_pos 1).trans_le hr2
    have hone : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlr : 1 ≤ Real.log (rLoc S m z) := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hr1
    have hlw : 1 ≤ Real.log (rW L s p) := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hr2
    have hle1 : rW L s p ≤ rLoc S m z * (1 + |M|) := by
      have h1 := (abs_le.1 hb).2
      have h2' := le_abs_self M
      have : |M| ≤ rLoc S m z * |M| :=
        le_mul_of_one_le_left (abs_nonneg M) (hone.trans hr1)
      nlinarith
    have hlog : Real.log (rW L s p) ≤ (1 + Λ) * Real.log (rLoc S m z) := by
      have h1 : Real.log (rW L s p) ≤ Real.log (rLoc S m z) + Λ := by
        rw [hΛ, ← Real.log_mul hr0.ne' (by positivity)]
        exact Real.log_le_log hw0 hle1
      nlinarith
    have hC5l : -C₅ * Real.log (rW L s p) ≥ -(|C₅| * ((1 + Λ) * Real.log (rLoc S m z))) := by
      have h1 : C₅ * Real.log (rW L s p) ≤ |C₅| * Real.log (rW L s p) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      have h2' : |C₅| * Real.log (rW L s p) ≤ |C₅| * ((1 + Λ) * Real.log (rLoc S m z)) :=
        mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
      linarith
    have hq2 := abs_le.1 hq1
    have hQa := le_abs_self Q
    have hC5a := le_abs_self C₅
    have hm0 : 0 ≤ |C₅| * (1 + Λ) := mul_nonneg (abs_nonneg _) (by linarith)
    constructor
    · have e1 : |Q| ≤ |Q| * Real.log (rLoc S m z) :=
        le_mul_of_one_le_right (abs_nonneg _) hlr
      have e2 : 0 ≤ |C₅| * Real.log (rLoc S m z) :=
        mul_nonneg (abs_nonneg _) (by linarith)
      nlinarith
    · linarith
end GlobalTheory.CompanionTheory.Ar.Giv.Compare
