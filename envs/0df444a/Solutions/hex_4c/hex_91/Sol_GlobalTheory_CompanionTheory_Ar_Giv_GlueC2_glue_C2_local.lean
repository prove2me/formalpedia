-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.GlueC2.glue_C2_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:41:43.516515+00:00
-- url     : https://prove2.me/submissions/5b60b919-c66f-416a-b143-76a837925b4f

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_c4.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_RegularizedMaxC2ExampleRealLine
import Definitions.hex_d5.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TendstoLocallyUniformlyOnOfNhds
import Definitions.hex_92.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizationGlueC2Explicit
import Theorems.hex_37.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GlueC2_tendstoC2On_congr
import Theorems.hex_c7.hex_4e.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GlueC2_tendstoC2On_add_small
import Theorems.hex_a1.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GlueC2_chart_C2_convergence
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GlueC2_glue_loc_rep
import Theorems.hex_ba.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_proof_0c8fb9e5ac31
import Theorems.hex_95.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegularizedMaxConvergenceC2_proof_f4030eb08b08
import Theorems.hex_61.hex_82.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Regular_ChartLeviThGe_proof_8dd34c3fa381
import Theorems.hex_f2.hex_d4.Thm_ReciprocityTheory_AnForm_A_regMax_contDiff
import Theorems.hex_d0.hex_6b.Thm_ReciprocityTheory_AnForm_A_two_le_inf
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
open GroundTheory.Heights₂.Heights.AnalyticLimit (TendstoC2On)
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
theorem _root_.solution [T2Space X] (A B : FinHolAtlas e X) [Nonempty (Fin B.n)] (s : X → X → ℂ)
    (ph : X → ℝ) (hAB : A.Compatible B) (hcov : ∀ x, ∃ j, x ∈ chartBall B j 1)
    (h2 : ∀ j, closedBall (0 : Fin e → ℂ) 2 ⊆ (B.chart j).target)
    (hbd : IsClosed (bdry s)) (hph : A.SmoothOn (bdry s)ᶜ ph) (η : Fin B.n → X → ℝ)
    (hη : ∀ j, A.Smooth (η j) ∧ (∀ y, -1 ≤ η j y ∧ η j y ≤ 0) ∧
      (∀ y ∈ chartBall B j 1, η j y = 0) ∧ ∀ y ∉ chartBall B j (9 / 8), η j y = -1)
    (K₀ t₀ : ℝ) (δ Mb : ℝ → ℝ) (f : ℝ → Fin B.n → X → ℝ) (ht₀ : 0 < t₀)
    (hδ : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (H : ∀ t, 0 < t → t ≤ t₀ → t ≤ δ t ∧ δ t ≤ 1 ∧
      (∀ j, A.SmoothOn (chartBall B j (5 / 4)) (f t j)) ∧
      (∀ j, ∀ y ∈ chartBall B j (5 / 4), |f t j y| ≤ Mb t) ∧
      ∀ j k, ∀ y ∈ chartBall B j (5 / 4) ∩ chartBall B k (5 / 4), |f t j y - f t k y| ≤ δ t)
    (hc : ∀ j, ∀ K' ⊆ ball (0 : Fin e → ℂ) (5 / 4) ∩ (B.chart j).symm ⁻¹' (bdry s)ᶜ, IsCompact K' →
      TendstoUniformlyOn (fun t => f t j ∘ (B.chart j).symm) (ph ∘ (B.chart j).symm) (𝓝[>] 0) K' ∧
      TendstoUniformlyOn (fun t => fderiv ℝ (f t j ∘ (B.chart j).symm))
        (fderiv ℝ (ph ∘ (B.chart j).symm)) (𝓝[>] 0) K' ∧
      TendstoUniformlyOn (fun t => fderiv ℝ (fderiv ℝ (f t j ∘ (B.chart j).symm)))
        (fderiv ℝ (fderiv ℝ (ph ∘ (B.chart j).symm))) (𝓝[>] 0) K' ∧
      ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ K',
        ‖fderiv ℝ (f t j ∘ (B.chart j).symm) z - fderiv ℝ (ph ∘ (B.chart j).symm) z‖ ≤ M * t)
    (jA : Fin A.n) (z₀ : Fin e → ℂ)
    (hz₀ : z₀ ∈ (A.chart jA).target ∩ (A.chart jA).symm ⁻¹' (bdry s)ᶜ) :
    ∃ N ∈ 𝓝 z₀, TendstoC2On (fun t => (fun y => ReciprocityTheory.AnForm.A.regMax (δ t)
        (fun j => glueArg B (f t) η (δ t) (Mb t) j y) + K₀ * δ t) ∘ (A.chart jA).symm)
      (ph ∘ (A.chart jA).symm) N := by
  classical
  have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ t₀ := by
    filter_upwards [Ioc_mem_nhdsGT ht₀] with t ht using ht
  have h2' : (2 : WithTop ℕ∞) ≤ ∞ := by
    first | exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤) | simp | exact WithTop.coe_le_coe.2 le_top
  obtain ⟨k₀, hk₀⟩ := hcov ((A.chart jA).symm z₀)
  obtain ⟨W, I, hWo, hyW, hWk, hk₀I, hWI, hrep⟩ := glue_loc_rep B h2 _ k₀ hk₀
  set W' := W ∩ (bdry s)ᶜ with hW'def
  have hW'o : IsOpen W' := hWo.inter hbd.isOpen_compl
  set U := (A.chart jA).target ∩ (A.chart jA).symm ⁻¹' W' with hUdef
  have hUo : IsOpen U := (A.chart jA).isOpen_inter_preimage_symm hW'o
  have hzU : z₀ ∈ U := ⟨hz₀.1, hyW, hz₀.2⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hUo.mem_nhds hzU)
  set N := closedBall z₀ (r / 2) with hNdef
  have hNU : N ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hball
  have hNc : IsCompact N := isCompact_closedBall _ _
  refine ⟨N, closedBall_mem_nhds z₀ (half_pos hr), ?_⟩
  set p := ph ∘ (A.chart jA).symm with hp
  have hpC : ContDiffOn ℝ 2 p U :=
    ((hph jA).of_le h2').mono fun z hz => ⟨hz.1, hz.2.2⟩
  let b : Fin B.n → Fin B.n := fun j => if j ∈ I then j else k₀
  have hb : ∀ j, b j ∈ I := by
    intro j
    by_cases hj : j ∈ I
    · simpa [b, hj] using hj
    · simpa [b, hj] using hk₀I
  have hWb : ∀ j, W' ⊆ chartBall B (b j) (5 / 4) := fun j y hy => hWI _ (hb j) hy.1
  let Q : Fin B.n → (Fin e → ℂ) → ℝ := fun j z =>
    4 * η (b j) ((A.chart jA).symm z) - (if j ∈ I then 0 else 1)
  have hQ : ∀ j, ContDiffOn ℝ 2 (Q j) U := by
    intro j
    have h1 : ContDiffOn ℝ 2 (η (b j) ∘ (A.chart jA).symm) U :=
      (((hη (b j)).1 jA).of_le h2').mono fun z hz => ⟨hz.1, trivial⟩
    exact (contDiffOn_const.mul h1).sub contDiffOn_const
  have hsm : ∀ t, 0 < t → t ≤ t₀ → ∀ j, ContDiffOn ℝ 2 (f t (b j) ∘ (A.chart jA).symm) U :=
    fun t h0 h1 j => (((H t h0 h1).2.2.1 (b j) jA).of_le h2').mono
      fun z hz => ⟨hz.1, hWb j hz.2⟩
  have hsmE : ∀ j, ∀ᶠ t in 𝓝[>] (0 : ℝ), ContDiffOn ℝ 2 (f t (b j) ∘ (A.chart jA).symm) U :=
    fun j => ev.mono fun t ht => hsm t ht.1 ht.2 j
  have hA := fun j => chart_C2_convergence A B hAB jA (b j) s ph hbd hph hW'o (hWb j)
    Set.inter_subset_right (fun t => f t (b j))
    (ev.mono fun t ht => (H t ht.1 ht.2).2.2.1 (b j)) (hc (b j)) hNc hNU
  have hAdd := fun j => tendstoC2On_add_small hUo hNU hNc hδ (hQ j) (hsmE j) (hA j).1
  choose M hM using fun j => (hA j).2
  choose C hC using fun j => (hAdd j).2
  let u : ℝ → Fin B.n → (Fin e → ℂ) → ℝ := fun t j z =>
    (f t (b j) ∘ (A.chart jA).symm) z + δ t * Q j z
  let M' : ℝ := ∑ j, (|C j| + |M j|)
  have hM'0 : ∀ j, |C j| + |M j| ≤ M' := fun j =>
    Finset.single_le_sum (f := fun j => |C j| + |M j|) (fun _ _ => by positivity) (Finset.mem_univ j)
  have hgrad : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, ∀ x ∈ N,
      ‖fderiv ℝ (u t j) x - fderiv ℝ p x‖ ≤ M' * δ t := by
    filter_upwards [ev, eventually_all.2 hM, eventually_all.2 hC] with t ht h1 h3 j x hx
    have hle := (H t ht.1 ht.2).1
    have hpos : 0 < δ t := ht.1.trans_le hle
    have a1 := h3 j x hx
    have a2 := h1 j x hx
    have a3 : C j * |δ t| ≤ |C j| * δ t := by
      rw [abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hpos.le
    have a4 : M j * t ≤ |M j| * δ t :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) ht.1.le).trans
        (mul_le_mul_of_nonneg_left hle (abs_nonneg _))
    have a5 : (|C j| + |M j|) * δ t ≤ M' * δ t := mul_le_mul_of_nonneg_right (hM'0 j) hpos.le
    calc ‖fderiv ℝ (u t j) x - fderiv ℝ p x‖
        = ‖(fderiv ℝ (u t j) x - fderiv ℝ (f t (b j) ∘ (A.chart jA).symm) x) +
            (fderiv ℝ (f t (b j) ∘ (A.chart jA).symm) x - fderiv ℝ p x)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ C j * |δ t| + M j * t := add_le_add a1 a2
      _ ≤ M' * δ t := by nlinarith
  have hratio : Tendsto (fun t => (M' * δ t) ^ 2 / δ t) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t => M' ^ 2 * δ t) (𝓝[>] 0) (𝓝 0) := by
      simpa using hδ.const_mul (M' ^ 2)
    refine h0.congr' ?_
    filter_upwards [ev] with t ht
    have hpos : 0 < δ t := ht.1.trans_le (H t ht.1 ht.2).1
    field_simp
  have hucd : ∀ t, 0 < t → t ≤ t₀ → ∀ j, ContDiffOn ℝ 2 (u t j) U :=
    fun t h0 h1 j => (hsm t h0 h1 j).add (contDiffOn_const.mul (hQ j))
  have hreg := GroundTheory.Heights₂.Heights.AnalyticLimit.RegularizedMaxConvergenceC2.proof (Fin B.n) U N p u δ
    (fun t => M' * δ t) hUo hNU hpC
    (ev.mono fun t ht => ⟨ht.1.trans_le (H t ht.1 ht.2).1, hucd t ht.1 ht.2⟩) hδ
    (fun j => (hAdd j).1) hgrad hratio
  have hevA : ∀ᶠ t in 𝓝[>] (0 : ℝ), ContDiffOn ℝ 2
      (fun x => ReciprocityTheory.AnForm.A.regMax (δ t) (fun j => u t j x) + δ t / 2) U := by
    filter_upwards [ev] with t ht
    have hpos : 0 < δ t := ht.1.trans_le (H t ht.1 ht.2).1
    exact (((ReciprocityTheory.AnForm.A.regMax_contDiff (ι := Fin B.n) hpos).of_le
      ReciprocityTheory.AnForm.A.two_le_inf).comp_contDiffOn (contDiffOn_pi.2 (hucd t ht.1 ht.2))).add
      contDiffOn_const
  have hfin := (tendstoC2On_add_small hUo hNU hNc hδ (Q := fun _ => K₀ - 1 / 2) contDiffOn_const
    hevA hreg).1
  refine tendstoC2On_congr hUo hNU ?_ hfin
  filter_upwards [ev] with t ht z hz
  obtain ⟨hle, hle1, -, hMb, hov⟩ := H t ht.1 ht.2
  have hpos : 0 < δ t := ht.1.trans_le hle
  have hr1 := hrep (f t) η (δ t) (Mb t) hpos hle1 (fun j => (hη j).2.2.1)
    (fun j => (hη j).2.2.2) hMb hov ((A.chart jA).symm z) hz.2.1
  have hu : (fun j => u t j z) = fun j => if j ∈ I then
      f t j ((A.chart jA).symm z) + 4 * δ t * η j ((A.chart jA).symm z)
      else f t k₀ ((A.chart jA).symm z) + 4 * δ t * η k₀ ((A.chart jA).symm z) - δ t := by
    funext j
    by_cases hj : j ∈ I
    · simp only [u, Q, b, hj, if_true, Function.comp_apply]; ring
    · simp only [u, Q, b, hj, if_false, Function.comp_apply]; ring
  simp only [Function.comp_apply]
  rw [hu, hr1]
  ring
end GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
