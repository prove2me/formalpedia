-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib.fibre_xi_potential
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:16:09.211098+00:00
-- url     : https://prove2.me/submissions/7d3cb6da-b9a0-41d2-8fc3-d8c497ef9475

import Mathlib
import Definitions.hex_f9.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsFibreChartIff
import Definitions.hex_0e.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreChartFifthStatement
import Definitions.hex_25.hex_25.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoByTwoMinorGramIdentityStatement
import Definitions.hex_5f.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogNormNonvanishingAnalyticHarmonicStatement
import Definitions.hex_0e.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularFunctionAnalyticOnChartStatement
import Definitions.hex_7a.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UnipotentValueNeZeroStatement
import Definitions.hex_4a.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_StepFactorNeZeroStatement
import Definitions.hex_bc.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreChartSixth
import Theorems.hex_af.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Fib_analyticAt_fin_tail
import Theorems.hex_fd.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Fib_analyticAt_facOf
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_3a.hex_b8.Thm_GlobalTheory_T_log_norm_nonvanishing_analytic_harmonic
import Theorems.hex_2c.hex_a5.Thm_GlobalTheory_T_regular_function_analytic_on_chart
import Theorems.hex_ae.hex_ac.Thm_GlobalTheory_T_step_factor_ne_zero
import Theorems.hex_c8.hex_d2.Thm_GlobalTheory_T_two_by_two_minor_gram_identity
import Theorems.hex_09.hex_70.Thm_GlobalTheory_T_two_point_fibre_chart_fifth
import Theorems.hex_68.hex_8c.Thm_GlobalTheory_T_unipotent_value_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (BM : BaseMetric M n) (FA : FlagAn BM d) (τ : Ψ) (a b ca cb : Fin N), (b : ℕ) = a + 1 → ((b : ℕ) < j ∨ j ≤ (a : ℕ)) → (ca : ℕ) = lastCol N j a → (cb : ℕ) = ca + 1 → ∀ (X : Type) (q : Fin 2 → X → FA.S.X) (Un : Set (Fin d → ℂ)) (Gn : (Fin d → ℂ) → Matrix (Fin 2) (Fin 2) ℂ) (ΦYn : (Fin (d + 1) → ℂ) → FA.S.X) (ΦWn : (Fin (d + 2) → ℂ) → X) (l : Fin BM.q) (H : Ψ → (Fin d → ℂ) → Matrix (Fin N) (Fin N) ℂ) (bp : (Fin d → ℂ) → BM.Rb.X), IsOpen Un → IsFibreData FA τ a ca cb q Un Gn ΦYn ΦWn l H bp → ∀ z : Fin (d + 1) → ℂ, Fin.tail z ∈ Un → ∃ Hh : (Fin (d + 1) → ℂ) → ℂ, AnalyticAt ℂ Hh z ∧ ∀ᶠ z' in 𝓝 z, ∑ p, (xiCoef τ a p : ℝ) * ((FA.S.comap some).potH p).φ (ΦYn z) (ΦYn z') = xiPot (Gn (Fin.tail z')) (z' 0) + (Hh z').re := by
  intro K _ ι _ Φ _ y Ψ _ _ N j M n d BM FA τ a b ca cb hb hab hca hcb X q Un Gn ΦYn ΦWn l H bp hUn hD z hz
  have hD' := hD
  obtain ⟨hH, hbc, hbk, hpt, hG, -, -⟩ := hD'
  choose Hp hPa hPe using fun p => GlobalTheory.T.two_point_fibre_chart_fifth K ι Φ y Ψ N j M n d BM FA τ a b ca cb hb hab hca hcb X q Un Gn ΦYn
    ΦWn l H bp hUn hD p z hz
  have htail : ∀ᶠ z' : Fin (d + 1) → ℂ in 𝓝 z, Fin.tail z' ∈ Un :=
    (analyticAt_fin_tail z).continuousAt.preimage_mem_nhds (hUn.mem_nhds hz)
  have hHa : ∀ τ' r s, AnalyticAt ℂ (fun u => H τ' (Fin.tail u) r s) z := fun τ' r s =>
    AnalyticAt.comp (g := fun w => H τ' w r s) (hH τ' r s _ hz) (analyticAt_fin_tail z)
  have hfac : ∀ i : Fin N, ∃ A : (Fin (d + 1) → ℂ) → ℂ, AnalyticAt ℂ A z ∧ ∀ᶠ z' in 𝓝 z,
      (if IsProperStep N j i then 0 else Real.log ‖facOf N j a (H τ (Fin.tail z')) i‖) = (A z').re := by
    intro i
    by_cases hp : IsProperStep N j i
    · exact ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun z' => by simp [hp]⟩
    · obtain ⟨A, hA, hAe⟩ := GlobalTheory.T.log_norm_nonvanishing_analytic_harmonic (d + 1) (fun u => facOf N j a (H τ (Fin.tail u)) i) z
        (analyticAt_facOf j a i (fun u => H τ (Fin.tail u)) z (hHa τ))
        (GlobalTheory.T.step_factor_ne_zero N j a i _ ((hpt _ hz).2 τ).1 ((hpt _ hz).2 τ).2)
      exact ⟨A, hA, hAe.mono fun z' h => by simpa [hp] using h⟩
  have hups : ∀ i : Fin N, ∃ A : (Fin (d + 1) → ℂ) → ℂ, AnalyticAt ℂ A z ∧ ∀ᶠ z' in 𝓝 z,
      upsLogAt BM l (τ, i) (bp (Fin.tail z')) = (A z').re := by
    intro i
    by_cases hp : M.blk (τ, i) = none
    · have hO : bp (Fin.tail z) ∈ BM.O l := (hpt _ hz).1.1
      have hreg := ((BM.good l _ hO).2.2 (τ, i) hp).2.1
      have hv := GlobalTheory.T.regular_function_analytic_on_chart (NonPluckerBlocks M.blk) (baseIdx ι M.blk) M.Ω M.x ((BM.F l).υ (τ, i)) d n BM.Rb Un bp (Fin.tail z)
        hUn hz hbc hbk hreg
      have hf : AnalyticAt ℂ (fun u => upsVal BM l (τ, i) (bp (Fin.tail u))) z :=
        AnalyticAt.comp (g := fun w => valAt M.x ((BM.F l).υ (τ, i)) (BM.Rb.lift (bp w) (bp w))) hv
          (analyticAt_fin_tail z)
      obtain ⟨A, hA, hAe⟩ := GlobalTheory.T.log_norm_nonvanishing_analytic_harmonic (d + 1) _ z hf
        (GlobalTheory.T.unipotent_value_ne_zero K ι Φ y Ψ N j M n d BM l (τ, i) _ hO hp)
      exact ⟨A, hA, hAe.mono fun z' h => by simpa [upsLogAt, hp] using h⟩
    · exact ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun z' => by simp [upsLogAt, hp]⟩
  choose Lf hLa hLe using hfac
  choose Uf hUa hUe using hups
  refine ⟨fun u => ∑ p, ((xiCoef τ a p : ℝ) : ℂ) * Hp p u -
    ∑ i, ((xiCoef τ a (τ, i) : ℝ) : ℂ) * (Lf i u + Uf i u), ?_, ?_⟩
  · refine AnalyticAt.sub (Finset.analyticAt_fun_sum _ fun p _ => analyticAt_const.mul (hPa p))
      (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul ((hLa i).add (hUa i)))
  · filter_upwards [htail, eventually_all.2 hPe, eventually_all.2 hLe, eventually_all.2 hUe] with z' hw h1 h2 h3
    have hs : ∑ p, (xiCoef τ a p : ℝ) * potAt BM l p (bp (Fin.tail z')) (flagAt H τ ca cb (z' 0) (Fin.tail z') p.1) =
        xiPot (Gn (Fin.tail z')) (z' 0) - ∑ i : Fin N, (xiCoef τ a (τ, i) : ℝ) *
          ((if IsProperStep N j i then 0 else Real.log ‖facOf N j a (H τ (Fin.tail z')) i‖) +
            upsLogAt BM l (τ, i) (bp (Fin.tail z'))) :=
      GlobalTheory.T.two_by_two_minor_gram_identity Ψ N j τ a b ca cb (fun τ' => BM.G l τ' (bp (Fin.tail z'))) (fun τ' => H τ' (Fin.tail z'))
        (fun p => upsLogAt BM l p (bp (Fin.tail z'))) (z' 0) (Gn (Fin.tail z')) M.j_le hb hab hca hcb
        (BM.G_pos l τ _ (hpt _ hw).1).1 (BM.G_pos l τ _ (hpt _ hw).1).2 ((hpt _ hw).2 τ).1 ((hpt _ hw).2 τ).2
        (hG _ hw)
    have e1 : ∑ p, (xiCoef τ a p : ℝ) * ((FA.S.comap some).potH p).φ (ΦYn z) (ΦYn z') =
        ∑ p, (xiCoef τ a p : ℝ) * potAt BM l p (bp (Fin.tail z')) (flagAt H τ ca cb (z' 0) (Fin.tail z') p.1) +
          ∑ p, (xiCoef τ a p : ℝ) * (Hp p z').re := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by rw [h1 p, mul_add]
    have e3 : ∑ i : Fin N, (xiCoef τ a (τ, i) : ℝ) *
          ((if IsProperStep N j i then 0 else Real.log ‖facOf N j a (H τ (Fin.tail z')) i‖) +
            upsLogAt BM l (τ, i) (bp (Fin.tail z'))) =
        ∑ i : Fin N, (xiCoef τ a (τ, i) : ℝ) * ((Lf i z').re + (Uf i z').re) :=
      Finset.sum_congr rfl fun i _ => by rw [h2 i, h3 i]
    rw [e1, hs, e3]
    simp only [Complex.sub_re, Complex.re_sum, Complex.re_ofReal_mul, Complex.add_re]
    ring
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
