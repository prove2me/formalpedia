-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.subst_pr_jetLogG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:56:28.361863+00:00
-- url     : https://prove2.me/submissions/a583214d-b2e3-4553-bd76-4a2b09c71163

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_78.hex_6d.Def_Formalism_GaussJetBounds_GaussJetProofs_LogarithmWeightComparison
import Definitions.hex_86.hex_84.Def_Formalism_GaussJetBounds_GaussJetProofs_OrbMul
import Definitions.hex_50.hex_5e.Def_Formalism_GaussJetBounds_GaussJetProofs_OneGauss
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
import Theorems.hex_ab.hex_22.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_subst_pr_eq_rename
import Theorems.hex_56.hex_7e.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_exists_embDomain_pr
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_36.hex_08.Thm_Formalism_FG_InvIntVAux_Low_sum
import Theorems.hex_f5.hex_2e.Thm_Formalism_LT_CoeffP_Bd_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
namespace Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
theorem _root_.solution (l : ℕ) [Fact l.Prime] (N0 N1 : ℕ) (v : V1 N0 N1) :
    MvPowerSeries.subst (fun w : V1 N0 N1 => (MvPowerSeries.X w.2 : MvPowerSeries (Fin N0 × Fin N1) ℂ_[l]))
      (Formalism.BasicNotions.jetLogG l 1 v) = oneLog (K := ℂ_[l]) l v.2 := by
  classical
  rw [subst_pr_eq_rename]
  ext n
  obtain ⟨m, rfl⟩ := exists_embDomain_pr N0 N1 n
  rw [MvPowerSeries.coeff_embDomain_rename]
  have hdeg : (Finsupp.embDomain (prEquiv N0 N1).toEmbedding m).degree = Formalism.BasicNotions.JetTdeg m := by
    show (Finsupp.embDomain (prEquiv N0 N1).toEmbedding m).sum (fun _ k => k) = m.sum (fun _ k => k)
    rw [Finsupp.sum_embDomain]
  show (∑ e ∈ Finset.range (Formalism.BasicNotions.JetTdeg m + 1), _) = ∑ e ∈ Finset.range (_ + 1), _
  rw [hdeg]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hs : Finsupp.single v.2 ((l ^ 2) ^ e) =
      Finsupp.embDomain (prEquiv N0 N1).toEmbedding
        (Finsupp.single (v.1 - 2 * (e : ZMod 1), v.2) ((l ^ 2) ^ e)) := by
    rw [Finsupp.embDomain_single]
    rfl
  have hiff : (m = Finsupp.single (v.1 - 2 * (e : ZMod 1), v.2) ((l ^ 2) ^ e)) ↔
      (Finsupp.embDomain (prEquiv N0 N1).toEmbedding m = Finsupp.single v.2 ((l ^ 2) ^ e)) := by
    rw [hs, Finsupp.embDomain_inj]
  by_cases h : m = Finsupp.single (v.1 - 2 * (e : ZMod 1), v.2) ((l ^ 2) ^ e)
  · rw [if_pos (by exact h), if_pos (hiff.mp h)]
  · rw [if_neg (by exact h), if_neg (fun h' => h (hiff.mpr h'))]
end Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
