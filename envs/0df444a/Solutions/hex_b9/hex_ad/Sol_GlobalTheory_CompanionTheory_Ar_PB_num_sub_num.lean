-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.num_sub_num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:10:25.574028+00:00
-- url     : https://prove2.me/submissions/77faaf97-f78c-403c-b782-916975f05bdb

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_a4.hex_e5.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GenFibreExists
import Definitions.hex_9a.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PtsIntegralLogNormRatEqBaseStatement
import Definitions.hex_63.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationPotentialDegreeCompatibilityStatement
import Definitions.hex_53.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityProperties
import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_5f.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionDifferenceTelescopingIntegral
import Theorems.hex_ea.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_PB_Tele_snoc_smooth
import Theorems.hex_8f.hex_bd.Thm_GlobalTheory_CompanionTheory_Ar_PB_Tele_position_metric
import Theorems.hex_ef.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_PB_Tele_position_integral
import Theorems.hex_fd.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_PB_Tele_toEnd_self
import Theorems.hex_3e.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_PB_Tele_toEnd_succAbove
import Theorems.hex_c8.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_degree
import Theorems.hex_c8.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_metricLocal
import Theorems.hex_f7.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_resExists
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_88.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_PB_anSys_open_basics
import Theorems.hex_06.hex_78.Thm_GlobalTheory_T_realisation_potential_degree_compatibility
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_45.hex_ec.Thm_ReciprocityTheory_AnForm_M_PLC_continuous_of_smooth
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0a.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_resExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open Tele
namespace GlobalTheory.CompanionTheory.Ar.PB
theorem _root_.solution : Inputs → ∀ (II : IntersectionSystem), IsFullIntersectionSystem II → ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (D : ℕ) (σ : Type) [Fintype σ] (S : AnSys D σ) (P : Ideal (MRing ι)) (Re : Realis S P) (t t' : ℝ) (w : Fin (D + 1) → σ), 0 < t → t ≤ S.t₀ → 0 < t' → t' ≤ S.t₀ → Re.num II t w - Re.num II t' w = ∑ r : Fin (D + 1), mInt S.A (fun i => S.potT (w (r.succAbove i)) (if r.succAbove i < r then t else t')) (fun x => S.phT (w r) t x - S.phT (w r) t' x) := by
  intro hIn II hII K _ ι _ D σ _ S P Re t t' w ht ht0 ht' ht'0
  have hF := hII.1
  have hP := Re.arith
  have hpot := (GlobalTheory.T.realisation_potential_degree_compatibility hIn.resExists K ι D σ S P Re).1
  have hbasic := (anSys_open_basics D σ S).2.2.2.1
  have hsc : ∀ (b : Prop) [Decidable b], 0 < (if b then t else t') ∧ (if b then t else t') ≤ S.t₀ := by
    intro b _
    split_ifs
    exacts [⟨ht, ht0⟩, ⟨ht', ht'0⟩]
  let Wd : ℕ → Fin (D + 1) → HermLine ι := fun m j => Re.line (w j) (if (j : ℕ) < m then t else t')
  have hdeg : (Re.deg : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Re.deg_pos.ne'
  have step : ∀ r : Fin (D + 1), II K ι P (D + 1) (Wd (r + 1)) - II K ι P (D + 1) (Wd r) =
      Re.deg * mInt S.A (fun i => S.potT (w (r.succAbove i)) (if r.succAbove i < r then t else t'))
        (fun x => S.phT (w r) t x - S.phT (w r) t' x) := by
    intro r
    let L : Fin D → HermLine ι := fun i => Re.line (w (r.succAbove i)) (if r.succAbove i < r then t else t')
    have hL : ∀ i, IsSmoothHerm (L i) := fun i => Re.line_smooth _ _ (hsc _).1 (hsc _).2
    have hsm : ∀ B : HermLine ι, IsSmoothHerm B → ∀ j : Fin (D + 1),
        IsSmoothHerm ((Fin.snoc L B : Fin (D + 1) → HermLine ι) j) := fun B hB j => snoc_smooth hL hB j
    have e1 : Wd (r + 1) = (Fin.snoc L (Re.line (w r) t) : Fin (D + 1) → HermLine ι) ∘ toEnd r := by
      funext j
      rcases Fin.eq_self_or_eq_succAbove r j with rfl | ⟨i, rfl⟩
      · rw [Function.comp_apply, toEnd_self, Fin.snoc_last]
        exact congrArg (Re.line (w _)) (if_pos (Nat.lt_succ_self _))
      · have hne : ((r.succAbove i : Fin (D + 1)) : ℕ) ≠ r := fun h => Fin.succAbove_ne r i (Fin.ext h)
        have hiff : ((r.succAbove i : Fin (D + 1)) : ℕ) < r + 1 ↔ r.succAbove i < r := by
          rw [Fin.lt_def]
          omega
        rw [Function.comp_apply, toEnd_succAbove, Fin.snoc_castSucc]
        exact congrArg (Re.line (w (r.succAbove i))) (if_congr hiff rfl rfl)
    have e0 : Wd r = (Fin.snoc L (Re.line (w r) t') : Fin (D + 1) → HermLine ι) ∘ toEnd r := by
      funext j
      rcases Fin.eq_self_or_eq_succAbove r j with rfl | ⟨i, rfl⟩
      · rw [Function.comp_apply, toEnd_self, Fin.snoc_last]
        exact congrArg (Re.line (w _)) (if_neg (lt_irrefl _))
      · rw [Function.comp_apply, toEnd_succAbove, Fin.snoc_castSucc]
        exact congrArg (Re.line (w (r.succAbove i))) (if_congr Fin.lt_def.symm rfl rfl)
    rw [e1, e0, (hF K ι).1 P (D + 1) _ (toEnd r) hP fun j => hsm _ (Re.line_smooth _ _ ht ht0) _,
      (hF K ι).1 P (D + 1) _ (toEnd r) hP fun j => hsm _ (Re.line_smooth _ _ ht' ht'0) _]
    have hab : (Re.line (w r) t).a = (Re.line (w r) t').a := (Re.line_deg _ _).trans (Re.line_deg _ _).symm
    have hsl := position_metric hIn.metricLocal II hF hP L hL _ _ (Re.line_smooth (w r) t ht ht0)
      (Re.line_smooth (w r) t' ht' ht'0) hab
    rw [hsl, sub_sub_cancel]
    refine position_integral hIn.resExists Re.R S.A Re.π Re.holo Re.deg Re.br hP Re.degree L _ hL
      (fun i => hbasic _ _ (hsc _).1 (hsc _).2) (fun i => hpot _ _ (hsc _).1 (hsc _).2) _ _
      (Re.line_smooth _ _ ht ht0) (Re.line_smooth _ _ ht' ht'0) hab _ ?_ ?_
    · exact (ReciprocityTheory.AnForm.M.PLC.continuous_of_smooth S.A ((S.reg (w r)).2.2 t ht ht0).1).sub
        (ReciprocityTheory.AnForm.M.PLC.continuous_of_smooth S.A ((S.reg (w r)).2.2 t' ht' ht'0).1)
    · intro x
      rw [Re.line_eq _ _ ht ht0, Re.line_eq _ _ ht' ht'0]
      ring
  have tel : II K ι P (D + 1) (Wd (D + 1)) - II K ι P (D + 1) (Wd 0) =
      ∑ r : Fin (D + 1), (II K ι P (D + 1) (Wd (r + 1)) - II K ι P (D + 1) (Wd r)) := by
    rw [Fin.sum_univ_eq_sum_range (fun m => II K ι P (D + 1) (Wd (m + 1)) - II K ι P (D + 1) (Wd m)) (D + 1)]
    exact (Finset.sum_range_sub (fun m => II K ι P (D + 1) (Wd m)) (D + 1)).symm
  have hWt : Wd (D + 1) = fun j => Re.line (w j) t := by
    funext j
    simp [Wd, j.is_lt]
  have hWt' : Wd 0 = fun j => Re.line (w j) t' := by
    funext j
    simp [Wd]
  simp only [Realis.num]
  rw [← sub_div, ← hWt, ← hWt', tel, Finset.sum_congr rfl fun r _ => step r, ← Finset.mul_sum,
    mul_div_cancel_left₀ _ hdeg]
end GlobalTheory.CompanionTheory.Ar.PB
