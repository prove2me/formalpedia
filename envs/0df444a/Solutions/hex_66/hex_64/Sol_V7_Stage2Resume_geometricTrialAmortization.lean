-- Prove2me | solution 1 for V7.Stage2Resume.geometricTrialAmortization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:47:38.721196+00:00
-- url     : https://prove2.me/submissions/a1a49eb7-3392-4b7a-8999-db416092740c

import Definitions.hex_28.hex_fd.Def_V7_Proofs_Stage2Resume_Transport
import Definitions.hex_81.hex_3d.Def_V7_Proofs_Stage2Resume_Amortization
import Theorems.hex_72.hex_ae.Thm_V7_Stage2Resume_pathGeometricSumsR1
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_04.hex_f3.Thm_O3_euclideanA_succ
import Theorems.hex_e8.hex_19.Thm_O3_euclideanA_zero
import Theorems.hex_c9.hex_ac.Thm_O3_euclideanEstimateState_zero
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_97.hex_ca.Thm_O3_ogmgAllInterpolationChecks_length
import Theorems.hex_78.hex_d5.Thm_O3_ogmgExecutionTrace_length
import Theorems.hex_34.hex_a7.Thm_O3_ogmgFunctionValue_zero
import Theorems.hex_bc.hex_d5.Thm_O3_ogmgGradient_eq
import Theorems.hex_ba.hex_f5.Thm_O3_ogmgInterpolationCheck_kind
import Theorems.hex_69.hex_c2.Thm_O3_ogmgObservation_gradient
import Theorems.hex_af.hex_93.Thm_O3_ogmgObservation_point
import Theorems.hex_06.hex_c6.Thm_O3_ogmgObservation_value
import Theorems.hex_27.hex_fa.Thm_O3_ogmgPairTerm_self
import Theorems.hex_20.hex_87.Thm_O3_ogmgState_succ_previousV
import Theorems.hex_47.hex_a0.Thm_O3_ogmgState_zero_current
import Theorems.hex_69.hex_da.Thm_O3_ogmgState_zero_previousV
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_ce.hex_27.Thm_O3_stage9ExecutionConfig_horizon
import Theorems.hex_f6.hex_d3.Thm_O3_stage9ExecutionConfig_theta
import Theorems.hex_59.hex_28.Thm_O3_stage9Kappa_zero
import Theorems.hex_99.hex_0c.Thm_O3_stage9P_succ
import Theorems.hex_df.hex_17.Thm_O3_stage9P_zero
import Theorems.hex_80.hex_95.Thm_O3_stage9Theta_endpoint
import Theorems.hex_5e.hex_94.Thm_O3_stage9Theta_zero
import Theorems.hex_f0.hex_2c.Thm_V7_Stage1E03_legacyInstance_L
import Theorems.hex_c9.hex_b2.Thm_V7_Stage1E03_legacyInstance_eps
import Theorems.hex_47.hex_1a.Thm_V7_Stage1E03_legacyInstance_f
import Theorems.hex_97.hex_e6.Thm_V7_Stage1E03_legacyInstance_grad
import Theorems.hex_60.hex_bd.Thm_V7_Stage1E03_legacyInstance_oracle
import Theorems.hex_3f.hex_21.Thm_V7_Stage1E03_legacyInstance_radius
import Theorems.hex_a0.hex_28.Thm_V7_Stage1E03_legacyInstance_x0
import Theorems.hex_76.hex_a0.Thm_V7_Stage1E03_ogmgStep_eq_source
import Theorems.hex_ed.hex_e6.Thm_V7_Stage1E03_phaseABudget_eq
import Theorems.hex_a0.hex_7c.Thm_V7_Stage1E03_phaseAGuardsFrom_length
import Theorems.hex_78.hex_aa.Thm_V7_Stage1E03_phaseAGuardsFrom_zero
import Theorems.hex_0a.hex_97.Thm_V7_Stage1E03_phaseATraceFrom_length
import Theorems.hex_3b.hex_88.Thm_V7_Stage1E03_phaseATraceFrom_zero
import Theorems.hex_df.hex_77.Thm_V7_Stage1E03_sourceEstimateState_eq_legacy
import Theorems.hex_2e.hex_cf.Thm_V7_Stage1E03_sourceEstimateState_succ
import Theorems.hex_e7.hex_54.Thm_V7_Stage1E03_sourceEstimateState_zero
import Theorems.hex_42.hex_a1.Thm_V7_Stage1E03_sourceNewTrace_length
import Theorems.hex_a1.hex_c1.Thm_V7_Stage1E03_sourcePlannedTrace_length
import Theorems.hex_d3.hex_4f.Thm_V7_Stage2Resume_acceptedRadius_pos
import Theorems.hex_e5.hex_41.Thm_V7_Stage2Resume_actualReportCallsLeVisitSum
import Theorems.hex_3f.hex_1e.Thm_V7_Stage2Resume_amortizationConstant_pos
import Theorems.hex_69.hex_0c.Thm_V7_Stage2Resume_endpointCoefficient_le_constant
import Theorems.hex_0e.hex_ba.Thm_V7_Stage2Resume_epochRadius_pos
import Theorems.hex_2c.hex_1c.Thm_V7_Stage2Resume_epochScale_pos
import Theorems.hex_cd.hex_ba.Thm_V7_Stage2Resume_localCostExponent_le_one
import Theorems.hex_6e.hex_d8.Thm_V7_Stage2Resume_raggedVisitGridSum
import Theorems.hex_ea.hex_cb.Thm_V7_Stage2_localCostExponent_pos
import Theorems.hex_c7.hex_f9.Thm_V7_Stage2_one_sub_two_neg_rpow_pos
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.euclideanA_succ
attribute [local simp] O3.euclideanA_zero
attribute [local simp] O3.euclideanEstimateState_zero
attribute [local simp] O3.euclideanPhaseTrace_length
attribute [local simp] O3.euclideanTrialTrace_length
attribute [local simp] O3.finiteDataOGMGTrace_length
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.ogmgAllInterpolationChecks_length
attribute [local simp] O3.ogmgExecutionTrace_length
attribute [local simp] O3.ogmgFunctionValue_zero
attribute [local simp] O3.ogmgGradient_eq
attribute [local simp] O3.ogmgInterpolationCheck_kind
attribute [local simp] O3.ogmgObservation_gradient
attribute [local simp] O3.ogmgObservation_point
attribute [local simp] O3.ogmgObservation_value
attribute [local simp] O3.ogmgPairTerm_self
attribute [local simp] O3.ogmgState_succ_previousV
attribute [local simp] O3.ogmgState_zero_current
attribute [local simp] O3.ogmgState_zero_previousV
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] O3.stage9ExecutionConfig_horizon
attribute [local simp] O3.stage9ExecutionConfig_theta
attribute [local simp] O3.stage9Kappa_zero
attribute [local simp] O3.stage9P_succ
attribute [local simp] O3.stage9P_zero
attribute [local simp] O3.stage9Theta_endpoint
attribute [local simp] O3.stage9Theta_zero
attribute [local simp] V7.Stage1E03.legacyInstance_L
attribute [local simp] V7.Stage1E03.legacyInstance_eps
attribute [local simp] V7.Stage1E03.legacyInstance_f
attribute [local simp] V7.Stage1E03.legacyInstance_grad
attribute [local simp] V7.Stage1E03.legacyInstance_oracle
attribute [local simp] V7.Stage1E03.legacyInstance_radius
attribute [local simp] V7.Stage1E03.legacyInstance_x0
attribute [local simp] V7.Stage1E03.ogmgStep_eq_source
attribute [local simp] V7.Stage1E03.phaseABudget_eq
attribute [local simp] V7.Stage1E03.phaseAGuardsFrom_length
attribute [local simp] V7.Stage1E03.phaseAGuardsFrom_zero
attribute [local simp] V7.Stage1E03.phaseATraceFrom_length
attribute [local simp] V7.Stage1E03.phaseATraceFrom_zero
attribute [local simp] V7.Stage1E03.sourceEstimateState_eq_legacy
attribute [local simp] V7.Stage1E03.sourceEstimateState_succ
attribute [local simp] V7.Stage1E03.sourceEstimateState_zero
attribute [local simp] V7.Stage1E03.sourceNewTrace_length
attribute [local simp] V7.Stage1E03.sourcePlannedTrace_length


section
set_option autoImplicit true
namespace V7
namespace Stage2Resume
open scoped BigOperators
private theorem currentRaggedMainBound {p eps G L R Ma : ℝ}
    (hp : 1 < p) (heps : 0 < eps) (hG : 0 < G) (hR : 0 < R)
    (hMa : 0 < Ma) (S : ℕ) (lastRadius : ℕ → ℕ)
    (hMsBound : ∀ s ≤ S, (2 : ℝ) ^ s * Ma < 2 * L)
    (hDBound : ∀ s ≤ S, ∀ j ≤ lastRadius s,
      (2 : ℝ) ^ j * G / ((2 : ℝ) ^ s * Ma) ≤ 2 * R)
    (hgeom : ∀ b : ℝ, 0 < b →
      (∀ s ≤ S,
        ∑ j ∈ Finset.range (lastRadius s + 1),
            ((((2 : ℝ) ^ s * Ma) *
              ((2 : ℝ) ^ j * G / ((2 : ℝ) ^ s * Ma)) / eps) ^ b) ≤
          ((((2 : ℝ) ^ s * Ma) *
              ((2 : ℝ) ^ (lastRadius s) * G / ((2 : ℝ) ^ s * Ma)) / eps) ^ b) /
            (1 - (2 : ℝ) ^ (-b))) ∧
      (∑ s ∈ Finset.range (S + 1),
          (((2 : ℝ) ^ s * Ma * R / eps) ^ b) ≤
        (((2 : ℝ) ^ S * Ma * R / eps) ^ b) /
          (1 - (2 : ℝ) ^ (-b)))) :
    let a := localCostExponent p
    (∑ s ∈ Finset.range (S + 1),
      ∑ j ∈ Finset.range (lastRadius s + 1),
        ((((2 : ℝ) ^ s * Ma) *
          ((2 : ℝ) ^ j * G / ((2 : ℝ) ^ s * Ma)) / eps) ^ a) ≤
      amortizationConstant a * (max 1 (L * R / eps)) ^ a) := by
  dsimp
  let a := localCostExponent p
  let den := 1 - (2 : ℝ) ^ (-a)
  let factor := (2 : ℝ) ^ a / den
  let Kbar := max 1 (L * R / eps)
  have ha : 0 < a := V7.Stage2.localCostExponent_pos hp
  have hale : a ≤ 1 := localCostExponent_le_one hp
  have hden : 0 < den := V7.Stage2.one_sub_two_neg_rpow_pos ha
  have hfactor : 0 ≤ factor := div_nonneg (Real.rpow_nonneg (by norm_num) _) hden.le
  have hK : 0 < Kbar := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hinner := (hgeom a ha).1
  have houter := (hgeom a ha).2
  have hperEpoch : ∀ s ≤ S,
      ∑ j ∈ Finset.range (lastRadius s + 1),
          ((((2 : ℝ) ^ s * Ma) *
            ((2 : ℝ) ^ j * G / ((2 : ℝ) ^ s * Ma)) / eps) ^ a) ≤
        factor * (((2 : ℝ) ^ s * Ma * R / eps) ^ a) := by
    intro s hs
    have hM : 0 < (2 : ℝ) ^ s * Ma := epochScale_pos hMa s
    have hD : 0 < (2 : ℝ) ^ (lastRadius s) * G / ((2 : ℝ) ^ s * Ma) :=
      epochRadius_pos hG hMa s (lastRadius s)
    have hx : 0 < (2 : ℝ) ^ s * Ma * R / eps :=
      div_pos (mul_pos hM hR) heps
    have hkappaLe :
        ((2 : ℝ) ^ s * Ma) *
            ((2 : ℝ) ^ (lastRadius s) * G / ((2 : ℝ) ^ s * Ma)) / eps ≤
          2 * ((2 : ℝ) ^ s * Ma * R / eps) := by
      have hDle := hDBound s hs (lastRadius s) (le_refl _)
      calc
        ((2 : ℝ) ^ s * Ma) *
              ((2 : ℝ) ^ (lastRadius s) * G / ((2 : ℝ) ^ s * Ma)) / eps
            ≤ ((2 : ℝ) ^ s * Ma) * (2 * R) / eps :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hDle hM.le) heps.le
        _ = 2 * ((2 : ℝ) ^ s * Ma * R / eps) := by ring
    have hkappaPow :
        ((((2 : ℝ) ^ s * Ma) *
            ((2 : ℝ) ^ (lastRadius s) * G / ((2 : ℝ) ^ s * Ma)) / eps) ^ a) ≤
          (2 * ((2 : ℝ) ^ s * Ma * R / eps)) ^ a :=
      Real.rpow_le_rpow (div_nonneg (mul_nonneg hM.le hD.le) heps.le)
        hkappaLe ha.le
    have htwopow :
        (2 * ((2 : ℝ) ^ s * Ma * R / eps)) ^ a =
          (2 : ℝ) ^ a * (((2 : ℝ) ^ s * Ma * R / eps) ^ a) := by
      rw [Real.mul_rpow (by norm_num) hx.le]
    calc
      ∑ j ∈ Finset.range (lastRadius s + 1),
          ((((2 : ℝ) ^ s * Ma) *
            ((2 : ℝ) ^ j * G / ((2 : ℝ) ^ s * Ma)) / eps) ^ a)
          ≤ ((((2 : ℝ) ^ s * Ma) *
              ((2 : ℝ) ^ (lastRadius s) * G / ((2 : ℝ) ^ s * Ma)) / eps) ^ a) /
              den := by simpa [den] using hinner s hs
      _ ≤ (2 * ((2 : ℝ) ^ s * Ma * R / eps)) ^ a / den :=
        div_le_div_of_nonneg_right hkappaPow hden.le
      _ = factor * (((2 : ℝ) ^ s * Ma * R / eps) ^ a) := by
        rw [htwopow]
        dsimp [factor]
        ring
  have hsumEpoch :
      (∑ s ∈ Finset.range (S + 1),
        ∑ j ∈ Finset.range (lastRadius s + 1),
          ((((2 : ℝ) ^ s * Ma) *
            ((2 : ℝ) ^ j * G / ((2 : ℝ) ^ s * Ma)) / eps) ^ a) ≤
        factor * (∑ s ∈ Finset.range (S + 1),
          (((2 : ℝ) ^ s * Ma * R / eps) ^ a))) := by
    calc
      _ ≤ ∑ s ∈ Finset.range (S + 1),
          factor * (((2 : ℝ) ^ s * Ma * R / eps) ^ a) := by
        apply Finset.sum_le_sum
        intro s hs
        exact hperEpoch s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
      _ = factor * (∑ s ∈ Finset.range (S + 1),
          (((2 : ℝ) ^ s * Ma * R / eps) ^ a)) := by
        rw [Finset.mul_sum]
  have hterminalBase : (2 : ℝ) ^ S * Ma * R / eps ≤ 2 * Kbar := by
    have hMS := hMsBound S (le_refl _)
    have hLR : L * R / eps ≤ Kbar := le_max_right _ _
    have h1 : (2 : ℝ) ^ S * Ma * R ≤ 2 * L * R := by nlinarith
    calc
      (2 : ℝ) ^ S * Ma * R / eps ≤ 2 * L * R / eps :=
        div_le_div_of_nonneg_right h1 heps.le
      _ = 2 * (L * R / eps) := by ring
      _ ≤ 2 * Kbar := mul_le_mul_of_nonneg_left hLR (by norm_num)
  have hterminalPos : 0 ≤ (2 : ℝ) ^ S * Ma * R / eps :=
    (div_pos (mul_pos (epochScale_pos hMa S) hR) heps).le
  have hterminalPow :
      (((2 : ℝ) ^ S * Ma * R / eps) ^ a) ≤ (2 * Kbar) ^ a :=
    Real.rpow_le_rpow hterminalPos hterminalBase ha.le
  have hKpow : 0 ≤ Kbar ^ a := Real.rpow_nonneg hK.le _
  calc
    ∑ s ∈ Finset.range (S + 1),
      ∑ j ∈ Finset.range (lastRadius s + 1),
        ((((2 : ℝ) ^ s * Ma) *
          ((2 : ℝ) ^ j * G / ((2 : ℝ) ^ s * Ma)) / eps) ^ a)
        ≤ factor * (∑ s ∈ Finset.range (S + 1),
          (((2 : ℝ) ^ s * Ma * R / eps) ^ a)) := hsumEpoch
    _ ≤ factor * ((((2 : ℝ) ^ S * Ma * R / eps) ^ a) / den) :=
      mul_le_mul_of_nonneg_left (by simpa [den] using houter) hfactor
    _ ≤ factor * ((2 * Kbar) ^ a / den) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hterminalPow hden.le) hfactor
    _ = factor ^ (2 : ℕ) * Kbar ^ a := by
      rw [Real.mul_rpow (by norm_num) hK.le]
      dsimp [factor]
      ring
    _ ≤ amortizationConstant a * Kbar ^ a :=
      mul_le_mul_of_nonneg_right (endpointCoefficient_le_constant ha hale) hKpow
end Stage2Resume
end V7
end

set_option autoImplicit true
open V7
open V7.Stage2Resume
open scoped BigOperators
namespace V7.Stage2Resume
theorem _root_.solution : GeometricTrialAmortizationStatement := by
  let C := amortizationConstant (1 / 2)
  refine ⟨C, amortizationConstant_pos (by norm_num), ?_⟩
  intro p hp
  let a := localCostExponent p
  let Cp := amortizationConstant a
  refine ⟨Cp, amortizationConstant_pos (V7.Stage2.localCostExponent_pos hp), ?_⟩
  intro eps G L R Ma Da heps hepsG hL hR hMa hMaBound hDaEq hDaBound
    S lastRadius d visits reports
  dsimp only
  intro hpath hgrid hMsBound hDBound
  have hG : 0 < G := lt_trans heps hepsG
  have hDa : 0 < Da := acceptedRadius_pos hG hMa hDaEq
  have hgeom := pathGeometricSumsR1 heps hG hMa hR.le S lastRadius
  refine ⟨hgeom, ?_⟩
  have hmain := currentRaggedMainBound hp heps hG hR hMa S lastRadius
    hMsBound hDBound hgeom
  have hconst : (if p = 2 then C else Cp) = amortizationConstant a := by
    by_cases hp2 : p = 2
    · subst p
      simp [C, Cp, a, localCostExponent]
    · simp [hp2, Cp]
  rw [hconst]
  refine ⟨hmain, ?_⟩
  intro henvelope
  have hvisitSum := actualReportCallsLeVisitSum
    (C := amortizationConstant a) (a := a) (eps := eps)
    visits reports hpath.1 henvelope
  have hgridSum :
      (visits.map (fun visit => (visit.M * visit.D / eps) ^ a)).sum =
        (∑ s ∈ Finset.range (S + 1),
          ∑ j ∈ Finset.range (lastRadius s + 1),
            ((((2 : ℝ) ^ s * Ma) *
              ((2 : ℝ) ^ j * G / ((2 : ℝ) ^ s * Ma)) / eps) ^ a)) := by
    rw [hgrid]
    exact raggedVisitGridSum eps Ma G a S lastRadius
  rw [hgridSum] at hvisitSum
  calc
    (((reports.map (fun report => report.calls)).sum : ℕ) : ℝ)
        ≤ amortizationConstant a *
          (∑ s ∈ Finset.range (S + 1),
            ∑ j ∈ Finset.range (lastRadius s + 1),
              ((((2 : ℝ) ^ s * Ma) *
                ((2 : ℝ) ^ j * G / ((2 : ℝ) ^ s * Ma)) / eps) ^ a)) := hvisitSum
    _ ≤ amortizationConstant a *
        (amortizationConstant a * (max 1 (L * R / eps)) ^ a) :=
      mul_le_mul_of_nonneg_left hmain
        (amortizationConstant_pos (V7.Stage2.localCostExponent_pos hp)).le
    _ = amortizationConstant a ^ (2 : ℕ) *
        (max 1 (L * R / eps)) ^ a := by ring
end V7.Stage2Resume
