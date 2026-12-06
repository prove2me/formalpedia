-- Prove2me | solution 1 for GlobalTheory.Survey.NumericBoundConstants.row_DF
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:25:43.181526+00:00
-- url     : https://prove2.me/submissions/f9967dc8-8c84-4f18-b342-a63563b40a5c

import Mathlib
import Definitions.hex_20.hex_df.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfRefinedInputs
import Definitions.hex_2c.hex_eb.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PolyConstantLeZBasePowFour
import Definitions.hex_6d.hex_03.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_LogQdLeRd
import Definitions.hex_0c.hex_3d.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_PageSupportRows
import Theorems.hex_62.hex_57.Thm_Formalism_BasicNotions_D7_eight_le_f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.NumericBoundConstants
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
theorem solution {large₂ : SizeData₂ D} {X : PJ D B P j} {CK C1 A1 : ℝ} {ka wL wF : WeightFamilies.Wt D j} {T nP nW : ℕ} {h0 : ℝ}
    (h : SetC large₂ X CK C1 A1 ka wL wF T nP nW h0) : 3 ≤ DF wL := by
  obtain ⟨-, -, -, hh0, -, hlast, -, -, -, -, -, -, -, -, hL, -, -, -, -, h40, hTm, -⟩ := h
  have hp : 0 < (D.R.sigW j).1 := by
    have := D.R.m_add_three_le_k
    unfold Ranks.sigW; simp only; omega
  have hne : Nonempty D.what₂.Tau := by
    rw [← Fintype.card_pos_iff, D.what₂.card_Tau]
    have := D.eight_le_f; omega
  obtain ⟨τ⟩ := hne
  let i : Fin (D.R.sigW j).1 := ⟨(D.R.sigW j).1 - 1, by omega⟩
  have hi : i.1 + 1 = (D.R.sigW j).1 := by simp only [i]; omega
  have h1 := hL.2.1 τ i
  rw [if_neg (by omega)] at h1
  unfold gapZ at h1
  rw [dif_neg (by omega)] at h1
  have h2 := hlast τ i hi
  have h3 : 2 * T ^ 2 ≤ ka.aP τ i := by
    have : (2 * (T : ℝ) ^ 2) ≤ (ka.aP τ i : ℝ) := by linarith
    exact_mod_cast this
  have hTp : (0 : ℤ) < (Tp D j T : ℕ) := by unfold Tp; positivity
  have h4 : (3 : ℤ) ≤ wL.aP τ i := by
    rw [h1, Int.fdiv_eq_ediv_of_nonneg _ hTp.le, Int.le_ediv_iff_mul_le hTp]
    unfold Tp
    zify at h3 h40 hTm
    push_cast
    nlinarith [Int.natCast_nonneg (WeightFamilies.dimY D j)]
  have h5 : 3 ≤ wL.aP τ i := by exact_mod_cast h4
  unfold DF degP
  calc 3 ≤ wL.aP τ i := h5
    _ ≤ ∑ i, wL.aP τ i := Finset.single_le_sum (f := fun i => wL.aP τ i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    _ ≤ (∑ i, wL.aP τ i) + ∑ i, wL.aM τ i := Nat.le_add_right _ _
    _ ≤ _ := Finset.single_le_sum (f := fun τ => (∑ i, wL.aP τ i) + ∑ i, wL.aM τ i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
