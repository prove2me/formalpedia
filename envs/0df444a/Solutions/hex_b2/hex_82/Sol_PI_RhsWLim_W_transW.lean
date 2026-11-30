-- Prove2me | solution 1 for PI.RhsWLim.W.transW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:08:13.518961+00:00
-- url     : https://prove2.me/submissions/26d9e912-b300-40c5-85c3-b29861209e36

import Mathlib
import Definitions.hex_ae.hex_dc.Def_Formalism_PeriodIntegrals_RhsWLim
import Definitions.hex_1c.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_VolumeLieE
import Definitions.hex_b4.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_HaarUniq
import Definitions.hex_6c.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_MBaseMem
import Definitions.hex_d1.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_ConstCut
import Definitions.hex_ea.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_RhsTest
import Definitions.hex_93.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_TransW
import Theorems.hex_2e.hex_b7.Thm_PI_RhsWLim_W_boost_mem
import Theorems.hex_22.hex_57.Thm_PI_RhsWLim_W_hermHb_self
import Theorems.hex_56.hex_32.Thm_PI_RhsWLim_W_emb_mulVec_out
import Theorems.hex_67.hex_5b.Thm_PI_RhsWLim_W_wLast_inWb
import Theorems.hex_ec.hex_df.Thm_PI_RhsWLim_W_wbPart_wLast
import Theorems.hex_6e.hex_6d.Thm_PI_RhsWLim_W_MB_emb_mem_UWb
import Theorems.hex_37.hex_ec.Thm_PI_RhsWLim_W_herm_wb
import Theorems.hex_ce.hex_8c.Thm_PI_RhsWLim_W_wbPart_emb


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
open MeasureTheory Filter Topology Matrix ComplexConjugate
open scoped ENNReal
open PI PI.RhsWLim PI.RhsWLim.W
open PI.RhsWLim
variable {k r : ℕ}
namespace PI.RhsWLim.W
theorem _root_.solution : TransW := by
  intro k r z hz hT
  set T := Tz k r z with hTdef
  set s : ℝ := Real.sqrt T with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 hT
  have hss : s * s = T := Real.mul_self_sqrt hT.le
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  set u : Fin (k + 1) → ℂ := fun j => z (wI k r j) / s with hu
  set y : Fin k → ℂ := fun l => u l.castSucc with hy
  set c : ℂ := u (Fin.last k) with hcdef

  have hTform : T = Complex.normSq (z (wI k r (Fin.last k))) - ∑ l : Fin k, Complex.normSq (z (wI k r l.castSucc)) := by
    rw [hTdef, Tz, herm_wb _ _ hz, hermHb_self, Complex.ofReal_re]
    simp only [wbPart]; ring
  have hnq : ∀ a : ℂ, Complex.normSq (a / s) = Complex.normSq a / T := by
    intro a; rw [Complex.normSq_div, Complex.normSq_ofReal, hss]
  have hBA : Complex.normSq c - ∑ l : Fin k, Complex.normSq (y l) = 1 := by
    simp only [hcdef, hy, hu, hnq]
    rw [← Finset.sum_div, ← sub_div, ← hTform, div_self hT.ne']
  have hA0 : 0 ≤ ∑ l : Fin k, Complex.normSq (y l) := Finset.sum_nonneg fun l _ => Complex.normSq_nonneg _
  have hc0 : c ≠ 0 := by
    intro h; rw [h, map_zero] at hBA; linarith
  have hS : ∑ l, conj (y l) * y l = ((‖c‖ : ℝ) : ℂ) ^ 2 - 1 := by
    have e1 : ∑ l, conj (y l) * y l = ((∑ l : Fin k, Complex.normSq (y l) : ℝ) : ℂ) := by
      push_cast [Complex.normSq_eq_conj_mul_self]; rfl
    have e2 : (‖c‖ : ℝ) ^ 2 = Complex.normSq c := (Complex.normSq_eq_norm_sq c).symm
    have hA : ∑ l : Fin k, Complex.normSq (y l) = Complex.normSq c - 1 := by linarith
    rw [e1, ← Complex.ofReal_pow, e2, hA]
    push_cast; ring
  refine ⟨embWb k r (boost y c), MB.emb_mem_UWb (boost_mem y c hS hc0), ?_⟩
  funext i
  by_cases hi : i.val < r ∨ r + k < i.val
  · rw [emb_mulVec_out _ _ i hi, wLast_inWb _ i hi, hz i hi]
  · push Not at hi
    obtain ⟨j, rfl⟩ : ∃ j : Fin (k + 1), wI k r j = i :=
      ⟨⟨i.val - r, by omega⟩, by apply Fin.ext; simp only [wI]; omega⟩
    have e := congrFun (wbPart_emb (boost y c) _ (wLast_inWb (k := k) (r := r) (s : ℂ))) j
    simp only [wbPart] at e
    rw [e, Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.last k)]
    · have hb : boost y c j (Fin.last k) = u j := by
        induction j using Fin.lastCases with
        | last => simp [boost, hcdef]
        | cast j' => simp [boost, hy]
      have hw := wbPart_wLast (k := k) (r := r) (s : ℂ) (Fin.last k)
      rw [hb, hw, if_pos rfl]
      simp only [hu]
      field_simp
    · intro m _ hm
      have hw := wbPart_wLast (k := k) (r := r) (s : ℂ) m
      rw [hw, if_neg hm, mul_zero]
    · simp
end PI.RhsWLim.W
