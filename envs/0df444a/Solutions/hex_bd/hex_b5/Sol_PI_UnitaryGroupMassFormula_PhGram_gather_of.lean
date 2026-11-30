-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.PhGram.gather_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:41:23.544743+00:00
-- url     : https://prove2.me/submissions/d1925e17-b9fb-4ce7-8833-0dcec803b721

import Mathlib
import Definitions.hex_2f.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_PhGramOf
import Definitions.hex_86.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_HasSubstGood
import Definitions.hex_30.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_Assemble
import Theorems.hex_0b.hex_b3.Thm_PI_UnitaryGroupMassFormula_PhGram_good_X
import Theorems.hex_96.hex_65.Thm_PI_UnitaryGroupMassFormula_PhGram_hP_fst
import Theorems.hex_c1.hex_ed.Thm_PI_UnitaryGroupMassFormula_PhGram_cc_X
import Theorems.hex_0f.hex_2c.Thm_PI_UnitaryGroupMassFormula_PhGram_goodMul
import Theorems.hex_b3.hex_1a.Thm_PI_UnitaryGroupMassFormula_PhGram_mulBy_mulBy
import Theorems.hex_bc.hex_cd.Thm_PI_UnitaryGroupMassFormula_PhGram_sAdd
import Theorems.hex_6d.hex_42.Thm_PI_UnitaryGroupMassFormula_PhGram_sOfEq
import Theorems.hex_5e.hex_f0.Thm_PI_UnitaryGroupMassFormula_PhGram_sSum
import Theorems.hex_dd.hex_e7.Thm_PI_UnitaryGroupMassFormula_PhGram_sTrans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.PhGram
open PI.FglGram
variable {p : ℕ} [Fact p.Prime]
namespace PI.UnitaryGroupMassFormula.PhGram
theorem _root_.solution (hSF : SumFirst) : Gather := by
  intro p _ l ex ph S H hC κ _ k A hA
  have hcol : ∀ i, Simeq (phAt ph (lin l ex (fun e => (A e i).1) (fun e => (Xv e : MvPowerSeries (Fin k) ℂ_[p]))))
      (∑ j, MvPowerSeries.C ((A j i).1 * (A j i).2) * phAt ph (Xv j) +
        ∑ j, ∑ j' ∈ Finset.univ.filter (fun j' => j < j'),
          be l ex ph (mulBy l ex ((A j' i).2 * (A j i).1) (Xv j)) (Xv j')) :=
    fun i => hC k (fun j => (A j i).1) (fun j => (A j i).2) (fun j => by simpa using hA j i)
  unfold PhOn GramRhs
  refine sTrans (sSum Finset.univ fun i _ => hcol i) ?_
  rw [Finset.sum_add_distrib]
  refine sAdd (sOfEq ?_) ?_
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← map_sum, hP_fst]
  · have e1 : (∑ i, ∑ j, ∑ j' ∈ Finset.univ.filter (fun j' => j < j'),
          be l ex ph (mulBy l ex ((A j' i).2 * (A j i).1) (Xv j)) (Xv j') : MvPowerSeries (Fin k) ℂ_[p]) =
        ∑ j, ∑ j' ∈ Finset.univ.filter (fun j' => j < j'), ∑ i,
          be l ex ph (mulBy l ex ((A j' i).2 * (A j i).1) (Xv j)) (Xv j') := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
    rw [e1]
    refine sSum _ fun j _ => sSum _ fun j' _ => ?_
    have hg : ∀ i ∈ (Finset.univ : Finset κ),
        Good (mulBy l ex ((A j' i).2 * (A j i).1) (Xv j : MvPowerSeries (Fin k) ℂ_[p])) := by
      intro i _
      rw [← mulBy_mulBy H.data _ _ (cc_X _)]
      exact goodMul p l ex ph S H (Fin k) (A j' i).swap (H.swap _ (hA j' i)) _
        (goodMul p l ex ph S H (Fin k) (A j i) (hA j i) _ (good_X j))
    have h := hSF p l ex ph S H (Fin k) κ Finset.univ (fun i => (A j' i).2 * (A j i).1) (Xv j) (Xv j')
      (good_X j) (good_X j') hg
    have e2 : (hP (A j) (A j')).1 = ∑ i, (A j' i).2 * (A j i).1 := by
      rw [hP_fst]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [e2]
    exact h
end PI.UnitaryGroupMassFormula.PhGram
