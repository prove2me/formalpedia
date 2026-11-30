-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move.sum_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:56:44.145633+00:00
-- url     : https://prove2.me/submissions/6214ec5b-30e6-4280-a76e-5c6f14971d78

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_17.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetFacChange
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_46.hex_36.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentFrameComparison
import Theorems.hex_2a.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_sum_xi
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move
variable {Ψ : Type} [DecidableEq Ψ] {N j : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move
theorem _root_.solution (τ : Ψ) (hj : j ≤ N) (a b : Fin N) (hb : (b : ℕ) = a + 1) (hc : (b : ℕ) < j ∨ j ≤ (a : ℕ)) (w o : ℝ)
    (hw : j = 0 → w = 0) (ho : j = N → o = 0) :
    ∑ i : Fin N, (xiCoef τ a (τ, i) : ℝ) *
      ((if IsProperStep N j i then 0 else
          (if (i : ℕ) + 1 = j then (if (a : ℕ) < j then w else 0) else o)) -
        ((if j ≤ (i : ℕ) + 1 then w else 0) + (if (i : ℕ) + 1 = N then o else 0))) = 0 := by
  let G : ℕ → ℝ := fun n => (if n + 1 ≠ j ∧ n + 1 ≠ N then 0 else
      (if n + 1 = j then (if (a : ℕ) < j then w else 0) else o)) -
    ((if j ≤ n + 1 then w else 0) + (if n + 1 = N then o else 0))
  have hg : ∀ i : Fin N, ((if IsProperStep N j i then 0 else
      (if (i : ℕ) + 1 = j then (if (a : ℕ) < j then w else 0) else o)) -
        ((if j ≤ (i : ℕ) + 1 then w else 0) + (if (i : ℕ) + 1 = N then o else 0))) = G i := by
    intro i
    by_cases h : IsProperStep N j i
    · rw [if_pos h]
      simp only [G]
      rw [if_pos (show (i : ℕ) + 1 ≠ j ∧ (i : ℕ) + 1 ≠ N from h)]
    · rw [if_neg h]
      simp only [G]
      rw [if_neg (show ¬ ((i : ℕ) + 1 ≠ j ∧ (i : ℕ) + 1 ≠ N) from h)]
  rw [Finset.sum_congr rfl fun i _ => by rw [hg i], sum_xi τ a b hb fun i => G i]
  have hbN := b.2
  have haN := a.2
  have hlow : ∀ n, n + 1 < j → G n = 0 := fun n hn => by
    simp only [G]
    rw [if_pos ⟨by omega, by omega⟩, if_neg (by omega), if_neg (by omega)]
    simp
  have hhigh : ∀ n, j ≤ n + 1 → (n + 1 = j → ¬ (a : ℕ) < j) → n + 1 < N → G n = -w := fun n hn h1 h2 => by
    simp only [G]
    rw [if_pos hn, if_neg (by omega : ¬ n + 1 = N)]
    by_cases e : n + 1 = j
    · rw [if_neg (by omega), if_pos e, if_neg (h1 e)]
      simp
    · rw [if_pos ⟨e, by omega⟩]
      simp
  rcases hc with hc | hc
  · rw [hlow a (by omega)]
    have e0 : G b = 0 := by
      by_cases e : (b : ℕ) + 1 = j
      · simp only [G]
        rw [if_neg (by omega), if_pos e, if_pos (by omega), if_pos (by omega)]
        by_cases e' : (b : ℕ) + 1 = N
        · rw [if_pos e', ho (by omega)]
          simp
        · rw [if_neg e']
          simp
      · exact hlow b (by omega)
    rw [e0]
    split_ifs with h
    · rw [hlow _ (by show (a : ℕ) - 1 + 1 < j; omega)]
      simp
    · simp
  · rw [hhigh a (by omega) (by omega) (by omega)]
    have e0 : G b = -w := by
      by_cases e : (b : ℕ) + 1 = N
      · simp only [G]
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos e]
        ring
      · exact hhigh b (by omega) (by omega) (by omega)
    rw [e0]
    split_ifs with h
    · rw [show G ((⟨(a : ℕ) - 1, by omega⟩ : Fin N) : ℕ) = -w from hhigh _ (by show j ≤ (a : ℕ) - 1 + 1; omega)
        (by intro e; show ¬ (a : ℕ) < j; omega) (by show (a : ℕ) - 1 + 1 < N; omega)]
      ring
    · rw [hw (by omega)]
      ring
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move
