-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CFin.Ratio.t_pair
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:18:04.182142+00:00
-- url     : https://prove2.me/submissions/96978e6f-516f-4a55-8dde-d3a8fe049008

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
import Definitions.hex_a4.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeepConeWeightRatioBound
import Theorems.hex_04.hex_da.Thm_GlobalTheory_CompanionTheory_CFin_Ratio_ext_bnd
import Theorems.hex_f5.hex_ba.Thm_GlobalTheory_CompanionTheory_CFin_Ratio_ext_of_lt
import Theorems.hex_96.hex_26.Thm_GlobalTheory_CompanionTheory_CFin_Ratio_no_deep_of_cnt_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.CFin
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CFin GlobalTheory.CompanionTheory.CFin.Ratio
variable {r : ℕ} {c t₁ : ℝ} {t : Fin r → ℝ}
theorem solution (hc : 0 < c) (ht1 : 1 ≤ t₁) (ht : t ∈ cone r c) {i l : Fin r}
    (h : cnt (deep t₁ t) i = cnt (deep t₁ t) l) :
    t i ≤ bnd r c t₁ * t l ∧ t l ≤ bnd r c t₁ * t i := by
  rcases le_total i l with hil | hli
  · have := ext_bnd hc ht1 ht (i := i.val) (l := l.val) hil l.isLt.le
      (fun j hj a b => no_deep_of_cnt_eq hil h ⟨j, hj⟩ (show i ≤ (⟨j, hj⟩ : Fin r) from a) b)
    rw [ext_of_lt t i.isLt, ext_of_lt t l.isLt] at this
    exact this
  · have := ext_bnd hc ht1 ht (i := l.val) (l := i.val) hli i.isLt.le
      (fun j hj a b => no_deep_of_cnt_eq hli h.symm ⟨j, hj⟩ (show l ≤ (⟨j, hj⟩ : Fin r) from a) b)
    rw [ext_of_lt t i.isLt, ext_of_lt t l.isLt] at this
    exact ⟨this.2, this.1⟩
