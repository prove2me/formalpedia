-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.IAT.ratGLStab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:04:17.148578+00:00
-- url     : https://prove2.me/submissions/a0ffc2b9-20d6-40fe-919b-81f60452c345

import Definitions.hex_c3.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntegralityAtFormsOfIncrements
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
import Definitions.hex_99.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_DownOperatorPreservesRationalForm
import Theorems.hex_58.hex_1b.Thm_PI_UnitaryGroupMassFormula_IAT_ratO_loc
import Theorems.hex_85.hex_9c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_span_closure
import Theorems.hex_15.hex_1a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwE_det_mem
import Theorems.hex_ac.hex_64.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwE_elim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField Classical IsDedekindDomain Formalism.UG
namespace PI.UnitaryGroupMassFormula.IAT
theorem _root_.solution (D : D7) {n : ℕ} (ν : DomWeight n) (s : ℤ) (M M' : Matrix (Fin n) (Fin n) ℂ) (hMM' : M * M' = 1)
    (hM : ∀ a b, M a b ∈ ratO D) (hM' : ∀ a b, M' a b ∈ ratO D) (g : MvPolynomial (Fin n × Fin n) ℤ)
    (hg : g ∈ delSq ℤ n ν) :
    M.det ^ s • Formalism.GradedWeylDivisibility.rowAct ℂ M (MvPolynomial.map (Int.castRingHom ℂ) g) ∈
      bwA_span (ratO D) le_rfl ν.natW := by
  have hM'M : M' * M = 1 := mul_eq_one_comm.1 hMM'
  have hEO : M ∈ bwA_EO (ratO D) n := bwE_elim (ratO_loc D) M hM ⟨M', hM', hM'M⟩
  have hg' : MvPolynomial.map (Int.castRingHom ℂ) g ∈ bwA_span (ratO D) le_rfl ν.natW :=
    Submodule.subset_span ⟨g, hg, rfl⟩
  have hrow := bwA_span_closure (ratO D) le_rfl ν.natW M hEO _ hg'
  have hdet : M.det * M'.det = 1 := by rw [← Matrix.det_mul, hMM', Matrix.det_one]
  have hdM : M.det ∈ ratO D := bwE_det_mem hM
  have hdM' : M'.det ∈ ratO D := bwE_det_mem hM'
  have hds : M.det ^ s ∈ ratO D := by
    rcases s with k | k
    · rw [Int.ofNat_eq_natCast, zpow_natCast]
      exact pow_mem hdM k
    · have e : M.det ^ (Int.negSucc k) = M'.det ^ (k + 1) := by
        rw [zpow_negSucc, ← inv_pow]
        congr 1
        exact inv_eq_of_mul_eq_one_right hdet
      rw [e]
      exact pow_mem hdM' _
  have e : M.det ^ s • Formalism.GradedWeylDivisibility.rowAct ℂ M (MvPolynomial.map (Int.castRingHom ℂ) g) =
      (⟨M.det ^ s, hds⟩ : ratO D) • Formalism.GradedWeylDivisibility.rowAct ℂ M (MvPolynomial.map (Int.castRingHom ℂ) g) := rfl
  rw [e]
  exact Submodule.smul_mem _ _ hrow
end PI.UnitaryGroupMassFormula.IAT
