-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.IAT.ratSpan_subP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:04:20.614749+00:00
-- url     : https://prove2.me/submissions/ce5161a6-7f4c-4709-878e-abed7d8c8dd4

import Definitions.hex_c3.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntegralityAtFormsOfIncrements
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
import Definitions.hex_99.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_DownOperatorPreservesRationalForm
import Theorems.hex_68.hex_56.Thm_PI_UnitaryGroupMassFormula_IAT_ratSpan_ten
import Theorems.hex_81.hex_34.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_rowAct_one
import Theorems.hex_9d.hex_bb.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_ten_update
import Theorems.hex_fb.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_substitution_tensor
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
open Classical
namespace PI.UnitaryGroupMassFormula.IAT
theorem _root_.solution (D : D7) {N : ℕ} (lam : D.what₂.Tau → DomWeight N) (τv : D.what₂.Tau)
    (o : D.what₂.Tau → Matrix (Fin N) (Fin N) ℂ) (ho : ∀ τ, τ ≠ τv → o τ = 1) (c : ℂ)
    (hB : ∀ g ∈ delSq ℤ N (lam τv),
      c • Formalism.GradedWeylDivisibility.rowAct ℂ (o τv) (MvPolynomial.map (Int.castRingHom ℂ) g) ∈
        bwA_span (ratO D) le_rfl (lam τv).natW)
    (P : MvPolynomial (D.what₂.Tau × Fin N × Fin N) ℂ) (hP : P ∈ Formalism.L2.Forms.RatSpan D lam) :
    c • subP o P ∈ Formalism.L2.Forms.RatSpan D lam := by
  induction hP using AddSubgroup.closure_induction with
  | mem p hp =>
    obtain ⟨r, f, hf, rfl⟩ := hp
    set F : D.what₂.Tau → MvPolynomial (Fin N × Fin N) ℂ := fun τ => MvPolynomial.map (Int.castRingHom ℂ) (f τ) with hF
    have h1 : (fun τ => Formalism.GradedWeylDivisibility.rowAct ℂ (o τ) (F τ)) = Function.update F τv (Formalism.GradedWeylDivisibility.rowAct ℂ (o τv) (F τv)) := by
      funext τ
      by_cases h : τ = τv
      · subst h; rw [Function.update_self]
      · rw [Function.update_of_ne h, ho τ h, bwA_rowAct_one]
    have e : c • subP o (D.what₂.embLL r • Formalism.L2.Forms.ten F) =
        D.what₂.embLL r • Formalism.L2.Forms.ten (Function.update F τv (c • Formalism.GradedWeylDivisibility.rowAct ℂ (o τv) (F τv))) := by
      rw [map_smul, substitution_tensor, h1, smul_comm, bwA_ten_update, bwA_ten_update, map_smul, smul_mul_assoc]
    rw [e]
    exact ratSpan_ten D lam τv f hf _ (hB (f τv) (hf τv)) r
  | zero => rw [map_zero, smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, smul_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg, smul_neg]; exact neg_mem hx
end PI.UnitaryGroupMassFormula.IAT
