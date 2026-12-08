-- Prove2me | solution 1 for GlobalTheory.CasCentre.cas_Eop_mem_Zalg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T05:41:13.402487+00:00
-- url     : https://prove2.me/submissions/bc2a2d65-b7a0-4fdd-ba13-afe99a2f5458

import Mathlib
import Definitions.hex_36.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasKOp
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_b1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemOfQdetMem
import Definitions.hex_5a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CasimirScalarOfCapelliDeterminantEigenvalue
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirGlFactorEmbeddingMemCapelliAlgebra
import Theorems.hex_62.hex_20.Thm_GlobalTheory_CasCentre_cas_mem_of_qdet_mem
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_CuspRep_glRel_Eop
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot GlobalTheory.HCAlpha MeasureTheory
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CasCentre
open Finset Polynomial
variable {A : Type} [Ring A] [Algebra ℂ A]
namespace GlobalTheory.CasCentre
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (τ : E →+* ℂ),
    Formalism.REAL.Cas (Eop (a := a) τ) ∈ Zalg E a := by
  intro E _ _ _ a τ
  refine cas_mem_of_qdet_mem (Eop τ) (glRel_Eop τ) (Zalg E a) fun u => ?_
  have e : Formalism.REAL.qdet (Eop (a := a) τ) u = cap τ (u - ((a : ℂ) - 1) / 2) := by
    rw [cap]; congr 1; ring
  rw [e]
  exact Algebra.subset_adjoin ⟨τ, _, rfl⟩
end GlobalTheory.CasCentre
