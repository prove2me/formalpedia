-- Prove2me | solution 1 for GlobalTheory.HerbCore.eq_zero_of_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:51:33.87656+00:00
-- url     : https://prove2.me/submissions/5aa1af7e-4231-4df2-8a5c-c0f1489343e4

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
import Definitions.hex_3c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsSaturatedSubmoduleIffExistsIsComplOfValuationR
import Definitions.hex_aa.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelLengthFiltrationInterKerCofactorLinearFactor
import Theorems.hex_2f.hex_5d.Thm_GlobalTheory_HerbCore_ev_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HermitianPreEigenvalues Polynomial Module
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.HerbCore
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {S : Type} [Fintype S] [DecidableEq S]
  {a : S → Int0 v} {N : ℕ} {Fil : Submodule (RS a) (Fin N → RS a)}
namespace GlobalTheory.HerbCore
theorem _root_.solution (ha : Function.Injective a) (r : RS a) (h : ∀ s, ev a s r = 0) : r = 0 := by
  have hmon : (∏ s, (X - Polynomial.C (a s)) : (Int0 v)[X]).Monic :=
    monic_prod_of_monic _ _ fun s _ => monic_X_sub_C _
  have hdeg : (∏ s, (X - Polynomial.C (a s)) : (Int0 v)[X]).natDegree = Fintype.card S := by
    rw [natDegree_prod_of_monic _ _ (fun s _ => monic_X_sub_C _)]; simp
  induction r using AdjoinRoot.induction_on with
  | ih p =>
    have hmk : AdjoinRoot.mk (∏ s, (X - Polynomial.C (a s))) p =
        AdjoinRoot.mk (∏ s, (X - Polynomial.C (a s))) (p %ₘ ∏ s, (X - Polynomial.C (a s))) := by
      rw [AdjoinRoot.mk_eq_mk]
      refine ⟨p /ₘ ∏ s, (X - Polynomial.C (a s)), ?_⟩
      have := modByMonic_add_div p (∏ s, (X - Polynomial.C (a s)))
      linear_combination this.symm
    rw [hmk] at h ⊢
    have hev : ∀ s, (p %ₘ ∏ s, (X - Polynomial.C (a s))).eval (a s) = 0 := by
      intro s
      rw [← ev_mk]; exact h s
    by_cases hq : p %ₘ ∏ s, (X - Polynomial.C (a s)) = 0
    · rw [hq, map_zero]
    · have hlt : (p %ₘ ∏ s, (X - Polynomial.C (a s))).natDegree < Fintype.card S := by
        rw [← hdeg]
        exact natDegree_lt_natDegree hq (degree_modByMonic_lt _ hmon)
      rw [eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ ha hev hlt, map_zero]
end GlobalTheory.HerbCore
