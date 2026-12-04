-- Prove2me | solution 1 for GlobalTheory.BrCompare.comp_comm_rE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:28:27.078569+00:00
-- url     : https://prove2.me/submissions/a4a80067-c35e-45af-a276-ae050dbbbe9a

import Mathlib
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_13.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TracePowApply
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
import Definitions.hex_74.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaPhiBranchOperator
import Definitions.hex_95.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDeterminantFirstRowsMemBmW
import Theorems.hex_31.hex_b5.Thm_GlobalTheory_BrCompare_rowE_eq_deriv
import Theorems.hex_cf.hex_33.Thm_Formalism_BranchingDeterminantCap_bm_deriv_monomial_WH
import Theorems.hex_d3.hex_e8.Thm_Formalism_BranchingDeterminantCap_commute_weightedComponent_of_monomial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BranchingDeterminantCap Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.Mem.Gelf GlobalTheory.Mem.GelfCheck
noncomputable section
open GlobalTheory GlobalTheory.BrCompare
variable {K : Type} [Field K]
namespace GlobalTheory.BrCompare
theorem _root_.solution {B : Type} [AddCommMonoid B] [IsRightCancelAdd B] (n m : ℕ) (w : Fin (n + 1) × Fin m → B)
    (hw : ∀ (a a' : Fin n) s, w (a.castSucc, s) = w (a'.castSucc, s)) (β : B) (i j : Fin n) :
    Commute (weightedHomogeneousComponent w β : Module.End K (MvPolynomial (Fin (n + 1) × Fin m) K)) (rE K n m i j) := by
  refine commute_weightedComponent_of_monomial w _ (fun μ => ?_) β
  have h := bm_deriv_monomial_WH (R := K) w 0 (fun v : Fin (n + 1) × Fin m =>
      if v.1 = j.castSucc then (X (i.castSucc, v.2) : MvPolynomial (Fin (n + 1) × Fin m) K) else 0)
    (fun v => by
      split_ifs with hv
      · obtain ⟨a, s⟩ := v
        obtain rfl : a = j.castSucc := hv
        rw [add_zero, hw j i]
        exact isWeightedHomogeneous_X K w _
      · exact isWeightedHomogeneous_zero K w _) μ
  rwa [add_zero, ← rowE_eq_deriv] at h
end GlobalTheory.BrCompare
