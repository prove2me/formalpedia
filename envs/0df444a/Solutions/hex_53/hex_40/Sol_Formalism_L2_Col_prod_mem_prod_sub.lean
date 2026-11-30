-- Prove2me | solution 1 for Formalism.L2.Col.prod_mem_prod_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:35:29.61205+00:00
-- url     : https://prove2.me/submissions/161dd9fc-2eec-4168-9a67-a203e69159a9

import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial Formalism.L2.DIV
open Formalism.REAL (fockF)
open Formalism.GradedWeylDivisibility (blockAct)
open scoped ComplexOrder Pointwise
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] {κ : Type} (t : Finset κ)
    (M : κ → Submodule R A) (x : κ → A) (h : ∀ i ∈ t, x i ∈ M i) : ∏ i ∈ t, x i ∈ ∏ i ∈ t, M i := by
  classical
  revert h
  refine Finset.induction_on t ?_ ?_
  · intro _
    rw [Finset.prod_empty, Finset.prod_empty]
    exact Submodule.one_le.mp le_rfl
  · intro a t ha ih h
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Submodule.mul_mem_mul (h a (Finset.mem_insert_self a t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end Formalism.L2.Col
