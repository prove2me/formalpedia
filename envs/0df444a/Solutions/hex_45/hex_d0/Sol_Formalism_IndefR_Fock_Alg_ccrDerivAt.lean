-- Prove2me | solution 1 for Formalism.IndefR.Fock.Alg.ccrDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:06:35.272325+00:00
-- url     : https://prove2.me/submissions/d4d5f376-8d8c-4368-be2a-3d16e321523f

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
import Theorems.hex_6c.hex_1d.Thm_Formalism_IndefR_Fock_Alg_aM_zero
import Theorems.hex_06.hex_be.Thm_Formalism_IndefR_Fock_Alg_aM_smul
import Theorems.hex_03.hex_0e.Thm_Formalism_IndefR_Fock_Alg_aM_add
import Theorems.hex_62.hex_2e.Thm_Formalism_IndefR_Fock_Alg_opPow_mem
import Theorems.hex_32.hex_ea.Thm_Formalism_IndefR_Fock_Alg_aM_opPow
import Theorems.hex_51.hex_86.Thm_Formalism_IndefR_Fock_Alg_pt_monomial
import Theorems.hex_87.hex_48.Thm_Formalism_IndefR_Fock_Alg_pt_sum
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
open Formalism.IndefR.Datum Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Alg
open Formalism.IndefR.Fock.Sk
namespace Formalism.IndefR.Fock.Alg
theorem _root_.solution : CCRDerivAt := by
  classical
  unfold CCRDerivAt
  intro ι X _ Sm aP aM v h hv i hi P
  have mem : ∀ s : Finset (ι →₀ ℕ), ∑ α ∈ s, P.coeff α • opPow aP α v ∈ Sm := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact h.zero_mem
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact h.add_mem _ _ (h.smul_mem _ _ (opPow_mem h hv a)) ih
  have key : ∀ s : Finset (ι →₀ ℕ), aM i (∑ α ∈ s, P.coeff α • opPow aP α v) =
      ∑ α ∈ s, pureTensorL aP v (MvPolynomial.pderiv i (MvPolynomial.monomial α (P.coeff α))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact aM_zero h i
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, aM_add h i (h.smul_mem _ _ (opPow_mem h hv a)) (mem s), ih,
        aM_smul h i _ (opPow_mem h hv a), aM_opPow h hv i hi a, MvPolynomial.pderiv_monomial, pt_monomial,
        smul_smul]
  conv_lhs => rw [pt_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum]
  exact key _
end Formalism.IndefR.Fock.Alg
