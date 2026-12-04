-- Prove2me | solution 1 for GlobalTheory.KFixIrr.EvenStepTens.sum_update_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:19:20.542648+00:00
-- url     : https://prove2.me/submissions/f9504d0a-9a3e-4fdf-8f06-6cc64b6d7615

import Mathlib
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartTensorSpan
import Definitions.hex_c8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionHomogeneousEigenvectorStatement
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Definitions.hex_51.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFixedDegreeFiltrationStepUp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.RealLift MvPolynomial
open GlobalTheory GlobalTheory.KFixIrr GlobalTheory.KFixIrr.EvenStepTens
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ℕ}
namespace GlobalTheory.KFixIrr.EvenStepTens
theorem _root_.solution (h : ι → Formalism.BasicNotions.TH.Pol P Q R S) (e : ι → ℕ) (hh : ∀ v, (h v).totalDegree ≤ e v) (w : ι)
    (g' : Formalism.BasicNotions.TH.Pol P Q R S) (k : ℕ) (hg' : g'.totalDegree ≤ k) :
    ∑ v, (Function.update h w g' v).totalDegree ≤ k + ∑ v ∈ Finset.univ.erase w, e v := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w), Function.update_self]
  have e1 : ∑ v ∈ Finset.univ.erase w, (Function.update h w g' v).totalDegree =
      ∑ v ∈ Finset.univ.erase w, (h v).totalDegree :=
    Finset.sum_congr rfl fun v hv => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  rw [e1]
  exact Nat.add_le_add hg' (Finset.sum_le_sum fun v _ => hh v)
end GlobalTheory.KFixIrr.EvenStepTens
