-- Prove2me | solution 1 for GlobalTheory.HilbTensorRep.exists_continuousLinearMap_tens_update
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:52:17.237382+00:00
-- url     : https://prove2.me/submissions/319e20ab-809f-4a9c-8ff0-4a6ecbb6e607

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Definitions.hex_46.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommutantScalar
import Theorems.hex_1b.hex_cf.Thm_GlobalTheory_HilbTensorRep_ext_vec
import Theorems.hex_98.hex_19.Thm_GlobalTheory_HilbTensorRep_norm_tens
import Theorems.hex_69.hex_27.Thm_GlobalTheory_HilbTensorRep_inner_update

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.HilbTensorRep
variable {ι : Type} [Fintype ι] {H : ι → Type} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
  {tens : (∀ i, H i) → Hs}
variable [DecidableEq ι]
namespace GlobalTheory.HilbTensorRep
theorem _root_.solution (hi : ∀ x y, ⟪tens x, tens y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ)
    (hd : Dense (Submodule.span ℂ (Set.range tens) : Set Hs)) (v : ι) (x : ∀ i, H i) :
    ∃ L : H v →L[ℂ] Hs, ∀ a, L a = tens (Function.update x v a) := by
  have hadd : ∀ a b : H v, tens (Function.update x v (a + b))
      = tens (Function.update x v a) + tens (Function.update x v b) := by
    intro a b
    refine ext_vec hd fun y => ?_
    rw [inner_add_right, inner_update hi, inner_update hi, inner_update hi, inner_add_right, add_mul]
  have hsmul : ∀ (c : ℂ) (a : H v), tens (Function.update x v (c • a))
      = c • tens (Function.update x v a) := by
    intro c a
    refine ext_vec hd fun y => ?_
    rw [inner_smul_right, inner_update hi, inner_update hi, inner_smul_right, mul_assoc]
  let f : H v →ₗ[ℂ] Hs :=
    { toFun := fun a => tens (Function.update x v a)
      map_add' := hadd
      map_smul' := hsmul }
  refine ⟨f.mkContinuous (∏ i ∈ Finset.univ.erase v, ‖x i‖) fun a => ?_, fun a => rfl⟩
  show ‖tens (Function.update x v a)‖ ≤ _
  rw [norm_tens hi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v),
    Function.update_self, mul_comm]
  refine le_of_eq (congrArg (· * ‖a‖) (Finset.prod_congr rfl fun i hi' => ?_))
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi')]
end GlobalTheory.HilbTensorRep
