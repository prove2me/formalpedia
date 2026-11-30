-- Prove2me | solution 1 for GlobalTheory.HilbTensorRep.inner_update
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:43:39.741337+00:00
-- url     : https://prove2.me/submissions/f91d9d8a-2af7-4afa-97e7-8e2c77fc89b4

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Definitions.hex_46.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommutantScalar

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
theorem _root_.solution (hi : ∀ x y, ⟪tens x, tens y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ) (v : ι)
    (y x : ∀ i, H i) (a : H v) :
    ⟪tens y, tens (Function.update x v a)⟫_ℂ
      = ⟪y v, a⟫_ℂ * ∏ i ∈ Finset.univ.erase v, ⟪y i, x i⟫_ℂ := by
  rw [hi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi' => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi')]
end GlobalTheory.HilbTensorRep
