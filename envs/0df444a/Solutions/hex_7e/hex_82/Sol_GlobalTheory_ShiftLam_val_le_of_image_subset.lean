-- Prove2me | solution 1 for GlobalTheory.ShiftLam.val_le_of_image_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:49:39.797183+00:00
-- url     : https://prove2.me/submissions/6a931413-4fc2-45e8-902c-302b19ad8377

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_52.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantProductOrdersStatement
import Definitions.hex_18.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantFrameRankStatement
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantOrderStatement
import Definitions.hex_33.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisQuotientLatticeEigenStatement
import Definitions.hex_0d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumEigenMultiplicityStatement
import Definitions.hex_b9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomEqCanonicalStatement
import Definitions.hex_e0.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantValuation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.ShiftLam
namespace GlobalTheory.ShiftLam
theorem _root_.solution {C O W : Type} [Field C] [CommRing O] [Algebra O C]
    [AddCommGroup W] [Module C W] [Module O W] [IsScalarTower O C W]
    (v : Valuation C NNReal) (hv : v.Integers O) {e : W} (he : e ≠ 0) {μ l : C}
    (H : (fun w => l • w) '' (Submodule.span O {e} : Set W) ⊆
      (fun w => μ • w) '' (Submodule.span O {e} : Set W)) :
    v l ≤ v μ := by
  obtain ⟨w, hw, hwe⟩ := H ⟨e, Submodule.subset_span rfl, rfl⟩
  obtain ⟨o, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have hmu : μ * algebraMap O C o = l := by
    apply smul_left_injective C he
    simp only [mul_smul, algebraMap_smul]
    exact hwe
  rw [← hmu, map_mul]
  exact mul_le_of_le_one_right (by positivity) (hv.map_le_one o)
end GlobalTheory.ShiftLam
