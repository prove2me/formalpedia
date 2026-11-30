-- Prove2me | solution 1 for GlobalTheory.TorCls.AtP.algebraMap_qr_one_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:31:54.107312+00:00
-- url     : https://prove2.me/submissions/d489ad30-9d8c-440e-926a-e5b7f6b26cfd

import Mathlib
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_65.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQrOneBijective
import Theorems.hex_5f.hex_6b.Thm_GlobalTheory_TorCls_AtP_qr_one_eq_bot
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.TorCls
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.TorCls GlobalTheory.TorCls.AtP
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.TorCls.AtP
theorem _root_.solution : Function.Bijective (algebraMap ℚ_[p] (Qr p 1)) := by
  refine ⟨(algebraMap ℚ_[p] (Qr p 1)).injective, fun x => ?_⟩
  have hx : (x : PadicAlgCl p) ∈ (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) := by
    rw [← qr_one_eq_bot]; exact x.2
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hx
  exact ⟨a, Subtype.ext ha⟩
end GlobalTheory.TorCls.AtP
