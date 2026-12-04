-- Prove2me | solution 1 for GlobalTheory.UnitaryHeckeBaseChange.exists_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:32:52.955795+00:00
-- url     : https://prove2.me/submissions/4e28ff86-3d95-420d-8022-d4b264f67cee

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele
open scoped TensorProduct
open GlobalTheory GlobalTheory.UnitaryHeckeBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.UnitaryHeckeBaseChange
theorem _root_.solution (h : IsCMExt F E σ) {x : E} (hx : σ x = x) : ∃ t, algebraMap F E t = x := by
  obtain ⟨h', rfl⟩ := (isCMExt_iff σ).1 h
  haveI := h'.totallyReal
  haveI := h'.totallyComplex
  haveI := h'.quadratic
  haveI := IsCMExtension.isCMField F E
  obtain ⟨t, ht⟩ := (CMExtension.equivMaximalRealSubfield F E).surjective
    ⟨x, (IsCMField.complexConj_eq_self_iff E x).1 hx⟩
  exact ⟨t, (CMExtension.equivMaximalRealSubfield_apply F E t).symm.trans (congrArg Subtype.val ht)⟩
end GlobalTheory.UnitaryHeckeBaseChange
