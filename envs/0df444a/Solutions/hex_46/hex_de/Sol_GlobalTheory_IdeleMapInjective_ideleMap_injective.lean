-- Prove2me | solution 1 for GlobalTheory.IdeleMapInjective.ideleMap_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:28:17.950326+00:00
-- url     : https://prove2.me/submissions/292ba5d0-6651-4e4e-86b0-447f3889c3b9

import Mathlib
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Definitions.hex_d1.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IdeleMapOfAlgebraMaximalRealSubfieldInjective
import Theorems.hex_e3.hex_62.Thm_GlobalTheory_IdeleMapInjective_adeleMap_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField HeckeCharacterZeroLocus.ThmBIn GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele GlobalTheory.UnitaryHeckeBaseChange
open GlobalTheory GlobalTheory.IdeleMapInjective
namespace GlobalTheory.IdeleMapInjective
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] :
    Function.Injective (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele.ideleMap (maximalRealSubfield E) E) := by
  have h : IsCMExt (maximalRealSubfield E) E (IsCMField.complexConj E).toAlgHom :=
    ⟨inferInstance, inferInstance, Algebra.IsQuadraticExtension.finrank_eq_two _ _,
      fun τ x => IsCMField.complexEmbedding_complexConj E τ x⟩
  intro a b hab
  exact Units.ext (adeleMap_injective h (congrArg Units.val hab))
end GlobalTheory.IdeleMapInjective
