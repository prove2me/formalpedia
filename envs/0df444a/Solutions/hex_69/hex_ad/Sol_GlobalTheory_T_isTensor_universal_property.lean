-- Prove2me | solution 1 for GlobalTheory.T.isTensor_universal_property
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:15:06.510186+00:00
-- url     : https://prove2.me/submissions/9172280f-b87e-416d-ae8a-6198f6458fb9

import Mathlib
import Definitions.hex_96.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTensorUniversalProperty
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_94.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTensorUniversalPropertyStatement
import Theorems.hex_97.hex_f5.Thm_GlobalTheory_EtC_Pair_isTensor_universal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] {I J K : Cx R} (τ : Pair I J K), τ.IsTensor → (∀ {I' J' K' : Cx R} (ν : Pair I' J' K') (f : I ⟶ I') (g : J ⟶ J'), ∃! u : K ⟶ K', τ.Compat ν f g u) ∧ (I.IsStrictlyGE 0 → J.IsStrictlyGE 0 → K.IsStrictlyGE 0) ∧ ∀ {K' : Cx R} (u : K ⟶ K'), ∃ ν : Pair I J K', τ.Compat ν (𝟙 I) (𝟙 J) u := by
  first | (exact @GlobalTheory.EtC.Pair.isTensor_universal) | (exact GlobalTheory.EtC.Pair.isTensor_universal) | (intros; apply GlobalTheory.EtC.Pair.isTensor_universal  <;> assumption)
end _root_.GlobalTheory.T
