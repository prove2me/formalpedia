-- Prove2me | solution 1 for GlobalTheory.T.tensor_flat_complex_preserves_quasiIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:13:03.932327+00:00
-- url     : https://prove2.me/submissions/f9cfd209-8359-445f-a48f-8a5f7e8f1690

import Mathlib
import Definitions.hex_2f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorFlatComplexPreservesQuasiIso
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_bb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorFlatComplexPreservesQuasiIsoStatement
import Theorems.hex_98.hex_69.Thm_GlobalTheory_EtC_tensor_quasiIso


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] {I I' J T T' : Cx R} [I.IsStrictlyGE 0] [I'.IsStrictlyGE 0] [J.IsStrictlyGE 0] (τ : Pair I J T) (τ' : Pair I' J T'), τ.IsTensor → τ'.IsTensor → (∀ t, FlatS (J.X t)) → ∀ (f : I ⟶ I') [QuasiIso f] (u : T ⟶ T'), τ.Compat τ' f (𝟙 J) u → QuasiIso u := by
  first | (exact @GlobalTheory.EtC.tensor_quasiIso) | (exact GlobalTheory.EtC.tensor_quasiIso) | (intros; apply GlobalTheory.EtC.tensor_quasiIso  <;> assumption)
end _root_.GlobalTheory.T
