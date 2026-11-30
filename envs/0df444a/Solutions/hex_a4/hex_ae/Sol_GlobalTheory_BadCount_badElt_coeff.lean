-- Prove2me | solution 1 for GlobalTheory.BadCount.badElt_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:47:52.113856+00:00
-- url     : https://prove2.me/submissions/fc426426-5303-4cc2-bd85-daa9ed53b8a9

import Mathlib
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_f6.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneSubGoodIdempotentEqBadTupleSums

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module Polynomial
open GlobalTheory GlobalTheory.BadCount
open Classical
variable (D : D7)
attribute [local instance] neZeroG factG
namespace GlobalTheory.BadCount
theorem _root_.solution (k : Fin 2) (S : Finset (Tup D k)) (g : G0g D.nd) :
    (badElt D k S).coeff g = if ∀ kv : (Σ k : Fin 2, D.nd.PlG k), kv.1 ≠ k → g kv = 1 then
      ∑ t ∈ S, ∏ v : D.nd.PlG k, (D.ntypes.eSer k (t v)).coeff (g ⟨k, v⟩) else 0 := by
  unfold badElt
  rfl
end GlobalTheory.BadCount
