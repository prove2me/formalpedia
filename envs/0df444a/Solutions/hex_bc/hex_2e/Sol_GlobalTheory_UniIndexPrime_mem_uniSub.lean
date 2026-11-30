-- Prove2me | solution 1 for GlobalTheory.UniIndexPrime.mem_uniSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:04:08.880724+00:00
-- url     : https://prove2.me/submissions/42eb3aea-32a3-4466-9673-604e73202dc9

import Mathlib
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_ec.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsUnitriGlEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
open GlobalTheory GlobalTheory.UniIndexPrime
namespace GlobalTheory.UniIndexPrime
theorem _root_.solution {k : ℕ} {A : Type} [CommRing A] (x : GL (Fin k) A) :
    x ∈ uniSub k A ↔ IsUnitri (x : Matrix (Fin k) (Fin k) A) :=
  ⟨fun h => ⟨fun i j hij => (h i j).1 hij, fun i => (h i i).2⟩,
    fun h i j => ⟨h.1 i j, h.2 i⟩⟩
end GlobalTheory.UniIndexPrime
