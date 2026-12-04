-- Prove2me | solution 1 for GlobalTheory.HyodoOrth.goodO_Zl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:18:18.994811+00:00
-- url     : https://prove2.me/submissions/7cb75d28-32e4-46c5-b6e5-5ffa93898376

import Mathlib
import Definitions.hex_88.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CrystallineCocycles
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_7d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CupProductFiniteClassesCoboundary
import Definitions.hex_01.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamCocycleDimensionCompare

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.HyodoDef GlobalTheory.Pst TensorProduct Module
open GlobalTheory GlobalTheory.HyodoOrth
open GlobalTheory.BKOrth
namespace GlobalTheory.HyodoOrth
theorem _root_.solution (l : ℕ) [Fact l.Prime] : GoodO (Qp := ℚ_[l]) ℚ_[l] ℤ_[l] := by
  refine ⟨⟨inferInstance, inferInstance, inferInstance⟩, inferInstance, inferInstance, inferInstance, ?_⟩
  exact (PadicInt.isOpenEmbedding_coe (p := l)).isOpen_range
end GlobalTheory.HyodoOrth
