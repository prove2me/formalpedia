-- Prove2me | solution 1 for GlobalTheory.OpenFiniteIndex.compactSpace_fixing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:41:25.401359+00:00
-- url     : https://prove2.me/submissions/54d6416f-8be7-4ade-bbe9-bbdda0dc17d1

import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_d9.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIndexOfIsOpenAbsGaloisFinExt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon
open scoped Formalism.Per
open GlobalTheory GlobalTheory.OpenFiniteIndex
namespace GlobalTheory.OpenFiniteIndex
theorem _root_.solution (l : ℕ) [Fact l.Prime] (K : FinExt l) : CompactSpace ↥(GK K) := by
  haveI : FiniteDimensional ℚ_[l] K.1 := K.2
  have hc : IsClosed ((K.1.fixingSubgroup : Subgroup (GQ l)) : Set (GQ l)) :=
    IntermediateField.fixingSubgroup_isClosed K.1
  exact isCompact_iff_compactSpace.mp hc.isCompact
end GlobalTheory.OpenFiniteIndex
