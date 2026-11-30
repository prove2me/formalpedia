-- Prove2me | solution 1 for GlobalTheory.HerrNatural.hausdorff_of_module_topology_finite_dimensional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:52:46.108931+00:00
-- url     : https://prove2.me/submissions/f4b773e9-7a2f-425b-acf7-75ae85add6b3

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_f1.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HausdorffOfModuleTopologyFiniteDimensional

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HerrNatural
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
namespace GlobalTheory.HerrNatural
theorem _root_.solution (L V : Type) [Field L] [TopologicalSpace L] [IsTopologicalRing L]
    [T2Space L] [AddCommGroup V] [Module L V] [TopologicalSpace V] [IsModuleTopology L V]
    [FiniteDimensional L V] : T2Space V := by
  let b := Module.finBasis L V
  exact T2Space.of_injective_continuous (f := b.equivFun) b.equivFun.injective
    (IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap)
end GlobalTheory.HerrNatural
