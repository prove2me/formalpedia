-- Prove2me | solution 1 for P2M_GlobalTheory_T_stabilizer_relIndex_intUnits_ne_zero__1ac2059bb534
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:02:09.6003+00:00
-- url     : https://prove2.me/submissions/987a9b84-49fe-471f-9586-596e53369b33

import Mathlib
import Definitions.hex_2e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StabilizerRelIndexIntUnitsNeZero
import Definitions.hex_c2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComapInlMemStLat
import Definitions.hex_7f.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StabilizerRelIndexIntUnitsNeZeroStatement
import Theorems.hex_bd.hex_c7.Thm_GlobalTheory_UnitLemma_StabIdx_stabilizer_relIndex_intUnits_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O E A : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)] [Field E] [Algebra O E] [IsFractionRing O E] [CommRing A] [Algebra O A] [Algebra E A] [IsScalarTower O E A] [Module.Finite E A] (g : A), (LinearMap.mulLeft E g).charpoly.Separable → ∀ L : stLat O E g, (MulAction.stabilizer Aˣ L).relIndex (intUnits O A) ≠ 0 := by
  first | exact @GlobalTheory.UnitLemma.StabIdx.stabilizer_relIndex_intUnits_ne_zero | exact GlobalTheory.UnitLemma.StabIdx.stabilizer_relIndex_intUnits_ne_zero | (intros; apply GlobalTheory.UnitLemma.StabIdx.stabilizer_relIndex_intUnits_ne_zero <;> assumption)
end _root_.GlobalTheory.T
