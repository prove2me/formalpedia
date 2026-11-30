-- Prove2me | solution 1 for GlobalTheory.UnitLemma.StabIdx.stabilizer_relIndex_intUnits_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:33:28.845287+00:00
-- url     : https://prove2.me/submissions/6c551cce-c243-487f-b130-a23548cf8caa

import Mathlib
import Definitions.hex_c2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComapInlMemStLat
import Definitions.hex_c7.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraEtaleOfSeparableCharpolyMulLeftStatement
import Definitions.hex_c6.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralClosureFgFiniteEtaleDvrStatement
import Definitions.hex_2e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StabilizerRelIndexIntUnitsNeZero
import Theorems.hex_15.hex_56.Thm_GlobalTheory_UnitLemma_StabIdx_relIndex_ne_zero_of_fg
import Theorems.hex_6a.hex_24.Thm_GlobalTheory_T_algebraEtale_of_separable_charpoly_mulLeft
import Theorems.hex_da.hex_c4.Thm_GlobalTheory_T_integralClosure_fg_finiteEtale_dvr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma Polynomial
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.StabIdx
variable {O E A : Type} [CommRing O] [Field E] [CommRing A] [Algebra O A] [Algebra E A]
variable [IsDomain O] [Algebra O E] [IsFractionRing O E] [IsScalarTower O E A]
namespace GlobalTheory.UnitLemma.StabIdx
theorem _root_.solution : ∀ (O E A : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)] [Field E] [Algebra O E]
    [IsFractionRing O E] [CommRing A] [Algebra O A] [Algebra E A] [IsScalarTower O E A]
    [Module.Finite E A] (g : A), (LinearMap.mulLeft E g).charpoly.Separable →
    ∀ L : stLat O E g, (MulAction.stabilizer Aˣ L).relIndex (intUnits O A) ≠ 0 := by
  intro O E A _ _ _ _ _ _ _ _ _ _ _ _ g hg L
  haveI := GlobalTheory.T.algebraEtale_of_separable_charpoly_mulLeft E A g hg
  exact relIndex_ne_zero_of_fg (GlobalTheory.T.integralClosure_fg_finiteEtale_dvr O E A) L
end GlobalTheory.UnitLemma.StabIdx
