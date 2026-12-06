-- Prove2me | solution 1 for GlobalTheory.OrdLoc.OrdinaryEmbeddings.inj_ZO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:13:29.697802+00:00
-- url     : https://prove2.me/submissions/88cec6d2-21a8-42f7-9175-2e978c549d85

import Mathlib
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_e0.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_SaturatedOrdinaryIdealCutsOutCrystallineLocusStatement
import Definitions.hex_9a.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_OrdinaryLocusIdealLeKerOfIsBasePointStatement
import Definitions.hex_ef.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_UnramifiedLiftDeformation
import Definitions.hex_ba.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_UnivEx
import Definitions.hex_fa.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PtCont
import Definitions.hex_ed.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_OnOrdinaryComponentIffContinuousCrystallineLift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
open GlobalTheory GlobalTheory.OrdLoc GlobalTheory.OrdLoc.OrdinaryEmbeddings
open nonZeroDivisors
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsAdicComplete (maximalIdeal O) O] (D : Dat3 l O) (U : D.Univ)
omit [IsAdicComplete (maximalIdeal O) O] [CharZero O]
namespace GlobalTheory.OrdLoc.OrdinaryEmbeddings
theorem _root_.solution : Function.Injective (algebraMap ℤ_[l] O) := by
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra h
  have hp : (Ideal.comap (algebraMap ℤ_[l] O) ⊥).IsPrime := inferInstance
  have hm : (Ideal.comap (algebraMap ℤ_[l] O) ⊥).IsMaximal := hp.isMaximal h
  have h2 : (⊥ : Ideal O).IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := ℤ_[l]) _ hm
  exact IsDiscreteValuationRing.not_a_field O (IsLocalRing.eq_maximalIdeal h2).symm
end GlobalTheory.OrdLoc.OrdinaryEmbeddings
