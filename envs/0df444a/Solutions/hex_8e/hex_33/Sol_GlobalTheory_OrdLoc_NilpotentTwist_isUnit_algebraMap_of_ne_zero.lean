-- Prove2me | solution 1 for GlobalTheory.OrdLoc.NilpotentTwist.isUnit_algebraMap_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:29:17.014897+00:00
-- url     : https://prove2.me/submissions/7f1149e9-ca62-4c02-bf0a-6ff858fb984b

import Mathlib
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_04.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ExpEqOneAddAddSq
import Definitions.hex_47.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_NilpotentTwistStatement
import Definitions.hex_25.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_IsUnitCharacterDiffAtChosenInertiaStatement
import Definitions.hex_36.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ChosenFrobeniusIsFrobeniusStatement
import Definitions.hex_7a.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_GaloisSubgroupLBasicPropertiesStatement
import Definitions.hex_78.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_SaturatingElementUnramifiedTwistEqPowMulUnit
import Theorems.hex_ee.hex_61.Thm_CrisToDeRhamInjective_Bridge_alg_Bcris_injective_aux_algebraMap_injective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective
import Theorems.hex_8b.hex_31.Thm_Reformulated_AutPerF_Bst_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
open GlobalTheory GlobalTheory.OrdLoc GlobalTheory.OrdLoc.NilpotentTwist
namespace GlobalTheory.OrdLoc.NilpotentTwist
theorem _root_.solution {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O]
    [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] (C : Type) [CommRing C] [Algebra ℚ_[l] C] [Algebra O C]
    [Algebra ℤ_[l] C] [IsScalarTower ℤ_[l] O C] [IsScalarTower ℤ_[l] ℚ_[l] C] {c : O} (hc : c ≠ 0) :
    IsUnit (algebraMap O C c) := by
  have hI : (Ideal.span {c}).comap (algebraMap ℤ_[l] O) ≠ ⊥ :=
    Ideal.comap_ne_bot_of_integral_mem hc (Ideal.mem_span_singleton_self c) (Algebra.IsIntegral.isIntegral c)
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hn
  obtain ⟨d, hd⟩ := hn
  have hq : algebraMap ℤ_[l] ℚ_[l] n ≠ 0 := by
    first
      | exact (map_ne_zero_iff _ (IsFractionRing.injective ℤ_[l] ℚ_[l])).mpr hn0
      | exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℤ_[l] ℚ_[l])).mpr hn0
  have hu : IsUnit (algebraMap ℤ_[l] C n) := by
    rw [IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] C]
    exact (isUnit_iff_ne_zero.mpr hq).map (algebraMap ℚ_[l] C)
  rw [IsScalarTower.algebraMap_apply ℤ_[l] O C, hd, map_mul] at hu
  exact isUnit_of_mul_isUnit_left hu
end GlobalTheory.OrdLoc.NilpotentTwist
