-- Prove2me | solution 1 for GlobalTheory.CrFrac.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:35:55.021651+00:00
-- url     : https://prove2.me/submissions/37511a8d-0c83-4043-ac0c-03b4a8c53bf3

import Mathlib
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_ef.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_UnramifiedLiftDeformation
import Definitions.hex_6f.hex_27.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_CrystallineDeformationAmalgamateOverFibreProductStatement
import Definitions.hex_b8.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_OrdIdealEqBotOfCrystallineDeformationStatement
import Definitions.hex_43.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_SaturatingElementUnramifiedTwistEqPowMulUnitStatement
import Definitions.hex_0e.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_OrdinaryIdealSaturatorsMapAlgHomStatement
import Definitions.hex_9b.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ExistsTruncatedPolynomialThickeningFibreSquareStatement
import Definitions.hex_33.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_CrystallineTwistByUnramifiedCharacterStatement
import Definitions.hex_f0.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_CrystallineDeformationPointsSaturatedOrdinaryIde
import Theorems.hex_f6.hex_84.Thm_GlobalTheory_CrFrac_core
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_ec.hex_d8.Thm_GlobalTheory_T_exists_truncated_polynomial_thickening_fibre_square
import Theorems.hex_f0.hex_d7.Thm_ReciprocityTheory_Coh_ContinuousSections_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
open GlobalTheory GlobalTheory.CrFrac
namespace GlobalTheory.CrFrac
theorem _root_.solution (hL : LocalPublishedTheorems) {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CharZero O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsAdicComplete (maximalIdeal O) O] (D : Dat3 l O)
    (U : D.Univ) (E : Type) [Field E] [Algebra ℚ_[l] E] [Module.Finite ℚ_[l] E] [Algebra O E] [Algebra ℤ_[l] E]
    [IsScalarTower ℤ_[l] O E] [IsScalarTower ℤ_[l] ℚ_[l] E] [IsFractionRing O E]
    (B : Type) [CommRing B] [Algebra ℚ_[l] B] [Module.Finite ℚ_[l] B] [Algebra O B] [Algebra ℤ_[l] B]
    [IsScalarTower ℤ_[l] O B] [IsScalarTower ℤ_[l] ℚ_[l] B] [Algebra E B] [IsScalarTower O E B]
    [IsScalarTower ℚ_[l] E B] (π : B →ₐ[E] E) (hπ : ∀ a, π a = 0 → IsNilpotent a) (f : U.R →ₐ[O] B)
    (hf : D.InDcr (π : B →+* E) (push f U.r.hom)) : GlobalTheory.OrdLoc.IY D U ≤ RingHom.ker f := by
  rintro a ⟨k, hk⟩
  haveI : Module.Finite E B := Module.Finite.of_restrictScalars_finite ℚ_[l] E B
  obtain ⟨C, _, _, _, T, _, _, _, πC, p₁, p₂, t, ht, hπC, hπT, hcomp, hsurj, hcanc⟩ := GlobalTheory.T.exists_truncated_polynomial_thickening_fibre_square π hπ (2 * k)
  letI : Algebra O C := Algebra.compHom C (algebraMap O E)
  letI : Algebra ℚ_[l] C := Algebra.compHom C (algebraMap ℚ_[l] E)
  letI : Algebra ℤ_[l] C := Algebra.compHom C (algebraMap ℤ_[l] E)
  haveI : IsScalarTower O E C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower ℚ_[l] E C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower ℤ_[l] O C := IsScalarTower.of_algebraMap_eq fun x =>
    congrArg (algebraMap E C) (IsScalarTower.algebraMap_apply ℤ_[l] O E x)
  haveI : IsScalarTower ℤ_[l] ℚ_[l] C := IsScalarTower.of_algebraMap_eq fun x =>
    congrArg (algebraMap E C) (IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] E x)
  haveI : Module.Finite ℚ_[l] C := Module.Finite.trans E C
  letI : Algebra O T := Algebra.compHom T (algebraMap O E)
  letI : Algebra ℚ_[l] T := Algebra.compHom T (algebraMap ℚ_[l] E)
  letI : Algebra ℤ_[l] T := Algebra.compHom T (algebraMap ℤ_[l] E)
  haveI : IsScalarTower O E T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower ℚ_[l] E T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower ℤ_[l] O T := IsScalarTower.of_algebraMap_eq fun x =>
    congrArg (algebraMap E T) (IsScalarTower.algebraMap_apply ℤ_[l] O E x)
  haveI : IsScalarTower ℤ_[l] ℚ_[l] T := IsScalarTower.of_algebraMap_eq fun x =>
    congrArg (algebraMap E T) (IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] E x)
  haveI : Module.Finite ℚ_[l] T := Module.Finite.trans E T
  exact core hL D U E B π hπ f hf C T πC p₁ p₂ t ht hπC hπT hcomp hsurj k hcanc a hk
end GlobalTheory.CrFrac
