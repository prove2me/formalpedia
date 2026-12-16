-- Prove2me | solution 2 for GlobalTheory.SiegTh.TraitScale.isUnit_natCast
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T08:30:58.993023+00:00
-- url     : https://prove2.me/submissions/b9215044-8d1e-4c17-82a8-0a0eeab8daac

import Mathlib
import Definitions.hex_6e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotSymEOfNe
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_79.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsTwoLevelsPrimitiveAtTraitStatement
import Definitions.hex_e6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaConstantListAlgClosedStatement
import Definitions.hex_f1.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantListRealisedSystemUpToRootsOfUnityStatement
import Definitions.hex_31.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedThetaSystemSectionGeneratesFieldFibres
import Definitions.hex_7e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolFibOfPoint
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_89.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThValAtAndNotIsThValue
import Definitions.hex_94.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonScaleThetaConstantsAtTrait
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7d.hex_dd.Thm_GlobalTheory_StabTriv_isUnit_natCast
import Theorems.hex_04.hex_0c.Thm_GlobalTheory_ThetaInValues_isUnit_natCast
import Theorems.hex_80.hex_51.Thm_GlobalTheory_UnivPol_isUnit_natCast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.SiegTh Classical
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SiegTh GlobalTheory.SiegTh.TraitScale
theorem _root_.solution {o V : Type} [CommRing o] [CommRing V] [IsDomain V] (f : o →+* FractionRing V)
    (hf : ∀ a, f a ∈ Set.range (algebraMap V (FractionRing V))) {m : ℕ} (hm : IsUnit (m : o)) : IsUnit (m : V) := by
  obtain ⟨u, hu⟩ := hm
  obtain ⟨v, hv⟩ := hf (↑u⁻¹ : o)
  refine IsUnit.of_mul_eq_one v ?_
  apply IsFractionRing.injective V (FractionRing V)
  rw [map_mul, hv, map_one, map_natCast]
  have h1 : f ((m : o) * ↑u⁻¹) = 1 := by rw [← hu, Units.mul_inv, map_one]
  rwa [map_mul, map_natCast] at h1
