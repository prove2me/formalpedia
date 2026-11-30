-- Prove2me | solution 1 for GlobalTheory.KeySmoothBase.exists_unit_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:01:40.875878+00:00
-- url     : https://prove2.me/submissions/c2cb5983-f46c-4c51-84a6-6999836493fd

import Mathlib
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_1f.hex_ea.Def_ReciprocityTheory_CommutativeAlgebra_MaximalIdealSquares_RingKrullDimQuotientSpanSingletonAddOne
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ValueAtNormalForm
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_67.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsUnitThetaKeyRuleSmoothBase
import Theorems.hex_08.hex_00.Thm_GlobalTheory_KeySmoothBase_valueAt_bot
import Theorems.hex_63.hex_ad.Thm_GlobalTheory_KeyCancel_keyPB_cancel
import Theorems.hex_ae.hex_31.Thm_GlobalTheory_KeyPow_exists_keyPB_ring
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeySmoothBase
variable (κ : ∀ (K : Type) [Field K] [CharZero K], KeyIn K → Kˣ)
variable {κ}
namespace GlobalTheory.KeySmoothBase
theorem _root_.solution (hF : FieldClause κ) (hU : UnitClause κ) (R : Type) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CharZero R] (y : KeyIn R) : ∃ u : Rˣ, ∀ p, ValueAt κ y u p := by
  obtain ⟨xK, hK⟩ := exists_keyPB_ring y (algebraMap R (FractionRing R))
  obtain ⟨u, hu, hsp⟩ := hU R (FractionRing R) y xK hK
  refine ⟨u, fun p => ?_⟩
  by_cases hp : p = ⊥
  · exact hp ▸ valueAt_bot hF hK hu
  intro K _ _ f x hf hx
  subst hf
  haveI := RingHom.ker_isPrime f
  haveI : (RingHom.ker f).IsMaximal := Ring.DimensionLEOne.maximalOfPrime hp inferInstance
  letI := Ideal.Quotient.field (RingHom.ker f)
  haveI : CharZero (R ⧸ RingHom.ker f) := (RingHom.kerLift f).charZero
  obtain ⟨xk, hk⟩ := exists_keyPB_ring y (Ideal.Quotient.mk (RingHom.ker f))
  have e : (RingHom.kerLift f).comp (Ideal.Quotient.mk (RingHom.ker f)) = f :=
    RingHom.ext fun a => RingHom.kerLift_mk f a
  rw [hF _ K (RingHom.kerLift f) xk x (GlobalTheory.KeyCancel.keyPB_cancel _ _ _ y xk x _ _ hk (e.symm ▸ hx)),
    hsp _ _ xk Ideal.Quotient.mk_surjective hk, RingHom.kerLift_mk]
end GlobalTheory.KeySmoothBase
