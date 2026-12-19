-- Prove2me | solution 1 for GlobalTheory.GSep.UAssembly.projective_of_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T11:39:22.24748+00:00
-- url     : https://prove2.me/submissions/ef0760a6-5391-460c-866e-2965a45f89fe

import Mathlib
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_04.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierTermSystemClassSumsUnboundedLevelsOneIndeStatement
import Definitions.hex_a6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierTermSystemExactOfGeometricUniformisationStatement
import Definitions.hex_1d.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberOfUnitaryMonomialUniformisationStatement
import Definitions.hex_60.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberExistsIntegralTermsUnitShiftStatement
import Definitions.hex_c2.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberTermsIsThetaTermsTorsionFramesStatement
import Definitions.hex_d0.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonemptyOpenThetaRingRegularStatement
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinkedThetaSystemRegularMonomialFamilyStatement
import Definitions.hex_25.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtSqrtUniformiserCompleteDvrStatement
import Definitions.hex_c5.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelStalkNormalNoetherianFractionRingStatement
import Definitions.hex_11.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSystemUniversalUnitaryDeepTowersStatement
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterGroupFinrankLeMinSignatureUnitaryTrait
import Definitions.hex_29.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryFourierSystemTraitsChart
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.USep
open GlobalTheory GlobalTheory.GSep GlobalTheory.GSep.UAssembly
namespace GlobalTheory.GSep.UAssembly
theorem _root_.solution (E : Type) [Field E] [NumberField E] (X : Type) [AddCommGroup X] [Module (𝓞 E) X]
    [Module.Free ℤ X] [Module.Finite ℤ X] : Module.Projective (𝓞 E) X := by
  have : Module.Finite (𝓞 E) X := Module.Finite.of_restrictScalars_finite ℤ _ _
  have : Module.Flat (𝓞 E) X := by
    rw [IsDedekindDomain.flat_iff_torsion_eq_bot, eq_bot_iff]
    rintro x ⟨c, hc⟩
    by_contra hx
    have hc0 : (c : 𝓞 E) ≠ 0 := nonZeroDivisors.coe_ne_zero c
    obtain ⟨r, hr, α, hα⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) (c : 𝓞 E)).exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero hc0)
    have h0 : r • x = 0 := by
      rw [← algebraMap_smul (𝓞 E) r x, hα, mul_comm, mul_smul]
      rw [← Submonoid.smul_def, hc, smul_zero]
    exact hx ((smul_eq_zero.1 h0).resolve_left hr)
  have : Module.FinitePresentation (𝓞 E) X := Module.finitePresentation_of_finite _ _
  exact Module.Flat.projective_of_finitePresentation
end GlobalTheory.GSep.UAssembly
