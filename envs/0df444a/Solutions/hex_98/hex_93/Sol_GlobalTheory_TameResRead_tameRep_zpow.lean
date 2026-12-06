-- Prove2me | solution 1 for GlobalTheory.TameResRead.tameRep_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:28:04.337972+00:00
-- url     : https://prove2.me/submissions/07c2ab9e-9387-4b86-babf-7ff82f71d2fb

import Mathlib
import Definitions.hex_e4.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameValuesGaloisCharFormResidueUnitCharacter
import Definitions.hex_10.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIneOfUnit
import Definitions.hex_c5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OpenKerCharWildEqOneOfPowEqOne
import Definitions.hex_a3.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowJoint
import Definitions.hex_92.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInertiaTameCharPrimitiveRootOfUniformizerR
import Definitions.hex_c4.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjInertiaTameCharOtherPlace
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsZetaPowCloseToUnitZpow
import Definitions.hex_82.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ToUnitsCompToCircle
import Definitions.hex_c6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinPartMulIncAMem
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_80.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsetTwistExceptionalPlaces
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameEquivApply
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_60.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidueCharacterArtinTameGaloisEqTameValue
import Theorems.hex_ee.hex_a6.Thm_GlobalTheory_TameResRead_zpow_apply_root
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_22.hex_85.Thm_GlobalTheory_TameValChar_L_vone
import Theorems.hex_8c.hex_23.Thm_GlobalTheory_TameValChar_ne_zero_of_not_mem
import Theorems.hex_2e.hex_d7.Thm_GlobalTheory_TameValChar_two_le_normV_and_not_mem
import Theorems.hex_ec.hex_de.Thm_GlobalTheory_TameValChar_zpow_close
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.PFlat.div_self



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.StandardLattice Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.TwInputs GlobalTheory.SeriesTie GlobalTheory.ExportSeries NumberField IsDedekindDomain
open Formalism.MainNotions.IntegralHeckeForms (TwOK)
open Formalism.AUTREP (GAf)
open GlobalTheory.FormInner (frameEquiv)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.TameResRead
open GlobalTheory.TameValChar
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
namespace GlobalTheory.TameResRead
theorem _root_.solution {A : ValuationSubring Ω} {P : HeightOneSpectrum (𝓞 E)} (hA : Formalism.ConjugateSelfDual.IsPlaceOver A P)
    {σ : Formalism.ConjugateSelfDual.G E Ω} (hσ : σ ∈ ReciprocityTheory.Gal.Ine (F := E) A) {ϖ : 𝓞 E} {π : Ω} (h1 : ϖ ∈ P.asIdeal) (h2 : ϖ ∉ P.asIdeal ^ 2)
    (hπ : π ^ (normV P - 1) = algebraMap E Ω (ϖ : E)) {u : 𝓞 E} (hu : u ∉ P.asIdeal)
    (hv : A.valuation (σ π / π - algebraMap E Ω (u : E)) < 1) (e : ℤ) : NX.TameRep P e (σ ^ e) u := by
  obtain ⟨hq2, hq1⟩ := two_le_normV_and_not_mem P
  have hϖ : algebraMap E Ω (ϖ : E) ≠ 0 := by
    intro h
    apply h2
    have h' : ((ϖ : E)) = 0 := (map_eq_zero _).1 h
    rw [show ϖ = 0 from RingOfIntegers.coe_eq_zero_iff.1 h']
    exact zero_mem _
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [zero_pow (ne_zero_of_not_mem hq1)] at hπ
    exact hϖ hπ.symm
  have hζ : (σ π / π) ^ (normV P - 1) = 1 := by
    rw [div_pow, ← map_pow, hπ, AlgEquiv.commutes, div_self hϖ]
  refine ⟨A, hA, zpow_mem hσ e, ϖ, π, h1, h2, hπ, ?_⟩
  rw [zpow_apply_root hA hq1 hσ hζ (div_mul_cancel₀ _ hπ0).symm e, mul_div_cancel_right₀ _ hπ0]
  exact zpow_close (L_vone P A hA u hu) hv e
end GlobalTheory.TameResRead
