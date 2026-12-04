-- Prove2me | solution 1 for GlobalTheory.ModelSum.good_of_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:30:08.37323+00:00
-- url     : https://prove2.me/submissions/20687c86-8fdd-4b10-abff-e590e14d89a8

import Mathlib
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_1a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasFramesOfAmpFrames
import Definitions.hex_9d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSectionPowerTransportCartesianSquareStatement
import Definitions.hex_9d.hex_de.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TransitionFramesPushOpenImmersionImageStatement
import Definitions.hex_7a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasFramesDisjointUnionCechDataStatement
import Definitions.hex_fa.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAmpleCechLineBundleDisjointUnionPushforwardStatement
import Definitions.hex_45.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasTransitionCompatibleFramesOfNoCompleteDVRPoinStatement
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PulledSectionsFormBasisIdOfPulledSectionsFormBasStatement
import Definitions.hex_43.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardPulledSectionsFormBasisEqPowDimStatement
import Definitions.hex_6c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardBasisPolarisationPowerZeroEqOneStatement
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianLocusIsOpenOfOpenImmersionCoverStatement
import Definitions.hex_f1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FibresSplitOfOpenImmersionCoverStatement
import Definitions.hex_0c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasFibrewiseThetaOfOpenImmersionCoverStatement
import Definitions.hex_d9.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverOfIsComplOpenImmersionsStatement
import Definitions.hex_06.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsCompleteDVRPointGenericPointStatement
import Definitions.hex_8e.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAbelianTripleGlueTwoOpenImmersionsStatement
import Definitions.hex_20.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPointsOpenIntegralCover
import Theorems.hex_af.hex_0c.Thm_GlobalTheory_T_abelianLocus_isOpen_of_openImmersion_cover
import Theorems.hex_c3.hex_f5.Thm_GlobalTheory_T_fibresSplit_of_openImmersion_cover
import Theorems.hex_6e.hex_dc.Thm_GlobalTheory_T_hasFibrewiseTheta_of_openImmersion_cover
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models GlobalTheory.ModelSum
noncomputable section
open GlobalTheory GlobalTheory.ModelSum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {O : Type} [CommRing O] {M : Scheme.{0}} {sM : M ⟶ Sp O} {tM : SAB H M} {m n : ℕ} {r s : ℤ}
namespace GlobalTheory.ModelSum
theorem _root_.solution {Z Z₁ Z₂ : Scheme.{0}} {f₁ : Z₁ ⟶ Z} {f₂ : Z₂ ⟶ Z} [IsOpenImmersion f₁] [IsOpenImmersion f₂]
    {t : SAB H Z} {t₁ : SAB H Z₁} {t₂ : SAB H Z₂} (n₁ : SABMap t₁ t f₁) (n₂ : SABMap t₂ t f₂)
    (h : ∀ z, z ∈ Set.range f₁ ∨ z ∈ Set.range f₂) (g₁ : Models.Good t₁) (g₂ : Models.Good t₂) : Models.Good t := by
  let Y : Bool → Scheme.{0} := fun b => match b with | true => Z₁ | false => Z₂
  let f : ∀ b, Y b ⟶ Z := fun b => match b with | true => f₁ | false => f₂
  let u : ∀ b, SAB H (Y b) := fun b => match b with | true => t₁ | false => t₂
  let k : ∀ b, SABMap (u b) t (f b) := fun b => match b with | true => n₁ | false => n₂
  have ho : ∀ b, IsOpenImmersion (f b) := by rintro (_ | _) <;> assumption
  have hc : ∀ z, ∃ b, z ∈ Set.range (f b) := fun z => (h z).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  have hg : ∀ b, Models.Good (u b) := by rintro (_ | _) <;> assumption
  exact ⟨GlobalTheory.T.abelianLocus_isOpen_of_openImmersion_cover E H Z t _ Y f u k ho hc fun b => (hg b).1, GlobalTheory.T.fibresSplit_of_openImmersion_cover E H Z t _ Y f u k ho hc fun b => (hg b).2.1,
    GlobalTheory.T.hasFibrewiseTheta_of_openImmersion_cover E H Z t _ Y f u k ho hc fun b => (hg b).2.2⟩
end GlobalTheory.ModelSum
