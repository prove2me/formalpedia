-- Prove2me | solution 1 for GlobalTheory.TorRef.associated_germ_of_traitOrdPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:43:00.063515+00:00
-- url     : https://prove2.me/submissions/4f8ca548-b4ec-4ee9-a7ec-e15d6ddfae4d

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_e3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelObjectDescendsFgSubfield
import Definitions.hex_f1.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkGenerizationGermCompatStatement
import Definitions.hex_6b.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaleCompletionOfDimOneNormalStatement
import Definitions.hex_11.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericPointInOpenOfEtaleStatement
import Definitions.hex_43.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMonomialLevelFormDvrStatement
import Definitions.hex_02.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularFnAgreeOnOverlap
import Theorems.hex_82.hex_03.Thm_GlobalTheory_TorRef_associated_of_associated_heightOne
import Theorems.hex_5c.hex_67.Thm_GlobalTheory_TorRef_germ_ne_zero_of_isRegularFn
import Theorems.hex_4b.hex_5d.Thm_GlobalTheory_TorRef_associated_germ_of_traitOrdPt_of_codimOne
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_7e.hex_76.Thm_GlobalTheory_AbelianLocusNormalisation_isProper_of_isProjOver
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_ad.hex_b0.Thm_GlobalTheory_SchemeWords_isProper_of_isProjOver
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_97.hex_a9.Thm_GlobalTheory_SpreadAb_isProper_of_isProjOver
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ea.hex_85.Thm_GlobalTheory_T_stalk_generization_germ_compat
import Theorems.hex_b0.hex_06.Thm_GlobalTheory_ThetaDescent_isProper_of_isProjOver
import Theorems.hex_9f.hex_77.Thm_GlobalTheory_TopOfFamily_isLocallyNoetherian
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_bb.hex_49.Thm_GlobalTheory_UnivPol_isLocallyNoetherian
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_65.hex_d8.Thm_ReciprocityTheory_PGsh_Up_FrobeniusGroupField_proj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
open GlobalTheory GlobalTheory.TorRef
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
namespace GlobalTheory.TorRef
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} (Z : GMod Xo c) (Cn : ∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] (m : ℕ), (Fin m → LinearMap.BilinForm ℤ X) → Prop) (φ : InvFun (𝓞 E)), HasCones Cn Z → ∀ (U V : Z.X.Opens) (f : Γ(Z.X, U)) (g : Γ(Z.X, V)), IsRegularFn f → IsRegularFn g → (∀ q, q ∈ U → q ∈ V → ringKrullDim (Z.X.presheaf.stalk q) ≤ 1 → TraitOrdPt φ Z U f q ∧ TraitOrdPt φ Z V g q) → ∀ (x : Z.X) (hx : x ∈ U) (hx' : x ∈ V), Associated ((Z.X.presheaf.germ U x hx).hom f) ((Z.X.presheaf.germ V x hx').hom g) := by
  intro E _ _ _ H D l Xo c Z Cn φ hC U V f g hfr hgr hord x hx hx'
  have := GlobalTheory.ThetaDescent.isProper_of_isProjOver Z.proj
  have : IsLocallyNoetherian Z.X := LocallyOfFiniteType.isLocallyNoetherian Z.s
  haveI := (Z.normal x).1
  haveI := (Z.normal x).2
  refine associated_of_associated_heightOne _ _ (germ_ne_zero_of_isRegularFn hfr x hx) (germ_ne_zero_of_isRegularFn hgr x hx') ?_
  intro p _ hp
  obtain ⟨q, e, hqx, he⟩ := GlobalTheory.T.stalk_generization_germ_compat x p
  have hqU : q ∈ U := hqx.mem_open U.isOpen hx
  have hqV : q ∈ V := hqx.mem_open V.isOpen hx'
  have hd : ringKrullDim (Z.X.presheaf.stalk q) = 1 := by
    rw [ringKrullDim_eq_of_ringEquiv e, IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p), hp]
    rfl
  obtain ⟨hf, hg⟩ := hord q hqU hqV hd.le
  have ha := associated_germ_of_traitOrdPt_of_codimOne Z Cn φ hC hqU hqV hd hf hg
  rw [← he U hqU hx f, ← he V hqV hx' g]
  exact ha.map e
end GlobalTheory.TorRef
