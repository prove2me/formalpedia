-- Prove2me | solution 1 for GlobalTheory.ModelSum.amp_of_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:30:03.971411+00:00
-- url     : https://prove2.me/submissions/a5c463c5-3457-48d6-adf0-27ea93ccc702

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
import Theorems.hex_a5.hex_a6.Thm_GlobalTheory_ModelSum_lbIso_of_map
import Theorems.hex_0e.hex_66.Thm_GlobalTheory_LN_Frames_exists_ampFrames
import Theorems.hex_77.hex_13.Thm_GlobalTheory_ModelSum_exists_ampFrames
import Theorems.hex_dc.hex_b7.Thm_GlobalTheory_ModelSum_hasFrames_of_ampFrames
import Theorems.hex_3e.hex_12.Thm_GlobalTheory_T_hasFrames_disjointUnionCechData
import Theorems.hex_e2.hex_83.Thm_GlobalTheory_T_isAmpleCechLineBundle_disjointUnion_pushforward
import Theorems.hex_d1.hex_01.Thm_GlobalTheory_T_transitionFrames_push_openImmersion_image
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_51.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocusOne
import Theorems.hex_ca.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocus_pullback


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
    (h : IsCompl (Set.range f₁) (Set.range f₂)) {N : ℕ} (A₁ : LN.AmpFrames t₁.G t₁.PP.L N)
    (A₂ : LN.AmpFrames t₂.G t₂.PP.L N) (hn : A₂.n = A₁.n) (hr : A₂.r = A₁.r) (hs : A₂.s = A₁.s) :
    ∃ A : LN.AmpFrames t.G t.PP.L N, A.n = A₁.n ∧ A.r = A₁.r ∧ A.s = A₁.s := by
  have key : ∀ {Y : Scheme.{0}} {f : Y ⟶ Z} [IsOpenImmersion f] {u : SAB H Y} (k : SABMap u t f)
      (A : LN.AmpFrames u.G u.PP.L N), HasFrames t.G t.PP.L N (pushLB f A.A) A.n A.r A.s := fun {Y f _ u} k A =>
    GlobalTheory.T.transitionFrames_push_openImmersion_image _ _ _ _ f k.φ _ _ t.PP.isLB u.PP.isLB k.cart.1 (lbIso_of_map k)
      (fun x hx => (abLocus_pullback abLocusOne t.semi k.cart.1 x).1 hx) N _ _ _ _ (hasFrames_of_ampFrames A)
  have h₂ := key n₂ A₂
  rw [hn, hr, hs] at h₂
  obtain ⟨a, b⟩ := GlobalTheory.T.isAmpleCechLineBundle_disjointUnion_pushforward Z Z₁ Z₂ f₁ f₂ A₁.A A₂.A h A₁.isLB A₂.isLB A₁.ample A₂.ample
  obtain ⟨A, -, e⟩ := exists_ampFrames a b (GlobalTheory.T.hasFrames_disjointUnionCechData Z _ _ N _ _ _ _ _ (fun i j => le_bot_iff.1 (by
    rintro _ ⟨⟨x, -, rfl⟩, y, -, e⟩
    exact (Set.disjoint_left.1 h.disjoint ⟨x, rfl⟩ ⟨y, e⟩).elim)) (key n₁ A₁) h₂)
  exact ⟨A, e⟩
end GlobalTheory.ModelSum
