-- Prove2me | solution 1 for GlobalTheory.ModelSum.hasModel_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:30:13.833164+00:00
-- url     : https://prove2.me/submissions/7d3e3c31-619c-4078-9ebb-b2d029cdb132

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
import Theorems.hex_67.hex_ff.Thm_GlobalTheory_ModelSum_exists_pull
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_37.hex_10.Thm_GlobalTheory_ModelSum_proper_of_map
import Theorems.hex_26.hex_e4.Thm_GlobalTheory_ModelSum_range_subset_abLocus
import Theorems.hex_94.hex_54.Thm_GlobalTheory_ModelSum_rank_eq
import Theorems.hex_0e.hex_66.Thm_GlobalTheory_LN_Frames_exists_ampFrames
import Theorems.hex_77.hex_13.Thm_GlobalTheory_ModelSum_exists_ampFrames
import Theorems.hex_dc.hex_b7.Thm_GlobalTheory_ModelSum_hasFrames_of_ampFrames
import Theorems.hex_d4.hex_67.Thm_GlobalTheory_SectionLimit_exists_pull
import Theorems.hex_69.hex_58.Thm_GlobalTheory_T_exists_completeDVR_point_genericPoint
import Theorems.hex_31.hex_f0.Thm_GlobalTheory_T_hasTransitionCompatibleFrames_of_no_completeDVR_points
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_UU_exists_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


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
theorem _root_.solution (hL : Out.Laws) (hL' : Out.Laws2) (hp : IsProper tM.G.hom) (hA : Out.RelAmple tM.G tM.PP.L)
    (hK : Out.KTriv tM.G tM.PP.L) {g : ℕ} (hg : SmoothOfRelativeDimension g tM.G.hom) {V : Scheme.{0}} {i : V ⟶ M}
    {tV : SAB H V} (k : SABMap tV tM i) {sV : V ⟶ Sp O} (C : ZOn sV tV m) [IsIntegral C.Z]
    (A : LN.AmpFrames C.t.G C.t.PP.L (m ^ 2)) : HasModel sV tV m (max 1 ((m ^ 2) ^ g)) A.r A.s := by
  suffices h : HasFrames C.t.G C.t.PP.L (m ^ 2) A.A (max 1 ((m ^ 2) ^ g)) A.r A.s by
    obtain ⟨A', -, e⟩ := exists_ampFrames A.isLB A.ample h
    exact ⟨{ C with amp := A' }, e⟩
  by_cases hT : ∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W], LN.CDvr W → IsEmpty (Sp W ⟶ C.Z)
  · exact GlobalTheory.T.hasTransitionCompatibleFrames_of_no_completeDVR_points _ _ _ _ _ _ _ _ _ (le_max_left _ _) hT (hasFrames_of_ampFrames A)
  push Not at hT
  obtain ⟨W, _, _, _, hW, ⟨χ₀⟩⟩ := hT
  have := hW.2.2
  obtain ⟨R, _, _, _, hR, χ, hχ⟩ := GlobalTheory.T.exists_completeDVR_point_genericPoint C.Z W χ₀
  have := C.j_open
  have := C.j_dom
  have hj : Set.range χ ⊆ Set.range C.j := by
    rintro _ ⟨y, rfl⟩
    rw [hχ]
    exact ((genericPoint_spec C.Z).mem_open_set_iff C.j.isOpenEmbedding.isOpen_range).2
      (by rw [Set.univ_inter]; exact C.j.denseRange.nonempty_iff.2 inferInstance |>.elim fun x => ⟨_, x, rfl⟩)
  obtain ⟨a, ha⟩ := exists_chart A.isLB (genericPoint C.Z)
  have hU : Set.range χ ⊆ Set.range (A.A.U a).ι := by
    rintro _ ⟨y, rfl⟩
    rw [hχ, Scheme.Opens.range_ι]
    exact ha
  obtain ⟨t', ⟨p⟩⟩ := exists_pull (IsOpenImmersion.lift C.j χ hj) C.tW
  obtain ⟨q⟩ := map_comp C.m₁ k rfl
  obtain ⟨p₁⟩ := map_comp p q rfl
  obtain ⟨p₂⟩ := map_comp (k := IsOpenImmersion.lift (A.A.U a).ι χ hU ≫ (A.A.U a).ι) p C.m₂
    (by rw [IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac])
  have hb := (A.trait a R hR (IsOpenImmersion.lift (A.A.U a).ι χ hU) (by
    rintro _ ⟨y, rfl⟩
    exact range_subset_abLocus p₂ (proper_of_map p₁ hp) ⟨_, rfl⟩)).2
  rw [← rank_eq hL hL' hp hA hK hg p₁ p₂ _ _ hb]
  exact hasFrames_of_ampFrames A
end GlobalTheory.ModelSum
