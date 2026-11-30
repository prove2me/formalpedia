-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurvesLift_proof_f3b8f7a0259e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:45:10.307166+00:00
-- url     : https://prove2.me/submissions/09de836d-3401-4322-8bcc-20bbef4badae

import Mathlib
import Definitions.hex_31.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OneBlockPnPt
import Definitions.hex_d3.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemMIdealOverIff
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_7f.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPointDegreePos
import Definitions.hex_cf.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MIdealOverOneBlockEq
import Theorems.hex_2b.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_not_mem_iff_unit_locIn_3da6e60bcd52
import Theorems.hex_f7.hex_27.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_unit_mul_pow_iff_694e4d6f7ce0
import Theorems.hex_49.hex_56.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_residue_coe_d331753d7798
import Theorems.hex_84.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mIdealOver_oneBlock_eq_f05b7ca208a1
import Theorems.hex_88.hex_63.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_baseComap_mIdealOver_543a0c28bb57
import Theorems.hex_45.hex_14.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_proof_c27e72dcc134
import Theorems.hex_cf.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_proof_e9bfb864d7e9
import Theorems.hex_e9.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_proof_d61a65c793bb
import Theorems.hex_23.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_proof_91cbdf9130a4
import Theorems.hex_84.hex_06.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyShift_proof_788f8a1a83b2
import Theorems.hex_b0.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyUnique_proof_e0340555c578
import Theorems.hex_2e.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_proof_d5dace6f400d
import Theorems.hex_25.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_GradedFinite_proof_4a0254b94345
import Theorems.hex_d5.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbAddBlock_proof_430964d65828
import Theorems.hex_fc.hex_48.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbDegreeBound_proof_bc085c65b8cd
import Theorems.hex_76.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_proof_2cb040962af2
import Theorems.hex_ce.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_proof_ecf8ad090624
import Theorems.hex_38.hex_76.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_proof_059e7dc472f4
import Theorems.hex_92.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_proof_a61ca187712b
import Theorems.hex_c5.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBase_proof_7031e1a11260
import Theorems.hex_f8.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumSymm_proof_70e6ef43d2f0
import Theorems.hex_b6.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumUnique_proof_a93d885aebf6
import Theorems.hex_a2.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumZeroSlot_proof_c5f44b3a0cb0
import Theorems.hex_ec.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_proof_3f3db06eb8f6
import Theorems.hex_a8.hex_46.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MultEqualsCoeff_proof_7c9b0279ef2d
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_70.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_proof_c7e248874611
import Theorems.hex_99.hex_19.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PolyOfDiffs_proof_8e68944cb141
import Theorems.hex_1e.hex_02.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PrimeFiltration_proof_ad209974f87b
import Theorems.hex_1d.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProductWithProjectiveSpace_proof_878b39cc99c3
import Theorems.hex_dc.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaDegree_proof_0aacacc92e0d
import Theorems.hex_6f.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_proof_f3a1f51a2659
import Theorems.hex_0a.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameHilbFn_proof_75a7cbad319e
import Theorems.hex_2d.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameIntNum_proof_50f5ecdcc75d
import Theorems.hex_eb.hex_07.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiHomog_proof_0a47e7848016
import Theorems.hex_04.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiProjPrime_proof_175cae7f6f64
import Theorems.hex_a9.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SplitRelDeg_proof_9b289c5f4e63
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_a5.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DegLTGrowth_proof_525f96c4cfdc
import Theorems.hex_20.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EventualPolynomial_proof_d71a9f72ffb5
import Theorems.hex_7c.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FiltrationHilbSum_proof_901599275078
import Theorems.hex_00.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbertDimZero_proof_935b4911a71d
import Theorems.hex_ae.hex_68.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbertIncrement_proof_ddd57b5a829d
import Theorems.hex_c6.hex_08.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbertPrime_proof_fb04600de6ab
import Theorems.hex_4e.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntersectionRecursion_proof_ca8a6143516b
import Theorems.hex_4d.hex_12.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MixedNumberPolynomial_proof_ede43e0d059c
import Theorems.hex_bd.hex_46.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ModulesFromPrimes_proof_78b271f116d0
import Theorems.hex_ef.hex_85.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MultigradedFiltration_proof_7648869e9d91
import Theorems.hex_4f.hex_37.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MultigradedHilbertPolynomial_proof_7a4174071d37
import Theorems.hex_54.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RankOfSections_proof_eb1b90cb3307
import Theorems.hex_0c.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_HilbertPositive_proof_3bcdb4af9ee8
import Theorems.hex_8f.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_HilbertPositive_weight_blockWeight_one_1f9e9196eb67
import Theorems.hex_e5.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PointDegreePos_proof_e59ff81ded37
import Theorems.hex_a5.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Irrelevant_proof_a0f9d6421b8f
import Theorems.hex_e7.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Point_proof_d22f31b4a055
import Theorems.hex_ba.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_mul_block_f05544e8d7c4
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_b0.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isMultiProjPrime_mIdealOver_86581a543f69
import Theorems.hex_30.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_locIn_6a2007de8134
import Theorems.hex_8c.hex_49.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_mIdealOver_iff_242511b4a22d
import Theorems.hex_7a.hex_07.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_Ample_proof_129e6c6908c2
import Theorems.hex_a2.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_oneBlock_homogeneousComponent_cdc548b95706
import Theorems.hex_07.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_AssociatedMultiHomogPrime_proof_749a219c930b
import Theorems.hex_57.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlockAdjoinPrime_proof_5bce0e875870
import Theorems.hex_f2.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ColonMultiHomog_proof_89514dc80a8c
import Theorems.hex_26.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ConservationOfNumber_proof_6bf074de633c
import Theorems.hex_79.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutByForm_proof_b44260dcf444
import Theorems.hex_54.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutPieces_proof_0d2ae38a67a0
import Theorems.hex_12.hex_16.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTClosure_proof_64088810f424
import Theorems.hex_13.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTEventuallyConst_proof_42eb709a2798
import Theorems.hex_1d.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTOfUnitSteps_proof_41122ca94b7b
import Theorems.hex_f9.hex_17.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DiffStepExpansion_proof_58c438165979
import Theorems.hex_e8.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimStrictDrop_proof_15777780f510
import Theorems.hex_09.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EventualValueFacts_proof_11bc4474d04d
import Theorems.hex_11.hex_72.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepHilb_proof_9860939069fd
import Theorems.hex_cb.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepLength_proof_86d6f2aa590e
import Theorems.hex_d5.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericPieceRank_proof_7cb93377162e
import Theorems.hex_ad.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceFree_proof_1de8e556616d
import Theorems.hex_8f.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceQuot_proof_ce5357543371
import Theorems.hex_a3.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbDegBound_proof_217df29a6fd6
import Theorems.hex_79.hex_05.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnCut_proof_a651fe2909d2
import Theorems.hex_51.hex_47.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnVanishBlock_proof_30f55825ab61
import Theorems.hex_5e.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumAssoc_proof_dc97b3a45d1b
import Theorems.hex_5e.hex_88.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumOfFiltration_proof_3beeaac7352f
import Theorems.hex_a3.hex_99.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumVanish_proof_7f139f099c8c
import Theorems.hex_06.hex_57.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MinimalPrimeMultiHomog_proof_00f169244e2b
import Theorems.hex_ca.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MixedDiffLinear_proof_c8fa9d60a210
import Theorems.hex_41.hex_40.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultAtPrimeAtMinimal_proof_af70a5a37a53
import Theorems.hex_62.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultiHomogPrimeCriterion_proof_5052a3ab7930
import Theorems.hex_21.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrimeFiltration_proof_b2d01b14f6ac
import Theorems.hex_c6.hex_16.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_RelevantDimGe_proof_edf5b5ec95d4
import Theorems.hex_94.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialCycleEval_proof_017382fa96cd
import Theorems.hex_23.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialDimBound_proof_548075edbce9
import Theorems.hex_27.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealCorresp_proof_bd738eb41ba7
import Theorems.hex_77.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealMultiHomog_proof_41306882bd1b
import Theorems.hex_79.hex_79.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealSurj_proof_5a2bf0b15861
import Theorems.hex_32.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialMultAt_proof_48501fc8ffc0
import Theorems.hex_70.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialPieceRank_proof_72f9ec9b0a7a
import Theorems.hex_07.hex_32.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_TopDimMinimal_proof_02dfc18e0d04
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver chartRingOver)
noncomputable section
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace ModelCurvesLift
theorem _root_.solution : ModelCurvesLift.Statement := by
  intro F _ K _ _ ι _ Ω _ _ y k₀ N e x hx hy P hP hxP
  classical
  have := hP.isPrime
  have hxv : ∀ i, x i = y ⟨k₀, e.symm i⟩ := fun i => by rw [hx]; rfl

  set pp : Ideal (Kleiman.Poly F N) := P.comap (renameEquiv F (HilbertPositive.blockEquiv N)).symm with hpp
  have hmemP : ∀ g, Kleiman.oneBlock (S := F) (N := N) g ∈ pp ↔ g ∈ P := by
    intro g
    rw [hpp, Ideal.mem_comap]
    change (renameEquiv F (HilbertPositive.blockEquiv N)).symm (renameEquiv F (HilbertPositive.blockEquiv N) g) ∈ P ↔ _
    rw [AlgEquiv.symm_apply_apply]
  have hsurj : ∀ f : Kleiman.Poly F N, ∃ g, Kleiman.oneBlock (S := F) (N := N) g = f := fun f =>
    ⟨(renameEquiv F (HilbertPositive.blockEquiv N)).symm f,
      (renameEquiv F (HilbertPositive.blockEquiv N)).apply_symm_apply f⟩
  have hpp_prime : pp.IsPrime := Ideal.comap_isPrime _ _
  have hpp_homog : ∀ f ∈ pp, ∀ d : ℕ, homogeneousComponent d f ∈ pp := by
    intro f hf d
    obtain ⟨g, rfl⟩ := hsurj f
    rw [hmemP] at hf
    rw [← Kleiman.oneBlock_homogeneousComponent, hmemP]
    have heq : weightedHomogeneousComponent (NumbersDVR.blockWeight (fun _ : Unit => Fin (N + 1))) (fun _ => d) g =
        homogeneousComponent d g := by
      ext m
      rw [coeff_weightedHomogeneousComponent, coeff_homogeneousComponent, HilbertPositive.weight_blockWeight_one m]
      congr 1
      apply propext
      constructor
      · intro h; exact congrFun h ()
      · intro h; funext u; exact h
    rw [← heq]
    exact hP.multiHomog g hf _
  have hpp_le : Kleiman.primeOf (S := F) x ≤ pp := by
    intro f hf
    obtain ⟨g, rfl⟩ := hsurj f
    rw [hmemP]
    apply hxP
    rw [mIdealOver_oneBlock_eq, Ideal.mem_comap]
    exact hf
  obtain ⟨j, hjP⟩ := hP.relevant ()
  have hXj : (X j : Kleiman.Poly F N) ∉ pp := by
    have h1 : (X j : Kleiman.Poly F N) = Kleiman.oneBlock (S := F) (N := N) (X ⟨(), j⟩) := by
      rw [Kleiman.oneBlock, rename_X]
    rw [h1, hmemP]
    exact hjP
  have hj : x j ≠ 0 := by
    intro h0
    apply hjP
    apply hxP
    show mConeMapOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (X ⟨(), j⟩) = 0
    simp [mConeMapOver, IndefiniteRowSideFullHecke.Kleiman2.oneBlock, h0]

  obtain ⟨hcp, hpt⟩ := Kleiman.PrimeFiltration.Point.proof F Ω N x pp hpp_prime hpp_homog hpp_le j hj hXj
  have := hcp
  let CR := Kleiman.chartRing F x (Kleiman.singleChart hj)
  let Ip : Ideal CR := Kleiman.chartPrime pp hj
  let ψ : CR →ₐ[F] Ip.ResidueField := IsScalarTower.toAlgHom F CR Ip.ResidueField
  have hker : RingHom.ker ψ = Ip := Ideal.ker_algebraMap_residueField Ip
  have hpy : Kleiman.primeOf (S := F) (fun i => ψ (Kleiman.ratio hj i)) = pp := hpt _ ψ hker

  let c' : ∀ _ : Unit, ι k₀ := fun _ => e.symm j
  let B := chartRingOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) c'
  have hyj : y ⟨k₀, e.symm j⟩ ≠ 0 := by rw [← hxv]; exact hj
  have hBC : B ≤ CR := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨⟨⟨⟩, b⟩, rfl⟩
    have h1 : y ⟨k₀, b⟩ / y ⟨k₀, e.symm j⟩ = x (e b) / x j := by rw [hxv, hxv, e.symm_apply_apply]
    show y ⟨k₀, b⟩ / y ⟨k₀, e.symm j⟩ ∈ CR
    rw [h1]
    exact (Kleiman.ratio (S := F) hj (e b)).2
  let q' : Ideal B := RingHom.ker (ψ.comp (Subalgebra.inclusion hBC))
  have hq' : q'.IsPrime := RingHom.ker_isPrime _

  have hRB : IndefiniteRowSideFullHecke.Kleiman2.locIn B q' ∈
      IndefiniteRowSideFullHecke.Kleiman2.modelPts F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) :=
    ⟨c', fun _ => hyj, q', hq', rfl⟩
  rw [← (hy.2 : IndefiniteRowSideFullHecke.Kleiman2.modelPts F y = _)] at hRB
  obtain ⟨c, hc, p, hp, hRA⟩ := hRB
  have := hp
  let A := chartRingOver F y c
  let u : (Σ k, ι k) → A := fun q => ⟨y q / y ⟨q.1, c q.1⟩, Algebra.subset_adjoin ⟨q, rfl⟩⟩
  let φ : A →ₐ[F] IndefiniteRowSideFullHecke.Kleiman2.ResField F y c p :=
    { (algebraMap (A ⧸ p) (IndefiniteRowSideFullHecke.Kleiman2.ResField F y c p)).comp (Ideal.Quotient.mk p) with
      commutes' := fun _ => rfl }
  have hφ : ∀ a, φ a = 0 ↔ a ∈ p := by
    intro a
    have : IsFractionRing (A ⧸ p) (IndefiniteRowSideFullHecke.Kleiman2.ResField F y c p) :=
      inferInstanceAs (IsFractionRing (A ⧸ p) (FractionRing (A ⧸ p)))
    show algebraMap (A ⧸ p) (IndefiniteRowSideFullHecke.Kleiman2.ResField F y c p) (Ideal.Quotient.mk p a) = 0 ↔ a ∈ p
    rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hmod : ∀ q, IndefiniteRowSideFullHecke.Kleiman2.modVec F y c p q = φ (u q) := by
    intro q
    show IndefiniteRowSideFullHecke.Kleiman2.residue F y c p ((u q : A) : Ω) = _
    rw [residue_coe]
    rfl
  refine ⟨mIdealOver F (IndefiniteRowSideFullHecke.Kleiman2.modVec F y c p),
    isMultiProjPrime_mIdealOver _ fun k => ⟨c k, ?_⟩, ?_, ?_⟩
  ·
    rw [hmod]
    have h1 : u ⟨k, c k⟩ = 1 := Subtype.ext (by simp [u, div_self (hc k)])
    rw [h1, map_one]
    exact one_ne_zero
  ·
    intro f hf
    rw [mem_mIdealOver_iff] at hf ⊢
    intro b
    have hfb := weightedHomogeneousComponent_isWeightedHomogeneous (w := NumbersDVR.blockWeight ι) b f
    have key := aeval_mul_block y (fun k => (y ⟨k, c k⟩)⁻¹) b _ hfb
    rw [hf b, zero_mul] at key
    have hu : (fun q => A.val (u q)) = fun q => y q * (fun k => (y ⟨k, c k⟩)⁻¹) q.1 := by
      funext q
      simp [u, div_eq_mul_inv]
    have h0 : aeval u (weightedHomogeneousComponent (NumbersDVR.blockWeight ι) b f) = 0 := by
      apply Subtype.ext
      change A.val (aeval u _) = 0
      rw [comp_aeval_apply]
      exact (congrArg (fun v => aeval v (weightedHomogeneousComponent (NumbersDVR.blockWeight ι) b f)) hu).trans key
    have hw : IndefiniteRowSideFullHecke.Kleiman2.modVec F y c p = fun q => φ (u q) := funext hmod
    rw [hw, ← comp_aeval_apply, h0, map_zero]
  ·
    rw [baseComap_mIdealOver]
    have hPx : mIdealOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (fun i => ψ (Kleiman.ratio hj i))) = P := by
      ext g
      rw [mIdealOver_oneBlock_eq, Ideal.mem_comap, hpy, hmemP]
    rw [← hPx]
    ext f
    rw [mem_mIdealOver_iff, mem_mIdealOver_iff]
    refine forall_congr' fun b => ?_
    set g := weightedHomogeneousComponent (NumbersDVR.blockWeight fun _ : Unit => Fin (N + 1)) b f
    have hg : IsWeightedHomogeneous (NumbersDVR.blockWeight fun _ : Unit => Fin (N + 1)) g b :=
      weightedHomogeneousComponent_isWeightedHomogeneous b f
    let va : (Σ _ : Unit, Fin (N + 1)) → A := fun v => u ⟨k₀, e.symm v.2⟩
    let vb : (Σ _ : Unit, Fin (N + 1)) → B := fun v =>
      ⟨y ⟨k₀, e.symm v.2⟩ / y ⟨k₀, e.symm j⟩, Algebra.subset_adjoin ⟨⟨(), e.symm v.2⟩, rfl⟩⟩
    have hza : aeval (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec (IndefiniteRowSideFullHecke.Kleiman2.modVec F y c p) k₀ ∘ e.symm)) g =
        φ (aeval va g) := by
      rw [comp_aeval_apply]
      exact congrArg (fun v => aeval v g) (funext fun v => hmod _)
    have hzb : aeval (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (fun i => ψ (Kleiman.ratio hj i))) g =
        (ψ.comp (Subalgebra.inclusion hBC)) (aeval vb g) := by
      rw [comp_aeval_apply]
      refine congrArg (fun v => aeval v g) (funext fun v => ?_)
      show ψ (Kleiman.ratio hj v.2) = ψ (Subalgebra.inclusion hBC (vb v))
      congr 1
      apply Subtype.ext
      show x v.2 / x j = y ⟨k₀, e.symm v.2⟩ / y ⟨k₀, e.symm j⟩
      rw [hxv, hxv]

    set t : Ω := y ⟨k₀, c k₀⟩ / y ⟨k₀, e.symm j⟩ with ht
    have htB : t ∈ B := Algebra.subset_adjoin ⟨⟨(), c k₀⟩, rfl⟩
    have htR : t ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A p := by
      rw [← hRA]
      exact mem_locIn.mpr ⟨⟨t, htB⟩, 1, one_not_mem_of_prime hq', by simp⟩
    have ht0 : t ≠ 0 := div_ne_zero (hc k₀) hyj
    have htiA : t⁻¹ ∈ A := by
      rw [ht, inv_div]
      exact Algebra.subset_adjoin ⟨⟨k₀, e.symm j⟩, rfl⟩
    have hti : t⁻¹ ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A p :=
      mem_locIn.mpr ⟨⟨t⁻¹, htiA⟩, 1, one_not_mem_of_prime hp, by simp⟩
    have hab : ((aeval vb g : B) : Ω) = ((aeval va g : A) : Ω) * t ^ (b ()) := by
      have key := aeval_mul_block (fun v : (Σ _ : Unit, Fin (N + 1)) => ((va v : A) : Ω)) (fun _ => t) b g hg
      have hv : (fun v => B.val (vb v)) = fun v => ((va v : A) : Ω) * (fun _ : Unit => t) v.1 := by
        funext ⟨⟨⟩, i⟩
        show y ⟨k₀, e.symm i⟩ / y ⟨k₀, e.symm j⟩ = y ⟨k₀, e.symm i⟩ / y ⟨k₀, c k₀⟩ * t
        rw [ht]
        field_simp [hc k₀, hyj]
      change B.val (aeval vb g) = A.val (aeval va g) * _
      rw [comp_aeval_apply, comp_aeval_apply]
      refine (congrArg (fun v => aeval v g) hv).trans (key.trans ?_)
      simp
    rw [hza, hzb, hφ, ← RingHom.mem_ker]
    have e1 := not_mem_iff_unit_locIn (p := p) (aeval va g)
    have e2 := not_mem_iff_unit_locIn (p := q') (aeval vb g)
    rw [hab, hRA] at e2
    rw [← not_iff_not, e1]
    change _ ↔ aeval vb g ∉ q'
    rw [e2, unit_mul_pow_iff htR ht0 hti]
end ModelCurvesLift
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
