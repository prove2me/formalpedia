-- Prove2me | solution 1 for PositivityTheory.Rg.Bc.ArchbcB.B.M4.asmL_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:09:27.952484+00:00
-- url     : https://prove2.me/submissions/f7ce11db-de2d-4aef-942e-5d7bb212d3ef

import Mathlib
import Definitions.hex_dc.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_SymIdx
import Definitions.hex_87.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_ContrId
import Definitions.hex_cf.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_OneCoset
import Definitions.hex_cc.hex_ce.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_OrdLOfVOne
import Definitions.hex_0a.hex_30.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_OrdLEqNegLog
import Definitions.hex_d2.hex_0c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_Hilbert90NormOneUnitsOfUnrOfNotSplit
import Definitions.hex_e4.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_KerConjDiagonalEqSpan
import Definitions.hex_4a.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_IwfLeOneOfPowMul
import Definitions.hex_b4.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_BlockEmbeddingSecondVal
import Definitions.hex_4c.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactElementEigenvaluesUnitsStatement
import Definitions.hex_ef.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriAndMaximalCompactCriteriaStatement
import Definitions.hex_c1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLInvolutive
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Definitions.hex_84.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_InertDeltaFirstCaseEqPower
import Definitions.hex_9d.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_MaximalCurveCore
import Definitions.hex_61.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_UnitaryHeckeOrbitSingleCoset
import Definitions.hex_68.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_DiagonalConjDistinctValuationsEq
import Definitions.hex_c7.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_TwistedOrbitalIntegralIndicatorInvIndex
import Definitions.hex_90.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightExponentStrictlyAntitoneStatement
import Definitions.hex_49.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootsEqOfDistinctValuationsStatement
import Definitions.hex_5c.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_CharpolyConjDiagT
import Definitions.hex_2f.hex_4c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_NrmTwconjPf
import Definitions.hex_ec.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_Development
import Theorems.hex_3b.hex_de.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_g0
import Theorems.hex_df.hex_5e.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_g2
import Theorems.hex_e7.hex_33.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_g3
import Theorems.hex_ab.hex_05.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_iw_facts
import Theorems.hex_fb.hex_e6.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_nrm_twconj
import Theorems.hex_69.hex_b4.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_ext
import Theorems.hex_e2.hex_dc.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_aL_cancel
import Theorems.hex_3d.hex_95.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_aL_restr_anti
import Theorems.hex_bb.hex_ba.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_aL_dcos_mul
import Theorems.hex_a8.hex_35.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_aL_orb_val
import Theorems.hex_36.hex_96.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_aL_phiX_val
import Theorems.hex_63.hex_5d.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_aL_unqT
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_30.hex_dc.Thm_Formalism_FourierDecayAlt_P_B4_cast_ne_zero
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_d7.hex_56.Thm_GlobalTheory_CompanionTheory_Lbc_Contraction_e1
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_22.hex_fa.Thm_GlobalTheory_NonGenericCompare_Match_hS
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_a7.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_apply
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Matrix
open GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.Bc.ArchbcB.B.M4
theorem _root_.solution (hU : Unr E) (w : Pl E) (hw : ¬ IsSplitAt w) (n a : ℕ) (ha : a ≤ n) (b : GLw n w)
    (hb : IsWitt n w b) (ϖ : (w.adicCompletion E)ˣ) (hϖ : IsUnifAt ϖ) (x : Fin n → ℤ) (hx : StrictAnti x)
    (hc : Cone (lOf x)) (Q₁ Q₂ : (w.adicCompletion E)[X]) (hm₁ : Q₁.Monic) (hm₂ : Q₂.Monic)
    (hd₁ : Q₁.natDegree = a) (hd₂ : Q₂.natDegree = n - a) (hs : (Q₁ * Q₂).Separable) (hc₁ : IsCsr w Q₁)
    (hc₂ : IsCsr w Q₂) (s : Finset (Fin (n / 2))) (hA : CaseA w n a x Q₁ Q₂ s) :
    stTw2 a (n - a) w Q₁ Q₂ (phiX n w b ϖ x a) =
      (-qh w) ^ (-vRes n a (lOf x) s) * (((iwU n w b).relIndex (KL n w) : ℕ) : ℂ)⁻¹ := by
  obtain ⟨hsh1, hsh2, hsh3, h₁, h₂, hv₁, hv₂⟩ := hA
  have hy₁ := aL_restr_anti x hx _ h₁
  have hy₂ := aL_restr_anti x hx _ h₂
  obtain ⟨δ₁, hδ₁, hQδ₁⟩ := ext hU w hw ϖ hϖ a _ hy₁ Q₁ hm₁ hc₁ hv₁
  obtain ⟨δ₂, hδ₂, hQδ₂⟩ := ext hU w hw ϖ hϖ (n - a) _ hy₂ Q₂ hm₂ hc₂ hv₂
  obtain ⟨-, -, -, -, -, hr₁, -⟩ := iw_facts w hw a (tdiag ϖ (restr x _ h₁))
  obtain ⟨-, -, -, -, -, hr₂, -⟩ := iw_facts w hw (n - a) (tdiag ϖ (restr x _ h₂))
  set X : Set (GLw a w × GLw (n - a) w) :=
    {g | dcos a w (tdiag ϖ (restr x _ h₁)) g ≠ 0} ×ˢ {g | dcos (n - a) w (tdiag ϖ (restr x _ h₂)) g ≠ 0}
    with hXdef
  set θ := (thL a w).prodMap (thL (n - a) w) with hθ
  set S : Set (GLw a w × GLw (n - a) w) :=
    {y | (nrmL a w y.1).val.charpoly = Q₁ ∧ (nrmL (n - a) w y.2).val.charpoly = Q₂} with hS
  have hinv : ∀ δ ∈ S, ∀ g : GLw a w × GLw (n - a) w, g⁻¹ * δ * θ g ∈ S := by
    rintro δ ⟨e1, e2⟩ g
    exact ⟨(nrm_twconj w hw a g.1 δ.1).trans e1, (nrm_twconj w hw (n - a) g.2 δ.2).trans e2⟩
  have hval : ∀ y ∈ S, phiX n w b ϖ x a y =
      (-qh w) ^ (-vRes n a (lOf x) s) * (((iwU n w b).relIndex (KL n w) : ℕ) : ℂ)⁻¹ *
        ((iwGL a w).relIndex (GlobalTheory.LFun.KGL w a) : ℕ) *
        ((iwGL (n - a) w).relIndex (GlobalTheory.LFun.KGL w (n - a)) : ℕ) * X.indicator 1 y := by
    intro y hy
    rw [aL_phiX_val hU w hw n a b ϖ hϖ x hx Q₁ s ⟨hsh1, hsh2, hsh3⟩ h₁ h₂ hv₁ y hy.1, aL_dcos_mul]
  have horb : ∀ δ ∈ S, (∃ p, p⁻¹ * δ * θ p ∈ X) →
      twOrb θ ((GlobalTheory.LFun.KGL w a).prod (GlobalTheory.LFun.KGL w (n - a))) δ (phiX n w b ϖ x a) =
        (-qh w) ^ (-vRes n a (lOf x) s) * (((iwU n w b).relIndex (KL n w) : ℕ) : ℂ)⁻¹ := by
    intro δ hδ hP
    rw [g3 _ _ δ _ (X.indicator 1) _ (fun p => hval _ (hinv δ hδ p)),
      aL_orb_val hU w hw a (n - a) ϖ hϖ _ _ hy₁ hy₂ δ hP, Nat.cast_mul]
    exact aL_cancel _ _ _ (Nat.cast_ne_zero.mpr hr₁) (Nat.cast_ne_zero.mpr hr₂)
  have hδ₀ : ((δ₁, δ₂) : GLw a w × GLw (n - a) w) ∈ S := ⟨hQδ₁, hQδ₂⟩
  unfold stTw2
  apply g2 θ _ S 1 (phiX n w b ϖ x a) (δ₁, δ₂) _ hδ₀ hinv
  · intro g
    rw [Pi.one_apply, one_mul]
    apply horb _ (hinv _ hδ₀ g)
    refine ⟨g⁻¹, ?_⟩
    have e : (g⁻¹)⁻¹ * (g⁻¹ * (δ₁, δ₂) * θ g) * θ g⁻¹ = (δ₁, δ₂) := by
      rw [map_inv]; group
    rw [e]
    exact ⟨hδ₁, hδ₂⟩
  · intro δ hδ hne
    rw [Pi.one_apply, one_mul] at hne
    obtain ⟨p, hp⟩ : ∃ p, phiX n w b ϖ x a (p⁻¹ * δ * θ p) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hne (g0 θ _ δ _ hcon)
    have hyS := hinv δ hδ p
    rw [hval _ hyS] at hp
    have hyX : p⁻¹ * δ * θ p ∈ X := by
      by_contra hn
      rw [Set.indicator_of_notMem hn, mul_zero] at hp
      exact hp rfl
    obtain ⟨g₁, hg₁⟩ := aL_unqT hU w hw ϖ hϖ a _ hy₁ δ₁ _ hδ₁ hyX.1 (hyS.1.trans hQδ₁.symm)
    obtain ⟨g₂, hg₂⟩ := aL_unqT hU w hw ϖ hϖ (n - a) _ hy₂ δ₂ _ hδ₂ hyX.2 (hyS.2.trans hQδ₂.symm)
    refine ⟨(g₁, g₂) * p⁻¹, ?_⟩
    have hy : p⁻¹ * δ * θ p = (g₁, g₂)⁻¹ * (δ₁, δ₂) * θ (g₁, g₂) := Prod.ext hg₁ hg₂
    calc δ = p * (p⁻¹ * δ * θ p) * (θ p)⁻¹ := by group
      _ = ((g₁, g₂) * p⁻¹)⁻¹ * (δ₁, δ₂) * θ ((g₁, g₂) * p⁻¹) := by
        rw [hy, map_mul, map_inv]; group
end PositivityTheory.Rg.Bc.ArchbcB.B.M4
