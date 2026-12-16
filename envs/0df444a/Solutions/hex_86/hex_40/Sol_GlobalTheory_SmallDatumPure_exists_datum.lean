-- Prove2me | solution 1 for GlobalTheory.SmallDatumPure.exists_datum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:01:42.779587+00:00
-- url     : https://prove2.me/submissions/18ff4b18-895b-4881-875e-f2befa7233e9

import Mathlib
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTriple
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_b2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftPRouteSmall
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
import Definitions.hex_72.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPureSumZero
import Definitions.hex_6a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GenPtSSubset
import Definitions.hex_12.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmallModelThetaTransformInjectiveProductsStatement
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmulOfMapsInlMemS
import Definitions.hex_7c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatPtSLeClosureAndSelfDual
import Definitions.hex_69.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HTensMixHalfS
import Definitions.hex_5c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaussianDatumFlippedFiniteTensorBigRoute
import Definitions.hex_23.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerFixedFunctionsProportionalOfSelfDual
import Definitions.hex_86.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridLocalTensorPlacesSplitIdempotentSum
import Definitions.hex_78.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVacuumFinitePlacesRationalDarboux
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_ec.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFinitePureTensors
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_df.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeisenbergOperatorFixThetaDatumAwaySplitPlaces
import Definitions.hex_65.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeisenbergOrientedFiniteFixesFockPolynomialVecto
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FockVectorsChainIsVacuumOffThetaLevels
import Definitions.hex_2c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowestKTypeFockMapThetaVectors
import Definitions.hex_b6.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtYAndItYOfPair
import Definitions.hex_c8.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNegConjMemberHermitianLatticeSpaceData
import Definitions.hex_f8.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianLatticeLocalBases
import Definitions.hex_19.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLatticeLatticeBlockDirectSumScaled
import Definitions.hex_28.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledLatticeConjDirectSumTraceSelfDualStatement
import Definitions.hex_7a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPureTensorSumDatumRouteThroughSmallVertex
import Theorems.hex_96.hex_f1.Thm_GlobalTheory_SmallDatumPure_idem_mul_eq_zero
import Theorems.hex_f9.hex_1e.Thm_GlobalTheory_SmallDatumPure_fock_locVec
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_22.hex_a2.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_base
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_65.hex_9d.Thm_GlobalTheory_FockHol_CoeffDiff_fock
import Theorems.hex_88.hex_2e.Thm_GlobalTheory_HeckeDetChar_idem_mul_eq_zero
import Theorems.hex_28.hex_31.Thm_GlobalTheory_HeisSchA_rho_mem_schA
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_a3.hex_4c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RealDirectionThetaNonzero_ThetaFacts_std
import Theorems.hex_b6.hex_0c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SchwartzBruhatMixedFamilies_MixExpansion_std
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_7a.hex_e9.Thm_GlobalTheory_SmallDat_genPtS_subset
import Theorems.hex_69.hex_2b.Thm_GlobalTheory_SmallDat_heisS_box
import Theorems.hex_9c.hex_b9.Thm_GlobalTheory_SmallDat_thetaS_rho
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_d1.hex_7e.Thm_GlobalTheory_T_smallModel_thetaTransform_injective_products
import Theorems.hex_e2.hex_00.Thm_GlobalTheory_WeilM_hasSum_thetaSum
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open ValuativeRel
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.VacAny
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumB skewGram)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep IsTriple Acts SInf At latAtV)
open GlobalTheory.SchrodTheta GlobalTheory.SmallDat
noncomputable section
open GlobalTheory GlobalTheory.SmallDatumPure
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {μ₀ : T}
variable {W : G.Weil} {t : T} {i j : Fin D.R.m} {M : Vol G} {e : Num G i j} {Bs : Base D.host.F D.host.E}
  {Γ : GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.Geo G i j} {X : Chars D.host.F D.host.E} {om : Rep D.sp.cm.sig Γ.V Γ.W} {om' : Rep D.sp.cm.sig Γ.V' Γ.W}
namespace GlobalTheory.SmallDatumPure
theorem _root_.solution (hL : L.Is μ₀) (h : IsTripleOf W M t i j e Bs Γ X) (hT : IsTriple Bs Γ X om om') {ε : AE D}
    (hε : IsIdemSum ε (locPl G t)) {v : Pl D.host.F} (hv : ∀ w ∈ locPl G t, w.under (𝓞 D.host.F) ≠ v)
    {g₁ φ₁ f₁ : HomA G t i j → ℂ} {g₂ φ₂ f₂ : HomB G i j → ℂ} (v₁ : W.IsVac (.mu t i j) g₁) (v₂ : W.IsVac (.chi i j) g₂)
    (h₁ : IsLocVec W (.mu t i j) ε g₁ φ₁ f₁) (h₂ : IsLocVec W (.chi i j) ε g₂ φ₂ f₂) (P₁) (P₂) :
    ∃ Φ ∈ schA D.host.F (IxS G i j),
      HasTheta Γ.M'.co W.ψ Φ (boxS t e (W.fock (.mu t i j) f₁ P₁) (W.fock (.chi i j) f₂ P₂)) ∧
      ∀ γ ∈ genPtS t e v, Γ.M'.co.rho W.ψ γ Φ = Φ := by
  obtain ⟨-, hinj, hon⟩ := GlobalTheory.T.smallModel_thetaTransform_injective_products W M t i j e Bs Γ X om om' h hT
  obtain ⟨a₁, b₁⟩ := fock_locVec W v₁ h₁ P₁
  obtain ⟨a₂, b₂⟩ := fock_locVec W v₂ h₂ P₂
  have hstd : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsStd W.ψ := h.ψ ▸ hT.base.std
  obtain ⟨Φ, hΦ, hb⟩ := hon _ _ a₁ a₂
  refine ⟨Φ, hΦ, fun u => ?_, fun γ hγ => hinj _ (GlobalTheory.HeisSchA.rho_mem_schA Γ.M' W.ψ hstd γ Φ hΦ) _ hΦ ?_⟩
  · rw [← hb]
    exact GlobalTheory.WeilM.hasSum_thetaSum _ (GlobalTheory.HeisSchA.rho_mem_schA Γ.M' W.ψ hstd u Φ hΦ)
  have hl := genPtS_subset t e v hγ
  have c₁ : ∀ a b, At (evFin D.host.F v) (mapA t e γ a b) := fun a b u hu => by
    have : u • mapA t e γ = 0 := by
      rw [← mapA_smul, hl.1 u hu]; exact congrArg Prod.fst (map_zero (maps t e))
    exact congrFun (congrFun this a) b
  have c₂ : ∀ a b, At (evFin D.host.F v) (mapB e γ a b) := fun a b u hu => by
    have : u • mapB e γ = 0 := by
      rw [← mapB_smul, hl.1 u hu]; exact congrArg Prod.snd (map_zero (maps t e))
    exact congrFun (congrFun this a) b
  have d : heisO W.ψ _ _ (mapA t e γ) g₁ = g₁ ∧ heisO W.ψ _ _ (mapB e γ) g₂ = g₂ := by
    rcases hγ with ⟨γ', k, rfl⟩ | ⟨k, δ, hδ, hh⟩
    · rw [two_nsmul, mapA_add, mapB_add, ← two_nsmul, ← two_nsmul]
      exact ⟨v₁.2.lat.1 _ k.2.1, v₂.2.lat.1 _ k.2.2⟩
    · exact ⟨v₁.2.lat.2 δ hδ _ k.2.1 hh.1, v₂.2.lat.2 δ hδ _ k.2.2 hh.2⟩
  rw [thetaS_rho, hb, heisS_box t e Γ h.JW₁ h.JWW, b₁ _ hl.2.1 (fun a b => idem_mul_eq_zero hL hε hv (c₁ a b)) d.1,
    b₂ _ hl.2.2 (fun a b => idem_mul_eq_zero hL hε hv (c₂ a b)) d.2]
end GlobalTheory.SmallDatumPure
