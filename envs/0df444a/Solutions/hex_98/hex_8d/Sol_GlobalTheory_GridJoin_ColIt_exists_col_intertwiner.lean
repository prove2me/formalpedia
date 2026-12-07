-- Prove2me | solution 1 for GlobalTheory.GridJoin.ColIt.exists_col_intertwiner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:52:27.514911+00:00
-- url     : https://prove2.me/submissions/b1446e8f-a1ea-427d-8b3e-6947da7b0486

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_52.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealIntertwinerOfCompactGroupIntertwiner
import Definitions.hex_fc.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteLastStepRealIntertwiner
import Definitions.hex_f0.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfExpMulZero
import Definitions.hex_5e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHoweDualityIntertwinerUnitaryPairLocalStatement
import Definitions.hex_1d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridRowRealParameterSuccAllPlusLowestWeightsStatement
import Definitions.hex_11.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsColIntertwiner
import Theorems.hex_06.hex_2b.Thm_GlobalTheory_GridJoin_ColIt_exists_isIntw
import Theorems.hex_1e.hex_31.Thm_GlobalTheory_GridJoin_ColIt_om_ptOf_exp
import Theorems.hex_fd.hex_ff.Thm_GlobalTheory_GridJoin_ColIt_hasInfExp_mu
import Theorems.hex_be.hex_69.Thm_GlobalTheory_GridJoin_ColIt_isVacVec_of_isVac
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_72.hex_4e.Thm_GlobalTheory_CompactHowe_LastStep_compAt_atTau
import Theorems.hex_ae.hex_d3.Thm_GlobalTheory_CompactHowe_LastStep_compAt_one
import Theorems.hex_63.hex_e6.Thm_GlobalTheory_CompactHowe_LastStep_inFr_mem
import Theorems.hex_d9.hex_f1.Thm_GlobalTheory_CompactHowe_LastStep_map_update
import Theorems.hex_1f.hex_60.Thm_GlobalTheory_CompactHowe_LastStep_totalDegree_polAct
import Theorems.hex_e1.hex_65.Thm_GlobalTheory_CompactHowe_LastStep_update_mem
import Theorems.hex_59.hex_97.Thm_GlobalTheory_CompactIntertwiner_one_mem_UH
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_97.hex_0e.Thm_GlobalTheory_FinWeil_IsHeis_swap
import Theorems.hex_08.hex_90.Thm_GlobalTheory_Grid_WRep_swap_apply
import Theorems.hex_b7.hex_37.Thm_GlobalTheory_Grid_parP_m
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_f8.hex_b8.Thm_GlobalTheory_Mem_Lift_IsKerSys_swap
import Theorems.hex_14.hex_5b.Thm_GlobalTheory_PointAtPlaceHom_atTau_mem
import Theorems.hex_c7.hex_03.Thm_GlobalTheory_PointAtPlaceHom_one_mem_UH
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_c4.hex_21.Thm_GlobalTheory_SignedHC_HePair_swap
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_0c.hex_3e.Thm_GlobalTheory_T_allPositive_model_finiteDimensional_compactType
import Theorems.hex_d5.hex_b6.Thm_GlobalTheory_T_exists_equivariant_piTensor_polynomialBilinear
import Theorems.hex_42.hex_42.Thm_GlobalTheory_T_exists_howeDuality_intertwiner_unitaryPair_local
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_T_fockVectorsOfThetaDatum_injective
import Theorems.hex_6a.hex_87.Thm_GlobalTheory_T_gridRowRealParameter_succ_allPlus_lowestWeights
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_17.hex_6e.Thm_GlobalTheory_WeilVacMove_compAt_one
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
import Theorems.hex_1d.hex_8b.Thm_P2M_GlobalTheory_CompactHowe_LastStep_map_one__f1c0abeede7c
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.ChiGrid GlobalTheory.GridJoin
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chain GlobalTheory.CompactHowe
noncomputable section
open GlobalTheory GlobalTheory.GridJoin GlobalTheory.GridJoin.ColIt
open GlobalTheory.CompactHowe.LastStep
namespace GlobalTheory.GridJoin.ColIt
theorem _root_.solution : ∀ {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {sc : GlobalTheory.ChiGrid.Consts}, GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.HarishChandraModules → HostHyp D → ∀ {F : Face D A}, GlobalTheory.Hk3.Core R F → sc.cGap = 1 → ∀ {G' : GlobalTheory.ChiGrid.GridData R.toLevCh sc} (W : G'.Weil), W.Over R → ∀ G : GlobalTheory.Grid.GridPre R, G.IsSpaces → G.IsChars → SpAgree G W → (∀ i, i < D.R.m → ∀ κ : G'.CosAt i, IsThetaAt W.ψ (symplO _ _) (heisO W.ψ _ _) G.idem (latO (G'.pS (.chi i 0)) (G'.pT (.chi i 0)) (G'.latS (.chi i 0) : Set _) (G'.latT (.chi i 0) : Set _) fun _ => True) 1 (W.vac i) (cosInd G.idem κ) (W.cosVec i κ)) → ∀ j, j < D.R.m → ∀ (ω : T → GlobalTheory.Grid.WRep (G.Xp j).V (G.nX j).V) (f : WO (G.Xp j).V (G.nX j).V → ℂ), (∀ t, GlobalTheory.Grid.IsWeil R.ψ false (G.Xp j).V (G.nX j).V (R.toLevCh.mu t (j + 1)) (R.toLevCh.mu t (j + 1)) (ω t)) → GlobalTheory.Grid.IsVac R.ψ R.θ false (G.Xp j) (G.nX j) f → ∃ It : GlobalTheory.Grid.Pol (G.Xp j) (G.nX j) →ₗ[ℂ] SmT (G.Xp j).M →ₗ[ℂ] SmT (G.nX j).M, ∀ t, GlobalTheory.Grid.IsIntw R.θ (G.nX j).M (G.Xp j).M (ω t).swap (GlobalTheory.Grid.fock R.ψ R.θ false (G.Xp j) (G.nX j) f) It := by
  intro D Γ _ _ Pl0 T A Ks _ _ _ R sc _hDS _hHC _hHost F hC _hgap G' W _hW G hsp _hch _hag _hcos j hj ω f hω hf
  classical
  have hθ : IsInfFam R.θ := hC.models.inf

  have hS : (G.Xp j).V.SigOK ∧ (G.Xp j).S = parXp D j := by
    cases j with
    | zero => exact ⟨(hsp.P _ le_rfl).sigOK, (hsp.P _ le_rfl).par.trans (parP_m D)⟩
    | succ k => exact ⟨(hsp.X k (by omega)).sigOK, (hsp.X k (by omega)).par⟩
  have hT : (G.nX j).V.SigOK ∧ (G.nX j).S = parXp D (j + 1) :=
    ⟨(hsp.X j (by omega)).sigOK, (hsp.X j (by omega)).par⟩
  have en : ∀ τ, IsEnum (parXp D j τ) ((G.Xp j).M.lam τ) ((G.Xp j).M.ε τ) := fun τ => hS.2 ▸ (G.Xp j).M.enum τ
  have en' : ∀ τ, IsEnum (parXp D (j + 1) τ) ((G.nX j).M.lam τ) ((G.nX j).M.ε τ) := fun τ => hT.2 ▸ (G.nX j).M.enum τ
  have hp := fun τ => GlobalTheory.T.gridRowRealParameter_succ_allPlus_lowestWeights D j hj τ (G.Xp j).V.rank (G.nX j).V.rank _ _ _ _ (en τ) (en' τ)
  have hε := fun τ => (hp τ).1
  have hε' := fun τ => (hp τ).2.1
  choose x₁ x₃ h1 h3 hn ν n1 n2 n3 n4 using fun τ => (hp τ).2.2
  have m := fun τ => GlobalTheory.T.allPositive_model_finiteDimensional_compactType D (G.Xp j).V _ (G.Xp j).M τ (hε τ)
  have m' := fun τ => GlobalTheory.T.allPositive_model_finiteDimensional_compactType D (G.nX j).V _ (G.nX j).M τ (hε' τ)
  have hl := fun τ =>
    haveI := (m τ).1
    haveI := (m' τ).1
    GlobalTheory.T.exists_howeDuality_intertwiner_unitaryPair_local (G.nX j).V.rank (G.Xp j).V.rank (hn τ) (ν τ) (x₁ τ) (x₃ τ) _ _ ((G.Xp j).M.H τ) ((G.Xp j).M.σ τ) ((G.nX j).M.H τ) ((G.nX j).M.σ τ)
      (n1 τ) (n2 τ) (n3 τ) (n4 τ) (m τ).2.2.1 (m τ).2.2.2 (m' τ).2.2.1 (m' τ).2.2.2
  choose I I0 hI using hl
  obtain ⟨J, J0, hJ⟩ := GlobalTheory.T.exists_equivariant_piTensor_polynomialBilinear D.what₂.Tau (G.nX j).V.rank (G.Xp j).V.rank (G.Xp j).M.H (G.nX j).M.H I I0
  have key : ∀ (g : D.what₂.Tau → Matrix (Fin (G.Xp j).V.rank) (Fin (G.Xp j).V.rank) ℂ)
      (h : D.what₂.Tau → Matrix (Fin (G.nX j).V.rank) (Fin (G.nX j).V.rank) ℂ),
      (∀ τ, g τ ∈ Formalism.QuantumDeterminants.UH (gramAt D (G.Xp j).V τ)) → (∀ τ, h τ ∈ Formalism.QuantumDeterminants.UH (gramAt D (G.nX j).V τ)) → ∀ φ x,
      J (polAct (G.Xp j).M (G.nX j).M x₁ x₃ g h φ) (PiTensorProduct.map (fun τ => ((G.Xp j).M.σ τ (inFr (G.Xp j).M τ (g τ)) : (G.Xp j).M.H τ →ₗ[ℂ] (G.Xp j).M.H τ)) x) =
        PiTensorProduct.map (fun τ => ((G.nX j).M.σ τ (inFr (G.nX j).M τ (h τ)) : (G.nX j).M.H τ →ₗ[ℂ] (G.nX j).M.H τ)) (J φ x) := fun g h hg hh =>
    hJ _ _ _ _ _ fun τ P v => hI τ _ (hε' τ ▸ inFr_mem (G.nX j).M τ (hh τ)) _ (hε τ ▸ inFr_mem (G.Xp j).M τ (hg τ)) P v
  obtain ⟨It, hIt⟩ := exists_isIntw (Xs := WO (G.Xp j).V (G.nX j).V) R.θ (G.nX j).M (G.Xp j).M J
    (fun τ g => polAct (G.Xp j).M (G.nX j).M x₁ x₃ (fun _ => 1) (Function.update (fun _ => 1) τ g))
    (fun τ h => polAct (G.Xp j).M (G.nX j).M x₁ x₃ (Function.update (fun _ => 1) τ h) fun _ => 1) hθ
    (fun τ => ⟨(m' τ).1, (m' τ).2.1⟩) (fun τ => ⟨(m τ).1, (m τ).2.1⟩) J0
    (fun _ _ _ => totalDegree_polAct _ _ _ _ _ _ _) (fun _ _ _ => totalDegree_polAct _ _ _ _ _ _ _)
    (fun τ g hg φ x => by
      have := key (fun _ => 1) _ (fun _ => GlobalTheory.PointAtPlaceHom.one_mem_UH _) (update_mem τ hg) φ x
      rwa [map_update, GlobalTheory.CompactHowe.LastStep.map_one'] at this)
    (fun τ h hh φ x => by
      have := key _ (fun _ => 1) (update_mem τ hh) (fun _ => GlobalTheory.PointAtPlaceHom.one_mem_UH _) φ x
      rwa [map_update, GlobalTheory.CompactHowe.LastStep.map_one'] at this)
  have hvv := isVacVec_of_isVac hf
  have hstd : IsStdChar D R.ψ (-1) := hf.1
  have hinj := GlobalTheory.T.fockVectorsOfThetaDatum_injective D (G.Xp j).V (G.nX j).V _ _ R.ψ R.θ (G.Xp j).M (G.nX j).M f hstd hθ hvv
  have hmu := fun t τ => hasInfExp_mu R.toLevCh hC.lev t ⟨j, hj⟩ τ
  refine ⟨It, fun t => hIt ((ω t).swap) (GlobalTheory.Grid.fock R.ψ R.θ false (G.Xp j) (G.nX j) f) hinj (fun τ g hg φ => ?_) fun τ h hh φ => ?_⟩
  · rw [WRep.swap_apply]
    have := om_ptOf_exp hθ hS.1 hT.1 (G.Xp j).M (G.nX j).M hε hε' _ _ x₁ x₃ h1 h3 (hω t) (hmu t) (hmu t) hvv.theta hvv.vac
      (one_mem _) (GlobalTheory.PointAtPlaceHom.atTau_mem (θ := R.θ) (G.nX j).V τ g) φ
    rwa [compAt_atTau hθ τ hg, compAt_one] at this
  · rw [WRep.swap_apply]
    have := om_ptOf_exp hθ hS.1 hT.1 (G.Xp j).M (G.nX j).M hε hε' _ _ x₁ x₃ h1 h3 (hω t) (hmu t) (hmu t) hvv.theta hvv.vac
      (GlobalTheory.PointAtPlaceHom.atTau_mem (θ := R.θ) (G.Xp j).V τ h) (one_mem _) φ
    rwa [compAt_atTau hθ τ hh, compAt_one] at this
end GlobalTheory.GridJoin.ColIt
