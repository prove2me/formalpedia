-- Prove2me | solution 1 for GlobalTheory.GalLoc.triple_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T23:15:10.555524+00:00
-- url     : https://prove2.me/submissions/c459291a-80b1-4fd6-b775-4b07e19b7bbe

import Mathlib
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenLocOfCenReal
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoreEq
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_4a.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroWild_bcd00ddcccd6dbbf
import Definitions.hex_37.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroSupport_dfb73a3cc2ec71f1
import Definitions.hex_9d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGlobalAboveL
import Definitions.hex_63.hex_70.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsEmptyOfNotAll
import Definitions.hex_dc.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallySizesCongruencesHostFactsColumnChoicesStatement
import Definitions.hex_6d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FcLargeOfSup
import Definitions.hex_b0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideEigenExportStatement
import Definitions.hex_f6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistSecondStepKeptWithLocalisationsStatement
import Definitions.hex_b3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisHodgeOfCuspidalStatement
import Definitions.hex_a4.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualCompatibleRowsStatement
import Definitions.hex_9f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodPartEigensystemIsTripleEigensystemStatement
import Definitions.hex_47.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableGoodFormsMeetGenericTypeStatement
import Definitions.hex_8e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedPlaceLocalIndexStatement
import Definitions.hex_e9.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodCuspidalParameterLocalSideStatement
import Definitions.hex_54.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AuxiliaryPrimeNeTypePrime
import Definitions.hex_c6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepsOfCgTrue
import Definitions.hex_8b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AtMemAnd
import Definitions.hex_b8.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EigenOccurrenceWithLocalDataStatement
import Definitions.hex_9b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientFieldValuationFactsStatement
import Definitions.hex_4a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowParameterOfLocalLanglandsStatement
import Definitions.hex_7a.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CommutantFullOfLocalLanglandsStatement
import Definitions.hex_e3.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisSide
import Theorems.hex_7e.hex_27.Thm_GlobalTheory_GalLoc_triple_withLoc
import Theorems.hex_c9.hex_64.Thm_Formalism_DivisionValues_exponent_index_lattice_hstar
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_ab.hex_0f.Thm_Formalism_FourierDecayAlt_P_NFx3_ks
import Theorems.hex_f3.hex_f9.Thm_Formalism_FourierDecayAlt_P_Ux11_Norming_eq
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_fa.hex_66.Thm_Formalism_L2_G_Cmp_ValRat_all
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_05.hex_76.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_SZ_rp
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_b4.hex_24.Thm_GlobalTheory_Dict_ZGeo_roots
import Theorems.hex_a5.hex_46.Thm_GlobalTheory_Ex_AbPartIso_Carries_eq
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_da.hex_a8.Thm_GlobalTheory_Fc_Row0_row
import Theorems.hex_09.hex_35.Thm_GlobalTheory_Fc_RowE_row
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_3c.hex_cd.Thm_GlobalTheory_GalLoc_atMem_and
import Theorems.hex_08.hex_fb.Thm_GlobalTheory_GalLoc_atMem_imp
import Theorems.hex_bf.hex_8e.Thm_GlobalTheory_HeightCounting_Up_LocEx_atMem_imp
import Theorems.hex_0d.hex_d2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BalancedHermitianSpace_IsBalancedSpace_eq
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_c8.hex_9b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RationalHeckeScalars_RationalHeckeAt_row
import Theorems.hex_6c.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitPlaceUnitaryEvaluation_SplitRepresentatives_cm
import Theorems.hex_67.hex_b3.Thm_GlobalTheory_NRows_Inputs_ser
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_04.hex_4c.Thm_GlobalTheory_RepsObj_row
import Theorems.hex_6e.hex_d5.Thm_GlobalTheory_SeriesTie_HeckeTie_eq
import Theorems.hex_58.hex_24.Thm_GlobalTheory_ShFam_Amb_cm
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_1f.hex_92.Thm_GlobalTheory_T_residual_compatible_rows
import Theorems.hex_94.hex_61.Thm_GlobalTheory_ThetaInversion_chi
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_c0.hex_f4.Thm_GlobalTheory_UT_PrimPull_CoefPull_off
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_09.hex_c9.Thm_GlobalTheory_ZH_ClosedImm_Alone_eq
import Theorems.hex_e3.hex_4d.Thm_GlobalTheory_ZH_FibTorus_OnlyShort_eq
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ea.hex_69.Thm_NFOne_nf
import Theorems.hex_39.hex_94.Thm_P2M_Formalism_DivisionValues_ReductionFirst_InS_star__e6df83696a45
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d8.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_FD_PackingSeparation_pack
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_89.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_cg
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.TypeRec.factG
open GlobalTheory GlobalTheory.GalLoc
set_option maxHeartbeats 4000000
namespace GlobalTheory.GalLoc
theorem _root_.solution (hP : PrN) (hS : SerN) (hL : GlobalTheory.Published.LocalLanglandsGL)
    (hE : AtMem hL fun _ _ _ _ w Z _ _ t nch n c => ∃ Sb : Finset (PlE c.a.nt.D.host), (∀ i, Sb ⊆ (withLoc c.a.nt.L).ntw.S0 i) ∧ (∀ Rw : RowSide (withLoc c.a.nt.L), HEq Rw.locR c.a.nt.A.row.locR → GlobalTheory.TwInputs.EigTrue (withLoc c.a.nt.L) (cfL c.a.nt.L c.a.nt.cf) Rw Sb c.a.nt.eig) ∧ GlobalTheory.TwInputs.EigOcc (withLoc c.a.nt.L) ({ c.a.nt.S with } : RatDat (withLoc c.a.nt.L).ntw) c.a.nt.θ c.a.nt.hL Sb c.a.nt.eig)
    (hF : AtMem hL fun _ _ _ _ w Z _ _ t nch n c => ValLL0 (w.D Z) (TC.cf w.I w.l Z) ∧ (∀ (k : Fin 2) (z : ℂ), z ^ ((w.D Z).host.g k * ((w.D Z).host.g k - 1)) = 1 → z ∈ (embLL0 (w.D Z)).fieldRange) ∧ (∀ x : (w.D Z).LL0, star (x : (w.D Z).what₂.LL) ∈ (w.D Z).LL0))
    (hR : AtMem hL fun _ _ _ _ w Z _ _ t nch n c => ∀ Rw : RowSide (w.D Z), HEq Rw.locR c.a.nt.A.row.locR → GlobalTheory.TwInputs.RowParam (w.D Z) Rw)
    (hC : AtMem hL fun _ _ _ _ w Z _ _ t nch n c => GlobalTheory.TwInputs.CommAll (w.D Z) ∧ GlobalTheory.TwInputs.FullAll (w.D Z)) :
    AtMem hL fun _ _ _ _ w Z _ _ t nch n c => GlobalTheory.Triple.IsTriple (w.D Z) := by
  have hT := GlobalTheory.T.residual_compatible_rows hP hL
  refine atMem_imp (atMem_and hE (atMem_and hF (atMem_and hR (atMem_and hC hT)))) ?_
  intro K B f T w Z Wt p0 t nch n xd c hN H
  obtain ⟨⟨Sb, hSb, eT, eO⟩, ⟨val, roots, hstar⟩, rp, ⟨cm, fa⟩, rt⟩ := H
  obtain ⟨e⟩ := hN
  have eq := c.a.nt.eq
  have pk := c.a.nt.pack
  let L := c.a.nt.L

  have hψ : ∃ ψ : (withLoc L).nd.Loc → NC.HC (withLoc L).host.E,
      ∀ a, NC.ReadC (withLoc L).nd.plOm.1 ((withLoc L).ntw.psiL a) (NC.iotaC (withLoc L) a) (ψ a) 0 := by
    have h0 : ∃ ψ : (w.D Z).nd.Loc → NC.HC (w.D Z).host.E,
        ∀ a, NC.ReadC (w.D Z).nd.plOm.1 ((w.D Z).ntw.psiL a) (NC.iotaC (w.D Z) a) (ψ a) 0 :=
      ⟨c.a.all.chiD.psi, c.a.all.chi.psi⟩
    exact eq ▸ h0
  obtain ⟨ψ, hψ⟩ := hψ
  have cast2 : ∀ P : (D : D7) → CharFrame D → Prop, P (w.D Z) (TC.cf w.I w.l Z) → P (withLoc L) (cfL L c.a.nt.cf) :=
    fun P h => cast (congrArg (fun x : (Σ (D₁ : D7) (c₁ : CharFrame D₁) (C₁ : NChoice D₁), TupTied D₁ c₁ C₁) => P x.1 x.2.1) pk) h
  have chr : Nonempty (CharSide (withLoc L) (cfL L c.a.nt.cf)) :=
    cast2 (fun D cf => Nonempty (CharSide D cf)) ⟨{ c.a.chrN with }⟩
  obtain ⟨chr⟩ := chr
  have val' : ValLL0 (withLoc L) (cfL L c.a.nt.cf) := cast2 (fun D cf => ValLL0 D cf) val
  have roots' : ∀ (k : Fin 2) (z : ℂ), z ^ ((withLoc L).host.g k * ((withLoc L).host.g k - 1)) = 1 →
      z ∈ (embLL0 (withLoc L)).fieldRange := eq ▸ roots
  have star' : ∀ x : (withLoc L).LL0, star (x : (withLoc L).what₂.LL) ∈ (withLoc L).LL0 := eq ▸ hstar
  have grp : Nonempty (GrpSide (withLoc L)) := by
    have g0 : Nonempty (GrpSide (w.D Z)) := by
      let Ty := c.a.all.types
      exact ⟨⟨Ty.tA, Ty.tκ, Ty.teichC_def, Ty.ζ, Ty.ζ_gen, Ty.O, Ty.eSer_def, Ty.kv, Ty.tg_tame, Ty.O_equiv, Ty.O_tw⟩⟩
    exact eq ▸ g0
  obtain ⟨grp⟩ := grp
  have rp' : ∀ Rw : RowSide (withLoc L), HEq Rw.locR c.a.nt.A.row.locR → GlobalTheory.TwInputs.RowParam (withLoc L) Rw := eq ▸ rp
  have rt' : ∀ Rw : RowSide (withLoc L), HEq Rw.locR c.a.nt.A.row.locR → GlobalTheory.EigTie.ResTied (withLoc L) Rw := eq ▸ rt
  have cm' : GlobalTheory.TwInputs.CommAll (withLoc L) := eq ▸ cm
  have fa' : GlobalTheory.TwInputs.FullAll (withLoc L) := eq ▸ fa
  have exT : NExpTied (withLoc L) := eq ▸ c.a.all.exp
  have nf : GlobalTheory.TwInputs.NoFormsOff (withLoc L) := by
    have h0 : GlobalTheory.TwInputs.NoFormsOff (w.D Z) := fun i j hj b => e.ser.off i j b fun h => hj (Finset.mem_Icc.2 h)
    exact eq ▸ h0
  rw [eq]
  exact triple_withLoc hP hL c.a.nt.Bs L ψ hψ Sb hSb c.a.ratIn.ks c.a.nt.A.chiT grp chr val' roots' star' { c.a.nt.A.wdT with } { c.a.nt.cg with }
    eT eO rp' rt' nf exT cm' fa'
end GlobalTheory.GalLoc
