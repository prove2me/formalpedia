-- Prove2me | solution 1 for GlobalTheory.CharXFB.OffPl.psi_pair_trivial_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:14:35.350196+00:00
-- url     : https://prove2.me/submissions/c4a3c88b-d622-47c7-b292-9a9a49c3cfc6

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_b0.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MxAtOfMemDepLat
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_1c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealCompletionPropertiesAtPlace
import Definitions.hex_1a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodIdealZpowCompletionAdeleConjIff
import Definitions.hex_ad.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LineVectorPairingMemInverseIdealCompletion
import Definitions.hex_66.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMulInvIff
import Definitions.hex_df.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModulusIdealOffS0Trivial
import Definitions.hex_4f.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PsiEOffS0ColumnPair
import Theorems.hex_de.hex_10.Thm_GlobalTheory_CharXFB_OffPl_scaled_auxiliary_vector_mem_lattice_completion
import Theorems.hex_97.hex_2d.Thm_GlobalTheory_CharXFB_OffPl_pair_mem_idV
import Theorems.hex_c8.hex_58.Thm_GlobalTheory_CharXFB_OffPl_conjFI_stA
import Theorems.hex_bf.hex_93.Thm_GlobalTheory_CharXFB_OffPl_conjFI_stAbar
import Theorems.hex_15.hex_5e.Thm_GlobalTheory_CharXFB_OffPl_conjFI_modulBar
import Theorems.hex_61.hex_6a.Thm_GlobalTheory_CharXFB_OffPl_idV_modulBar_eq_one
import Theorems.hex_0d.hex_fd.Thm_GlobalTheory_CharXFB_OffPl_stair_prod
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_6a.hex_ff.Thm_Formalism_FourierDecayAlt_P_B2x2_map_ne_zero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_63.hex_81.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_HStrip_rev
import Theorems.hex_f5.hex_cd.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_rev
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_96.hex_ea.Thm_Formalism_L2_Pj_cmHost_imaginaryGenerator_ne_zero
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_93.hex_15.Thm_GlobalTheory_AdIsom_idem_mul_self
import Theorems.hex_9d.hex_89.Thm_GlobalTheory_ChiGrid_GridData_isV
import Theorems.hex_d5.hex_c0.Thm_GlobalTheory_ChiGrid_Places_modul_ne_bot
import Theorems.hex_91.hex_6a.Thm_GlobalTheory_ChiGrid_StairConj_conj_AA_and_stA
import Theorems.hex_91.hex_d3.Thm_GlobalTheory_ChiGrid_isSelfDualC_neg
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_62.hex_e1.Thm_GlobalTheory_FinPlLoc_idem_mem_intAt
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_1c.hex_86.Thm_GlobalTheory_SeeSaw_conjFI_AA
import Theorems.hex_dd.hex_42.Thm_GlobalTheory_SeeSaw_idV_props
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold
import Theorems.hex_d6.hex_18.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_idem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory.CharXFB
noncomputable section
open GlobalTheory GlobalTheory.CharXFB GlobalTheory.CharXFB.OffPl
open GlobalTheory.SeeSaw (idV FI conjFI)
namespace GlobalTheory.CharXFB.OffPl
theorem _root_.solution : All fun {D} _ _ {sc} {G} W _ => ∀ σ (h : 2 * (σ + 1) + 2 ≤ D.R.m) (h' : 2 * σ + 2 ≤ D.R.m) (u : WO (G.V (.grid (2 * σ + 2 + 1) 0)) (G.V (.grid (2 * σ + 2) 0))), u ∈ latRow G (2 * σ + 2) → ∀ (p : Fin (σ + 1)) (v : GlobalTheory.FinPl.Pl D), v ∉ G.pl.S0 → psiE W.ψ (GlobalTheory.FinPlLoc.idem D (· = v) * (incA D D.host.xi0 * hA _ (ratV fun k => (G.colDec (2 * σ + 2) (by omega) h').a k (Fin.castLE (by omega) p)) (u *ᵥ ratV fun k => (G.colDec (2 * (σ + 1) + 1) (by omega) (by omega)).a k (Fin.castLE (by omega) p : Fin (2 * (σ + 1) + 1 - 1)).rev))) = 1 := by
  intro D _ T L μ _ sc G W _ _ σ h h' u hu p v hv
  obtain ⟨h1, h2, h3, -, h5, -, -⟩ := GlobalTheory.SeeSaw.idV_props D W.ψ W.ψ_std v
  have hA0 : G.pl.stA sc ≠ 0 := ((GlobalTheory.ChiGrid.StairConj.conj_AA_and_stA D).2 T L G.pl sc).1
  have hB0 : G.pl.stAbar sc ≠ 0 := by rw [← conjFI_stA]; exact (map_ne_zero _).2 hA0
  have hAA : (D.host.AA : FI D) ≠ 0 := (GlobalTheory.ChiGrid.StairConj.conj_AA_and_stA D).1.1
  have hAb : (D.host.AAbar : FI D) ≠ 0 := by
    rw [← GlobalTheory.SeeSaw.conjFI_AA]; exact (map_ne_zero (conjFI D)).2 hAA
  have hT1 : 1 ≤ 2 * σ + 2 := by omega
  have hS1 : 1 ≤ 2 * (σ + 1) + 1 := by omega
  have hS2 : 2 * (σ + 1) + 1 ≤ D.R.m := by omega
  have sdT : IsSelfDualC (G.V (.grid (2 * σ + 2) 0)) (G.Λ (.grid (2 * σ + 2) 0)) :=
    (G.isV (X := .grid (2 * σ + 2) 0) ⟨h', Nat.zero_le _⟩ (fun j hj => by injection hj with e; omega)).sd
  have sdS : IsSelfDualC (negSp (G.V (.grid (2 * (σ + 1) + 1) 0))) (G.Λ (.grid (2 * (σ + 1) + 1) 0)) :=
    isSelfDualC_neg (G.isV (X := .grid (2 * (σ + 1) + 1) 0) ⟨hS2, Nat.zero_le _⟩
      (fun j hj => by injection hj with e; omega)).sd
  have hyS : ∀ t ∈ idV (stairId (G.pl.stA sc) (G.pl.stAbar sc) (2 * (σ + 1) + 1 - 1)
      (Fin.castLE (by omega) p : Fin (2 * (σ + 1) + 1 - 1)).rev) v,
      t • ratV (fun k => (G.colDec (2 * (σ + 1) + 1) hS1 hS2).a k (Fin.castLE (by omega) p : Fin (2 * (σ + 1) + 1 - 1)).rev)
        ∈ latV (negSp (G.V (.grid (2 * (σ + 1) + 1) 0))) (G.Λ (.grid (2 * (σ + 1) + 1) 0)) (· = v) := by
    intro t ht
    have := scaled_auxiliary_vector_mem_lattice_completion (G.colDec _ hS1 hS2) (G.sp.P _).lat _ _ v ht
    rw [← G.sp.colLat _ hS1 hS2] at this
    exact this
  have hyT : ∀ r ∈ idV (stairId (G.pl.stA sc) (G.pl.stAbar sc) (2 * σ + 2 - 1)
      (Fin.castLE (by omega) p : Fin (2 * σ + 2 - 1))) v,
      r • ratV (fun k => (G.colDec (2 * σ + 2) hT1 h').a k (Fin.castLE (by omega) p : Fin (2 * σ + 2 - 1)))
        ∈ latV (G.V (.grid (2 * σ + 2) 0)) (G.Λ (.grid (2 * σ + 2) 0)) (· = v) := by
    intro r hr
    have := scaled_auxiliary_vector_mem_lattice_completion (G.colDec _ hT1 h') (G.sp.P _).lat _ _ v hr
    rw [← G.sp.colLat _ hT1 h'] at this
    exact this
  have hbS : stairId (G.pl.stA sc) (G.pl.stAbar sc) (2 * (σ + 1) + 1 - 1)
      (Fin.castLE (by omega) p : Fin (2 * (σ + 1) + 1 - 1)).rev ≠ 0 := by
    unfold stairId; exact mul_ne_zero (pow_ne_zero _ hA0) (inv_ne_zero (pow_ne_zero _ hB0))
  have hbT : stairId (G.pl.stA sc) (G.pl.stAbar sc) (2 * σ + 2 - 1) (Fin.castLE (by omega) p : Fin (2 * σ + 2 - 1)) ≠ 0 := by
    unfold stairId; exact mul_ne_zero (pow_ne_zero _ hA0) (inv_ne_zero (pow_ne_zero _ hB0))
  have hX := pair_mem_idV W.ψ W.ψ_std sdS sdT hu.1 hbS hbT hyS hyT
  rw [stair_prod hA0 hB0 (conjFI_stA G.pl sc) (conjFI_stAbar G.pl sc)] at hX

  set X := GlobalTheory.FinPlLoc.idem D (· = v) * hA (G.V (.grid (2 * σ + 2) 0))
    (ratV fun k => (G.colDec (2 * σ + 2) hT1 h').a k (Fin.castLE (by omega) p : Fin (2 * σ + 2 - 1)))
    (u *ᵥ ratV fun k => (G.colDec (2 * (σ + 1) + 1) hS1 hS2).a k
      (Fin.castLE (by omega) p : Fin (2 * (σ + 1) + 1 - 1)).rev) with hXdef
  have hXI : X ∈ idAt D (· = v) := Ideal.mul_mem_right _ _ (GlobalTheory.FinPlLoc.idem_mem_idAt _)
  have hmB : ((G.pl.modulBar sc : Ideal (𝓞 D.host.E)) : FI D) ≠ 0 := by
    intro h0
    have := conjFI_modulBar G.pl sc
    rw [h0, map_zero] at this
    exact (FractionalIdeal.coeIdeal_eq_zero.not.2 (G.pl.modul_ne_bot sc)) this.symm
  have hX2 : X ∈ idV ((D.host.AA : FI D) * D.host.AAbar) v := by
    have e : (D.host.AAbar : FI D) * G.pl.stA sc =
        (D.host.AA * D.host.AAbar) * ((G.pl.modulBar sc : Ideal (𝓞 D.host.E)) : FI D)⁻¹ := by
      rw [GlobalTheory.ChiGrid.Places.stA]; ring
    rw [e] at hX
    have hall := (h2 _ _ hmB (mul_ne_zero hAA hAb) X hXI).2 hX
    have := (h2 1 _ one_ne_zero (mul_ne_zero hAA hAb) X hXI).1 fun a ha =>
      hall a ((idV_modulBar_eq_one G.pl sc hv a).2 ha)
    rwa [inv_one, mul_one] at this

  have hξ : D.host.xi0 ≠ 0 := GlobalTheory.ChiGrid.cmHost_imaginaryGenerator_ne_zero
  have hsI : GlobalTheory.FinPlLoc.idem D (· = v) * (incA D D.host.xi0 * hA (G.V (.grid (2 * σ + 2) 0))
      (ratV fun k => (G.colDec (2 * σ + 2) hT1 h').a k (Fin.castLE (by omega) p : Fin (2 * σ + 2 - 1)))
      (u *ᵥ ratV fun k => (G.colDec (2 * (σ + 1) + 1) hS1 hS2).a k
        (Fin.castLE (by omega) p : Fin (2 * (σ + 1) + 1 - 1)).rev)) ∈ idAt D (· = v) :=
    Ideal.mul_mem_right _ _ (GlobalTheory.FinPlLoc.idem_mem_idAt _)
  have hdI : GlobalTheory.FinPlLoc.idem D (· = v) * (incA D D.host.xi0 * hA (G.V (.grid (2 * σ + 2) 0))
      (ratV fun k => (G.colDec (2 * σ + 2) hT1 h').a k (Fin.castLE (by omega) p : Fin (2 * σ + 2 - 1)))
      (u *ᵥ ratV fun k => (G.colDec (2 * (σ + 1) + 1) hS1 hS2).a k
        (Fin.castLE (by omega) p : Fin (2 * (σ + 1) + 1 - 1)).rev)) ∈ idV (GlobalTheory.SeeSaw.dI D) v := by
    rw [GlobalTheory.SeeSaw.dI, mul_assoc]
    refine (h3 _ _ hξ _).2 ⟨?_, hsI⟩
    have e : incA D D.host.xi0⁻¹ * (GlobalTheory.FinPlLoc.idem D (· = v) * (incA D D.host.xi0 * hA (G.V (.grid (2 * σ + 2) 0))
      (ratV fun k => (G.colDec (2 * σ + 2) hT1 h').a k (Fin.castLE (by omega) p : Fin (2 * σ + 2 - 1)))
      (u *ᵥ ratV fun k => (G.colDec (2 * (σ + 1) + 1) hS1 hS2).a k
        (Fin.castLE (by omega) p : Fin (2 * (σ + 1) + 1 - 1)).rev))) = X := by
      rw [hXdef]
      calc _ = incA D (D.host.xi0⁻¹ * D.host.xi0) * X := by rw [hXdef, map_mul]; ring
        _ = X := by rw [inv_mul_cancel₀ hξ, map_one, one_mul]
    rw [e]; exact hX2
  have := (h5 _ hsI).1 hdI _ (GlobalTheory.FinPlLoc.idem_mem_intAt _)
  rwa [mul_comm, ← mul_assoc, GlobalTheory.FinPlLoc.idem_mul_self] at this
end GlobalTheory.CharXFB.OffPl
