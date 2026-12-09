-- Prove2me | solution 1 for GlobalTheory.SecondBaseChar.homLat_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T17:39:26.604113+00:00
-- url     : https://prove2.me/submissions/95d80e0a-da3c-4d50-babe-15f2102e8434

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_b0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartTraceCharacterIdempotentInverseDiffere
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSumAuxiliaryPlaces
import Definitions.hex_9d.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselSecondBasePointCharacterTrivialDepthLattic
import Theorems.hex_22.hex_2d.Thm_GlobalTheory_SecondBaseChar_col_mem
import Theorems.hex_62.hex_16.Thm_GlobalTheory_SecondBaseChar_coef_mem
import Theorems.hex_0a.hex_c9.Thm_GlobalTheory_SecondBaseChar_qX_apply
import Theorems.hex_8a.hex_a7.Thm_GlobalTheory_SecondBaseChar_mem_of_forall_mul
import Theorems.hex_65.hex_b4.Thm_GlobalTheory_SecondBaseChar_st_ne
import Theorems.hex_ab.hex_5f.Thm_GlobalTheory_SecondBaseChar_z_eq
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_f6.hex_f7.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_core
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_a9.hex_99.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_core
import Theorems.hex_77.hex_c8.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_core
import Theorems.hex_b8.hex_1d.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_core
import Theorems.hex_69.hex_eb.Thm_Formalism_FourierDecayAlt_P_Fr5_core
import Theorems.hex_93.hex_71.Thm_Formalism_FourierDecayAlt_P_G9_core
import Theorems.hex_34.hex_9c.Thm_Formalism_FourierDecayAlt_P_HenselRootsBounded_core
import Theorems.hex_3c.hex_85.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_B_core
import Theorems.hex_b0.hex_33.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_core
import Theorems.hex_75.hex_56.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_Adic_core
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1b.hex_00.Thm_Formalism_FourierDecayAlt_P_NthRootMeasurability_core
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ef.hex_91.Thm_Formalism_FourierDecayAlt_P_ScalarCastIdentities_core
import Theorems.hex_1c.hex_c0.Thm_Formalism_FourierDecayAlt_P_StrictBoxOrder_core
import Theorems.hex_67.hex_27.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_core
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_75.hex_0b.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Branch_core
import Theorems.hex_63.hex_81.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_HStrip_rev
import Theorems.hex_f5.hex_cd.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_rev
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_4c.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_core
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_4f.hex_8d.Thm_Formalism_NormUnitaryCountingLemmas_Final_n1
import Theorems.hex_f6.hex_cd.Thm_Formalism_NormUnitaryCountingLemmas_H1OnPoints_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core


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
noncomputable section
open GlobalTheory GlobalTheory.SecondBaseChar
open GlobalTheory.StdFrames (cpt)
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
namespace GlobalTheory.SecondBaseChar
theorem _root_.solution {F : Asc.Frames G} (hF : Std F) (ρ : ℕ) (h : 2 * ρ + 2 ≤ D.R.m) (i : Fin ρ) (hi : i.1 + 1 = ρ) :
    homLat (G.Λ (.grid (2 * ρ + 1 + 1) 0)) (G.Λ (.grid (2 * ρ + 1) 0)) ≤
      coefLat ((F.dJ ρ h).qX i) ((F.dB ρ h).i₀ *ᵥ vecB (F.oB ρ h) (F.ζ (ρ + 1)))
        (FractionalIdeal.spanSingleton (𝓞 D.host.E)⁰ D.host.xi0 * G.pl.stAbar sc) := by
  intro x hx
  obtain ⟨n1, n2⟩ := st_ne (sc := sc) G.pl
  have lS : G.Λ (.grid (2 * ρ + 1 + 1) 0) = _ := G.sp.colLat (2 * ρ + 2) (by omega) h
  have lT : G.Λ (.grid (2 * ρ + 1) 0) = _ := G.sp.colLat (2 * ρ + 1) (by omega) (by omega)
  set dS := G.colDec (2 * ρ + 2) (by omega) h with hdS
  set dT := G.colDec (2 * ρ + 1) (by omega) (by omega) with hdT
  let pS : Fin (2 * ρ + 2 - 1) := ⟨ρ, by omega⟩
  let pT : Fin (2 * ρ + 1 - 1) := ⟨i.1, by omega⟩
  have hrev : pT.rev ≠ pT := fun e => by
    have := congrArg Fin.val e
    rw [Fin.val_rev] at this
    change 2 * ρ + 1 - 1 - (i.1 + 1) = i.1 at this
    omega
  have hc := mem_of_forall_mul (I := stairId (G.pl.stA sc) (G.pl.stAbar sc) _ pS)
    (J := stairId (G.pl.stA sc) (G.pl.stAbar sc) _ pT)
    (x := ((dT.aᴴ * (G.V (.grid (2 * ρ + 1) 0)).gram) *ᵥ (x *ᵥ fun k => dS.a k pS)) pT.rev)
    (mul_ne_zero (pow_ne_zero _ n1) (inv_ne_zero (pow_ne_zero _ n2))) fun β hβ => by
      have h1 := hx _ (lS ▸ col_mem dS (G.Λ (.core (2 * ρ + 2))) _ pS hβ)
      rw [lT] at h1
      have h2 := coef_mem dT _ _ pT hrev h1
      rwa [mulVec_smul, mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm β] at h2
  have e : stairId (G.pl.stA sc) (G.pl.stAbar sc) _ pT * (stairId (G.pl.stA sc) (G.pl.stAbar sc) _ pS)⁻¹ =
      G.pl.stAbar sc := by
    have e1 : 2 * ρ + 1 - 1 - pT.1 = ρ + 1 := by change 2 * ρ + 1 - 1 - i.1 = _; omega
    have e2 : 2 * ρ + 2 - 1 - pS.1 = ρ + 1 := by change 2 * ρ + 2 - 1 - ρ = _; omega
    have e3 : pT.1 + 1 = ρ := hi
    have e4 : pS.1 + 1 = ρ + 1 := rfl
    unfold stairId
    rw [e1, e2, e3, e4, pow_succ (G.pl.stAbar sc)]
    field_simp
  rw [e, ← qX_apply dT (F.dJ ρ h) (hF.hJ ρ h) i pT rfl, hi] at hc
  have h3 := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 D.host.E)⁰ D.host.xi0) hc
  change ((F.dJ ρ h).qX *ᵥ (x *ᵥ _)) i ∈ (_ : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E)
  rw [z_eq hF ρ h, mulVec_smul, mulVec_smul, Pi.smul_apply, smul_eq_mul, pow_succ', mul_assoc, neg_mul]
  exact Submodule.neg_mem _ h3
end GlobalTheory.SecondBaseChar
