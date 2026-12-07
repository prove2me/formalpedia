-- Prove2me | solution 2 for GlobalTheory.SquareComm.dRho_mem_algF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:21.724717+00:00
-- url     : https://prove2.me/submissions/d6608599-c2f9-4fc1-ac4f-7d15aa13ac19

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_b0.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFockPolynomialOperatorHeisenbergDerivative
import Definitions.hex_0b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockOperatorsDistinctRealPlacesCommuteTheta
import Definitions.hex_77.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlkGLMem
import Definitions.hex_4d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergDerivativeMemFockAlgebraicThetaVectors
import Theorems.hex_52.hex_e1.Thm_GlobalTheory_SquareComm_AlgDeriv_exists_dRho_pure_all
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_AdelicU_IsRestrictedProd_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a1.hex_59.Thm_GlobalTheory_Cont_CoeffAt_add
import Theorems.hex_cf.hex_16.Thm_GlobalTheory_Cont_HolValueAt_add
import Theorems.hex_ea.hex_74.Thm_GlobalTheory_Cont_IsExtAt_add
import Theorems.hex_e2.hex_1d.Thm_GlobalTheory_Cont_ValueAt_add
import Theorems.hex_8a.hex_70.Thm_GlobalTheory_Eis_CosetConv_add
import Theorems.hex_2e.hex_18.Thm_GlobalTheory_Eis_CosetConv_smul
import Theorems.hex_c4.hex_0e.Thm_GlobalTheory_Eis_EisCoeffAt_add
import Theorems.hex_67.hex_ee.Thm_GlobalTheory_Eis_EisValueAt_add
import Theorems.hex_b0.hex_79.Thm_GlobalTheory_Eis_IsEisFamily_add
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_f2.hex_5a.Thm_GlobalTheory_FockIndep_aPlus_theta
import Theorems.hex_33.hex_a2.Thm_GlobalTheory_FockIndep_dRho_add
import Theorems.hex_7f.hex_29.Thm_GlobalTheory_FockIndep_dRho_smul
import Theorems.hex_e9.hex_b7.Thm_GlobalTheory_FockIndep_pure_mem
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_15.hex_f6.Thm_GlobalTheory_Ker_FockAlg_pure_mem
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_62.hex_12.Thm_GlobalTheory_NbVec_IntE_add
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
import Theorems.hex_68.hex_12.Thm_GlobalTheory_Orb_HasOrbInt_smul
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_6c.hex_77.Thm_GlobalTheory_OrientedHeis_theta_add
import Theorems.hex_82.hex_47.Thm_GlobalTheory_OrientedHeis_theta_smul
import Theorems.hex_e1.hex_69.Thm_GlobalTheory_OrientedHeis_theta_zero
import Theorems.hex_0a.hex_b7.Thm_GlobalTheory_Per_IsFact_smul
import Theorems.hex_c2.hex_a2.Thm_GlobalTheory_RealWeil_dRho_add
import Theorems.hex_23.hex_b6.Thm_GlobalTheory_RealWeil_dRho_smul
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_RestrMeas_IsCylProd_smul
import Theorems.hex_6b.hex_8a.Thm_GlobalTheory_RestrMeas_IsHaarProd_smul
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_Size_RapidDecSm_add
import Theorems.hex_fa.hex_91.Thm_GlobalTheory_Size_RapidDecSm_smul
import Theorems.hex_47.hex_c7.Thm_GlobalTheory_Size_dRho_add
import Theorems.hex_3d.hex_6f.Thm_GlobalTheory_Size_dRho_smul
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_4c.hex_1b.Thm_Reformulated_AutPerF_Ainf_theta_smul
import Theorems.hex_4e.hex_96.Thm_Reformulated_AutPerF_BdRPlus_theta_smul
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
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
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
noncomputable section
open GlobalTheory.SquareComm.AlgDeriv
namespace GlobalTheory.SquareComm
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D), IsStdChar D ψ (-1) → IsInfFam θ →
    ∀ (ε : Bool) (S X : HSp D) (A : Fr S) (B : Fr X), ∀ f ∈ algF ψ θ ε A B, ∀ (τ : D.what₂.Tau) (z : Matrix (Fin X.rank) (Fin S.rank) ℂ),
      dRho (heisO ψ (sgn ε S) X) θ τ z f ∈ algF ψ θ ε A B := by
  intro D ψ θ hψ hθ ε S X A B f hf τ z
  have hth : ∀ g ∈ algF ψ θ ε A B, IsThetaFunO ψ (sgn ε S) X g := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f₀, P, hf₀, rfl⟩ := hx
      exact GlobalTheory.FockIndep.pure_mem (A := aPlusAll (heisO ψ (sgn ε S) X) θ
          (fun ρ => cplxO ((frSgn ε A).cart ρ) (B.cart ρ)) A.onb B.onb) (fun _ _ => GlobalTheory.OrientedHeis.theta_add)
        (fun a _ => GlobalTheory.OrientedHeis.theta_smul a) (fun k _ h => GlobalTheory.FockIndep.aPlus_theta hψ hθ k.1 _ _ h) hf₀.1 P
    | zero => exact GlobalTheory.OrientedHeis.theta_zero
    | add x y _ _ hx hy => exact GlobalTheory.OrientedHeis.theta_add hx hy
    | smul a x _ hx => exact GlobalTheory.OrientedHeis.theta_smul a hx
  obtain ⟨L, hL⟩ := exists_dRho_pure_all (S := sgn ε S) (T := X) hψ hθ (frSgn ε A).cart (frSgn ε A).fr (frSgn ε A).ε
    B.cart B.fr B.ε (fun ρ => ⟨(frSgn ε A).fr_unit ρ, (frSgn ε A).fr_gram ρ, rfl⟩)
    (fun ρ => ⟨B.fr_unit ρ, B.fr_gram ρ, rfl⟩) τ z
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f₀, P, hf₀, rfl⟩ := hx
    exact Submodule.subset_span ⟨f₀, L P, hf₀, hL f₀ hf₀.1 (hf₀.2 τ) P⟩
  | zero =>
    have h0 := GlobalTheory.FockIndep.dRho_smul (S := sgn ε S) (T := X) hψ hθ τ z 0 (GlobalTheory.OrientedHeis.theta_zero (ψ := ψ) (S := sgn ε S) (T := X))
    rw [zero_smul, zero_smul] at h0
    rw [h0]
    exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    rw [GlobalTheory.FockIndep.dRho_add (S := sgn ε S) (T := X) hψ hθ τ z (hth x hx) (hth y hy)]
    exact Submodule.add_mem _ ihx ihy
  | smul a x hx ih =>
    rw [GlobalTheory.FockIndep.dRho_smul (S := sgn ε S) (T := X) hψ hθ τ z a (hth x hx)]
    exact Submodule.smul_mem _ a ih
end GlobalTheory.SquareComm
