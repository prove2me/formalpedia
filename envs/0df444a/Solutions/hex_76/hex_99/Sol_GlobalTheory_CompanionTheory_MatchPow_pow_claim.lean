-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MatchPow.pow_claim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:45:46.165836+00:00
-- url     : https://prove2.me/submissions/59c2b6f2-4ffe-47a6-a043-62b2850bd732

import Mathlib
import Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
import Definitions.hex_11.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalAlgebraHolds
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_bb.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactSupportDcos
import Definitions.hex_73.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingTransferOf
import Theorems.hex_06.hex_11.Thm_GlobalTheory_CompanionTheory_MatchPow_isHecke_const_mul
import Theorems.hex_d3.hex_50.Thm_GlobalTheory_CompanionTheory_MatchPow_isHecke_sum
import Theorems.hex_f2.hex_dc.Thm_GlobalTheory_CompanionTheory_MatchPow_conv_unit
import Theorems.hex_26.hex_d6.Thm_GlobalTheory_CompanionTheory_MatchPow_cone_add
import Theorems.hex_ab.hex_a1.Thm_GlobalTheory_CompanionTheory_MatchPow_lOf_add
import Theorems.hex_8a.hex_63.Thm_GlobalTheory_CompanionTheory_MatchPow_fU_hecke
import Theorems.hex_bb.hex_01.Thm_GlobalTheory_CompanionTheory_MatchPow_iwahori_pair_le_maximal
import Theorems.hex_21.hex_49.Thm_GlobalTheory_CompanionTheory_MatchPow_iwahori_pair_index_ne_zero
import Theorems.hex_e5.hex_3b.Thm_GlobalTheory_CompanionTheory_MatchPow_entT_hecke
import Theorems.hex_83.hex_bc.Thm_GlobalTheory_CompanionTheory_MatchPow_mconv_entT
import Theorems.hex_0d.hex_ea.Thm_GlobalTheory_CompanionTheory_MatchPow_lconv_comb
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ee.hex_14.Thm_Formalism_FourierDecayAlt_P_A5x5_relIndex_ne_zero
import Theorems.hex_78.hex_53.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_zero
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_d0.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_zero
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_97.hex_a9.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_zero
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_b9.hex_9a.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_relIndex_ne_zero
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_d2.hex_6a.Thm_GlobalTheory_CompanionTheory_IwLevels_isCompact_KL
import Theorems.hex_be.hex_25.Thm_GlobalTheory_CompanionTheory_IwLevels_isOpen_iwU
import Theorems.hex_4b.hex_a7.Thm_GlobalTheory_CompanionTheory_IwLevels_iwU_le_KL
import Theorems.hex_d2.hex_e0.Thm_GlobalTheory_CompanionTheory_IwLevels_relIndex_ne_zero
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_f9.hex_09.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InertSphericalIndices_HasResC_zero
import Theorems.hex_92.hex_a2.Thm_GlobalTheory_JetConj_JetRel_zero
import Theorems.hex_33.hex_b0.Thm_GlobalTheory_LocFinU_isCompact_KL
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f5.hex_6f.Thm_GlobalTheory_T_placeConjugation_properties_cmField
import Theorems.hex_ad.hex_87.Thm_GlobalTheory_ThetaConj_CjF_zero
import Theorems.hex_c5.hex_53.Thm_GlobalTheory_UnitLemma_StabIndex_relIndex_ne_zero
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_5d.hex_b5.Thm_ReciprocityTheory_GeometryOfNumbersTheory_IsFrame_relIndex_ne_zero
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F.MT
open PositivityTheory.Rg.BcB.F.Eig (lconv)
open PositivityTheory.Rg.BcB.F.U (lpow lone)
open PositivityTheory.Rg.BcN.F2 (mconv)
open Formalism.UG (qV)
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MatchPow
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.MatchPow
theorem _root_.solution (hFU : FUMul) (hD : DcosMul) (hU : Unr E) {w : Pl E} (hw : ¬ IsSplitAt w) {n : ℕ} (a : ℕ)
    {b : GLw n w} (hb : IsWitt n w b) {ϖ : (w.adicCompletion E)ˣ} (hϖ : IsUnifAt ϖ) {J : Type} [Fintype J]
    (c : J → ℂ) (x : J → Fin n → ℤ) (hx : ∀ j, StrictAnti (x j) ∧ Cone (lOf (x j))) (k : ℕ) :
    ∃ (J' : Type) (_ : Fintype J') (c' : J' → ℂ) (x' : J' → Fin n → ℤ),
      (∀ j, StrictAnti (x' j) ∧ Cone (lOf (x' j))) ∧
      lpow (iwU n w b) (fun γ => ∑ j, c j * fU n w b ϖ (lOf (x j)) γ) (k + 1) =
        (fun γ => alpha n w b ^ k * ∑ j, c' j * fU n w b ϖ (lOf (x' j)) γ) ∧
      ∀ s, mpow w (entT n w ϖ a c x s) (k + 1) = fun y => beta a (n - a) w ^ k * entT n w ϖ a c' x' s y := by
  induction k with
  | zero =>
    refine ⟨J, inferInstance, c, x, hx, ?_, fun s => ?_⟩
    · have hc : Continuous (cj w) := (GlobalTheory.T.placeConjugation_properties_cmField E hU w).1
      have ho := GlobalTheory.CompanionTheory.IwLevels.isOpen_iwU n w b
      have hle := GlobalTheory.CompanionTheory.IwLevels.iwU_le_KL n w b hb.1
      have hidx : (iwU n w b).relIndex (KL n w) ≠ 0 :=
        GlobalTheory.CompanionTheory.IwLevels.relIndex_ne_zero ho (GlobalTheory.CompanionTheory.IwLevels.isCompact_KL hw n hc)
      have hq : IsHecke (iwU n w b) (fun γ => ∑ j, c j * fU n w b ϖ (lOf (x j)) γ) :=
        isHecke_sum fun j => isHecke_const_mul _ (fU_hecke hw b ϖ _ hc)
      funext y
      have := conv_unit (f := fun γ => ∑ j, c j * fU n w b ϖ (lOf (x j)) γ) hle hidx (fun k hk z => (hq.2 k hk z).2) y
      rw [pow_zero, one_mul]
      exact this
    · funext y
      have := conv_unit (iwahori_pair_le_maximal a (n - a) w) (iwahori_pair_index_ne_zero a (n - a) w)
        (fun k hk z => ((entT_hecke n w ϖ a c x s).2 k hk z).2) y
      rw [pow_zero, one_mul]
      exact this
  | succ k ih =>
    obtain ⟨J', _, c', x', hx', e1, e2⟩ := ih
    refine ⟨J × J', inferInstance, fun p => c p.1 * c' p.2, fun p => x p.1 + x' p.2, fun p => ⟨?_, ?_⟩, ?_, fun s => ?_⟩
    · exact fun i j hij => add_lt_add ((hx p.1).1 hij) ((hx' p.2).1 hij)
    · rw [lOf_add]
      exact cone_add (hx p.1).2 (hx' p.2).2
    · show lconv _ (lpow (iwU n w b) _ (k + 1)) = _
      rw [e1, lconv_comb hFU hU hw hb hϖ c x c' x' hx hx', pow_succ]
    · show mconv _ (mpow w _ (k + 1)) = _
      rw [e2, mconv_entT hD n ϖ hϖ a c x c' x' hx hx', pow_succ]
end GlobalTheory.CompanionTheory.MatchPow
