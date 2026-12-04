-- Prove2me | solution 1 for GlobalTheory.Mem.Top.exists_nStage_grpTrue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:39:19.607125+00:00
-- url     : https://prove2.me/submissions/032d61db-6ae8-49fd-aba4-b6bd0e06c4ed

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_4e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaOfOfIsCharLab
import Definitions.hex_80.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRowsRest
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedDataCharacter
import Definitions.hex_93.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentThetaData
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonnegShaOK
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ZOfCoeffMem
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
import Theorems.hex_c7.hex_31.Thm_GlobalTheory_Mem_Top_five_le_type
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ
import Theorems.hex_3d.hex_c7.Thm_GlobalTheory_GLm_isSer_eSerC
import Theorems.hex_82.hex_8e.Thm_GlobalTheory_MemN_TypesInhab_adjoin_le
import Theorems.hex_f8.hex_bf.Thm_GlobalTheory_MemN_TypesInhab_exists_char
import Theorems.hex_61.hex_3b.Thm_GlobalTheory_MemN_TypesInhab_goodTupleIdempotent_central_and_action
import Theorems.hex_3c.hex_5e.Thm_GlobalTheory_MemN_TypesInhab_goodTupleIdempotent_coeff_mem_subring
import Theorems.hex_89.hex_e6.Thm_GlobalTheory_MemN_TypesInhab_not_good_unip
import Theorems.hex_b6.hex_10.Thm_GlobalTheory_MemN_exists_nexp_nth_of_isEmpty
import Theorems.hex_10.hex_72.Thm_GlobalTheory_Mem_GaloisStage_f_pos
import Theorems.hex_63.hex_ec.Thm_GlobalTheory_Mem_Pre_g_cond
import Theorems.hex_2c.hex_a9.Thm_GlobalTheory_Mem_Pre_g_split
import Theorems.hex_b1.hex_1e.Thm_GlobalTheory_Mem_Pre_restRowsFiniteGroupCard_pos
import Theorems.hex_20.hex_2d.Thm_GlobalTheory_Mem_TypePl_above_div
import Theorems.hex_28.hex_e5.Thm_GlobalTheory_Mem_TypePl_above_injective
import Theorems.hex_26.hex_26.Thm_GlobalTheory_Mem_locStage_inhabited
import Theorems.hex_da.hex_e5.Thm_GlobalTheory_TameInertiaGen_exists_tameGenAt
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.L2.Host GlobalTheory.Mem GlobalTheory.MemN GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.Mem.TypePl NumberField IsDedekindDomain Polynomial
attribute [local instance] factType
namespace GlobalTheory.Mem.Top
theorem _root_.solution (hG : GlobalTheory.Published.GreenCuspidal) (B : Base) (C : Cols B) (W : RowsRest B C)
    (hsha : ShaOK B.toPre W.shaLen) (heta : ∀ j w, 1 ≤ j → j ≤ B.R.m → W.etaJ j w = 0) (hOp : ∀ μ, W.eOp μ = 0)
    (hMt : ∀ μ j, W.eMt μ j = 0) (f : Fr B.toPre) :
    ∃ N : NStage B C W, IsEmpty N.nd.Loc ∧ IsEmpty N.ntw.Tw ∧ GrpTrue N f ∧
      (N.nd.PlG = fun k => ↥(placesOver B.host.F (B.host.g k))) ∧
      ∃ ω : Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g N.nd)) →ₐ[ℂ] ℂ,
        (∀ μ z, N.ntypes.cenAmb μ z = algebraMap ℂ _ (ω z)) ∧ ∀ μ j z, N.ntypes.cenMt μ j z = algebraMap ℂ _ (ω z) := by
  obtain ⟨ldat, hsha⟩ := hsha
  obtain ⟨L⟩ := locStage_inhabited
  let nd := trueLayer B C W f.W ldat hsha
  have hE : IsEmpty nd.Loc := inferInstanceAs (IsEmpty Empty)
  let A : NAut nd := GaloisStage.nAut nd (fun k v => above f.P (nd.g_split k) v)
    (fun k v => div_over f.P (above_div _ _ v)) (fun k => above_injective f.P (nd.g_split k))
    (fun k v v' => not_isConjPl f.P (nd.g_split k) (above_div _ _ v) (above_div _ _ v'))
  have hl : ∀ k w (p : A.LP w), A.items₂ k w p = (X - 1) ^ A.lpDim p := fun _ _ _ => rfl
  have hi : ∀ w (p : A.LP w) σ, A.inePol p σ = (X - 1) ^ A.lpDim p := fun _ _ _ => rfl
  choose tg htg using fun (k : Fin 2) (v : nd.PlG k) =>
    GlobalTheory.TameInertiaGen.exists_tameGenAt B.host.E nd.Om (A.plGw k v) (nd.plOm.1 (A.plGw k v)) (nd.plOm.2 _)
  have he : ∀ k, IsSer B.R.r (B.host.g k) B.toPre.restRowsFiniteGroupCard (eSerC (labDat (B.host.g k)) B.R.r) := fun k =>
    GlobalTheory.GLm.isSer_eSerC _ _ (five_le_type B.host (B.g_cond k)) hG _ _ B.toPre.restRowsFiniteGroupCard_pos
      ((dvd_pow_self _ (GaloisStage.f_pos B.R).ne').trans
        (Finset.dvd_prod_of_mem (fun k : Fin 2 => (Nat.card (GL (Fin B.R.r) (ZMod (B.host.g k)))) ^ B.R.f)
          (Finset.mem_univ k)))
  obtain ⟨T₀, hT₀⟩ : ∃ T : NTypes A, T.eSer = fun k => eSerC (labDat (B.host.g k)) B.R.r :=
    ⟨TypesInhab.types0 hl hi B.g_cond B.BB_disj tg htg _ he, rfl⟩
  have he₀ : ∀ k, IsSer B.R.r (B.host.g k) B.toPre.restRowsFiniteGroupCard (T₀.eSer k) := fun k => by rw [hT₀]; exact he k
  obtain ⟨hc, hm⟩ := TypesInhab.goodTupleIdempotent_central_and_action T₀ fun k p hp h0 => ((he₀ k).zero p).1 h0 hp
  obtain ⟨t, ht, -, ht0⟩ := hm (fun _ _ => (X - 1) ^ B.R.r) fun k _ =>
    ⟨(GaloisStage.monic_unip _).1, (GaloisStage.monic_unip _).2, GaloisStage.unip_coeff_zero _ _⟩
  obtain ⟨ω, h0⟩ := TypesInhab.exists_char ⟨T₀.e0, hc⟩ ht (ht0 (TypesInhab.not_good_unip T₀))
  let T : NTypes A := retype T₀ hl hi (fun k => labDat (B.host.g k)) ω
  have hTe : T.e0 = T₀.e0 := rfl
  have htie : T.IdempotentMatchesAction := by
    refine ⟨fun μ => ?_, fun μ j => ?_⟩
    · rw [hTe, NTypes.onAmb, dif_pos hc]
      change W.eOp μ = algebraMap ℂ _ (ω _)
      rw [h0, map_zero, hOp]
    · rw [hTe, NTypes.onMt, dif_pos hc]
      change W.eMt μ j = algebraMap ℂ _ (ω _)
      rw [h0, map_zero, hMt]
  have hy : ∀ x, ∃ y : ↥B.LL0, B.embLL (y : B.LL) = T.e0.coeff x := fun x => by
    obtain ⟨y, hy, hy'⟩ := TypesInhab.goodTupleIdempotent_coeff_mem_subring T₀ _
      (fun k p x => TypesInhab.adjoin_le B _ ((he₀ k).rat p x)) x
    exact ⟨⟨y, hy⟩, hy'⟩
  choose e hee using hy
  let tw := GaloisStage.nTw B.LL0 nd
  have hT : IsEmpty tw.Tw := inferInstanceAs (IsEmpty Empty)
  obtain ⟨Y, hY, ⟨th⟩⟩ := exists_nexp_nth_of_isEmpty B C W nd tw hT e
  exact ⟨{
    toLocStage := L
    nd := nd
    ntw := tw
    naut := A
    nbc := GaloisStage.nBC A
    nexp := Y
    ntypes := T
    nStage_trivialCharacter_compat := htie
    nStage_trivialCharacter_coeff_eq := fun g => by rw [hY]; exact hee g
    nth := th
    nbr := fun i => hE.elim i
    nbr_ind := fun i => hE.elim i
    self_good := fun i => hE.elim i
    ntwbr := fun i => hT.elim i
    ntwbr_ind := fun i => hT.elim i
    loc_tie := fun i => hE.elim i
    bc_tie := fun i => hE.elim i
    rbar_tie := fun i => hE.elim i
    mtpar_tie := fun i => hE.elim i
    Z_tie := fun i => hE.elim i
    Zgood_tie := fun i => hE.elim i
    etaJ_tie := fun j w h1 h2 => (heta j w h1 h2).trans (Finset.sum_eq_zero fun i _ => hE.elim i).symm },
    hE, hT, ⟨fun k v => above_div f.P (nd.g_split k) v, fun _ => rfl, fun _ _ _ => rfl,
      fun k p => congrFun (congrFun hT₀ k) p⟩, rfl, ω, fun _ _ => rfl, fun _ _ _ => rfl⟩
end GlobalTheory.Mem.Top
