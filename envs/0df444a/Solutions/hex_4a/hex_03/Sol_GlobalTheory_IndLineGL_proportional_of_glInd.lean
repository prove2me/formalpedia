-- Prove2me | solution 1 for GlobalTheory.IndLineGL.proportional_of_glInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:06:50.923888+00:00
-- url     : https://prove2.me/submissions/a17763a4-7677-4149-815b-6d6a1a5df3a2

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldFv
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_31.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetHomLeviTgtBoundStatement
import Definitions.hex_f8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetHomEquivTransferStatement
import Definitions.hex_13.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationCentralCharDistinctStatement
import Definitions.hex_cb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTorusCharacterStatement
import Definitions.hex_07.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellCharacterDistinctStatement
import Definitions.hex_3a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellIrreducibleSubquotientStatement
import Definitions.hex_0f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellMiddleIrreducibleStatement
import Definitions.hex_51.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIrreducibleAlt
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCharInducedJacquet
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_88.hex_37.Thm_GlobalTheory_CoverDS_HasTypes_of_equiv
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_DetProdCells_smul_of_equiv
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_df.hex_67.Thm_GlobalTheory_GLm_Cell_Ov_bb
import Theorems.hex_a0.hex_02.Thm_GlobalTheory_GenericUnitary_IsComplementaryProduct_of_equiv
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_0e.hex_ec.Thm_GlobalTheory_IndLineGL_HomLeOne_of_equiv
import Theorems.hex_db.hex_55.Thm_GlobalTheory_IndLineGL_isSmooth_detPair
import Theorems.hex_f9.hex_5a.Thm_GlobalTheory_IndLineGL_leviTgt_torusPt
import Theorems.hex_95.hex_53.Thm_GlobalTheory_IndLineGL_smul_of_equiv
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_c8.hex_c4.Thm_GlobalTheory_LeftEndJacquet_isIrreducible
import Theorems.hex_00.hex_d8.Thm_GlobalTheory_LocGL_HasSupport_isIrreducible
import Theorems.hex_a7.hex_9a.Thm_GlobalTheory_LocGL_HasSupport_of_equiv
import Theorems.hex_95.hex_82.Thm_GlobalTheory_LocGL_InertEquiv_of_equiv
import Theorems.hex_70.hex_33.Thm_GlobalTheory_LocGL_IsCosocle_of_equiv
import Theorems.hex_9c.hex_3b.Thm_GlobalTheory_LocGL_IsGenericFor_of_equiv
import Theorems.hex_89.hex_2f.Thm_GlobalTheory_LocGL_IsLSeg_of_equiv
import Theorems.hex_a1.hex_34.Thm_GlobalTheory_LocGL_IsL_of_equiv
import Theorems.hex_c2.hex_14.Thm_GlobalTheory_LocGL_IsSocle_of_equiv
import Theorems.hex_6f.hex_46.Thm_GlobalTheory_LocGL_IsZSeg_of_equiv
import Theorems.hex_84.hex_5d.Thm_GlobalTheory_LocGL_IsZ_of_equiv
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_46.hex_cd.Thm_GlobalTheory_MidMixedCell_isIrreducible
import Theorems.hex_e1.hex_a8.Thm_GlobalTheory_MixedCell_isIrreducible
import Theorems.hex_d4.hex_c0.Thm_GlobalTheory_OneFunctional_Iso_of_equiv
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_OneFunctional_Iso_trans
import Theorems.hex_cd.hex_89.Thm_GlobalTheory_Parabolic_HasCuspSupport_of_equiv
import Theorems.hex_27.hex_05.Thm_GlobalTheory_Phase_GaussSum_twist
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_75.hex_f3.Thm_GlobalTheory_RightEnd_isIrreducible
import Theorems.hex_8c.hex_67.Thm_GlobalTheory_SmGL_HasFiniteLength_of_equiv
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_57.hex_5c.Thm_GlobalTheory_SmGL_SizeMatrix_nonempty_cols
import Theorems.hex_4f.hex_82.Thm_GlobalTheory_SmGL_SizeMatrix_nonempty_rows
import Theorems.hex_5f.hex_24.Thm_GlobalTheory_T_cell_character_distinct
import Theorems.hex_26.hex_42.Thm_GlobalTheory_T_cell_functor_hom_le_one_of_irreducible
import Theorems.hex_80.hex_88.Thm_GlobalTheory_T_cell_functor_torus_character
import Theorems.hex_65.hex_40.Thm_GlobalTheory_T_cell_middle_irreducible
import Theorems.hex_ee.hex_f0.Thm_GlobalTheory_T_filtration_central_char_distinct
import Theorems.hex_59.hex_d3.Thm_GlobalTheory_T_jacquet_hom_equiv_transfer
import Theorems.hex_02.hex_29.Thm_GlobalTheory_T_jacquet_hom_leviTgt_bound
import Theorems.hex_bf.hex_24.Thm_GlobalTheory_WeilDeligne_IsPurePair_of_equiv
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11
import Theorems.hex_11.hex_76.Thm_P2M_GlobalTheory_IndLineGL_prod__detRep_eq_6f0d3a91828b
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped GlobalTheory.IndLineGL
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndLineGL
namespace GlobalTheory.IndLineGL
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (a a' m : ℕ), m + 2 = a + a' → a' < a → ∀ (α₀ β₀ : kˣ →* ℂˣ), IsSmoothChar α₀ → IsSmoothChar β₀ →
    (∀ x, ‖((α₀ x : ℂˣ) : ℂ)‖ = 1) → (∀ x, ‖((β₀ x : ℂˣ) : ℂ)‖ = 1) →
    ∀ (P P₁ : Type) [AddCommGroup P] [Module ℂ P] [AddCommGroup P₁] [Module ℂ P₁]
      (π : Representation ℂ (GL (Fin (a + a')) k) P) (σ₁ : Representation ℂ (GL (Fin m) k) P₁),
      IsSmooth π → Nonempty (π.Equiv (prod₂ (detRep (Fin a) α₀) (detRep (Fin a') β₀))) → σ₁.IsIrreducible →
      ∀ (e : (Σ i : Fin 3, Fin (blk3 m i)) ≃ Fin (a + a')) (ξ₁ ξ₂ : kˣ →* ℂˣ)
        (A A' : P →ₗ[ℂ] (GL (Fin (a + a')) k → P₁)),
        IsGLIndMap e π σ₁ ξ₁ ξ₂ A → IsGLIndMap e π σ₁ ξ₁ ξ₂ A' → A = 0 ∨ ∃ c : ℂ, A' = c • A := by
  intro hKP k _ _ _ _ a a' m hm ha α₀ β₀ hαs hβs hαu hβu P P₁ _ _ _ _ π σ₁ _ hπ hσ e ξ₁ ξ₂ A A' hA hA'
  refine GlobalTheory.T.jacquet_hom_leviTgt_bound k _ m e P P₁ π σ₁ ξ₁ ξ₂ ?_ A A' hA hA'
  refine GlobalTheory.T.jacquet_hom_equiv_transfer k _ m e P _ P₁ π _ σ₁ ξ₁ ξ₂ hπ ?_
  rw [prod₂_detRep_eq]
  obtain ⟨N, bb, hbb⟩ := hKP.geometricLemmaFiltration k Bool (Fin 3) (Fin (a + a')) (Two (Fin a) (Fin a'))
    (fun j : Fin 3 => Fin (blk3 m j)) (two (stdSum rfl)) e
  obtain ⟨S, hmono, h0, htop, hstep⟩ := hbb (ℂ ⊗[ℂ] ℂ) (detPair k a a' α₀ β₀) (isSmooth_detPair a a' hαs hβs)
  have hE : ∀ t : Fin N, Nonempty ((subQuot (S t.succ) (S t.castSucc)).Equiv
      (cellFunctor (bb t).nonempty_rows.some (bb t).nonempty_cols.some (detPair k a a' α₀ β₀))) :=
    fun t => hstep t _ _
  refine GlobalTheory.T.filtration_central_char_distinct _ _ N S hmono h0 htop ?_ fun t => ?_
  · intro t t' htt
    have hb : bb t ≠ bb t' := bb.injective.ne htt
    have hcn := GlobalTheory.T.cell_character_distinct k a a' m α₀ β₀ hαu hβu ha (bb t) (bb t') hb
    obtain ⟨t₁, t₂, hne⟩ := hcn
    have hτ : ∀ y, twist (leviTgt σ₁ ξ₁ ξ₂) (deltaHalf k fun i : Fin 3 => Fin (blk3 m i))⁻¹ (torusPt k m t₁ t₂) y =
        ((((deltaHalf k fun i : Fin 3 => Fin (blk3 m i))⁻¹ (torusPt k m t₁ t₂) : ℂˣ) : ℂ) *
      ((ξ₁ t₁ * ξ₂ t₂ : ℂˣ) : ℂ)) • y := fun y => by
      rw [twist_apply, leviTgt_torusPt, smul_smul]
    have hcell : ∀ s : Fin N, ∀ y, subQuot (S s.succ) (S s.castSucc) (torusPt k m t₁ t₂) y =
        (cellChar k a a' α₀ β₀ (bb s).1 t₁ t₂ : ℂ) • y := fun s y =>
      smul_of_equiv (hE s).some (GlobalTheory.T.cell_functor_torus_character k a a' m α₀ β₀ (bb s) (bb s).nonempty_rows.some
        (bb s).nonempty_cols.some t₁ t₂) y
    have hne' : (cellChar k a a' α₀ β₀ (bb t).1 t₁ t₂ : ℂ) ≠ cellChar k a a' α₀ β₀ (bb t').1 t₁ t₂ :=
      fun h => hne (Units.val_injective h)
    by_cases h1 : ((((deltaHalf k fun i : Fin 3 => Fin (blk3 m i))⁻¹ (torusPt k m t₁ t₂) : ℂˣ) : ℂ) *
      ((ξ₁ t₁ * ξ₂ t₂ : ℂˣ) : ℂ)) = cellChar k a a' α₀ β₀ (bb t).1 t₁ t₂
    · right
      exact ⟨torusPt k m t₁ t₂, _, _, fun h2 => hne' (h1.symm.trans h2), hτ, hcell t'⟩
    · left
      exact ⟨torusPt k m t₁ t₂, _, _, h1, hτ, hcell t⟩
  · refine HomLeOne.of_equiv (hE t).some ?_
    refine GlobalTheory.T.cell_functor_hom_le_one_of_irreducible k hKP a a' m α₀ β₀ hαs hβs P₁ σ₁ hσ ξ₁ ξ₂ (bb t) _ _ ?_
    by_cases hb : (bb t).1 false 0 = (bb t).1 false 2
    · exact GlobalTheory.T.cell_middle_irreducible k hKP a a' m α₀ β₀ hαs hβs hαu hβu (bb t) hb
    · exact GlobalTheory.MidMixedCell.isIrreducible hKP.geometricLemmaFiltration hKP.base.bernsteinZelevinskyFiniteness
        hKP.base.bernsteinUnitaryProductIrreducible k a a' m α₀ β₀ hαs hβs hαu hβu ha (bb t) hb
end GlobalTheory.IndLineGL
