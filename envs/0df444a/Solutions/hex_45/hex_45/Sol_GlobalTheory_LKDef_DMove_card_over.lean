-- Prove2me | solution 1 for GlobalTheory.LKDef.DMove.card_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:53:40.105485+00:00
-- url     : https://prove2.me/submissions/098d2a11-4fdc-4b8a-ad78-8ae23b7639e4

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagHermitianTrivialOfSumFourSquares
import Definitions.hex_b9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoveMarkOfIrreducible
import Definitions.hex_ef.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenbasisPsiInfinitePlaceDistinctRoots
import Definitions.hex_f0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTotallyRealEvenNegPlacesLocalNormStatement
import Definitions.hex_00.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmFieldConjExtendsOfAdjoinAbsSqStatement
import Definitions.hex_1d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicUnitCarryingFormToNormMultipleStatement
import Definitions.hex_94.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTripleTrivialOverRealsOfGramCongruentStatement
import Definitions.hex_2c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalCongrOfSimilitudeDistinctEigenvaluStatement
import Definitions.hex_e6.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalSignOfPositiveEigenvectorOnePositiveStatement
import Definitions.hex_03.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianCongrOfPositiveIndexEqStatement
import Definitions.hex_34.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegDefOfHermitianMatrixPositiveIndexEqZeroStatement
import Definitions.hex_a4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairGramInvCongruentStatement
import Definitions.hex_df.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkedSimilitudePairMinpolyRootsNormSqEqStatement
import Definitions.hex_6b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSubtypeEqOfMultiset
import Definitions.hex_21.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolynomialMoveDefiniteSimilitudePairMarked
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_36.hex_90.Thm_GlobalTheory_LKMid_MoveMark_emb_ext
import Theorems.hex_6e.hex_e3.Thm_GlobalTheory_LKMid_MoveMark_emb_root
import Theorems.hex_25.hex_53.Thm_GlobalTheory_LKMid_MoveMark_exists_emb
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKDef GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKDef GlobalTheory.LKDef.DMove
open GlobalTheory.LKMid.MoveMark
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}
variable {M : Type} [Field M] [NumberField M] [Algebra G.F M]
namespace GlobalTheory.LKDef.DMove
theorem _root_.solution (pb : PowerBasis G.F M) (τ : G.F →+* ℂ) (n : ℕ) (hn : (minpoly G.F pb.gen).natDegree = n)
    (hs : (minpoly G.F pb.gen).Separable) :
    (Finset.univ.filter (fun φ : M →+* ℂ => ∀ x, φ (algebraMap G.F M x) = τ x)).card = n := by
  have hne : minpoly G.F pb.gen ≠ 0 := minpoly.ne_zero pb.isIntegral_gen
  calc _ = (((minpoly G.F pb.gen).map τ).roots.toFinset).card := by
        refine Finset.card_bij (fun φ _ => φ pb.gen) (fun φ hφ => ?_) (fun φ hφ ψ hψ h => ?_) (fun z hz => ?_)
        · rw [Finset.mem_filter] at hφ
          rw [Multiset.mem_toFinset, Polynomial.mem_roots_map_of_injective τ.injective hne]
          have h0 := emb_root pb φ
          rwa [show φ.comp (algebraMap G.F M) = τ from RingHom.ext hφ.2] at h0
        · rw [Finset.mem_filter] at hφ hψ
          exact emb_ext pb φ ψ (fun x => (hφ.2 x).trans (hψ.2 x).symm) h
        · rw [Multiset.mem_toFinset, Polynomial.mem_roots_map_of_injective τ.injective hne] at hz
          obtain ⟨e, he, he'⟩ := exists_emb pb τ z hz
          exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩, he'⟩
    _ = n := by
        rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs.map), IsAlgClosed.card_roots_eq_natDegree,
          Polynomial.natDegree_map, hn]
end GlobalTheory.LKDef.DMove
