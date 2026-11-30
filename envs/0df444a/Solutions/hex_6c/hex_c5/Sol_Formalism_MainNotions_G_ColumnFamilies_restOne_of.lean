-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.restOne_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:34:29.362472+00:00
-- url     : https://prove2.me/submissions/f7416f2a-d3c8-4210-9242-2c68395fd701

import Definitions.hex_61.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestSplit
import Definitions.hex_18.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_CardPathIndexWeightMemEqMulChoose
import Theorems.hex_dc.hex_75.Thm_Formalism_MainNotions_G_ColumnFamilies_card_pathIndex_weight_mem_eq_mul_choose
import Theorems.hex_32.hex_61.Thm_Formalism_MainNotions_G_ColumnFamilies_standardWordFamily_satisfies_condition
import Theorems.hex_3a.hex_13.Thm_Formalism_MainNotions_G_ColumnFamilies_mem_span_wordMonomialProducts
import Theorems.hex_71.hex_75.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_ExponentSetCounting_expSet_card
import Theorems.hex_0d.hex_5a.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_ExponentSetCounting_expSet_finite
import Theorems.hex_e2.hex_e8.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_ExponentSetCounting_psiFam_mem
import Theorems.hex_b7.hex_f0.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Top_countCont
import Theorems.hex_d0.hex_b4.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Top_lemmaA2indep
import Theorems.hex_c1.hex_12.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Top_pathIdxFinite
import Theorems.hex_1f.hex_b2.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Top_polBRank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.InvariantFactorPaths.GelfandTsetlinBases
variable {n : ℕ}
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (hW : RestWord) (hT : RestTop) (hF : RestSplit) : RestOne := by
  intro k _ n N i isVec B pi G hpi hi hG hg
  have hI : LemmaA2indep := Top.lemmaA2indep
  have hR : PolBRank := Top.polBRank
  have hC : CountCont := Top.countCont
  have : Finite (PathIdx n N isVec B) := Top.pathIdxFinite n N isVec B
  have : Finite (PathIdx n i isVec B) := Top.pathIdxFinite n i isVec B
  have : Finite (ExponentSetCounting.expSet n i N B) := (ExponentSetCounting.expSet_finite hR n i N B).to_subtype
  let _ := Fintype.ofFinite {x : PathIdx n N isVec B // x.1.1 i ∈ pi}
  let _ := Fintype.ofFinite ({x : PathIdx n i isVec B // x.1.1 i ∈ pi} × ExponentSetCounting.expSet n i N B)
  set U := Submodule.span k (Set.range fun x : {x : PathIdx n N isVec B // x.1.1 i ∈ pi} =>
    psiFam k n N isVec B x.1) with hU
  set W := Submodule.span k (Set.range (pathExponentMonomial k n i N isVec B pi)) with hWd
  have hUW : U ≤ W := by
    rw [hU, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact mem_span_wordMonomialProducts hT hF k hi isVec B pi hpi _ (ExponentSetCounting.psiFam_mem k N isVec B x.1)
      (standardWordFamily_satisfies_condition hW k hi isVec B pi hpi x.1 x.2)
  have hli : LinearIndependent k (fun x : {x : PathIdx n N isVec B // x.1.1 i ∈ pi} =>
      psiFam k n N isVec B x.1) := (hI k n N isVec B).comp Subtype.val Subtype.val_injective
  have dU : Module.finrank k U = Fintype.card {x : PathIdx n N isVec B // x.1.1 i ∈ pi} :=
    finrank_span_eq_card hli
  have dW : Module.finrank k W ≤
      Fintype.card ({x : PathIdx n i isVec B // x.1.1 i ∈ pi} × ExponentSetCounting.expSet n i N B) :=
    finrank_range_le_card _
  have : FiniteDimensional k W := FiniteDimensional.span_of_finite k (Set.finite_range _)
  have hEq : U = W := Submodule.eq_of_le_of_finrank_le hUW (by
    rw [dU]
    refine dW.trans ?_
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod, card_pathIndex_weight_mem_eq_mul_choose hC hi]
    exact Nat.mul_le_mul_left _ (by rw [Nat.card_coe_set_eq]; exact ExponentSetCounting.expSet_card hR n i N B))
  have hGW : G ∈ W := mem_span_wordMonomialProducts hT hF k hi isVec B pi hpi G hG hg
  rw [← hEq, hU] at hGW
  rw [Set.image_eq_range]
  exact hGW
end Formalism.MainNotions.G.ColumnFamilies
