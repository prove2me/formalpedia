-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZSwap.swapProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T09:33:30.021434+00:00
-- url     : https://prove2.me/submissions/21ecc729-f2dc-4952-96c3-df71dcdfcd04

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_09.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSubquotientParIndProductsFlattened
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MultiProdCompCongr
import Definitions.hex_98.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionProductBlockRenamingEquivStatement
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_e0.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SwapProductSegments
import Theorems.hex_7f.hex_4d.Thm_GlobalTheory_CompanionTheory_BZSwap_prodIrr_congr
import Theorems.hex_82.hex_1e.Thm_GlobalTheory_CompanionTheory_BZSwap_sum_place
import Theorems.hex_ff.hex_7b.Thm_GlobalTheory_CompanionTheory_BZSwap_fin_three_forall
import Theorems.hex_f4.hex_df.Thm_P2M_GlobalTheory_CompanionTheory_BZSwap_fac__zero_74b4b3b24725
import Theorems.hex_71.hex_a0.Thm_P2M_GlobalTheory_CompanionTheory_BZSwap_fac__two_6c49b389c847
import Theorems.hex_79.hex_e0.Thm_GlobalTheory_CompanionTheory_BZSwap_fac_one
import Theorems.hex_a8.hex_75.Thm_P2M_GlobalTheory_CompanionTheory_BZSwap_fac__one_b96f54da9119
import Theorems.hex_ed.hex_8d.Thm_GlobalTheory_CompanionTheory_BZSwap_swap_core
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZSwap
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZSwap
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
    GlobalTheory.BZSeg.SwapProd k := by
  intro k _ _ _ _ h N x hd j hj M hd2 hd2' hd' hyp
  have t₁ : ∑ b : Fin 2, ((fac hj x 1 : Fin 2 → IrrGL k) b).1 = M := by
    rw [fac_one hj x]; exact hd2
  have t₂ : ∑ b : Fin 2, ((fac' hj x 1 : Fin 2 → IrrGL k) b).1 = M := by
    rw [fac'_one hj x]; exact hd2'
  let d : Fin 3 → ℕ := ![∑ b, (fac hj x 0 b).1, M, ∑ b, (fac hj x 2 b).1]
  have s₁ : ∀ a, ∑ b, (fac hj x a b).1 = d a := fin_three_forall rfl t₁ rfl
  have s₂ : ∀ a, ∑ b, (fac' hj x a b).1 = d a :=
    fin_three_forall (by rw [fac'_zero hj x]; rfl) t₂ (by rw [fac'_two hj x]; rfl)
  have hN : ∑ a, d a = N :=
    (Finset.sum_congr rfl fun a _ => (s₁ a).symm).trans ((sum_place hj fun c => (x c).1).trans hd)
  refine swap_core hj x d s₁ s₂ hN hd hd' (fin_three_forall ?_ ?_ ?_)
  · exact prodIrr_congr rfl _ _ (fun i => (congrFun (fac'_zero hj x).symm i).trans (congrArg _ (Fin.ext rfl))) _ _
  · have e₁ : Nonempty ((prodIrr (fac hj x 1 : Fin 2 → IrrGL k) t₁).Equiv (prodIrr ![x ⟨j, by omega⟩, x ⟨j + 1, hj⟩] hd2)) :=
      prodIrr_congr rfl _ _ (fun i => (congrFun (fac_one hj x) i).trans (congrArg _ (Fin.ext rfl))) _ _
    have e₂ : Nonempty ((prodIrr ![x ⟨j + 1, hj⟩, x ⟨j, by omega⟩] hd2').Equiv (prodIrr (fac' hj x 1 : Fin 2 → IrrGL k) t₂)) :=
      prodIrr_congr rfl _ _ (fun i => (congrFun (fac'_one hj x).symm i).trans (congrArg _ (Fin.ext rfl))) _ _
    obtain ⟨a⟩ := e₁
    obtain ⟨b⟩ := hyp
    obtain ⟨c⟩ := e₂
    exact ⟨(a.trans b).trans c⟩
  · exact prodIrr_congr rfl _ _ (fun i => (congrFun (fac'_two hj x).symm i).trans (congrArg _ (Fin.ext rfl))) _ _
end GlobalTheory.CompanionTheory.BZSwap
