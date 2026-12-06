-- Prove2me | solution 1 for PositivityTheory.Pf1.LDual2.isL_dual_of_admissible
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:14:37.588484+00:00
-- url     : https://prove2.me/submissions/f93b5379-f97e-48db-b45d-c980ed1953f5

import Mathlib
import Definitions.hex_57.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductRepresentationReorderEquiv
import Definitions.hex_43.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiProdCompInvTranspose
import Definitions.hex_85.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCosocleComp
import Definitions.hex_61.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalInvTranspose
import Definitions.hex_40.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistInvTransposeDetChar
import Definitions.hex_4f.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContragredientEqInvTransposeClass
import Definitions.hex_b8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIrreducibleComp
import Definitions.hex_c2.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SegDualExistsTerms
import Definitions.hex_e0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrecedesOfSegDualPrecedes
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_b1.hex_df.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_MultiProdCompInvTranspose
import Theorems.hex_3d.hex_58.Thm_GlobalTheory_CosocleComp_isCosocle_comp
import Theorems.hex_40.hex_6e.Thm_GlobalTheory_DualClassTranspose_dualCl_iff
import Theorems.hex_70.hex_33.Thm_GlobalTheory_LocGL_IsCosocle_of_equiv
import Theorems.hex_35.hex_96.Thm_GlobalTheory_LocLanglands_precedes_of_segDual_precedes
import Theorems.hex_3e.hex_2e.Thm_GlobalTheory_SegDualProof_segDual_exists_terms
import Theorems.hex_3e.hex_6d.Thm_GlobalTheory_TypeTame_invTranspose_invTranspose
import Theorems.hex_da.hex_66.Thm_PositivityTheory_Pf1_LDual2_dualMap
import Theorems.hex_41.hex_2e.Thm_PositivityTheory_Pf1_LDual2_isLSeg_dual
import Theorems.hex_aa.hex_fb.Thm_PositivityTheory_Pf1_LDual2_multiProd_comp_invTranspose
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.JHMult GlobalTheory.TypeTame
noncomputable section
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.LDual2
theorem solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k], GlobalTheory.Published.IrreducibleAdmissibleGL → ∀ (l : List (Segment k)) (x y : IrrGL k),
    IsL (l : Multiset (Segment k)) x.rep → DualCl x y →
    ∃ l' : List (Segment k), List.Forall₂ SegDual l l' ∧ IsL (l' : Multiset (Segment k)) y.rep := by
  intro k _ _ _ _ hA l x y hL hxy
  obtain ⟨D, hD, hDD, hnu, hcusp, hdeg⟩ := dualMap k hA
  choose f hf using fun Δ : Segment k => (GlobalTheory.SegDualProof.segDual_exists_terms k D hD hDD hnu hcusp hdeg Δ).1
  refine ⟨l.map f, ?_, ?_⟩
  · rw [List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun Δ _ => hf Δ
  obtain ⟨h, z, hd, ⟨Δ, ⟨hΔ, hord⟩, hz⟩, hcos⟩ := hL
  obtain ⟨h1, h2, rfl⟩ := (GlobalTheory.DualClassTranspose.dualCl_iff k hA x y).1 hxy
  have key : ∀ w : IrrGL k, ∃ (h1 : IsSmooth (w.rep.comp (invTranspose w.1)))
      (h2 : Representation.IsIrreducible (w.rep.comp (invTranspose w.1))),
      D w = IrrGL.of (w.rep.comp (invTranspose w.1)) h1 h2 :=
    fun w => (GlobalTheory.DualClassTranspose.dualCl_iff k hA w (D w)).1 ((hD w _).2 rfl)
  choose s1 s2 hs using key
  have hd' : ∑ a, (z (Fin.rev a)).1 = x.1 := by
    rw [← hd]
    exact Equiv.sum_comp Fin.revPerm fun a => (z a).1
  have hsurj : Function.Surjective (invTranspose (R := k) x.1) :=
    fun g => ⟨_, invTranspose_invTranspose _ g⟩
  have c1 := GlobalTheory.CosocleComp.isCosocle_comp _ _ _ _ _ _ (invTranspose (R := k) x.1) hsurj hcos
  obtain ⟨e1⟩ := multiProd_comp_invTranspose k h x.1 (fun a => (z a).1) (stdBlocks (fun a => (z a).1) hd)
    (stdBlocks (fun a => (z (Fin.rev a)).1) hd') _ (fun a => (z a).rep)
  have e2 := prodIrrEquiv hd' (fun a => (z (Fin.rev a)).rep.comp (invTranspose (z (Fin.rev a)).1))
    (fun a => s1 _) (fun a => s2 _)
  refine ⟨h, fun a => IrrGL.of ((z (Fin.rev a)).rep.comp (invTranspose (z (Fin.rev a)).1)) (s1 _) (s2 _),
    hd', ⟨fun a => f (Δ (Fin.rev a)), ⟨?_, fun i j hij hp => ?_⟩, fun a => ?_⟩,
    c1.of_equiv (IrrGL.equivOf _ h1 h2) (e1.trans e2)⟩
  · rw [← Multiset.map_coe, ← hΔ, Multiset.map_map]
    conv_rhs => rw [← Finset.map_univ_equiv (Fin.revPerm (n := h)), Finset.map_val, Multiset.map_map]
    rfl
  · exact hord _ _ (Fin.rev_lt_rev.2 hij)
      (GlobalTheory.LocLanglands.precedes_of_segDual_precedes k D hD hDD hnu hcusp hdeg _ _ _ _ (hf _) (hf _) hp)
  · have := isLSeg_dual hA D hD hDD hnu hcusp hdeg _ _ _ (hz (Fin.rev a)) (hf _)
    rw [hs] at this
    exact this
