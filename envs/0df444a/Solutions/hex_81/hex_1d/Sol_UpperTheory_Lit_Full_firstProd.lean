-- Prove2me | solution 1 for UpperTheory.Lit.Full.firstProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:36:18.08337+00:00
-- url     : https://prove2.me/submissions/9663e0dd-70f2-4f3f-a10d-a6bfef02c05b

import Mathlib
import Definitions.hex_3b.hex_85.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FirstIn
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_65.hex_a5.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_TCells
import Definitions.hex_a3.hex_5a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FPiece
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_98.hex_04.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FFirstProd
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_5f.hex_f3.Thm_GlobalTheory_DefLift_AllPlus_jm
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_3c.hex_b2.Thm_GlobalTheory_JHMult_jhMult_ne_zero_iff
import Theorems.hex_64.hex_63.Thm_GlobalTheory_JacquetExact_isSubquotient_jac
import Theorems.hex_d6.hex_7b.Thm_GlobalTheory_LocGL_SupportRing_exists_hasSupport
import Theorems.hex_29.hex_da.Thm_GlobalTheory_LocGL_SupportRing_hasSupport_of_isSubquotient_prodIrr
import Theorems.hex_65.hex_19.Thm_GlobalTheory_LocGL_SupportUnique_eq_singleton_of_isCusp
import Theorems.hex_ce.hex_0a.Thm_GlobalTheory_LocGL_SupportUnique_hasSupport_unique
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_OneFunctional_Iso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d4.hex_88.Thm_GlobalTheory_SmGL_isSmooth_parInd
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_42.hex_52.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_exists_hasSupport_99c0ef2bf9a6
import Theorems.hex_c0.hex_41.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_hasSupport_of_isSubquotient_prodIrr_625c59fb7fea
import Theorems.hex_b6.hex_18.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_hasSupport_unique_bae9e04147a6
import Theorems.hex_c1.hex_e1.Thm_UpperTheory_Lit_Cas_cells
import Theorems.hex_86.hex_64.Thm_UpperTheory_Lit_Full_piece


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult UpperTheory.Lit.Cas UpperTheory.Lit.Red
namespace UpperTheory.Lit.Full
theorem _root_.solution :
    GlobalTheory.Published.GeometricLemma → GlobalTheory.Published.BernsteinZelevinskyFiniteness → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (P : Set (IrrGL k)) (h : ℕ) (y : Fin h → IrrGL k) (x : IrrGL k) (hc : ∑ i, (y i).1 = x.1), (∀ i, FirstIn (y i) P) → jhMult x.rep (prodIrr y hc) ≠ 0 → FirstIn x P := by
  intro hG hBZ k _ _ _ _ P h y x hc hy hx q hq hq0 hjm
  classical
  have h1 : jm q hq (prodIrr y hc) ≠ 0 :=
    jhMult_ne_zero_iff.2 ((jhMult_ne_zero_iff.1 hjm).trans
      (GlobalTheory.JacquetExact.isSubquotient_jac _ (isSmooth_parInd _ _) (jhMult_ne_zero_iff.1 hx)))
  obtain ⟨z, hr, hz, hrow, hcol⟩ := UpperTheory.Lit.Cas.cells hG hBZ k h x.1 y hc q hq h1
  have hpos : 0 < ∑ i, (z i 0).1 := (hz 0).symm ▸ hq0.1
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  obtain ⟨A, hA, w, hwA, hwP⟩ :=
    (UpperTheory.Lit.Full.piece hG hBZ k (y i) P (z i) (hr i) (hrow i)).1 (hy i) (Nat.pos_of_ne_zero hi)
  choose t ht using fun j => GlobalTheory.CompanionTheory.Hypotheses₂.TD.exists_hasSupport hBZ hG (z j 0)
  have hS := GlobalTheory.CompanionTheory.Hypotheses₂.TD.hasSupport_of_isSubquotient_prodIrr (y := fun j => z j 0) (hd := hz 0) ht
    (q 0).2.rep.irr (jhMult_ne_zero_iff.1 (hcol 0))
  have e1 : ∑ j, t j = {q 0} := SupportUnique.eq_singleton_of_isCusp hq0 hS
  have e2 : t i = A := GlobalTheory.CompanionTheory.Hypotheses₂.TD.hasSupport_unique hG hBZ (ht i) hA
  have hw : w ∈ ∑ j, t j :=
    Multiset.mem_of_le (Finset.single_le_sum (f := t) (fun _ _ => zero_le) (Finset.mem_univ i)) (e2 ▸ hwA)
  rw [e1, Multiset.mem_singleton] at hw
  exact hw ▸ hwP
end UpperTheory.Lit.Full
