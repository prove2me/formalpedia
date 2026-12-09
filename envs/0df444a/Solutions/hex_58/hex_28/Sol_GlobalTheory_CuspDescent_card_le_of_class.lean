-- Prove2me | solution 1 for GlobalTheory.CuspDescent.card_le_of_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T00:01:28.443569+00:00
-- url     : https://prove2.me/submissions/813141af-3ad6-490c-bdd8-cd00d620cc31

import Mathlib
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_ca.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumEqZeroOfRankZero
import Definitions.hex_89.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicThreshold
import Definitions.hex_4b.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowDomainCriterionHolds
import Definitions.hex_79.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_HermLinApply
import Definitions.hex_e7.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_FirstMinimumInvariantContinuousPos
import Definitions.hex_02.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ModerateGrowthOfFirstMinimumAndFlowBounds
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e6.hex_00.Thm_GlobalTheory_ZJ_Core_Test_cl
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspDescent
variable {G : Type} [AddCommGroup G]
namespace GlobalTheory.CuspDescent
theorem _root_.solution {n M : ℕ} (hM : 0 < M) (cl : G → Fin n → ZMod M)
    (hcl : ∀ v w, cl v = cl w → ∃ u, v - w = (M : ℤ) • u) (Q : G → ℝ)
    (hsub : ∀ v w, Q (v - w) ≤ 2 * Q v + 2 * Q w) (hsm : ∀ (k : ℤ) v, Q (k • v) = (k : ℝ) ^ 2 * Q v)
    (δ η : ℝ) (hη : 4 * δ ≤ (M : ℝ) ^ 2 * η) (hT : {v | Q v < η}.Finite) :
    {v | Q v < δ}.Finite ∧ {v | Q v < δ}.ncard ≤ M ^ n * {v | Q v < η}.ncard := by
  classical
  haveI : NeZero M := ⟨hM.ne'⟩
  have h1 : ∀ a : Fin n → ZMod M, ∃ w, (∃ v, Q v < δ ∧ cl v = a) → Q w < δ ∧ cl w = a := by
    intro a
    by_cases h : ∃ v, Q v < δ ∧ cl v = a
    · obtain ⟨v, hv⟩ := h
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose rep hrep using h1
  have h2 : ∀ v, ∃ u, Q v < δ → v - rep (cl v) = (M : ℤ) • u ∧ Q u < η := by
    intro v
    by_cases hv : Q v < δ
    · obtain ⟨ha, hb⟩ := hrep (cl v) ⟨v, hv, rfl⟩
      obtain ⟨u, hu⟩ := hcl v _ hb.symm
      refine ⟨u, fun _ => ⟨hu, ?_⟩⟩
      have h3 := hsub v (rep (cl v))
      rw [hu, hsm] at h3
      have hM' : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
      push_cast at h3
      exact lt_of_mul_lt_mul_left (a := (M : ℝ) ^ 2) (by linarith) hM'.le
    · exact ⟨0, fun h => absurd h hv⟩
  choose g hg using h2
  have hfin : ((Set.univ : Set (Fin n → ZMod M)) ×ˢ {v | Q v < η}).Finite := Set.finite_univ.prod hT
  have hmap : Set.MapsTo (fun v => (cl v, g v)) {v | Q v < δ}
      ((Set.univ : Set (Fin n → ZMod M)) ×ˢ {v | Q v < η}) := fun v hv => ⟨trivial, (hg v hv).2⟩
  have hinj : Set.InjOn (fun v => (cl v, g v)) {v | Q v < δ} := by
    intro v hv w hw h
    have ha : cl v = cl w := congrArg Prod.fst h
    have hb : g v = g w := congrArg Prod.snd h
    have h1 := (hg v hv).1
    have h2 := (hg w hw).1
    rw [ha, hb, ← h2] at h1
    exact sub_left_injective h1
  refine ⟨Set.Finite.of_injOn hmap hinj hfin, ?_⟩
  have := Set.ncard_le_ncard_of_injOn _ hmap hinj hfin
  rwa [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const,
    ZMod.card, Finset.card_univ, Fintype.card_fin] at this
end GlobalTheory.CuspDescent
