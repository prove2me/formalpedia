-- Prove2me | solution 1 for GlobalTheory.SympUnip.finChar_eq_finprod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:17:56.275456+00:00
-- url     : https://prove2.me/submissions/7d5a9ff8-5521-46d3-ae0f-8a166a264809

import Mathlib
import Definitions.hex_9b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymp
import Definitions.hex_19.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerUnipotentRealisedOnAdelicSchwartz
import Definitions.hex_7b.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorForUnipotentMatrix
import Theorems.hex_35.hex_2e.Thm_GlobalTheory_SympUnip_eventually_integral
import Theorems.hex_08.hex_02.Thm_GlobalTheory_SympUnip_exists_finite_trivial
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_05.hex_05.Thm_GlobalTheory_QNorm_NormOpen_eventually_integral
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.SympUnip
open GlobalTheory.SympChange GlobalTheory.AdelicSvNQuad GlobalTheory.HeisSchA GlobalTheory.Published.Metaplectic
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.SympUnip
theorem _root_.solution (ψ : AddChar (AF F) ℂ) (hψ : Continuous ψ) (z : Af F) :
    (Function.mulSupport fun v : Pl F => GlobalTheory.LatVac.psiAt ψ v (evalV F v z)).Finite ∧
      finChar ψ z = ∏ᶠ v : Pl F, GlobalTheory.LatVac.psiAt ψ v (evalV F v z) := by
  classical
  obtain ⟨I, hI, h⟩ := exists_finite_trivial ψ hψ
  have hT : (I ∪ {v | evalV F v z ∉ v.adicCompletionIntegers F}).Finite := hI.union (eventually_integral z)
  have hloc : ∀ (v : Pl F) (y : Fv F v), GlobalTheory.LatVac.psiAt ψ v y = finChar ψ (singleFin v y) := fun _ _ => rfl
  have hsub : (Function.mulSupport fun v : Pl F => GlobalTheory.LatVac.psiAt ψ v (evalV F v z)) ⊆ hT.toFinset := by
    intro v hv
    by_contra hn
    rw [Set.Finite.coe_toFinset, Set.mem_union, not_or, Set.mem_setOf_eq, not_not] at hn
    refine hv ((hloc v _).trans (h _ (fun u => ?_) fun u hu => ?_))
    · by_cases huv : u = v
      · subst huv
        rw [evalV_singleFin_self]; exact hn.2
      · rw [evalV_singleFin_ne huv]; exact zero_mem _
    · exact evalV_singleFin_ne (fun e : u = v => hn.1 (e ▸ hu)) _
  refine ⟨hT.toFinset.finite_toSet.subset hsub, ?_⟩
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
  set s : Af F := ∑ v ∈ hT.toFinset, singleFin v (evalV F v z) with hs
  have hev : ∀ u, evalV F u s = if u ∈ hT.toFinset then evalV F u z else 0 := by
    intro u
    rw [hs, map_sum]
    split_ifs with hu
    · rw [Finset.sum_eq_single_of_mem u hu fun v _ hv => evalV_singleFin_ne hv.symm _, evalV_singleFin_self]
    · exact Finset.sum_eq_zero fun v hv => evalV_singleFin_ne (fun e : u = v => hu (e ▸ hv)) _
  have h1 : finChar ψ (z - s) = 1 := by
    refine h _ (fun u => ?_) fun u hu => ?_
    · rw [map_sub, hev]
      split_ifs with hu
      · rw [sub_self]; exact zero_mem _
      · rw [Set.Finite.mem_toFinset, Set.mem_union, not_or, Set.mem_setOf_eq, not_not] at hu
        rw [sub_zero]; exact hu.2
    · rw [map_sub, hev, if_pos (hT.mem_toFinset.2 (Or.inl hu)), sub_self]
  have h2 : ∀ T : Finset (Pl F), finChar ψ (∑ v ∈ T, singleFin v (evalV F v z)) =
      ∏ v ∈ T, GlobalTheory.LatVac.psiAt ψ v (evalV F v z) := by
    intro T
    induction T using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.prod_empty, AddChar.map_zero_eq_one]
    | insert a T ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih, hloc]
  rw [← h2, ← hs, ← one_mul (finChar ψ s), ← h1, ← AddChar.map_add_eq_mul, sub_add_cancel]
end GlobalTheory.SympUnip
