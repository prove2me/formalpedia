-- Prove2me | solution 1 for GlobalTheory.SchAFactor.exists_finset_of_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:36:58.844965+00:00
-- url     : https://prove2.me/submissions/d5f1c778-bcbd-45e7-b7b8-ed9982510eda

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_32.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupsIntegers
import Definitions.hex_60.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFunctionFactorizesAlmostAll
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
noncomputable section
open GlobalTheory GlobalTheory.SchAFactor
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.SchAFactor
theorem _root_.solution {C : Set (FiniteAdeleRing (𝓞 F) F)} (hC : IsCompact C) :
    ∃ T : Finset (Pl F), ∀ y ∈ C, ∀ v ∉ T, evalV F v y ∈ v.adicCompletionIntegers F := by
  classical
  let U : Set (FiniteAdeleRing (𝓞 F) F) := {f | ∀ v, f.1 v ∈ (v.adicCompletionIntegers F : Set (v.adicCompletion F))}
  have hU : IsOpen U := RestrictedProduct.isOpen_forall_mem (fun v => Valued.isOpen_valuationSubring _)
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun c : C => (fun y => y - c.1) ⁻¹' U)
    (fun c => hU.preimage (continuous_sub_right _)) (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, by
      intro v
      show (y - y).1 v ∈ _
      rw [sub_self]
      exact zero_mem _⟩)
  have hfin : ∀ c : C, {v : Pl F | ¬ c.1.1 v ∈ (v.adicCompletionIntegers F : Set (v.adicCompletion F))}.Finite :=
    fun c => Filter.eventually_cofinite.1 c.1.2
  refine ⟨t.biUnion fun c => (hfin c).toFinset, fun y hy v hv => ?_⟩
  obtain ⟨c, hct, hc⟩ := Set.mem_iUnion₂.1 (ht hy)
  have h1 : (y - c.1).1 v ∈ v.adicCompletionIntegers F := hc v
  have h2 : c.1.1 v ∈ v.adicCompletionIntegers F := by
    by_contra h
    exact hv (Finset.mem_biUnion.2 ⟨c, hct, (hfin c).mem_toFinset.2 h⟩)
  have e : evalV F v y = (y - c.1).1 v + c.1.1 v := by
    change y.1 v = y.1 v - c.1.1 v + c.1.1 v
    exact (sub_add_cancel _ _).symm
  rw [e]
  exact add_mem h1 h2
end GlobalTheory.SchAFactor
