-- Prove2me | solution 1 for PositivityTheory.ThK.SplitLoc.exists_toFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:51:26.77868+00:00
-- url     : https://prove2.me/submissions/e0856ff3-8f41-4517-a999-ac9fe322004b

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_c5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaBlockTriangular
import Definitions.hex_07.hex_6f.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InducedVanishOfVanishOnIntegral
import Theorems.hex_f1.hex_90.Thm_PositivityTheory_ThK_SplitLoc_law_parab
import Theorems.hex_b9.hex_2d.Thm_PositivityTheory_ThK_SplitLoc_twist_rhoD
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix Topology
open scoped TensorProduct
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitLoc
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.PRep
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {a a' : ℕ}
namespace PositivityTheory.ThK.SplitLoc
theorem _root_.solution {α β : kˣ →* ℂˣ} {F : GL (Fin (a + a')) k → ℂ} (hF : F ∈ indSp a a' α β) :
    ∃ f, toFn a a' α β f = F := by
  obtain ⟨U, hU, hUF⟩ := hF.1
  refine ⟨⟨⟨fun g => (TensorProduct.lid ℂ ℂ).symm (F g), fun p g => ?_⟩,
    mem_smoothPart_of_nhds (Filter.mem_of_superset (hU.mem_nhds U.one_mem) fun u hu => ?_)⟩, funext fun g => ?_⟩
  · refine Eq.trans ?_ (twist_rhoD α β (leviProj k (two (stdE a a')) p) _).symm
    rw [← map_smul, smul_eq_mul]
    exact congrArg _ (law_parab hF p g)
  · exact Subtype.ext (funext fun x => congrArg (TensorProduct.lid ℂ ℂ).symm (hUF u hu x))
  · exact (TensorProduct.lid ℂ ℂ).apply_symm_apply _
end PositivityTheory.ThK.SplitLoc
