-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.JacquetKernel.deep_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T10:15:48.170421+00:00
-- url     : https://prove2.me/submissions/6e5a492b-b51e-42f6-9fae-d6f42bec02f2

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_94.hex_4d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_JacquetKernel
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_05.hex_c7.Thm_GlobalTheory_IwahoriInj_deep_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.JacquetKernel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)
namespace UpperTheory.TNZ.Grp.JacquetKernel
theorem _root_.solution {ϖ : kˣ} (h : IsUnif ϖ) : GlobalTheory.IwahoriInj.Deep 1 (ϖ : k) := by
  obtain ⟨w, hw, hwϖ⟩ := h
  rw [GlobalTheory.IwahoriInj.deep_one_iff, ← hwϖ]
  have hnu : ¬ IsUnit w := hw.not_isUnit
  exact (Valuation.Integer.not_isUnit_iff_valuation_lt_one (v := valuation k) (x := w)).1 hnu
end UpperTheory.TNZ.Grp.JacquetKernel
