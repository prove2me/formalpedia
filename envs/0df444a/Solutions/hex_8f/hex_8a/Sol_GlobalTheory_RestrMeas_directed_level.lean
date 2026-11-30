-- Prove2me | solution 1 for GlobalTheory.RestrMeas.directed_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:47:08.196146+00:00
-- url     : https://prove2.me/submissions/a78f4da4-17ec-421a-aa23-7b14a899b402

import Mathlib
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Theorems.hex_ec.hex_48.Thm_GlobalTheory_RestrMeas_monotone_level

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.RestrMeas
variable {X W V : Type} {Ya : W → Type} {Yf : V → Type} {pa : ∀ w, X → Ya w} {pf : ∀ v, X → Yf v}
  {K : ∀ v, Set (Yf v)}
namespace GlobalTheory.RestrMeas
theorem _root_.solution (S₀ : Finset V) :
    Directed (· ⊆ ·) fun S : {S : Finset V // S₀ ⊆ S} => {x | ∀ v ∉ S.1, pf v x ∈ K v} := by
  classical
  exact fun S T => ⟨⟨S ∪ T, S.2.trans Finset.subset_union_left⟩, monotone_level Finset.subset_union_left,
    monotone_level Finset.subset_union_right⟩
end GlobalTheory.RestrMeas
