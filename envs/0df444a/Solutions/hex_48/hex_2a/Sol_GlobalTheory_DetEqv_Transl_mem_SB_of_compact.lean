-- Prove2me | solution 1 for GlobalTheory.DetEqv.Transl.mem_SB_of_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:28:44.697871+00:00
-- url     : https://prove2.me/submissions/4a859757-03fa-4690-87b6-99b5d4225a6d

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_48.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TranslationInvariantSchwartzBruhatMapFactorsInte
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfFiberIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.SplitWeil GlobalTheory.SplitWeil.HaarFactor
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.Transl
namespace GlobalTheory.DetEqv.Transl
theorem _root_.solution {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hf : IsLocallyConstant f) {K : Set X}
    (hK : IsCompact K) (h : ∀ x ∉ K, f x = 0) : f ∈ SB X := by
  refine ⟨hf, ?_⟩
  have hcl : IsClosed (Function.support f) := by
    have : Function.support f = (f ⁻¹' {0})ᶜ := by ext x; simp
    rw [this]
    exact (hf _).isClosed_compl
  refine hK.of_isClosed_subset (isClosed_tsupport f) ?_
  rw [tsupport, hcl.closure_eq]
  intro x hx
  by_contra hx'
  exact hx (h x hx')
end GlobalTheory.DetEqv.Transl
