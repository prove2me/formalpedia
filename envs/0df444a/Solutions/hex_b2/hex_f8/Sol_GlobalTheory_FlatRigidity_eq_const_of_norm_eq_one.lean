-- Prove2me | solution 1 for GlobalTheory.FlatRigidity.eq_const_of_norm_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:11:39.129458+00:00
-- url     : https://prove2.me/submissions/9e476aa8-2971-48cb-9d3b-d58195c4d838

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_05.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveClosedOneFormStatement
import Definitions.hex_6c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicIsRealPartHolomorphicStatement
import Definitions.hex_a5.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplyConnectedCoverStatement
import Definitions.hex_90.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricTranslationInvariantStatement
import Definitions.hex_43.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricChernFlatAltBis
import Definitions.hex_fd.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcSubOfContDiffOnStatement
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCharacterEqExpRiemannFormStatement
import Definitions.hex_3c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapRigidity
import Theorems.hex_f0.hex_c4.Thm_GlobalTheory_PrimLift_Etale_proj_mk
import Theorems.hex_04.hex_47.Thm_GlobalTheory_PrimLift_Etale_val_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PrimLift.Etale.proj_mk
attribute [local simp] GlobalTheory.PrimLift.Etale.val_mk



set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatRigidity
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.FlatRigidity
theorem _root_.solution {B : Set E} (hB : IsOpen B) (hc : IsPreconnected B)
    (f : Pt E g → ℂ) (hf : DifferentiableOn ℂ f (cov B g)) (h1 : ∀ P ∈ cov B g, ‖f P‖ = 1) :
    ∃ c : ℂ, ∀ P ∈ cov B g, f P = c := by
  rcases (cov B g).eq_empty_or_nonempty with he | ⟨P₀, hP₀⟩
  · exact ⟨0, fun P hP => by simp [he] at hP⟩
  refine ⟨f P₀, fun P hP => ?_⟩
  have hpc : IsPreconnected (cov B g) := hc.prod isPreconnected_univ
  have hm : IsMaxOn (norm ∘ f) (cov B g) P₀ := fun P hP => by
    simp [Function.comp, h1 P hP, h1 P₀ hP₀]
  exact Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hpc (hB.prod isOpen_univ) hf hP₀ hm hP
end GlobalTheory.FlatRigidity
