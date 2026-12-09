-- Prove2me | solution 1 for GlobalTheory.LocSW.Lin.linOm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T20:37:40.236093+00:00
-- url     : https://prove2.me/submissions/8865757b-0d91-4442-8e16-6bddf6d46ae7

import Mathlib
import Definitions.hex_27.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemKFinOfIsLocallyConstant
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_e3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantLinOm
import Definitions.hex_96.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantLinOm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM MeasureTheory Matrix ValuativeRel Filter
open scoped Topology
open GlobalTheory GlobalTheory.LocSW GlobalTheory.LocSW.Lin
variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A] {c : A →ₐ[k] A} {δ : A} {β ν κ : Type} [Fintype β]
  [DecidableEq β] [Fintype ν] [DecidableEq ν] [Fintype κ] {JB : Matrix β β A} [Invertible (2 : k)]
omit [Fintype κ] [Invertible (2 : k)]
namespace GlobalTheory.LocSW.Lin
theorem _root_.solution (e : (β → A) ≃ₗ[k] (κ → k)) (h : UG c JB) (φ : (κ → k) → ℂ) (x : κ → k) :
    linOm c JB e h φ x = φ (actC e (h : GL β A)⁻¹ x) := rfl
end GlobalTheory.LocSW.Lin
