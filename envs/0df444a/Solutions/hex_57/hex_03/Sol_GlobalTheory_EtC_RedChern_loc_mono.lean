-- Prove2me | solution 1 for GlobalTheory.EtC.RedChern.loc_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:15:44.657271+00:00
-- url     : https://prove2.me/submissions/c7eebd4a-7410-4d37-b7ba-55a50a75eb7b

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_75.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientReductionFirstChernClassTateTwistAltI

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.RedChern
namespace GlobalTheory.EtC.RedChern
theorem _root_.solution {U : Scheme.{0}} {P P' : ∀ V : Scheme.{0}, (V ⟶ U) → Prop} (h : Loc U P)
    (hP : ∀ V g, P V g → P' V g) : Loc U P' := by
  obtain ⟨S, hS, hP0⟩ := h
  exact ⟨S, hS, fun V g hg => hP V g (hP0 V g hg)⟩
end GlobalTheory.EtC.RedChern
