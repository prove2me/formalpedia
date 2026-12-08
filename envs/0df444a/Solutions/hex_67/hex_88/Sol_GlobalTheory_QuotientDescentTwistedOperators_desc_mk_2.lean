-- Prove2me | solution 2 for GlobalTheory.QuotientDescentTwistedOperators.desc_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:35:48.909483+00:00
-- url     : https://prove2.me/submissions/fc0a7af3-82c7-4116-ad44-40b8d6d5225b

import Mathlib
import Definitions.hex_73.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DescMk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.QuotientDescentTwistedOperators
open Topology
theorem solution {G : Type} [AddCommGroup G] [TopologicalSpace G] (Γ : AddSubgroup G)
    (f : G → ℂ) (hf : Continuous f) (hΓ : ∀ γ ∈ Γ, ∀ x, f (γ + x) = f x) (x : G) :
    desc Γ f hf hΓ (QuotientAddGroup.mk x) = f x := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold desc; try unfold QuotientAddGroup.mk; first | fun_prop | continuity | measurability | simp_all | aesop)
