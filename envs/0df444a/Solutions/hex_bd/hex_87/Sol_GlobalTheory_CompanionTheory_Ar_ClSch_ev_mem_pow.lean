-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ClSch.ev_mem_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:31:27.154915+00:00
-- url     : https://prove2.me/submissions/f7a3b4c8-b6de-4a79-8d89-638579299422

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel
import Theorems.hex_30.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_ev_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open Polynomial HomogeneousLocalization
variable {Ω : Type} [Field Ω] {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}
namespace GlobalTheory.CompanionTheory.Ar.ClSch
theorem _root_.solution {n : ℕ} {a : rees o x} (ha : a ∈ grading o x n) : ev a ∈ coordSpan o x ^ n := by
  rw [ev_of_mem ha]
  exact a.2 n
end GlobalTheory.CompanionTheory.Ar.ClSch
