-- Prove2me | solution 2 for GlobalTheory.TorsionFourier.charOfValues_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:41:39.16884+00:00
-- url     : https://prove2.me/submissions/da04b3a5-663b-4971-b13c-f76d17d1974f

import Mathlib
import Definitions.hex_3b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FourierExtractionTsumClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory
open GlobalTheory.TorsionFourier
variable {K X : Type} [Field K] [AddCommGroup X]
theorem solution {ι : Type} [Fintype ι] (b : Basis ι ℤ X) (u : ι → Kˣ) (x : X) :
    charOfValues b u (Multiplicative.ofAdd x) = ∏ i, u i ^ (b.repr x i) := by 
  rfl
