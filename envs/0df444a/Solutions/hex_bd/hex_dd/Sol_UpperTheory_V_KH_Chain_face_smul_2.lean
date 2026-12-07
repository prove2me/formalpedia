-- Prove2me | solution 2 for UpperTheory.V.KH.Chain.face_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:43:19.98295+00:00
-- url     : https://prove2.me/submissions/e77601a0-f8e6-4dac-bf86-02d5c5a5bf37

import Mathlib
import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory
open UpperTheory UpperTheory.V UpperTheory.V.KH
theorem solution {G P : Type} [Group G] [Preorder P] [MulAction G P]
    [CovariantClass G P (· • ·) (· < ·)] (p : ℕ) (i : Fin (p + 2)) (g : G)
    (c : Chain P (p + 1)) : Chain.face P p i (g • c) = g • Chain.face P p i c := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
