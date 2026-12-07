-- Prove2me | solution 2 for LateralTheory.E.D2.ChernPf.cast_rfl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:09:34.737552+00:00
-- url     : https://prove2.me/submissions/cabec9aa-1c94-413f-9019-3b482ba657a1

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_1c.hex_ad.Def_Development_EtaleCohomology_EtaleSheaves_LeafChernPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.D2 LateralTheory.E.D2.ChernPf
theorem solution {q : ℕ} {E : Spc} {n i : ℤ} (x : Ht q E n i) (h1 : n = n) (h2 : i = i) : x.cast h1 h2 = x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
