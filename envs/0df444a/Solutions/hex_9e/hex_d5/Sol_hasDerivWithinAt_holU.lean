-- Prove2me | solution 1 for hasDerivWithinAt_holU
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:39:08.243229+00:00
-- url     : https://prove2.me/submissions/13013d1f-0f21-4810-acd9-b9ff59b64a4d

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_80.hex_88.Thm_hasDerivWithinAt_holH

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) :
    HasDerivWithinAt (holU G k) (star ((-(I * k ^ 2 / 2)) •
      (star (holR G k r) * holV G k r * holA G k r * holR G k r))) (Ico 0 1) r :=
  (hasDerivWithinAt_holH k hG hr).star
