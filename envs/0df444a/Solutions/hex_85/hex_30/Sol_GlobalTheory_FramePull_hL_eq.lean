-- Prove2me | solution 1 for GlobalTheory.FramePull.hL_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T15:47:00.075965+00:00
-- url     : https://prove2.me/submissions/f5027bd5-af14-40a4-927a-e1b21f5aa1b1

import Mathlib
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerSeriesExpIntegralCanonGaugeAdditiveSecond
import Theorems.hex_f3.hex_b1.Thm_GlobalTheory_FramePull_actK_mul
import Theorems.hex_8b.hex_8b.Thm_GlobalTheory_FramePull_actK_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
open GlobalTheory GlobalTheory.FramePull
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
  {k : Type} [CommRing k] [Algebra ℚ k] [Algebra R k] (B : FB R d O)
variable {B} {h : PS k 2 d}
omit [Algebra ℚ k]
namespace GlobalTheory.FramePull
theorem _root_.solution (w0 : O) : B.hL k h w0 = ev ![B.actK k 1, B.actK k w0] h := by
  rw [FB.hL, ← actK_one B, ← actK_mul, _root_.mul_one]
end GlobalTheory.FramePull
