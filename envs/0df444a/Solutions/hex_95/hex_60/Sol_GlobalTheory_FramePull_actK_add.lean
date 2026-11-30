-- Prove2me | solution 1 for GlobalTheory.FramePull.actK_add
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T17:03:20.781851+00:00
-- url     : https://prove2.me/submissions/af89b3f7-7f81-485f-a79e-19c1ab1fd469

import Mathlib
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerSeriesExpIntegralCanonGaugeAdditiveSecond
import Theorems.hex_9e.hex_73.Thm_GlobalTheory_FramePull_map_ev_eq
import Theorems.hex_bb.hex_8c.Thm_GlobalTheory_FramePull_cz2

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
omit [Algebra ℚ k]
namespace GlobalTheory.FramePull
theorem _root_.solution (a b : O) : B.actK k (a + b) = addOf (B.FK k) (B.actK k a) (B.actK k b) := by
  funext i
  simp only [FB.actK, B.A.add_act, addOf]
  rw [map_ev_eq _ (cz2 (B.A.const a) (B.A.const b))]
  congr 1
  funext j; fin_cases j <;> rfl
end GlobalTheory.FramePull
