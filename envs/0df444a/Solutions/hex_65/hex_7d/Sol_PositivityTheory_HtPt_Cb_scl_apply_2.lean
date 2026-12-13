-- Prove2me | solution 2 for PositivityTheory.HtPt.Cb.scl_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:51:21.172323+00:00
-- url     : https://prove2.me/submissions/39f32a1f-f7d6-4fc1-ae4e-d3a415e7ce39

import Mathlib
import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
import Definitions.hex_d0.hex_a6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoeffEvPowOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cb
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
variable {R : Type} [CommRing R] {σ : Type} [Finite σ]
theorem solution (w : σ → ℕ) (m : σ →₀ ℕ) (s : σ) : scl w m s = w s * m s := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold scl; first | rfl | simp_all | ring | omega | grind | aesop)
