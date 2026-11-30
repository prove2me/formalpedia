-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.Dy.blkF_ne_inl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:18:35.617091+00:00
-- url     : https://prove2.me/submissions/b3784b2c-3d7f-42be-bd5e-67d73cf14c81

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_2f.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ModelDyWeights

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.Dy
variable {Ψ : Type} {p q : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.Dy
theorem _root_.solution (K₀ : Type) (r : Ψ × Fin (p + q)) (k : K₀) : blkF Ψ p q K₀ r ≠ some (.inl k) := by
  delta blkF
  split_ifs <;> simp
end GlobalTheory.CompanionTheory.Ar.PB.FMX.Dy
