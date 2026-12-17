-- Prove2me | solution 1 for GlobalTheory.ConstLat.supN_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:40:12.849939+00:00
-- url     : https://prove2.me/submissions/72bfd7b0-3614-4f2c-bd38-ca8b39b4eea7

import Mathlib
import Definitions.hex_a0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorAtZero
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastNeZeroG
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW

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
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag
open GlobalTheory.WholeFlag
open GlobalTheory GlobalTheory.ConstLat
variable {K : Type} [Field K] (w : AbsoluteValue K ℝ)
namespace GlobalTheory.ConstLat
theorem _root_.solution {n : ℕ} {x : Fin n → K} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, w (x i) ≤ r) : supN w x ≤ r :=
  Real.iSup_le h hr
end GlobalTheory.ConstLat
