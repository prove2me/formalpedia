-- Prove2me | solution 1 for GlobalTheory.WholeFlag.minorAt_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:54:36.319454+00:00
-- url     : https://prove2.me/submissions/663fa1d2-3212-4a23-bf17-c3b477048068

import Mathlib
import Definitions.hex_36.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfFlag
import Definitions.hex_a0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorAtZero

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
open GlobalTheory GlobalTheory.WholeFlag
namespace GlobalTheory.WholeFlag
theorem _root_.solution {K : Type} [CommRing K] {n g : ℕ} (H : Matrix (Fin n) (Fin g) K) (σ : Fin 0 → Fin n) :
    minorAt H 0 (Nat.zero_le g) σ = 1 :=
  Matrix.det_isEmpty
end GlobalTheory.WholeFlag
