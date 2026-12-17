-- Prove2me | solution 1 for GlobalTheory.HTLine.GrMinor.map_minor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:39:20.868351+00:00
-- url     : https://prove2.me/submissions/c6025306-518c-4107-a6be-9a2e639caa2f

import Mathlib
import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPRatio
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_df.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SuccessiveMinimaPositiveNorms
import Definitions.hex_4a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PresentationTangentCombination

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.HTLine
open Formalism.MainNotions.DIV.Cons (intO SCF)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HTLine GlobalTheory.HTLine.GrMinor
open GlobalTheory.LineNorm
namespace GlobalTheory.HTLine.GrMinor
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (ψ : R →+* S) {m g k : ℕ} (a : Fin m → Fin g → R)
    (hk : k ≤ m) (s : Fin k → Fin g) : ψ (minor a hk s) = minor (fun l i => ψ (a l i)) hk s := by
  unfold minor
  rw [RingHom.map_det]
  rfl
end GlobalTheory.HTLine.GrMinor
