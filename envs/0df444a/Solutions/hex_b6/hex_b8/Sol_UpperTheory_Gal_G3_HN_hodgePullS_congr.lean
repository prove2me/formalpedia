-- Prove2me | solution 1 for UpperTheory.Gal.G3.HN.hodgePullS_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:40:07.829788+00:00
-- url     : https://prove2.me/submissions/8e610496-2971-46d4-a99d-8b216ccdcd02

import Definitions.hex_50.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CubeCechEquivalences_HodgeBC_map
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_52.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_OmegaPullSCompRight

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
open CategoryTheory Limits AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR
open UpperTheory UpperTheory.Gal UpperTheory.Gal.G3 UpperTheory.Gal.G3.HN
open PositivityTheory.AutomorphicGaloisHodgeTate.G8.HBC
variable {k k' : Type} [CommRing k] [CommRing k'] {φ : k →+* k'}
namespace UpperTheory.Gal.G3.HN
theorem _root_.solution {X X' : Scheme.{0}} {s : X ⟶ Sp k} {s' : X' ⟶ Sp k'} {u v : X' ⟶ X}
    (huv : u = v) (hu : u ≫ s = s' ≫ spMap φ) (hv : v ≫ s = s' ≫ spMap φ) (j q : ℕ)
    (x : hodgeH s j q) : hodgePullS hu j q x = hodgePullS hv j q x := by
  subst huv
  rfl
end UpperTheory.Gal.G3.HN
