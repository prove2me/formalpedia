-- Prove2me | solution 1 for GlobalTheory.TwU.DatLoc.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:14:13.693122+00:00
-- url     : https://prove2.me/submissions/f556cdfe-1a21-40b6-8722-3b6700a93ea9

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {a b : ℕ} {SS : Finset (HeightOneSpectrum (𝓞 D.host.E))} {cl : ℕ}
  {N : Submodule (𝓞 D.host.E) (Fin a → D.host.E)} {N' : Submodule (𝓞 D.host.E) (Fin b → D.host.E)}
namespace GlobalTheory.TwU
namespace DatLoc
theorem _root_.solution {Ξ Ξ' : Formalism.L2.Col.HomE D.host.E a b → ℂ} (h : DatLoc D cc SS cl N N' Ξ) (h' : DatLoc D cc SS cl N N' Ξ') :
    DatLoc D cc SS cl N N' fun x => Ξ x + Ξ' x :=
  fun x x' hx => by
    show Ξ x + Ξ' x = Ξ x' + Ξ' x'
    rw [h x x' hx, h' x x' hx]
end DatLoc
end GlobalTheory.TwU
