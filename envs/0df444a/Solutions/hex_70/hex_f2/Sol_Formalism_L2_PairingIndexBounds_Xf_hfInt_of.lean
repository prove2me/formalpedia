-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.hfInt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:02:33.023927+00:00
-- url     : https://prove2.me/submissions/0b8ea03d-5ec0-42a6-8bf6-c6d92d90ff30

import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
import Theorems.hex_61.hex_98.Thm_Formalism_L2_PairingIndexBounds_Xf_delta_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.PairingIndexBounds.Xf
theorem _root_.solution (hA : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.HfIntRec) {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
    (hcc : IsCurveIdeal D cc) (hδ : IsDiscriminantTwelfthRootOfIdealLattice D cc δ) {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)} (hL : admitted D N N' L L') :
    Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.HfInt (tor0 D cc δ) (La D (tor0 D cc δ) L L') :=
  hA D cc hcc δ hδ (delta_ne_zero D hcc hδ) N N' L L' hL
end Formalism.L2.PairingIndexBounds.Xf
