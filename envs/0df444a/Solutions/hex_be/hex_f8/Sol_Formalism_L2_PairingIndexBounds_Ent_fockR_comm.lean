-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.fockR_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:36:17.278691+00:00
-- url     : https://prove2.me/submissions/274dd637-ba7d-48e2-a61d-ed6b2f74cb87

import Definitions.hex_f4.hex_ad.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_InterpolationHolds
import Definitions.hex_1f.hex_05.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_FockRSmulLeft
import Theorems.hex_1e.hex_3d.Thm_Formalism_L2_G_Model_TS_Top_fockRBilin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.MainNotions.G
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution {σ R : Type} [CommRing R] (f g : MvPolynomial σ R) : fockR f g = fockR g f :=
  (Top.fockRBilin σ R f 0 g 0).2.2
end Formalism.L2.PairingIndexBounds.Ent
