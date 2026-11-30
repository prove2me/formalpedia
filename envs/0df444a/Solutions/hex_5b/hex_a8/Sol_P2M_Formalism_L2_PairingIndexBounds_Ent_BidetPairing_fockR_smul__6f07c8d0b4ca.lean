-- Prove2me | solution 1 for P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_fockR_smul__6f07c8d0b4ca
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:08:55.745705+00:00
-- url     : https://prove2.me/submissions/aeaad5fa-ea8e-4d17-bf43-7176903a303f

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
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
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
open Formalism.L2.PairingIndexBounds.Ent.BidetPairing
namespace Formalism.L2.PairingIndexBounds.Ent.BidetPairing
theorem _root_.solution {σ R : Type} [CommRing R] (a : R) (f g : MvPolynomial σ R) : fockR (a • f) g = a * fockR f g :=
  (Top.fockRBilin σ R f 0 g a).2.1
end Formalism.L2.PairingIndexBounds.Ent.BidetPairing
