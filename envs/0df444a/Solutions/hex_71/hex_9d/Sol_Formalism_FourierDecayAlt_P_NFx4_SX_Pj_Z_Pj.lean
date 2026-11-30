-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.Pj_Z_Pj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:57:27.322195+00:00
-- url     : https://prove2.me/submissions/d4163221-5be4-4863-a18d-cfd781c0b526

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_4a.hex_a5.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_Pj_idem
import Theorems.hex_03.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_Pj_idem
import Theorems.hex_28.hex_c9.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_comm_Pj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution {Z : A} (hZ : ∀ f, Commute (d.κ f) Z) (ρ : M.Ty P) : Pj d.κ ρ * Z * Pj d.κ ρ = Z * Pj d.κ ρ := by
  rw [comm_Pj hd hZ, mul_assoc, Pj_idem]
end Formalism.FourierDecayAlt.P.NFx4.SX
