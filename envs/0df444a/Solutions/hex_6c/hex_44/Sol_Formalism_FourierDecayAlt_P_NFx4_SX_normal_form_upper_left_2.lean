-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx4.SX.normal_form_upper_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:29:10.34362+00:00
-- url     : https://prove2.me/submissions/d7014b0d-23c5-4c05-aaaf-e19a645f9d07

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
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
theorem solution (d : Q.NFData P A) (Y : ℂ) : d.QQ Y 0 0 = d.L.GGi * (d.κ fun ρ => M.wC P ρ Y) +
    d.L.GG * d.x Y * d.L.m0 Y * d.L.l0 Y + d.L.GG * d.L.m0 Y * d.L.GGi * d.weightedSumBis Y + d.S12 Y * d.L.l0 Y +
    d.L.GGi * d.S4 Y := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
