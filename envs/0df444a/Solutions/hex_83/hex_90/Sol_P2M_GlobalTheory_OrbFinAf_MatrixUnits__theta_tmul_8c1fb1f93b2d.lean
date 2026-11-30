-- Prove2me | solution 1 for P2M_GlobalTheory_OrbFinAf_MatrixUnits__theta_tmul_8c1fb1f93b2d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:05:16.590261+00:00
-- url     : https://prove2.me/submissions/7c456aef-cd35-4d5e-9133-35599724c791

import Mathlib
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntVZero
import Definitions.hex_39.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralTensorPointsSharpStableRing
import Definitions.hex_f3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupActionRingHom
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_2e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinLocalOrderTensorPadicMatrixAlmostAllStatement
import Definitions.hex_7a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulMemSpan
import Definitions.hex_42.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralMatrixUnitsAtPlaces

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbFinAf GlobalTheory.OrbFinAf.MatrixUnits₂
open Rat.HeightOneSpectrum
namespace GlobalTheory.OrbFinAf.MatrixUnits₂
theorem _root_.solution (p : ℕ) [Fact p.Prime] (G : HTGroup p) (v : AwayP p) [Fact (primesEquiv v.1 : ℕ).Prime]
    (r : ℚ_[(primesEquiv v.1 : ℕ)]) (c : G.C) :
    theta p G v (r ⊗ₜ c) = (adicCompletion.padicEquiv v.1).symm r ⊗ₜ c := rfl
end GlobalTheory.OrbFinAf.MatrixUnits₂
