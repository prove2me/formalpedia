-- Prove2me | solution 1 for GlobalTheory.Orb.IsRegClosed.of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:57:10.699652+00:00
-- url     : https://prove2.me/submissions/08d89cc9-0c5c-4ec0-9a0f-00612b47c841

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SecondCountableAndT2LocalField
import Definitions.hex_68.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeftMulMatrixTransfer
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Theorems.hex_91.hex_e3.Thm_GlobalTheory_Orb_isMulRightInvariant_cent
import Theorems.hex_d6.hex_d6.Thm_GlobalTheory_ClassParam_exists_cyclic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Matrix Polynomial GlobalTheory.AdelicU NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.ClassParam (krylov exists_cyclic)
open Formalism.UG (cT IsHerm cT_mul cT_one)
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.Orb
namespace GlobalTheory.Orb
namespace IsRegClosed
theorem _root_.solution {H : Type} [Group H] [TopologicalSpace H] {g : H} (h1 : IsMulCommutative (cent g))
    (h2 : IsClosed (range fun x : H => x⁻¹ * g * x)) (h3 : IsProperOrbit (cent g) g) : IsRegClosed g :=
  ⟨h1, fun dt _ => isMulRightInvariant_cent h1 dt, h2, h3⟩
end IsRegClosed
end GlobalTheory.Orb
