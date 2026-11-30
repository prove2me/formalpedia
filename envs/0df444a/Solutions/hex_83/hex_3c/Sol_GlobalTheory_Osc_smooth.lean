-- Prove2me | solution 1 for GlobalTheory.Osc.smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:28:50.56613+00:00
-- url     : https://prove2.me/submissions/48c2dd6f-249e-4780-a953-46383740f6dd

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_91.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousOfDense
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Definitions.hex_fd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoverTensorHom
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Theorems.hex_c7.hex_25.Thm_GlobalTheory_Osc_isDer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open Formalism.BasicNotions.TH MvPolynomial GlobalTheory.FockAlg
open scoped Matrix
open Oscillator
attribute [instance] Osc.nacg Osc.ips Osc.cs
open GlobalTheory.Osc
variable {P Q : ℕ} {T0 : GrpData P Q}
namespace GlobalTheory.Osc
theorem _root_.solution (O : Osc P Q T0) (f : OscPol P Q) : Smooth T0 O.Om (O.ι f) :=
  ⟨LinearMap.range O.ι, ⟨f, rfl⟩, by
    rintro _ ⟨g, rfl⟩ Z hZ
    exact ⟨_, ⟨_, rfl⟩, O.isDer hZ g⟩⟩
end GlobalTheory.Osc
