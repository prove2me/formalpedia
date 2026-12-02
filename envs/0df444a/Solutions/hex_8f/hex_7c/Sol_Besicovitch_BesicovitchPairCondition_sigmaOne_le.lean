-- Prove2me | solution 1 for Besicovitch.BesicovitchPairCondition.sigmaOne_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:54:47.701354+00:00
-- url     : https://prove2.me/submissions/8797a53e-4e0e-49a9-9d1d-c5f8bcb8fa81

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_c7.hex_2c.Def_Besicovitch_BPC_Rectifiability
public import Definitions.hex_d9.hex_2f.Def_Besicovitch_BPC_SixPointTransfer
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_92.hex_bb.Def_Besicovitch_Main_Bound
public import Theorems.hex_19.hex_dd.Thm_Besicovitch_BesicovitchPairCondition_forcesOneRectifiability
public import Theorems.hex_92.hex_04.Thm_Besicovitch_sigmaOne_le_of_forall_gt


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
namespace Besicovitch
namespace BesicovitchPairCondition
theorem _root_.solution {s : ℝ} (hpair : BesicovitchPairCondition E s)
    (hs : 0 < s) (hs_one : s < 1) : sigmaOne E ≤ s := by
  apply sigmaOne_le_of_forall_gt E hs.le
  intro gamma hs_gamma
  exact hpair.forcesOneRectifiability hs hs_one hs_gamma
end BesicovitchPairCondition
end Besicovitch
