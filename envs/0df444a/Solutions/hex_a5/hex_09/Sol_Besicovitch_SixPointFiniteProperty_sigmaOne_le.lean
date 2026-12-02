-- Prove2me | solution 1 for Besicovitch.SixPointFiniteProperty.sigmaOne_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:56:54.250515+00:00
-- url     : https://prove2.me/submissions/804e2f51-e920-4748-9d96-ba6ac87ae6cb

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_c7.hex_2c.Def_Besicovitch_BPC_Rectifiability
public import Definitions.hex_d9.hex_2f.Def_Besicovitch_BPC_SixPointTransfer
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_92.hex_bb.Def_Besicovitch_Main_Bound
public import Theorems.hex_78.hex_fa.Thm_Besicovitch_SixPointFiniteProperty_forcesOneRectifiability_of_gt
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
namespace SixPointFiniteProperty
theorem _root_.solution {s : ℝ}
    (hfinite : SixPointFiniteProperty E s) (hs : 0 < s) (hs_one : s < 1) :
    sigmaOne E ≤ s :=
  sigmaOne_le_of_forall_gt E hs.le
    fun _ hs_gamma ↦ hfinite.forcesOneRectifiability_of_gt hs hs_one hs_gamma
end SixPointFiniteProperty
end Besicovitch
