-- Prove2me | solution 1 for ALCS.ZeroClassProof.Pulse.norm_input
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:14:31.827615+00:00
-- url     : https://prove2.me/submissions/0440db53-4649-44f8-b28a-a0b0e1174996

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_3c.hex_0e.Def_ALCS_Background_Phillips
public import Definitions.hex_b3.hex_ec.Def_ALCS_ZeroClass
public import Theorems.hex_70.hex_fe.Thm_ALCS_norm_toLp_le


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
open scoped BigOperators
variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
open ALCS
open ALCS.ZeroClassProof
variable (S : ALCS 𝕜 X U ∞)
open ALCS.ZeroClassProof.Pulse
variable {h : ℝ} (P : Pulse U h)
namespace ALCS.ZeroClassProof.Pulse
theorem _root_.solution : ‖P.input‖ ≤ 1 :=
  norm_toLp_le _ (by norm_num) P.bound
end ALCS.ZeroClassProof.Pulse
