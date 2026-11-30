-- Prove2me | solution 1 for ALCS.ZeroClassProof.ell_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:16:44.262213+00:00
-- url     : https://prove2.me/submissions/c1b83b67-612f-4709-8478-4e93dc95398b

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_3c.hex_0e.Def_ALCS_Background_Phillips
public import Definitions.hex_b3.hex_ec.Def_ALCS_ZeroClass
public import Theorems.hex_a4.hex_6d.Thm_ALCS_ZeroClassProof_normRange_bddBelow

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
namespace ALCS.ZeroClassProof
theorem _root_.solution (t : ℝ) (ht : 0 < t) : ell S ≤ ‖S.Φ t‖ :=
  csInf_le (normRange_bddBelow S) ⟨t, ht, rfl⟩
end ALCS.ZeroClassProof
