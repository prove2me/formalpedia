-- Prove2me | solution 1 for ALCS.ZeroClassProof.h_geometric
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:22.413438+00:00
-- url     : https://prove2.me/submissions/616384e9-1555-4a14-90bc-e97a27106537

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_3c.hex_0e.Def_ALCS_Background_Phillips
public import Definitions.hex_b3.hex_ec.Def_ALCS_ZeroClass
public import Theorems.hex_ac.hex_87.Thm_ALCS_ZeroClassProof_h_zero
public import Theorems.hex_6f.hex_11.Thm_ALCS_ZeroClassProof_h_succ_le
public import Theorems.hex_05.hex_f9.Thm_Phillips_chi_apply
public import Theorems.hex_19.hex_aa.Thm_Phillips_e_apply
attribute [local simp] Phillips.chi_apply
attribute [local simp] Phillips.e_apply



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
theorem _root_.solution (n : ℕ) : h S n ≤ err n / 4 := by
  induction n with
  | zero => simp [h_zero, err]
  | succ n ih =>
    have := h_succ_le S n
    dsimp [err] at ih ⊢
    rw [pow_succ]
    linarith
end ALCS.ZeroClassProof
