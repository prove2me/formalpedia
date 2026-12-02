-- Prove2me | solution 1 for Besicovitch.exists_transfer_parameters
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:23:52.836157+00:00
-- url     : https://prove2.me/submissions/450348df-2dab-4159-bb56-cc037bb1c8a7

module
public import Mathlib.Data.Real.Basic
public import Definitions.hex_92.hex_e5.Def_Besicovitch_BPC_Parameters

set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
namespace Besicovitch
theorem _root_.solution {s β : ℝ} (hs : 0 < s) (hsβ : s < β) :
    ∃ q γ : ℝ, 0 < q ∧ q < 1 ∧ s / β < q ∧ 0 < γ ∧ γ < β ∧ s < γ * q := by
  have hβ : 0 < β := hs.trans hsβ
  have hs_div_beta : 0 < s / β := div_pos hs hβ
  have hs_div_beta_lt_one : s / β < 1 := (div_lt_one hβ).2 hsβ
  obtain ⟨q, hsq, hq1⟩ := exists_between hs_div_beta_lt_one
  have hq : 0 < q := hs_div_beta.trans hsq
  have hs_lt_beta_q : s < β * q := by
    simpa [mul_comm] using (div_lt_iff₀ hβ).1 hsq
  have hs_div_q_lt_beta : s / q < β := (div_lt_iff₀ hq).2 <| by
    simpa [mul_comm] using hs_lt_beta_q
  obtain ⟨γ, hsγ, hγβ⟩ := exists_between hs_div_q_lt_beta
  refine ⟨q, γ, hq, hq1, hsq, ?_, hγβ, ?_⟩
  · exact (div_pos hs hq).trans hsγ
  · exact (div_lt_iff₀ hq).1 hsγ
end Besicovitch
