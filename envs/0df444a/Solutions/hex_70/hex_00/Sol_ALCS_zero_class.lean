-- Prove2me | solution 1 for ALCS.zero_class
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:19:09.910291+00:00
-- url     : https://prove2.me/submissions/2848cd1a-8ed7-4af7-a871-3fa12e2bf3cb

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_3c.hex_0e.Def_ALCS_Background_Phillips
public import Definitions.hex_b3.hex_ec.Def_ALCS_ZeroClass
public import Theorems.hex_d6.hex_fc.Thm_ALCS_ZeroClassProof_doubling
public import Theorems.hex_89.hex_c8.Thm_ALCS_ZeroClassProof_Pulse_norm_input
public import Theorems.hex_68.hex_50.Thm_ALCS_ZeroClassProof_h_tendsto
public import Theorems.hex_07.hex_11.Thm_ALCS_ZeroClassProof_ell_nonneg
public import Theorems.hex_e9.hex_53.Thm_ALCS_ZeroClassProof_exists_norm_lt
public import Theorems.hex_11.hex_80.Thm_ALCS_ZeroClassProof_norm_Phi_tendsto
public import Theorems.hex_c6.hex_89.Thm_ALCS_ZeroClassProof_x_norm_tendsto
public import Theorems.hex_51.hex_92.Thm_ALCS_ZeroClassProof_x_moves_tendsto
public import Theorems.hex_8e.hex_0a.Thm_ALCS_norm_Phi_mono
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
open ZeroClassProof
namespace ALCS
theorem _root_.solution [CompleteSpace X] [CompleteSpace U] (S : ALCS 𝕜 X U ∞) :
    S.IsZeroClass := by
  have hx := x_norm_tendsto S
  have hm := x_moves_tendsto S
  have htwo : Tendsto (fun n => ‖S.Φ (2 * h S n)‖) atTop (𝓝 (ell S)) :=
    norm_Phi_tendsto S (fun n => 2 * h S n)
      (fun n => mul_pos (by norm_num) (h_pos S n))
      (by simpa only [mul_zero] using (h_tendsto S).const_mul 2)
  have hineq : ∀ n, 2 * ‖x S n‖ ≤ ‖S.Φ (2 * h S n)‖ +
      ‖S.T (h S n) (x S n) - x S n‖ := by
    intro n
    exact doubling S (h_pos S n).le (data S n).pulse.input
      (data S n).pulse.norm_input
  have hlimit : 2 * ell S ≤ ell S := by
    have hleft := hx.const_mul 2
    have hright := htwo.add hm
    have hle := le_of_tendsto_of_tendsto hleft hright
      (Filter.Eventually.of_forall hineq)
    simpa only [add_zero] using hle
  have hell : ell S = 0 := by
    have := ell_nonneg S
    linarith
  rw [IsZeroClass, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨τ, hτ, hnormτ⟩ := exists_norm_lt S ε hε
  rw [hell, zero_add] at hnormτ
  refine ⟨τ, hτ, fun t ht hdist => ?_⟩
  have ht0 : 0 ≤ t := ht
  have htτ : t < τ := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg ht0] using hdist
  have hsmall : ‖S.Φ t‖ < ε :=
    lt_of_le_of_lt (norm_Phi_mono S ht0 htτ.le) hnormτ
  simpa using hsmall
end ALCS
