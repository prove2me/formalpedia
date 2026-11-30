-- Prove2me | solution 1 for ALCS.ZeroClassProof.x_moves_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:18:31.633803+00:00
-- url     : https://prove2.me/submissions/e693c80e-d39e-49c0-b370-9267e9c8fb8a

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_3c.hex_0e.Def_ALCS_Background_Phillips
public import Definitions.hex_b3.hex_ec.Def_ALCS_ZeroClass
public import Theorems.hex_ca.hex_97.Thm_ALCS_ZeroClassProof_err_tendsto
public import Theorems.hex_df.hex_15.Thm_ALCS_ZeroClassProof_h_le_quarter
public import Theorems.hex_68.hex_50.Thm_ALCS_ZeroClassProof_h_tendsto
public import Theorems.hex_3f.hex_60.Thm_ALCS_ZeroClassProof_packedOperator_close
public import Theorems.hex_92.hex_a8.Thm_C0Semigroup_exists_exp_bound
public import Theorems.hex_05.hex_f9.Thm_Phillips_chi_apply
public import Theorems.hex_19.hex_aa.Thm_Phillips_e_apply
public import Theorems.hex_5a.hex_3e.Thm_Phillips_uniform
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
theorem _root_.solution [CompleteSpace X] :
    Tendsto (fun n => ‖S.T (h S n) (x S n) - x S n‖) atTop (𝓝 0) := by
  obtain ⟨ω, hω, M, hM, hbound⟩ := S.toC0Semigroup.exists_exp_bound
  let K : ℝ := M * Real.exp ω
  have hM0 : 0 ≤ M := le_trans (by norm_num) hM
  have hK : 0 ≤ K := mul_nonneg hM0 (Real.exp_pos _).le
  have hTbound : ∀ n, ‖S.T (h S n)‖ ≤ K := by
    intro n
    calc
      ‖S.T (h S n)‖ ≤ M * Real.exp (ω * h S n) :=
        hbound _ (h_pos S n).le
      _ ≤ M * Real.exp ω := by
        apply mul_le_mul_of_nonneg_left _ hM0
        apply Real.exp_le_exp.2
        have hn : h S n ≤ 1 := le_trans (h_le_quarter S n) (by norm_num)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hn hω
      _ = K := rfl
  let A : ℕ → X →L[𝕜] X :=
    fun n => S.T (h S n) - ContinuousLinearMap.id 𝕜 X
  have hAbound : ∀ n, ‖A n‖ ≤ K + 1 := by
    intro n
    calc
      ‖A n‖ ≤ ‖S.T (h S n)‖ + ‖ContinuousLinearMap.id 𝕜 X‖ := norm_sub_le _ _
      _ ≤ K + 1 := add_le_add (hTbound n) (ContinuousLinearMap.norm_id_le)
  have hPhillips : Tendsto
      (fun n => ‖A n (packedOperator S (Phillips.e n))‖) atTop (𝓝 0) := by
    exact Phillips.uniform (packedOperator S) S.T S.T_cont
      (h S) (fun n => (h_pos S n).le) (h_tendsto S)
  have herror : ∀ n, ‖S.T (h S n) (x S n) - x S n‖ ≤
      ‖A n (packedOperator S (Phillips.e n))‖ + (K + 1) * err n := by
    intro n
    let y := packedOperator S (Phillips.e n)
    have hxy : ‖x S n - y‖ ≤ err n := by
      rw [norm_sub_rev]
      exact packedOperator_close S n
    have hsplit : A n (x S n) = A n y + A n (x S n - y) := by
      rw [map_sub]
      abel
    calc
      ‖S.T (h S n) (x S n) - x S n‖ = ‖A n (x S n)‖ := rfl
      _ = ‖A n y + A n (x S n - y)‖ := congrArg norm hsplit
      _ ≤ ‖A n y‖ + ‖A n (x S n - y)‖ := norm_add_le _ _
      _ ≤ ‖A n y‖ + ‖A n‖ * ‖x S n - y‖ :=
        add_le_add le_rfl ((A n).le_opNorm _)
      _ ≤ ‖A n y‖ + (K + 1) * err n := by
        apply add_le_add le_rfl
        exact mul_le_mul (hAbound n) hxy (norm_nonneg _) (by linarith)
  apply squeeze_zero (fun n => norm_nonneg _) herror
  simpa only [mul_zero, add_zero] using
    hPhillips.add (err_tendsto.const_mul (K + 1))
end ALCS.ZeroClassProof
