-- Prove2me | solution 1 for Auto.aux_reduction_integrable_finset_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:47:17.191199+00:00
-- url     : https://prove2.me/submissions/4384cfb4-82bb-4901-b4e2-65c2dc9f6418

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {α : Type*} (Q : Finset α)
    (f : α → ℝ → ℝ) (hf : ∀ q ∈ Q, Integrable (f q)) :
    Integrable (fun p : ℝ => ∑ q ∈ Q, f q p) := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | insert q Q hq ih =>
      simp only [Finset.sum_insert hq]
      apply Integrable.add
      · exact hf q (by simp)
      · apply ih
        intro q hqmem
        exact hf q (by simp [hqmem])
end Auto
