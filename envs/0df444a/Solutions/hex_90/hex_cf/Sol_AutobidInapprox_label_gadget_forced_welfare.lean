-- Prove2me | solution 1 for AutobidInapprox.label_gadget_forced_welfare
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:19:03.380353+00:00
-- url     : https://prove2.me/submissions/1df35c93-aff3-41f9-b34b-384db5395531

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets

noncomputable section
open Classical
open AutobidInapprox

theorem solution {L : Type} [Fintype L]
    (η M K : ℝ) (hη : 0 ≤ η) (hM : 1 ≤ M) (hK : 0 ≤ K)
    (T : ℕ) (hT : 1 ≤ T) (m : ℕ → L → ℝ) (x : ℕ → L → Option L → ℝ)
    (hseq : (labelGadget L η M K).IsAuctionSeq T m x) :
    η * (K + Fintype.card L) ≤ (labelGadget L η M K).seqWelfare T x := by
  set G := labelGadget L η M K with hG
  let c : Option L → ℝ := fun j => j.elim (η * K) (fun _ => η)
  have hval : ∀ i j, c j ≤ G.val i j := by
    intro i j
    cases j with
    | none => simp [c, hG, labelGadget]
    | some σ' =>
      simp only [c, hG, labelGadget, Option.elim]
      split_ifs <;> nlinarith
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hround : ∀ t ∈ Finset.Icc 1 T, ∑ j, c j ≤ ∑ i, ∑ j, x t i j * G.val i j := by
    intro t ht
    obtain ⟨-, hx, -, hfull⟩ := hseq t ht
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    calc c j = ∑ i, x t i j * c j := by rw [← Finset.sum_mul, hfull j, one_mul]
      _ ≤ ∑ i, x t i j * G.val i j :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hval i j) (hx i j).1
  have hcsum : ∑ j, c j = η * (K + Fintype.card L) := by
    rw [Fintype.sum_option]
    simp [c, Finset.sum_const, Finset.card_univ]
    ring
  have hcardT : ((Finset.Icc 1 T).card : ℝ) = T := by simp
  unfold Instance.seqWelfare
  rw [← hcsum, one_div, inv_mul_eq_div, le_div_iff₀ hTpos]
  calc (∑ j, c j) * T = ∑ t ∈ Finset.Icc 1 T, ∑ j, c j := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardT, mul_comm]
    _ ≤ _ := Finset.sum_le_sum hround
