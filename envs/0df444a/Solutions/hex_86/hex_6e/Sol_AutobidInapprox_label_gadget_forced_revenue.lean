-- Prove2me | solution 1 for AutobidInapprox.label_gadget_forced_revenue
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:13:45.520853+00:00
-- url     : https://prove2.me/submissions/a194ef9a-925f-4944-a478-34598348ecaf

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets

noncomputable section
open Classical
open AutobidInapprox

theorem solution {L : Type} [Fintype L] [Nontrivial L]
    (η M K : ℝ) (hη : 0 ≤ η) (hM : 1 ≤ M) (hK : 0 ≤ K)
    (T : ℕ) (hT : 1 ≤ T) (m : ℕ → L → ℝ) (x : ℕ → L → Option L → ℝ)
    (hseq : (labelGadget L η M K).IsAuctionSeq T m x) :
    η * (K + Fintype.card L) ≤ (labelGadget L η M K).seqRevenue T m x := by
  set G := labelGadget L η M K with hG
  -- lower bound on each item's value for everybody
  let c : Option L → ℝ := fun j => j.elim (η * K) (fun _ => η)
  have hval : ∀ i j, c j ≤ G.val i j := by
    intro i j
    cases j with
    | none => simp [c, hG, labelGadget]
    | some σ' =>
      simp only [c, hG, labelGadget, Option.elim]
      split_ifs <;> nlinarith
  have hc0 : ∀ j, 0 ≤ c j := fun j => by cases j <;> simp [c] <;> positivity
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  -- per round, per item: every winner pays at least c j
  have hho : ∀ t ∈ Finset.Icc 1 T, ∀ i j, c j ≤ G.highestOther (m t) i j := by
    intro t ht i j
    obtain ⟨hm, -, -, -⟩ := hseq t ht
    obtain ⟨i', hi'⟩ := exists_ne i
    have hb : G.bid (m t) i' j ≤ G.highestOther (m t) i j :=
      (Finset.le_fold_max _).2 (Or.inr ⟨i', Finset.mem_erase.2 ⟨hi', Finset.mem_univ _⟩, le_rfl⟩)
    have hbv : c j ≤ G.bid (m t) i' j := by
      unfold Instance.bid
      have h1 := hval i' j
      have h2 := hc0 j
      nlinarith [(hm i').1]
    exact hbv.trans hb
  have hround : ∀ t ∈ Finset.Icc 1 T,
      ∑ j, c j ≤ ∑ i, ∑ j, x t i j * G.highestOther (m t) i j := by
    intro t ht
    obtain ⟨-, hx, -, hfull⟩ := hseq t ht
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    calc c j = ∑ i, x t i j * c j := by rw [← Finset.sum_mul, hfull j, one_mul]
      _ ≤ ∑ i, x t i j * G.highestOther (m t) i j :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hho t ht i j) (hx i j).1
  have hcsum : ∑ j, c j = η * (K + Fintype.card L) := by
    rw [Fintype.sum_option]
    simp [c, Finset.sum_const, Finset.card_univ]
    ring
  have hcardT : ((Finset.Icc 1 T).card : ℝ) = T := by simp
  unfold Instance.seqRevenue
  rw [← hcsum, one_div, inv_mul_eq_div, le_div_iff₀ hTpos]
  calc (∑ j, c j) * T = ∑ t ∈ Finset.Icc 1 T, ∑ j, c j := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardT, mul_comm]
    _ ≤ _ := Finset.sum_le_sum hround
