-- Prove2me | solution 1 for AutobidInapprox.edge_item_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:02:11.661294+00:00
-- url     : https://prove2.me/submissions/c29de557-60ab-4988-819c-9f3798de5af7

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

open AutobidInapprox

theorem solution {N S L : Type} [Fintype N] [Fintype S] (I : Instance N S) (ε β : ℝ)
    (edgeB incB : N) (c : L → N) (edgeItem incItem : S)
    (hG : EdgeGadget I ε edgeB incB c edgeItem incItem) (hε : 0 < ε)
    (hβ : β * (1 + ε) < ε) (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x) :
    x edgeB edgeItem = 1 ∧ ∀ i, i ≠ edgeB → x i edgeItem = 0 := by
  obtain ⟨hm, hx, htop, hsum, _, _⟩ := h
  have hME := hm edgeB
  have hMpos : 0 < I.M := by linarith [hME.1, hME.2]
  have hβ1 : β < 1 := by nlinarith
  have hbidE : 1 + ε ≤ I.bid m edgeB edgeItem := by
    simp only [Instance.bid, hG.val_edge_edge]; nlinarith [hME.1]
  have hbidO : ∀ i, i ≠ edgeB → I.bid m i edgeItem ≤ 1 := by
    intro i hi
    simp only [Instance.bid]
    by_cases hc : ∃ σ, i = c σ
    · obtain ⟨σ, rfl⟩ := hc
      rw [hG.val_c_edge σ]
      have := (hm (c σ)).2
      rw [mul_one_div, div_le_one hMpos]; exact this
    · push Not at hc
      rw [hG.val_other_edge i hi hc]; simp
  have hzero : ∀ i, i ≠ edgeB → x i edgeItem = 0 := by
    intro i hi
    by_contra hne
    have hpos : 0 < x i edgeItem := lt_of_le_of_ne (hx i edgeItem).1 (Ne.symm hne)
    have h1 := htop i edgeItem hpos edgeB
    have h2 := hbidO i hi
    have h3 : (1 - β) * (1 + ε) ≤ (1 - β) * I.bid m edgeB edgeItem :=
      mul_le_mul_of_nonneg_left hbidE (by linarith)
    nlinarith
  refine ⟨?_, hzero⟩
  have := hsum edgeItem
  rw [Finset.sum_eq_single edgeB (fun i _ hi => hzero i hi) (by simp)] at this
  exact this
