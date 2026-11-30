-- Prove2me | solution 1 for FactorialHypergraph.abs_card_Ico_mod_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:53:04.109024+00:00
-- url     : https://prove2.me/submissions/eaab9347-0f1a-4b28-b72c-6d1c9892adc8

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Theorems.hex_4e.hex_a3.Thm_FactorialHypergraph_card_window_le
import Theorems.hex_44.hex_38.Thm_FactorialHypergraph_card_block

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (t₀ t₁ d r : ℕ) (hd : 0 < d) (hr : r < d) :
    |((((Finset.Ico t₀ t₁).filter (fun t => t % d = r)).card : ℝ)) -
      ((Finset.Ico t₀ t₁).card : ℝ) / (d : ℝ)| ≤ 1 := by
  classical
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rcases Nat.lt_or_ge t₁ t₀ with hlt | hge
  · rw [Finset.Ico_eq_empty (by omega)]
    simp
  · set H := t₁ - t₀ with hH
    have hIco : Finset.Ico t₀ t₁ = Finset.Ico t₀ (t₀ + (d * (H / d) + H % d)) := by
      have hdm : d * (H / d) + H % d = H := Nat.div_add_mod H d
      rw [hdm]
      congr 1
      omega
    rw [hIco, card_block d r hd hr (H / d) t₀ (H % d)]
    have hcard : (Finset.Ico t₀ (t₀ + (d * (H / d) + H % d))).card = H := by
      rw [Nat.card_Ico]
      have hdm : d * (H / d) + H % d = H := Nat.div_add_mod H d
      omega
    rw [hcard]
    set N₀ := ((Finset.Ico (t₀ + d * (H / d)) (t₀ + d * (H / d) + H % d)).filter
      (fun t => t % d = r)).card with hN₀
    have hN₀le : N₀ ≤ 1 := card_window_le _ _ _ _ (le_of_lt (Nat.mod_lt _ hd))
    have hHd : (H : ℝ) = (d : ℝ) * ((H / d : ℕ) : ℝ) + ((H % d : ℕ) : ℝ) := by
      have hdm : d * (H / d) + H % d = H := Nat.div_add_mod H d
      exact_mod_cast hdm.symm
    have hmod : ((H % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt _ hd
    have hmod0 : (0 : ℝ) ≤ ((H % d : ℕ) : ℝ) := by positivity
    have hN₀R : (N₀ : ℝ) ≤ 1 := by exact_mod_cast hN₀le
    have hN₀0 : (0 : ℝ) ≤ (N₀ : ℝ) := by positivity
    have hHdiv : (H : ℝ) / (d : ℝ) = ((H / d : ℕ) : ℝ) + ((H % d : ℕ) : ℝ) / (d : ℝ) := by
      rw [hHd]; field_simp
    have hfrac0 : (0 : ℝ) ≤ ((H % d : ℕ) : ℝ) / (d : ℝ) := by positivity
    have hfrac1 : ((H % d : ℕ) : ℝ) / (d : ℝ) ≤ 1 := by
      rw [div_le_one hdR]; linarith
    rw [abs_le]
    push_cast
    rw [hHdiv]
    constructor <;> linarith
end FactorialHypergraph
