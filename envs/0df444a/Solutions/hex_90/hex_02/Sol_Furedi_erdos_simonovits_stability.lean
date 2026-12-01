-- Prove2me | solution 1 for Furedi.erdos_simonovits_stability
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:26:18.490479+00:00
-- url     : https://prove2.me/submissions/655cd57b-076f-4800-bbe2-0d1b52e2e918

module
public import Mathlib
public import Definitions.hex_e1.hex_32.Def_StabilityLib_Furedi
public import Theorems.hex_d8.hex_2d.Thm_Furedi_exists_partition_symmDiff_le

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open Furedi
variable {V : Type*} [Fintype V]
namespace Furedi
theorem _root_.solution {p : ℕ} (hp : 0 < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (W : Type) [Fintype W] (G : SimpleGraph W), G.CliqueFree (p + 1) →
      (1 - 1 / (p : ℝ)) * (card W : ℝ) ^ 2 / 2 - δ * (card W : ℝ) ^ 2 ≤ G.edgeSet.ncard →
      ∃ f : W → Fin p,
        ((symmDiff G ((⊤ : SimpleGraph (Fin p)).comap f)).edgeSet.ncard : ℝ) ≤
          ε * (card W : ℝ) ^ 2 := by
  refine ⟨ε / 3, by positivity, fun W _ G hG hedge => ?_⟩
  set n := card W
  set T := (SimpleGraph.turanGraph n p).edgeFinset.card
  set e := G.edgeSet.ncard
  obtain ⟨f, -, h2⟩ := exists_partition_symmDiff_le G hp hG (t := T - e) le_add_tsub
  refine ⟨f, ?_⟩
  have hT : (T : ℝ) ≤ (1 - 1 / (p : ℝ)) * (n : ℝ) ^ 2 / 2 := by
    have h := mul_card_edgeFinset_turanGraph_le (r := p) (n := n)
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have hc : (2 * p * T : ℝ) ≤ ((p : ℝ) - 1) * (n : ℝ) ^ 2 := by
      have := (Nat.cast_le (α := ℝ)).mpr h
      push_cast [Nat.cast_sub (show 1 ≤ p from hp)] at this
      exact this
    rw [show (1 - 1 / (p : ℝ)) * (n : ℝ) ^ 2 / 2 = ((p - 1) * (n : ℝ) ^ 2) / (2 * p) by
      field_simp]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have ht : ((T - e : ℕ) : ℝ) ≤ ε / 3 * (n : ℝ) ^ 2 := by
    rcases le_total T e with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]; positivity
    · rw [Nat.cast_sub h]; linarith
  have := (Nat.cast_le (α := ℝ)).mpr h2
  push_cast at this
  linarith
end Furedi
