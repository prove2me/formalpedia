-- Prove2me | solution 1 for Cycbp.FoldWalk.midedge
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:51:32.521332+00:00
-- url     : https://prove2.me/submissions/88807299-5e69-4e59-91eb-a7e471669bff

import Definitions.hex_9f.hex_62.Def_FMS1_Even_Upper_NonBip_Fold
import Theorems.hex_b4.hex_39.Thm_Cycbp_adj_skip
import Theorems.hex_e2.hex_db.Thm_Cycbp_MidEdgeAux_step_path

namespace Cycbp

universe u

namespace MidEdgeAux

variable {V : Type u} {G : SimpleGraph V} {k : ℕ} {u : ℕ → V} {L c : ℕ}

theorem fold_eq (hf : FoldWalk G u L c) {p q : ℕ} (hp : p ≤ L) (hq : q ≤ L) (hne : p ≠ q)
    (e : u p = u q) : p + q = 2 * c + 1 := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hf.sym p q h hq e
  · have := hf.sym q p h hp e.symm; omega

/-- A window inside the left arm. -/
theorem winL (hk : 3 ≤ k) (hf : FoldWalk G u L c) (i : ℕ) {x : ℕ} (hx : x + (k - 1) ^ i ≤ c)
    (hc : c ≤ L) : (proc k G i).Adj (u x) (u (x + (k - 1) ^ i)) := by
  refine adj_skip hk i (p := x) (fun t ht => hf.walk _ (by omega)) (fun s t hs ht e => ?_)
  by_contra hst
  have := fold_eq hf (p := x + s) (q := x + t) (by omega) (by omega) (by omega) e
  omega

/-- A window inside the right arm (it may start at the fold vertex `c`). -/
theorem winR (hk : 3 ≤ k) (hf : FoldWalk G u L c) (i : ℕ) {x : ℕ} (hx : c ≤ x)
    (hxL : x + (k - 1) ^ i ≤ L) : (proc k G i).Adj (u x) (u (x + (k - 1) ^ i)) := by
  have hB : 0 < (k - 1) ^ i := pow_pos (by omega) i
  refine adj_skip hk i (p := x) (fun t ht => hf.walk _ (by omega)) (fun s t hs ht e => ?_)
  by_contra hst
  have := fold_eq hf (p := x + s) (q := x + t) (by omega) (by omega) (by omega) e
  have hcL : c < L := by omega
  have hadj := hf.walk c hcL
  rcases (by omega : (x + s = c ∧ x + t = c + 1) ∨ (x + s = c + 1 ∧ x + t = c)) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2] at e; exact G.ne_of_adj hadj e
  · rw [h1, h2] at e; exact G.ne_of_adj hadj e.symm

end MidEdgeAux

end Cycbp

namespace Cycbp.FoldWalk
end Cycbp.FoldWalk
open Cycbp
universe u

open Cycbp.FoldWalk in
open MidEdgeAux in
theorem solution {V : Type u} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {u : ℕ → V} {L c : ℕ} (hf : FoldWalk G u L c) {i h : ℕ} (hi : 1 ≤ i)
    (hh : 2 * h + (k - 1) = (k - 1) ^ i) :
    (h ≤ c → c + h + (k - 1) ≤ L → (proc k G i).Adj (u (c - h)) (u (c + h + (k - 1)))) ∧
    (h + (k - 1) ≤ c → c + h ≤ L → (proc k G i).Adj (u (c - h - (k - 1))) (u (c + h))) := by
  obtain ⟨r, hr⟩ := heven
  obtain ⟨S, hS⟩ : ∃ S, k = 2 * S + 2 := ⟨r - 1, by omega⟩
  induction i, hi using Nat.le_induction generalizing h with
  | base =>
    rw [pow_one] at hh
    have h0 : h = 0 := by omega
    subst h0
    refine ⟨fun _ hL => ?_, fun hc hL => ?_⟩
    · have := winR (k := k) (by omega) hf 1 (x := c) le_rfl (by rw [pow_one]; omega)
      rw [pow_one] at this
      simpa using this
    · have := winL (k := k) (by omega) hf 1 (x := c - (k - 1)) (by rw [pow_one]; omega) (by omega)
      rw [pow_one, show c - (k - 1) + (k - 1) = c by omega] at this
      simpa using this
  | succ i hi ih =>
    have hodd : Odd ((k - 1) ^ i) := Odd.pow ⟨S, by omega⟩
    have hge : k - 1 ≤ (k - 1) ^ i := Nat.le_self_pow (by omega) _
    obtain ⟨m, hm⟩ := hodd
    obtain ⟨h', hh'⟩ : ∃ h', 2 * h' + (k - 1) = (k - 1) ^ i := ⟨m - S, by omega⟩
    have hpow : (k - 1) ^ (i + 1) = 2 * (S * (k - 1) ^ i) + (k - 1) ^ i := by
      rw [pow_succ, show k - 1 = 2 * S + 1 by omega]; ring
    have hhe : h = h' + S * (k - 1) ^ i := by omega
    obtain ⟨ihA, ihB⟩ := ih hh'
    subst hhe
    refine ⟨fun hc hL => ?_, fun hc hL => ?_⟩
    · have := step_path hk hf hS h' 0 (k - 1) (Or.inl ⟨rfl, rfl⟩) hi (by omega) (by omega)
        (by
          have := ihA (by omega) (by omega)
          rwa [Nat.sub_zero, show c + (k - 1) + h' = c + h' + (k - 1) by omega])
      rwa [Nat.sub_zero, show c + (k - 1) + (h' + S * (k - 1) ^ i) =
        c + (h' + S * (k - 1) ^ i) + (k - 1) by omega] at this
    · have := step_path hk hf hS h' (k - 1) 0 (Or.inr ⟨rfl, rfl⟩) hi (by omega) (by omega)
        (by
          have := ihB (by omega) (by omega)
          rw [Nat.add_zero]
          rwa [show c - h' - (k - 1) = c - (k - 1) - h' by omega] at this)
      rwa [show c - (k - 1) - (h' + S * (k - 1) ^ i) = c - (h' + S * (k - 1) ^ i) - (k - 1) by
        omega, add_zero] at this
