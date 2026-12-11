-- Prove2me | solution 1 for Cycbp.nonbip_host_even
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T12:21:03.061056+00:00
-- url     : https://prove2.me/submissions/d53fc3c1-9abf-4d1a-8ccf-a207c1e928d8

import Definitions.hex_01.hex_09.Def_Cycbp_Extract
import Definitions.hex_fc.hex_47.Def_Cycbp_Far
import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
import Definitions.hex_cc.hex_fd.Def_FMS1_Even_Upper_NonBip_RepSum
import Definitions.hex_64.hex_f2.Def_FMS1_Even_Upper_NonBip_MidPath
import Theorems.hex_2f.hex_3f.Thm_Cycbp_exists_walk_fn
import Theorems.hex_82.hex_a2.Thm_Cycbp_topath
import Theorems.hex_f3.hex_ed.Thm_Cycbp_inSig_of_even_gt
import Theorems.hex_55.hex_20.Thm_Cycbp_PP_adj_of_inSig_even
import Theorems.hex_a7.hex_bf.Thm_Cycbp_exists_foldWalk
import Theorems.hex_76.hex_7a.Thm_Cycbp_FoldWalk_card_arms
import Theorems.hex_43.hex_a8.Thm_Cycbp_FoldWalk_midpath
import Theorems.hex_bb.hex_f9.Thm_Cycbp_FoldWalk_midwalk
import Theorems.hex_d2.hex_e5.Thm_Cycbp_FoldWalk_long_chain
import Theorems.hex_5a.hex_83.Thm_Cycbp_FoldWalk_longwalk
import Theorems.hex_b8.hex_26.Thm_Cycbp_short_oddWalk_even
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.GetD
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.IntervalCases

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {k : ℕ}

theorem proc_proc {V : Type u} (k : ℕ) (G : SimpleGraph V) (a b : ℕ) :
    proc k (proc k G a) b = proc k G (b + a) := by
  unfold proc; rw [Function.iterate_add_apply]

end Cycbp

namespace Cycbp

/-- For `4 ≤ k` and `2 ≤ n` the truncated argument of `rE` is the integer `2n + k² − 5k`. -/
theorem rE_arg_cast {n k : ℕ} (hk : 4 ≤ k) (hn : 2 ≤ n) :
    ((2 * n + k ^ 2 - 5 * k : ℕ) : ℤ) = 2 * (n : ℤ) + (k : ℤ) ^ 2 - 5 * (k : ℤ) := by
  have h : 5 * k ≤ 2 * n + k ^ 2 := by nlinarith
  push_cast [h]
  ring

end Cycbp

namespace Cycbp

universe u

variable {V : Type u}

/-- A walk function gives a `SimpleGraph.Walk` of the same length. -/
theorem WalkFn.exists_walk {G : SimpleGraph V} {L : ℕ} {u : ℕ → V} (h : WalkFn G L u) :
    ∃ w : G.Walk (u 0) (u L), w.length = L := by
  obtain ⟨w, hw⟩ := exists_walk_fn (G := G) u L 0 (fun t ht => by simpa using h t ht)
  have hl : w.length = L := by
    have := congrArg List.length hw
    rw [SimpleGraph.Walk.length_support] at this
    simpa using this
  exact ⟨w.copy rfl (by simp), by simpa using hl⟩

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem two_cube_le_pow {k : ℕ} (hk : 8 ≤ k) {j : ℕ} (hj : 4 ≤ j) : 2 * k ^ 3 ≤ (k - 1) ^ j := by
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 8 := ⟨k - 8, by omega⟩
  have h4 : 2 * (a + 8) ^ 3 ≤ (a + 8 - 1) ^ 4 := by
    rw [show a + 8 - 1 = a + 7 by omega]
    have : 2 * (a + 8) ^ 3 + (a ^ 4 + 26 * a ^ 3 + 246 * a ^ 2 + 988 * a + 1377) =
        (a + 7) ^ 4 := by ring
    omega
  exact le_trans h4 (Nat.pow_le_pow_right (by omega) hj)

end Cycbp

namespace Cycbp

universe u

/-- **Claim 6.9 with the sharp threshold.** -/
theorem FoldWalk.midwalk' {V : Type u} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {u : ℕ → V} {L c : ℕ} (hf : FoldWalk G u L c) (hodd : Odd L) (hcL : c < L) (hL : L ≤ 2 * c + 1)
    (hne : u 0 ≠ u L) (hlarge : 4 * (k - 1) ^ 2 ≤ L) {i : ℕ} (hi : 2 ≤ i)
    (hmid : 2 * (L : ℤ) + 4 * ((k : ℤ) - 1) ^ 2 + ((k : ℤ) - 1) * ((k : ℤ) ^ 2 - 6 * k + 4) <
      2 * ((k : ℤ) - 1) ^ i + 2) :
    (proc k G i).Adj (u 0) (u L) := by
  obtain ⟨m, f, hp, hme, hm2, hmb⟩ := hf.midpath hk heven hodd hcL hL hne hlarge
  have hpos := hp.pos
  have hk4 : (4 : ℤ) ≤ k := by exact_mod_cast hk
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by push_cast [show 1 ≤ k by omega]; ring
  have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by push_cast [show 1 ≤ m by omega]; ring
  have hL1 : 1 ≤ L := by
    have : 1 ≤ 4 * (k - 1) ^ 2 := by
      have : 1 ≤ (k - 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    omega
  have hLm : ((L - 1 : ℕ) : ℤ) = (L : ℤ) - 1 := by push_cast [hL1]; ring
  set P : ℤ := ((k : ℤ) - 1) ^ (i - 1) with hP
  have hpowi : ((k : ℤ) - 1) ^ i = ((k : ℤ) - 1) * P := by
    rw [hP, ← pow_succ']; congr 1; omega
  rw [hpowi] at hmid
  have hmbZ : ((k : ℤ) - 1) * ((m : ℤ) - 1) ≤ (L : ℤ) - 1 + 2 * ((k : ℤ) - 1) ^ 2 := by
    have h' : (((k - 1) * (m - 1) : ℕ) : ℤ) ≤ ((L - 1 + 2 * (k - 1) ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast hmb
    push_cast [hk1, hm1, hLm] at h'
    exact h'
  have hgt : (k : ℤ) ^ 2 - 6 * (k : ℤ) + 4 < 2 * (P - ((m - 1 : ℕ) : ℤ)) := by
    rw [hm1]
    by_contra hc
    push Not at hc
    have hB : (0 : ℤ) ≤ (k : ℤ) - 1 := by linarith
    have h2 := mul_le_mul_of_nonneg_left hc hB
    nlinarith [h2, hmbZ, hmid]
  have hev : Even (P - ((m - 1 : ℕ) : ℤ)) := by
    have hBodd : Odd ((k : ℤ) - 1) := by
      obtain ⟨r, hr⟩ := heven
      exact ⟨(r : ℤ) - 1, by rw [hr]; push_cast; ring⟩
    have hPodd : Odd P := hBodd.pow
    have hModd : Odd (((m - 1 : ℕ) : ℤ)) := by
      obtain ⟨r, hr⟩ := hme
      exact ⟨(r : ℤ) - 1, by rw [hm1, hr]; push_cast; ring⟩
    exact hPodd.sub_odd hModd
  have hsig := inSig_of_even_gt hk heven hev hgt
  have hadj : (PP k m (i - 1)).Adj (⟨0, hpos⟩ : Fin m) ⟨m - 1, by omega⟩ := by
    apply PP_adj_of_inSig_even hk heven hm2 (by omega)
    · show 0 < m - 1; omega
    · show InSig k (((k : ℤ) - 1) ^ (i - 1) - (((m - 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)))
      simpa [hP] using hsig
  have := topath (k := k) hp hadj
  rw [proc_proc, show i - 1 + 1 = i by omega] at this
  exact this

/-- **Claim 6.11 at `k = 6`**, for every round `i ≥ 4`. -/
theorem FoldWalk.longwalk_six {V : Type u} {G : SimpleGraph V} {u : ℕ → V} {L c : ℕ}
    (hf : FoldWalk G u L c) (hodd : Odd L) (hcL : c < L) (hL : L ≤ 2 * c + 1) (hne : u 0 ≠ u L)
    {i : ℕ} (hi : 4 ≤ i) (hlong : 5 ^ i ≤ L + 59) (harm : 2 * c + 10 ≤ 5 ^ i)
    (harm' : 2 * (L - c) + 10 ≤ 5 ^ i) : (proc 6 G i).Adj (u 0) (u L) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 5 ^ (i - 1) := ⟨_, rfl⟩
  have hpow : 5 ^ i = 5 * B := by
    rw [hB, ← pow_succ']; congr 1; omega
  rw [hpow] at hlong harm harm'
  have hB125 : 125 ≤ B := by
    rw [hB]
    calc 125 = 5 ^ 3 := by norm_num
      _ ≤ 5 ^ (i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hBodd : Odd B := by
    rw [hB]; exact Odd.pow (by decide)
  obtain ⟨β, hβ⟩ := hBodd
  obtain ⟨h, hh⟩ : ∃ h, 2 * h + 5 = B := ⟨β - 2, by omega⟩
  obtain ⟨lam, hlam⟩ := hodd
  obtain ⟨d, hd⟩ : ∃ d, L = c + 1 + d := ⟨L - 1 - c, by omega⟩
  have hdL : L - 1 - c = d := by omega
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = 1 := ⟨1, rfl⟩
  have htB : t * B = B := by rw [ht, one_mul]
  have htBZ : (t : ℤ) * (B : ℤ) = B := by exact_mod_cast htB
  -- the choice of `j0, j0'`
  obtain ⟨j0, j0', hj, hpar, hpar'⟩ : ∃ j0 j0' : ℕ,
      ((j0 = h ∧ j0' = h + 4) ∨ (j0 = h + 5 ∧ j0' + 1 = h)) ∧
      (∃ m : ℤ, (c : ℤ) - j0 - 2 = 2 * m) ∧ (∃ m : ℤ, (d : ℤ) - j0' - 2 = 2 * m) := by
    rcases Int.even_or_odd ((c : ℤ) - h - 2) with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨h, h + 4, Or.inl ⟨rfl, rfl⟩, ⟨m, by omega⟩, ⟨lam - m - h - 4, by push_cast; omega⟩⟩
    · exact ⟨h + 5, h - 1, Or.inr ⟨rfl, by omega⟩, ⟨m - 2, by push_cast; omega⟩,
        ⟨lam - m - h - 2, by push_cast [Nat.cast_sub (show 1 ≤ h by omega)]; omega⟩⟩
  have hjb : h ≤ j0 ∧ j0 ≤ h + 5 ∧ h ≤ j0' + 1 ∧ j0' ≤ h + 4 := by
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hjt : j0 + t * B < L - 1 - c := by rw [htB, hdL]; omega
  have hjt' : j0' + t * B < L - 1 - c := by rw [htB, hdL]; omega
  have hv : InSig 6 ((B : ℤ) - ((c : ℤ) - ((j0 : ℤ) + t * B))) := by
    obtain ⟨m, hm⟩ := hpar
    rw [htBZ, show (B : ℤ) - ((c : ℤ) - ((j0 : ℤ) + B)) = 2 * ((B : ℤ) - 1 - m) by omega]
    exact inSig_of_even_gt (k := 6) (by norm_num) ⟨3, rfl⟩ (even_two_mul _)
      (by push_cast; omega)
  have hw : InSig 6 ((B : ℤ) - (((L : ℤ) - 1 - c) - ((j0' : ℤ) + t * B))) := by
    obtain ⟨m, hm⟩ := hpar'
    rw [htBZ, show (B : ℤ) - (((L : ℤ) - 1 - c) - ((j0' : ℤ) + B)) = 2 * ((B : ℤ) - 1 - m) by
      push_cast [hd]; omega]
    exact inSig_of_even_gt (k := 6) (by norm_num) ⟨3, rfl⟩ (even_two_mul _)
      (by push_cast; omega)
  exact hf.long_chain (k := 6) (by norm_num) ⟨3, rfl⟩ hcL hL hne (i := i) (B := B) (h := h)
    (t := t) (j0 := j0) (j0' := j0') (by omega) (by rw [hB]) (by omega) (by omega)
    (by rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, by omega⟩
        · exact Or.inr ⟨by omega, h2⟩)
    hjt hjt' hv hw (by omega) (by omega)

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- Non-bipartite hosts for `k ≥ 8`: Theorem S' for short odd walks, the FMS I lemmas for long
ones. -/
theorem adj_nonbip_even [Fintype V] {k : ℕ} (hk : 8 ≤ k) (heven : Even k) {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : k + 1 ≤ Fintype.card V) {R : ℕ → V} {a b : V}
    (hR : IsPathFn G k R a b) (hnb : ¬ G.Colorable 2) {n : ℕ}
    (hn : Fintype.card V ≤ n) {I : ℕ} (hIk : k / 2 + 1 ≤ I)
    (hIr : rE n k ≤ I) {x y : V} (hxy : x ≠ y) : (proc k G I).Adj x y := by
  have hk4 : 4 ≤ k := by omega
  have hb : 1 < k - 1 := by omega
  have hn2 : 2 ≤ n := by omega
  obtain ⟨u, L, c, hf, hodd, hcL, hL, hends⟩ := exists_foldWalk hconn hnb hxy
  have hne : u 0 ≠ u L := by
    rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]; exact hxy
    · rw [h0, h1]; exact hxy.symm
  suffices hmain : (proc k G I).Adj (u 0) (u L) by
    rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1] at hmain; exact hmain
    · rw [h0, h1] at hmain; exact hmain.symm
  have hb2 : 9 ≤ (k - 1) ^ 2 := by
    have : 3 ^ 2 ≤ (k - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  by_cases hshort : L < 4 * (k - 1) ^ 2
  · obtain ⟨w, hw⟩ := hf.walk.exists_walk
    exact proc_mono k G hIk (short_oddWalk_even (by omega) heven hconn hcard hR hne w
      (by rw [hw]; exact hodd) (by rw [hw]; exact hshort))
  push Not at hshort
  by_cases hmid : L + k ^ 3 ≤ (k - 1) ^ I
  · exact hf.midwalk hk4 heven hodd hcL hL hne hshort (by omega) hmid
  push Not at hmid
  have hclog : 2 * n + k ^ 2 - 5 * k ≤ (k - 1) ^ I :=
    le_trans (Nat.le_pow_clog hb _) (Nat.pow_le_pow_right (by omega) hIr)
  have hclogZ : 2 * (n : ℤ) + (k : ℤ) ^ 2 - 5 * (k : ℤ) ≤ ((k : ℤ) - 1) ^ I := by
    rw [← rE_arg_cast hk4 hn2]
    have : (((k - 1) ^ I : ℕ) : ℤ) = ((k : ℤ) - 1) ^ I := by
      push_cast [show 1 ≤ k by omega]; ring
    rw [← this]
    exact_mod_cast hclog
  obtain ⟨hc1, hc2⟩ := hf.card_arms hcL hL (by omega) hne
  have hcn : (c : ℤ) + 2 ≤ n := by exact_mod_cast (le_trans hc1 hn)
  have hcn' : (L : ℤ) - c + 2 ≤ n := by
    have : L - c + 2 ≤ n := le_trans hc2 hn
    have h' : ((L - c + 2 : ℕ) : ℤ) ≤ n := by exact_mod_cast this
    push_cast [show c ≤ L by omega] at h'
    exact h'
  exact hf.longwalk hk4 heven hodd hcL hL hne (two_cube_le_pow hk (by omega)) hmid
    (by linarith) (by linarith)

/-- Non-bipartite hosts at `k = 6`: Theorem S' (with Lemma K6) for short odd walks, the sharp
forms of FMS I Claims 6.9 and 6.11 for long ones. -/
theorem adj_nonbip_six [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 7 ≤ Fintype.card V) {R : ℕ → V} {a b : V} (hR : IsPathFn G 6 R a b)
    (hnb : ¬ G.Colorable 2) {n : ℕ} (hn : Fintype.card V ≤ n) {I : ℕ} (hI4 : 4 ≤ I)
    (hIr : rE n 6 ≤ I) {x y : V} (hxy : x ≠ y) : (proc 6 G I).Adj x y := by
  obtain ⟨u, L, c, hf, hodd, hcL, hL, hends⟩ := exists_foldWalk hconn hnb hxy
  have hne : u 0 ≠ u L := by
    rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]; exact hxy
    · rw [h0, h1]; exact hxy.symm
  suffices hmain : (proc 6 G I).Adj (u 0) (u L) by
    rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1] at hmain; exact hmain
    · rw [h0, h1] at hmain; exact hmain.symm
  by_cases hshort : L < 100
  · obtain ⟨w, hw⟩ := hf.walk.exists_walk
    exact proc_mono 6 G hI4 (short_oddWalk_even (k := 6) (by norm_num) ⟨3, rfl⟩ hconn hcard hR
      hne w (by rw [hw]; exact hodd) (by rw [hw]; exact lt_of_lt_of_le hshort (by norm_num)))
  push Not at hshort
  by_cases hmid : L + 59 < 5 ^ I
  · have hmidZ : (L : ℤ) + 59 < (5 : ℤ) ^ I := by exact_mod_cast hmid
    exact hf.midwalk' (k := 6) (by norm_num) ⟨3, rfl⟩ hodd hcL hL hne (le_trans (by norm_num) hshort)
      (by omega) (by push_cast; norm_num; linarith)
  push Not at hmid
  have hclog : 2 * n + 6 ^ 2 - 5 * 6 ≤ (6 - 1) ^ I :=
    le_trans (Nat.le_pow_clog (by norm_num) _) (Nat.pow_le_pow_right (by norm_num) hIr)
  norm_num at hclog
  obtain ⟨hc1, hc2⟩ := hf.card_arms hcL hL (by omega) hne
  exact hf.longwalk_six hodd hcL hL hne hI4 hmid (by omega) (by omega)

end Cycbp

open Cycbp
open SimpleGraph
universe u
variable {V : Type u}

/-- **Non-bipartite hosts** (the non-bipartite case of Theorem M'). Let `k ≥ 6` be even and `G` a
connected graph that is not bipartite, has at least `k + 1` and at most `n` vertices and contains a
`k`-path. Then `G_I` is complete for every `I ≥ max(k/2 + 1, r(n,k))`. -/
theorem solution [Fintype V] {k : ℕ} (hk : 6 ≤ k) (heven : Even k) {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : k + 1 ≤ Fintype.card V) {R : ℕ → V} {a b : V}
    (hR : IsPathFn G k R a b) (hnb : ¬ G.Colorable 2) {n : ℕ} (hn : Fintype.card V ≤ n) {I : ℕ}
    (hI : max (k / 2 + 1) (rE n k) ≤ I) : proc k G I = ⊤ := by
  have h1 : k / 2 + 1 ≤ I := le_trans (le_max_left _ _) hI
  have h2 : rE n k ≤ I := le_trans (le_max_right _ _) hI
  ext x y
  simp only [top_adj]
  refine ⟨fun h => (proc k G I).ne_of_adj h, fun hxy => ?_⟩
  rcases (by obtain ⟨m, hm⟩ := heven; omega : k = 6 ∨ 8 ≤ k) with rfl | h8
  · exact adj_nonbip_six hconn hcard hR hnb hn (by omega) h2 hxy
  · exact adj_nonbip_even h8 heven hconn hcard hR hnb hn h1 h2 hxy
