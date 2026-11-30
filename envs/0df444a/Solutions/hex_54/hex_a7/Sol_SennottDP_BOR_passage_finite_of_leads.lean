-- Prove2me | solution 1 for SennottDP.BOR.passage_finite_of_leads
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T08:41:18.503728+00:00
-- url     : https://prove2.me/submissions/e43d37e7-a9f0-44a5-a0c1-1642b75bc954

import Mathlib
import Definitions.hex_1c.hex_42.Def_SennottDP_BOR_ChainMatrix
import Theorems.hex_be.hex_77.Thm_SennottDP_BOR_chain_bridges
import Theorems.hex_d4.hex_42.Thm_SennottDP_BOR_chain_first_passage

open scoped ENNReal NNReal
open Filter Topology

namespace SennottDP.BOR

open Classical

section Aux
variable {S : Type} [Countable S] {Act : Type} {M : SennottDP.Discounted.MDC S Act}
lemma stateProb_eq_pw (d : RandStationaryPolicy M) (i : S) (t : ℕ) (j : S) :
    stateProb d.toPolicy i t j = pw (kerG d ∅) t i j := (chain_bridges M d).1 i t j

lemma firstPassHit_eq_fh (d : RandStationaryPolicy M) (i : S) (G : Set S) (t : ℕ) (j : S) :
    firstPassHit d.toPolicy i G t j = fh d G i t j := (chain_bridges M d).2.1 i G t j

lemma expCost_eq_mc (d : RandStationaryPolicy M) (i : S) (t : ℕ) :
    expCost d.toPolicy i t = ∑' j, pw (kerG d ∅) t i j * cst d j := (chain_bridges M d).2.2.1 i t

lemma passageCost_eq_mc (d : RandStationaryPolicy M) (i : S) (G : Set S) :
    passageCost d.toPolicy i G = ∑' t, ∑' j, pw (kerG d G) t i j * cst d j :=
  (chain_bridges M d).2.2.2 i G

lemma hitProb_eq (d : RandStationaryPolicy M) (i : S) (G : Set S) :
    hitProb d.toPolicy i G = ∑' t, fp d G i t := (chain_first_passage M d).1 i G

lemma inR_of_sum_sv (d : RandStationaryPolicy M) (i : S) (G : Set S)
    (h : ∑' t, sv d G i t ≠ ⊤) : InR d.toPolicy i G := (chain_first_passage M d).2.1 i G h

lemma meanPassage_eq_sum_sv (d : RandStationaryPolicy M) (i : S) (G : Set S)
    (h1 : hitProb d.toPolicy i G = 1) : meanPassage d.toPolicy i G = ∑' t, sv d G i t := by
  by_cases hs : ∑' t, sv d G i t = ⊤
  · rw [hs]
    by_contra hne
    have hlt : meanPassage d.toPolicy i G < ⊤ := lt_top_iff_ne_top.2 hne
    have := (chain_first_passage M d).2.2 i G ⟨h1, hlt⟩
    rw [this, hs] at hlt; exact lt_irrefl _ hlt
  · exact (chain_first_passage M d).2.2 i G (inR_of_sum_sv d i G hs)

lemma sum_sv_ne_top_of_inR (d : RandStationaryPolicy M) (i : S) (G : Set S)
    (h : InR d.toPolicy i G) : ∑' t, sv d G i t ≠ ⊤ := by
  rw [← (chain_first_passage M d).2.2 i G h]; exact h.2.ne

lemma kerG_sum_one (d : RandStationaryPolicy M) (k : S) : ∑' j, kerG d ∅ k j = 1 := by
  simp only [kerG, Set.mem_empty_iff_false, if_false]
  rw [ENNReal.tsum_comm]
  calc ∑' a, ∑' j, d.dist k a * M.P k a j = ∑' a, d.dist k a * ∑' j, M.P k a j := by
        simp_rw [ENNReal.tsum_mul_left]
    _ = ∑ a ∈ M.A k, d.dist k a * ∑' j, M.P k a j := by
        rw [tsum_eq_sum]
        intro a ha; simp [d.dist_supp k a ha]
    _ = ∑ a ∈ M.A k, d.dist k a := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [M.P_sum k a ha, mul_one]
    _ = 1 := d.dist_sum k

lemma kerG_eq (d : RandStationaryPolicy M) (G : Set S) (k j : S) :
    kerG d G k j = if j ∈ G then 0 else kerG d ∅ k j := by
  simp [kerG]

lemma kerG_anti (d : RandStationaryPolicy M) {G H : Set S} (hGH : G ⊆ H) (k j : S) :
    kerG d H k j ≤ kerG d G k j := by
  rw [kerG_eq d H, kerG_eq d G]
  by_cases hj : j ∈ H
  · simp [hj]
  · have : j ∉ G := fun h => hj (hGH h)
    simp [hj, this]

lemma pw_anti (d : RandStationaryPolicy M) {G H : Set S} (hGH : G ⊆ H) :
    ∀ n i j, pw (kerG d H) n i j ≤ pw (kerG d G) n i j := by
  intro n
  induction n with
  | zero => intro i j; simp [pw]
  | succ n ih =>
    intro i j
    simp only [pw]
    gcongr with k
    · exact ih i k
    · exact kerG_anti d hGH k j

lemma pw_zero_apply (p : S → S → ℝ≥0∞) (i j : S) : pw p 0 i j = if i = j then 1 else 0 := rfl

lemma pw_succ_apply (p : S → S → ℝ≥0∞) (n : ℕ) (i j : S) :
    pw p (n+1) i j = ∑' k, pw p n i k * p k j := rfl

lemma tsum_pw_zero (p : S → S → ℝ≥0∞) (i : S) (g : S → ℝ≥0∞) :
    ∑' j, pw p 0 i j * g j = g i := by
  rw [tsum_eq_single i]
  · simp [pw]
  · intro j hj; simp [pw, Ne.symm hj]

lemma fh_succ (d : RandStationaryPolicy M) (G : Set S) (i : S) (t : ℕ) (j : S) :
    fh d G i (t+1) j = if j ∈ G then ∑' k, pw (kerG d G) t i k * kerG d ∅ k j else 0 := rfl

lemma fh_zero (d : RandStationaryPolicy M) (G : Set S) (i j : S) : fh d G i 0 j = 0 := rfl

lemma fh_eq_zero_of_not_mem (d : RandStationaryPolicy M) (G : Set S) (i : S) (t : ℕ) (j : S)
    (hj : j ∉ G) : fh d G i t j = 0 := by
  cases t with
  | zero => rfl
  | succ t => simp [fh_succ, hj]

/-- One step: mass that survives `t` steps either enters `G` at `t+1` or survives `t+1` steps. -/
lemma step_split (d : RandStationaryPolicy M) (G : Set S) (i : S) (t : ℕ) (w : S → ℝ≥0∞) :
    ∑' k, pw (kerG d G) t i k * ∑' j, kerG d ∅ k j * w j =
      ∑' j, fh d G i (t+1) j * w j + ∑' j, pw (kerG d G) (t+1) i j * w j := by
  have e : ∀ k, pw (kerG d G) t i k * ∑' j, kerG d ∅ k j * w j =
      ∑' j, (if j ∈ G then pw (kerG d G) t i k * kerG d ∅ k j * w j else 0) +
      ∑' j, pw (kerG d G) t i k * kerG d G k j * w j := by
    intro k
    rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
    refine tsum_congr (fun j => ?_)
    rw [kerG_eq d G k j]
    by_cases hj : j ∈ G <;> simp [hj, mul_assoc]
  rw [tsum_congr e, ENNReal.tsum_add]
  congr 1
  · rw [ENNReal.tsum_comm]
    refine tsum_congr (fun j => ?_)
    rw [fh_succ]
    by_cases hj : j ∈ G
    · simp only [hj, if_true]
      rw [ENNReal.tsum_mul_right]
    · simp [hj]
  · rw [ENNReal.tsum_comm]
    refine tsum_congr (fun j => ?_)
    rw [pw_succ_apply, ENNReal.tsum_mul_right]

lemma sv_succ (d : RandStationaryPolicy M) (G : Set S) (i : S) (t : ℕ) :
    sv d G i t = ∑' j, fh d G i (t+1) j + sv d G i (t+1) := by
  have := step_split d G i t (fun _ => 1)
  simp only [mul_one, kerG_sum_one] at this
  exact this

lemma sv_zero (d : RandStationaryPolicy M) (G : Set S) (i : S) : sv d G i 0 = 1 := by
  simpa [sv] using tsum_pw_zero (kerG d G) i (fun _ => 1)

lemma sv_add_partial (d : RandStationaryPolicy M) (G : Set S) (i : S) :
    ∀ t, sv d G i t + ∑ s ∈ Finset.range (t+1), fp d G i s = 1 := by
  intro t
  induction t with
  | zero => simp [sv_zero, fp, fh_zero]
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih, sv_succ d G i t, fp]
    ring

lemma sv_le_one (d : RandStationaryPolicy M) (G : Set S) (i : S) (t : ℕ) : sv d G i t ≤ 1 := by
  rw [← sv_add_partial d G i t]; exact le_self_add

lemma partial_fp_le_one (d : RandStationaryPolicy M) (G : Set S) (i : S) (t : ℕ) :
    ∑ s ∈ Finset.range t, fp d G i s ≤ 1 := by
  cases t with
  | zero => simp
  | succ t => rw [← sv_add_partial d G i t]; exact le_add_self

lemma tsum_fp_le_one (d : RandStationaryPolicy M) (G : Set S) (i : S) :
    ∑' t, fp d G i t ≤ 1 :=
  ENNReal.tsum_le_of_sum_range_le (fun t => partial_fp_le_one d G i t)

lemma pw_succ_mem (d : RandStationaryPolicy M) (G : Set S) (t : ℕ) (i x : S) (hx : x ∈ G) :
    pw (kerG d G) (t+1) i x = 0 := by
  rw [pw_succ_apply]
  refine ENNReal.tsum_eq_zero.2 (fun l => ?_)
  simp [kerG, hx]

lemma pw_succ_not_mem (d : RandStationaryPolicy M) (G : Set S) (t : ℕ) (i x : S) (hx : x ∉ G) :
    pw (kerG d G) (t+1) i x = ∑' l, pw (kerG d G) t i l * kerG d ∅ l x := by
  rw [pw_succ_apply]
  refine tsum_congr (fun l => ?_)
  rw [kerG_eq d G l x, if_neg hx]

/-- Last exit decomposition from the state `j` itself (reverse inequality). -/
lemma last_exit_ge (d : RandStationaryPolicy M) (j : S) : ∀ (n : ℕ) (k : S),
    pw (kerG d ∅) n j k ≤
      ∑ m ∈ Finset.range (n + 1), pw (kerG d ∅) m j j * pw (kerG d {j}) (n - m) j k := by
  intro n
  induction n with
  | zero => intro k; simp [pw_zero_apply]
  | succ n ih =>
    intro k
    rw [Finset.sum_range_succ, Nat.sub_self]
    by_cases hk : k = j
    · subst hk
      simp [pw_zero_apply]
    · rw [pw_succ_apply]
      calc ∑' l, pw (kerG d ∅) n j l * kerG d ∅ l k
          ≤ ∑' l, (∑ m ∈ Finset.range (n + 1), pw (kerG d ∅) m j j * pw (kerG d {j}) (n - m) j l) *
              kerG d ∅ l k := by gcongr with l; exact ih l
        _ = ∑ m ∈ Finset.range (n + 1), pw (kerG d ∅) m j j * pw (kerG d {j}) (n + 1 - m) j k := by
            simp_rw [Finset.sum_mul]
            rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
            refine Finset.sum_congr rfl (fun m hm => ?_)
            rw [Finset.mem_range] at hm
            rw [show n + 1 - m = (n - m) + 1 by omega, pw_succ_not_mem d {j} _ _ _ hk,
              ← ENNReal.tsum_mul_left]
            exact tsum_congr (fun l => by ring)
        _ ≤ _ := le_self_add

/-- First entrance decomposition (inequality), keeping a taboo set `H`. -/
lemma first_entrance_le (d : RandStationaryPolicy M) (H G : Set S) (i : S) : ∀ (n : ℕ) (k : S),
    pw (kerG d H) n i k ≤ pw (kerG d (H ∪ G)) n i k +
      ∑ m ∈ Finset.range (n + 1), ∑' y,
        (if y ∈ H then 0 else fh d (H ∪ G) i m y) * pw (kerG d H) (n - m) y k := by
  intro n
  induction n with
  | zero => intro k; simp [pw_zero_apply, fh_zero]
  | succ n ih =>
    intro k
    by_cases hkH : k ∈ H
    · rw [pw_succ_mem d H _ _ _ hkH]; exact zero_le
    rw [pw_succ_not_mem d H _ _ _ hkH]
    have step1 : ∑' l, pw (kerG d H) n i l * kerG d ∅ l k ≤
        ∑' l, pw (kerG d (H ∪ G)) n i l * kerG d ∅ l k +
        ∑ m ∈ Finset.range (n + 1), ∑' y,
          (if y ∈ H then 0 else fh d (H ∪ G) i m y) * pw (kerG d H) (n + 1 - m) y k := by
      calc ∑' l, pw (kerG d H) n i l * kerG d ∅ l k
          ≤ ∑' l, (pw (kerG d (H ∪ G)) n i l + ∑ m ∈ Finset.range (n + 1), ∑' y,
              (if y ∈ H then 0 else fh d (H ∪ G) i m y) * pw (kerG d H) (n - m) y l) *
                kerG d ∅ l k := by gcongr with l; exact ih l
        _ = _ := by
            simp_rw [add_mul]
            rw [ENNReal.tsum_add]
            congr 1
            simp_rw [Finset.sum_mul]
            rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
            refine Finset.sum_congr rfl (fun m hm => ?_)
            rw [Finset.mem_range] at hm
            simp_rw [ENNReal.tsum_mul_right.symm]
            rw [ENNReal.tsum_comm]
            refine tsum_congr (fun y => ?_)
            rw [show n + 1 - m = (n - m) + 1 by omega, pw_succ_not_mem d H _ _ _ hkH,
              ← ENNReal.tsum_mul_left]
            exact tsum_congr (fun l => by ring)
    refine step1.trans ?_
    rw [Finset.sum_range_succ (fun m => ∑' y, (if y ∈ H then 0 else fh d (H ∪ G) i m y) *
      pw (kerG d H) (n + 1 - m) y k) (n+1), Nat.sub_self]
    have hlast : ∑' y, (if y ∈ H then 0 else fh d (H ∪ G) i (n+1) y) * pw (kerG d H) 0 y k =
        if k ∈ H then 0 else fh d (H ∪ G) i (n+1) k := by
      rw [tsum_eq_single k]
      · simp [pw_zero_apply]
      · intro y hy; simp [pw_zero_apply, hy]
    rw [hlast, if_neg hkH]
    by_cases hkG : k ∈ H ∪ G
    · rw [fh_succ, if_pos hkG]
      exact (add_comm _ _).le.trans le_add_self
    · rw [pw_succ_not_mem d (H ∪ G) _ _ _ hkG]
      exact add_le_add le_rfl le_self_add

/-- A convolution bound for finite sums. -/
lemma conv_le (f b : ℕ → ℝ≥0∞) (N : ℕ) :
    ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range (n + 1), f m * b (n - m) ≤
      (∑' m, f m) * ∑ n ∈ Finset.range N, b n := by
  rw [Finset.sum_comm' (t' := Finset.range N) (s' := fun m => Finset.Ico m N)
    (h := fun n m => by simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
  rw [Finset.mul_sum]
  calc ∑ m ∈ Finset.range N, ∑ n ∈ Finset.Ico m N, f m * b (n - m)
      = ∑ m ∈ Finset.range N, f m * ∑ u ∈ Finset.range (N - m), b u := by
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
        simp
    _ ≤ ∑ m ∈ Finset.range N, f m * ∑ u ∈ Finset.range N, b u := by
        gcongr with m
        exact Nat.sub_le N m
    _ = (∑ m ∈ Finset.range N, f m) * ∑ u ∈ Finset.range N, b u := by rw [Finset.sum_mul]
    _ ≤ (∑' m, f m) * ∑ u ∈ Finset.range N, b u := by gcongr; exact ENNReal.sum_le_tsum _
    _ = ∑ i ∈ Finset.range N, (∑' m, f m) * b i := by rw [Finset.mul_sum]

/-- In a chain, if `j` is positive recurrent and `j` leads to `x`, then the mean first passage time
from `j` to `x` is finite. -/
lemma sum_sv_ne_top_of_leads (d : RandStationaryPolicy M) (j x : S) (hjx : x ≠ j)
    (hpos : ∑' t, sv d {j} j t ≠ ⊤) (hlead : ∃ n, pw (kerG d ∅) n j x ≠ 0) :
    ∑' t, sv d {x} j t ≠ ⊤ := by
  set K : Set S := {x} ∪ {j} with hK
  set p := ∑' m, fh d K j m x
  set q := ∑' m, fh d K j m j
  -- p > 0
  have hp : p ≠ 0 := by
    obtain ⟨n, hn⟩ := hlead
    have hle := last_exit_ge d j n x
    have hsum : ∑ m ∈ Finset.range (n + 1), pw (kerG d ∅) m j j * pw (kerG d {j}) (n - m) j x ≠ 0 :=
      fun h0 => hn (le_antisymm (h0 ▸ hle) zero_le)
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    have hc : pw (kerG d {j}) (n - m) j x ≠ 0 := right_ne_zero_of_mul hm
    obtain ⟨r, hr⟩ : ∃ r, n - m = r + 1 := by
      rcases Nat.exists_eq_succ_of_ne_zero (show n - m ≠ 0 from fun h0 => by
        rw [h0, pw_zero_apply, if_neg (Ne.symm hjx)] at hc; exact hc rfl) with ⟨r, hr⟩
      exact ⟨r, hr⟩
    rw [hr] at hc
    have hfe := first_entrance_le d {j} {x} j (r+1) x
    rw [pw_succ_mem d ({j} ∪ {x}) _ _ _ (by simp), zero_add] at hfe
    have hsum2 : ∑ m' ∈ Finset.range (r + 1 + 1), ∑' y,
        (if y ∈ ({j} : Set S) then 0 else fh d ({j} ∪ {x}) j m' y) *
          pw (kerG d {j}) (r + 1 - m') y x ≠ 0 := fun h0 => hc (le_antisymm (h0 ▸ hfe) zero_le)
    obtain ⟨m', -, hm'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum2
    obtain ⟨y, hy⟩ : ∃ y, (if y ∈ ({j} : Set S) then 0 else fh d ({j} ∪ {x}) j m' y) *
        pw (kerG d {j}) (r + 1 - m') y x ≠ 0 := by
      by_contra hcon; push_neg at hcon
      exact hm' (ENNReal.tsum_eq_zero.2 hcon)
    have hy1 := left_ne_zero_of_mul hy
    have hyj : y ∉ ({j} : Set S) := fun h => hy1 (by simp [h])
    rw [if_neg hyj] at hy1
    have hyx : y = x := by
      by_contra hne
      exact hy1 (fh_eq_zero_of_not_mem d _ j m' y (by simp_all))
    subst hyx
    have hKeq : ({j} ∪ {y} : Set S) = K := Set.union_comm _ _
    rw [hKeq] at hy1
    exact fun h0 => hy1 (le_antisymm (h0 ▸ ENNReal.le_tsum (f := fun m => fh d K j m y) m') zero_le)
  -- p + q ≤ 1
  have hpq : p + q ≤ 1 := by
    calc p + q = ∑' m, (fh d K j m x + fh d K j m j) := (ENNReal.tsum_add).symm
      _ ≤ ∑' m, fp d K j m := by
          refine ENNReal.tsum_le_tsum (fun m => ?_)
          have := ENNReal.sum_le_tsum (f := fun y => fh d K j m y) ({x, j} : Finset S)
          rwa [Finset.sum_pair hjx] at this
      _ ≤ 1 := tsum_fp_le_one d K j
  have hp1 : p ≤ 1 := le_trans le_self_add hpq
  have hq : q ≤ 1 - p := by
    rw [ENNReal.le_sub_iff_add_le_left (ne_top_of_le_ne_top ENNReal.one_ne_top hp1) hp1]
    exact hpq
  -- the renewal inequality
  set A := ∑' n, sv d K j n
  have hA : A ≠ ⊤ := by
    refine ne_top_of_le_ne_top hpos (ENNReal.tsum_le_tsum (fun n => ?_))
    exact ENNReal.tsum_le_tsum (fun k => pw_anti d (by simp [hK]) n j k)
  have hstep : ∀ n, sv d {x} j n ≤ sv d K j n +
      ∑ m ∈ Finset.range (n + 1), fh d K j m j * sv d {x} j (n - m) := by
    intro n
    calc sv d {x} j n = ∑' k, pw (kerG d {x}) n j k := rfl
      _ ≤ ∑' k, (pw (kerG d K) n j k + ∑ m ∈ Finset.range (n + 1),
            fh d K j m j * pw (kerG d {x}) (n - m) j k) := by
          refine ENNReal.tsum_le_tsum (fun k => ?_)
          refine (first_entrance_le d {x} {j} j n k).trans (le_of_eq ?_)
          congr 1
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [tsum_eq_single j]
          · have : j ∉ ({x} : Set S) := fun h => hjx (Set.mem_singleton_iff.1 h).symm
            rw [if_neg this]
          · intro y hy
            by_cases hyx : y = x
            · simp [hyx]
            · rw [if_neg (by simpa using hyx),
                fh_eq_zero_of_not_mem d _ j m y (by simp [hyx, hy]), zero_mul]
      _ = _ := by
          rw [ENNReal.tsum_add, sv]
          congr 1
          rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [sv, ENNReal.tsum_mul_left]
  have hN : ∀ N, ∑ n ∈ Finset.range N, sv d {x} j n ≤ A / p := by
    intro N
    set SN := ∑ n ∈ Finset.range N, sv d {x} j n
    have hSN : SN ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) ?_
      calc SN ≤ ∑ n ∈ Finset.range N, (1 : ℝ≥0∞) := Finset.sum_le_sum (fun n _ => sv_le_one d _ j n)
        _ = N := by simp
    have h1 : SN ≤ A + (1 - p) * SN := by
      calc SN ≤ ∑ n ∈ Finset.range N, (sv d K j n +
            ∑ m ∈ Finset.range (n + 1), fh d K j m j * sv d {x} j (n - m)) :=
            Finset.sum_le_sum (fun n _ => hstep n)
        _ = ∑ n ∈ Finset.range N, sv d K j n +
            ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range (n + 1), fh d K j m j * sv d {x} j (n - m) :=
            Finset.sum_add_distrib
        _ ≤ A + q * SN := by
            gcongr
            · exact ENNReal.sum_le_tsum _
            · exact conv_le _ _ N
        _ ≤ A + (1 - p) * SN := by gcongr
    have h2 : p * SN + (1 - p) * SN ≤ A + (1 - p) * SN := by
      rw [← add_mul, add_tsub_cancel_of_le hp1, one_mul]; exact h1
    have h3 : p * SN ≤ A :=
      (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top (by simp) hSN)).1 h2
    rw [ENNReal.le_div_iff_mul_le (Or.inl hp) (Or.inl (ne_top_of_le_ne_top ENNReal.one_ne_top hp1)),
      mul_comm]
    exact h3
  refine ne_top_of_le_ne_top (ENNReal.div_ne_top hA hp) ?_
  exact ENNReal.tsum_le_of_sum_range_le hN

lemma leadsTo_iff (d : RandStationaryPolicy M) (i j : S) :
    LeadsTo d.toPolicy i j ↔ ∃ n, pw (kerG d ∅) n i j ≠ 0 := by
  simp [LeadsTo, stateProb_eq_pw]

lemma posRecurrent_iff (d : RandStationaryPolicy M) (j : S) :
    PosRecurrent d.toPolicy j ↔ ∑' t, sv d {j} j t ≠ ⊤ := by
  constructor
  · intro h; exact sum_sv_ne_top_of_inR d j {j} h
  · intro h; exact inR_of_sum_sv d j {j} h

/-- Weighted survival: `E[w(X_n); T > n]`. -/
noncomputable def wsv (d : RandStationaryPolicy M) (G : Set S) (i : S) (n : ℕ) (w : S → ℝ≥0∞) :
    ℝ≥0∞ :=
  ∑' k, pw (kerG d G) n i k * w k

/-- In a chain, if `j` is positive recurrent and `j` leads to `x`, then the mean first passage time
from `j` to `x` is finite. -/
lemma sum_wsv_ne_top_of_leads (d : RandStationaryPolicy M) (j x : S) (hjx : x ≠ j) (w : S → ℝ≥0∞)
    (hpos : ∑' t, wsv d {j} j t w ≠ ⊤) (hfin : ∀ n, wsv d ∅ j n w ≠ ⊤)
    (hlead : ∃ n, pw (kerG d ∅) n j x ≠ 0) :
    ∑' t, wsv d {x} j t w ≠ ⊤ := by
  set K : Set S := {x} ∪ {j} with hK
  set p := ∑' m, fh d K j m x
  set q := ∑' m, fh d K j m j
  -- p > 0
  have hp : p ≠ 0 := by
    obtain ⟨n, hn⟩ := hlead
    have hle := last_exit_ge d j n x
    have hsum : ∑ m ∈ Finset.range (n + 1), pw (kerG d ∅) m j j * pw (kerG d {j}) (n - m) j x ≠ 0 :=
      fun h0 => hn (le_antisymm (h0 ▸ hle) zero_le)
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    have hc : pw (kerG d {j}) (n - m) j x ≠ 0 := right_ne_zero_of_mul hm
    obtain ⟨r, hr⟩ : ∃ r, n - m = r + 1 := by
      rcases Nat.exists_eq_succ_of_ne_zero (show n - m ≠ 0 from fun h0 => by
        rw [h0, pw_zero_apply, if_neg (Ne.symm hjx)] at hc; exact hc rfl) with ⟨r, hr⟩
      exact ⟨r, hr⟩
    rw [hr] at hc
    have hfe := first_entrance_le d {j} {x} j (r+1) x
    rw [pw_succ_mem d ({j} ∪ {x}) _ _ _ (by simp), zero_add] at hfe
    have hsum2 : ∑ m' ∈ Finset.range (r + 1 + 1), ∑' y,
        (if y ∈ ({j} : Set S) then 0 else fh d ({j} ∪ {x}) j m' y) *
          pw (kerG d {j}) (r + 1 - m') y x ≠ 0 := fun h0 => hc (le_antisymm (h0 ▸ hfe) zero_le)
    obtain ⟨m', -, hm'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum2
    obtain ⟨y, hy⟩ : ∃ y, (if y ∈ ({j} : Set S) then 0 else fh d ({j} ∪ {x}) j m' y) *
        pw (kerG d {j}) (r + 1 - m') y x ≠ 0 := by
      by_contra hcon; push_neg at hcon
      exact hm' (ENNReal.tsum_eq_zero.2 hcon)
    have hy1 := left_ne_zero_of_mul hy
    have hyj : y ∉ ({j} : Set S) := fun h => hy1 (by simp [h])
    rw [if_neg hyj] at hy1
    have hyx : y = x := by
      by_contra hne
      exact hy1 (fh_eq_zero_of_not_mem d _ j m' y (by simp_all))
    subst hyx
    have hKeq : ({j} ∪ {y} : Set S) = K := Set.union_comm _ _
    rw [hKeq] at hy1
    exact fun h0 => hy1 (le_antisymm (h0 ▸ ENNReal.le_tsum (f := fun m => fh d K j m y) m') zero_le)
  -- p + q ≤ 1
  have hpq : p + q ≤ 1 := by
    calc p + q = ∑' m, (fh d K j m x + fh d K j m j) := (ENNReal.tsum_add).symm
      _ ≤ ∑' m, fp d K j m := by
          refine ENNReal.tsum_le_tsum (fun m => ?_)
          have := ENNReal.sum_le_tsum (f := fun y => fh d K j m y) ({x, j} : Finset S)
          rwa [Finset.sum_pair hjx] at this
      _ ≤ 1 := tsum_fp_le_one d K j
  have hp1 : p ≤ 1 := le_trans le_self_add hpq
  have hq : q ≤ 1 - p := by
    rw [ENNReal.le_sub_iff_add_le_left (ne_top_of_le_ne_top ENNReal.one_ne_top hp1) hp1]
    exact hpq
  -- the renewal inequality
  set A := ∑' n, wsv d K j n w
  have hA : A ≠ ⊤ := by
    refine ne_top_of_le_ne_top hpos (ENNReal.tsum_le_tsum (fun n => ?_))
    exact ENNReal.tsum_le_tsum (fun k => by gcongr; exact pw_anti d (by simp [hK]) n j k)
  have hstep : ∀ n, wsv d {x} j n w ≤ wsv d K j n w +
      ∑ m ∈ Finset.range (n + 1), fh d K j m j * wsv d {x} j (n - m) w := by
    intro n
    calc wsv d {x} j n w = ∑' k, pw (kerG d {x}) n j k * w k := rfl
      _ ≤ ∑' k, (pw (kerG d K) n j k + ∑ m ∈ Finset.range (n + 1),
            fh d K j m j * pw (kerG d {x}) (n - m) j k) * w k := by
          refine ENNReal.tsum_le_tsum (fun k => ?_)
          gcongr
          refine (first_entrance_le d {x} {j} j n k).trans (le_of_eq ?_)
          congr 1
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [tsum_eq_single j]
          · have : j ∉ ({x} : Set S) := fun h => hjx (Set.mem_singleton_iff.1 h).symm
            rw [if_neg this]
          · intro y hy
            by_cases hyx : y = x
            · simp [hyx]
            · rw [if_neg (by simpa using hyx),
                fh_eq_zero_of_not_mem d _ j m y (by simp [hyx, hy]), zero_mul]
      _ = _ := by
          simp_rw [add_mul, Finset.sum_mul]
          rw [ENNReal.tsum_add, wsv]
          congr 1
          rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [wsv, ← ENNReal.tsum_mul_left]
          exact tsum_congr (fun k => by ring)
  have hN : ∀ N, ∑ n ∈ Finset.range N, wsv d {x} j n w ≤ A / p := by
    intro N
    set SN := ∑ n ∈ Finset.range N, wsv d {x} j n w
    have hSN : SN ≠ ⊤ := by
      refine ENNReal.sum_ne_top.2 (fun n _ => ne_top_of_le_ne_top (hfin n) ?_)
      exact ENNReal.tsum_le_tsum (fun k => by gcongr; exact pw_anti d (Set.empty_subset _) n j k)
    have h1 : SN ≤ A + (1 - p) * SN := by
      calc SN ≤ ∑ n ∈ Finset.range N, (wsv d K j n w +
            ∑ m ∈ Finset.range (n + 1), fh d K j m j * wsv d {x} j (n - m) w) :=
            Finset.sum_le_sum (fun n _ => hstep n)
        _ = ∑ n ∈ Finset.range N, wsv d K j n w +
            ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range (n + 1),
              fh d K j m j * wsv d {x} j (n - m) w :=
            Finset.sum_add_distrib
        _ ≤ A + q * SN := by
            gcongr
            · exact ENNReal.sum_le_tsum _
            · exact conv_le _ _ N
        _ ≤ A + (1 - p) * SN := by gcongr
    have h2 : p * SN + (1 - p) * SN ≤ A + (1 - p) * SN := by
      rw [← add_mul, add_tsub_cancel_of_le hp1, one_mul]; exact h1
    have h3 : p * SN ≤ A :=
      (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top (by simp) hSN)).1 h2
    rw [ENNReal.le_div_iff_mul_le (Or.inl hp) (Or.inl (ne_top_of_le_ne_top ENNReal.one_ne_top hp1)),
      mul_comm]
    exact h3
  refine ne_top_of_le_ne_top (ENNReal.div_ne_top hA hp) ?_
  exact ENNReal.tsum_le_of_sum_range_le hN

end Aux

end SennottDP.BOR

open SennottDP.BOR in
theorem solution {S Act : Type} [Countable S] (M : SennottDP.Discounted.MDC S Act)
    (d : RandStationaryPolicy M) (j x : S) (hjx : x ≠ j) (hj : PosRecurrent d.toPolicy j)
    (hlead : LeadsTo d.toPolicy j x) :
    InR d.toPolicy j {x} ∧
      (passageCost d.toPolicy j {j} < ⊤ → (∀ n, expCost d.toPolicy j n ≠ ⊤) →
        passageCost d.toPolicy j {x} < ⊤) :=
  by
    refine ⟨inR_of_sum_sv d j {x} (sum_sv_ne_top_of_leads d j x hjx ((posRecurrent_iff d j).1 hj)
      ((leadsTo_iff d j x).1 hlead)), fun hc hfin => ?_⟩
    rw [passageCost_eq_mc]
    refine lt_top_iff_ne_top.2 (sum_wsv_ne_top_of_leads d j x hjx (cst d) ?_ (fun n => ?_)
      ((leadsTo_iff d j x).1 hlead))
    · have : ∑' t, wsv d {j} j t (cst d) = passageCost d.toPolicy j {j} :=
        (passageCost_eq_mc d j {j}).symm
      rw [this]; exact hc.ne
    · have : wsv d ∅ j n (cst d) = expCost d.toPolicy j n := (expCost_eq_mc d j n).symm
      rw [this]; exact hfin n
