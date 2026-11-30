-- Prove2me | solution 1 for SennottDP.BOR.acoi_policy_passage
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T08:41:22.121642+00:00
-- url     : https://prove2.me/submissions/6830f207-bb69-47ea-bfb9-d85a96a76770

import Mathlib
import Definitions.hex_1c.hex_42.Def_SennottDP_BOR_ChainMatrix
import Theorems.hex_be.hex_77.Thm_SennottDP_BOR_chain_bridges
import Theorems.hex_d4.hex_42.Thm_SennottDP_BOR_chain_first_passage
import Theorems.hex_54.hex_a7.Thm_SennottDP_BOR_passage_finite_of_leads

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

lemma ennreal_tsum_succ (f : ℕ → ℝ≥0∞) : ∑' t, f t = f 0 + ∑' t, f (t+1) :=
  tsum_eq_zero_add' ENNReal.summable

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

lemma pw_sum_one (d : RandStationaryPolicy M) : ∀ t i, ∑' j, pw (kerG d ∅) t i j = 1 := by
  intro t
  induction t with
  | zero => intro i; simpa using tsum_pw_zero (kerG d ∅) i (fun _ => 1)
  | succ t ih =>
    intro i
    simp only [pw]
    rw [ENNReal.tsum_comm]
    calc ∑' k, ∑' j, pw (kerG d ∅) t i k * kerG d ∅ k j
        = ∑' k, pw (kerG d ∅) t i k * ∑' j, kerG d ∅ k j := by simp_rw [ENNReal.tsum_mul_left]
      _ = 1 := by simp_rw [kerG_sum_one, mul_one]; exact ih i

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

lemma hitProb_le_one (d : RandStationaryPolicy M) (i : S) (G : Set S) :
    hitProb d.toPolicy i G ≤ 1 := by
  rw [hitProb_eq]; exact tsum_fp_le_one d G i

lemma passageCost_eq (d : RandStationaryPolicy M) (i : S) (G : Set S) :
    passageCost d.toPolicy i G = ∑' t, ∑' j, pw (kerG d G) t i j * cst d j :=
  passageCost_eq_mc d i G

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

/-- Last exit decomposition (inequality): paths from `i` that visit `j` at time `s` and then avoid
`j` up to time `t`. -/
lemma last_exit_le (d : RandStationaryPolicy M) (i j : S) : ∀ (t : ℕ) (k : S),
    ∑ s ∈ Finset.range (t + 1), pw (kerG d ∅) s i j * pw (kerG d {j}) (t - s) j k ≤
      pw (kerG d ∅) t i k := by
  intro t
  induction t with
  | zero =>
    intro k
    simp only [zero_add, Finset.sum_range_one, Nat.sub_self]
    by_cases hk : j = k
    · subst hk; simp [pw_zero_apply]
    · simp [pw_zero_apply, hk]
  | succ t ih =>
    intro k
    rw [Finset.sum_range_succ, Nat.sub_self]
    by_cases hk : k = j
    · subst hk
      have h0 : ∀ s ∈ Finset.range (t + 1),
          pw (kerG d ∅) s i k * pw (kerG d {k}) (t + 1 - s) k k = 0 := by
        intro s hs
        rw [Finset.mem_range] at hs
        rw [show t + 1 - s = (t - s) + 1 by omega, pw_succ_mem d {k} _ _ _ rfl, mul_zero]
      rw [Finset.sum_eq_zero h0]
      simp [pw_zero_apply]
    · have h0 : pw (kerG d {j}) 0 j k = 0 := by simp [pw_zero_apply, Ne.symm hk]
      rw [h0, mul_zero, add_zero]
      have hs : ∀ s ∈ Finset.range (t + 1), pw (kerG d ∅) s i j * pw (kerG d {j}) (t + 1 - s) j k =
          ∑' m, pw (kerG d ∅) s i j * pw (kerG d {j}) (t - s) j m * kerG d ∅ m k := by
        intro s hs
        rw [Finset.mem_range] at hs
        rw [show t + 1 - s = (t - s) + 1 by omega, pw_succ_not_mem d {j} _ _ _ hk,
          ← ENNReal.tsum_mul_left]
        exact tsum_congr (fun m => by ring)
      rw [Finset.sum_congr rfl hs, ← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable),
        pw_succ_apply]
      refine ENNReal.tsum_le_tsum (fun m => ?_)
      rw [← Finset.sum_mul]
      gcongr
      exact ih m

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

lemma sv_mul_le_one (d : RandStationaryPolicy M) (i k : S) (t : ℕ) :
    ∑ s ∈ Finset.range (t + 1), pw (kerG d ∅) s i k * sv d {k} k (t - s) ≤ 1 := by
  calc ∑ s ∈ Finset.range (t + 1), pw (kerG d ∅) s i k * sv d {k} k (t - s)
      = ∑' x, ∑ s ∈ Finset.range (t + 1), pw (kerG d ∅) s i k * pw (kerG d {k}) (t - s) k x := by
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [sv, ENNReal.tsum_mul_left]
    _ ≤ ∑' x, pw (kerG d ∅) t i x := ENNReal.tsum_le_tsum (fun x => last_exit_le d i k t x)
    _ = 1 := pw_sum_one d t i

lemma one_sub_hit_le_sv (d : RandStationaryPolicy M) (i : S) (G : Set S) (m : ℕ) :
    1 - hitProb d.toPolicy i G ≤ sv d G i m := by
  rw [tsub_le_iff_right, hitProb_eq]
  calc (1 : ℝ≥0∞) = sv d G i m + ∑ s ∈ Finset.range (m+1), fp d G i s :=
        (sv_add_partial d G i m).symm
    _ ≤ sv d G i m + ∑' s, fp d G i s := by gcongr; exact ENNReal.sum_le_tsum _

/-- Expected number of visits to a transient state is finite. -/
lemma sum_pw_le_of_transient (d : RandStationaryPolicy M) (i k : S)
    (h : hitProb d.toPolicy k {k} < 1) :
    ∑' t, pw (kerG d ∅) t i k ≤ (1 - hitProb d.toPolicy k {k})⁻¹ := by
  set δ := 1 - hitProb d.toPolicy k {k}
  have hδ : δ ≠ 0 := (tsub_pos_of_lt h).ne'
  have hpart : ∀ t, δ * ∑ s ∈ Finset.range (t + 1), pw (kerG d ∅) s i k ≤ 1 := by
    intro t
    calc δ * ∑ s ∈ Finset.range (t + 1), pw (kerG d ∅) s i k
        = ∑ s ∈ Finset.range (t + 1), pw (kerG d ∅) s i k * δ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      _ ≤ ∑ s ∈ Finset.range (t + 1), pw (kerG d ∅) s i k * sv d {k} k (t - s) := by
          gcongr with s; exact one_sub_hit_le_sv d k {k} _
      _ ≤ 1 := sv_mul_le_one d i k t
  refine ENNReal.tsum_le_of_sum_range_le (fun t => ?_)
  rw [ENNReal.le_inv_iff_mul_le, mul_comm]
  exact le_trans (by gcongr; exact Nat.le_succ t) (hpart t)

lemma fh_mono_taboo (d : RandStationaryPolicy M) (H G : Set S) (i : S) (m : ℕ) (y : S) :
    (if y ∈ H then 0 else fh d (H ∪ G) i m y) ≤ fh d G i m y := by
  split_ifs with hy
  · exact zero_le
  cases m with
  | zero => simp [fh_zero]
  | succ m =>
    rw [fh_succ, fh_succ]
    by_cases hyG : y ∈ G
    · rw [if_pos (Set.mem_union_right H hyG), if_pos hyG]
      gcongr with l
      exact pw_anti d Set.subset_union_right m i l
    · rw [if_neg (by simp [hy, hyG])]; exact zero_le

/-- Composition of first passages: `m_{ix} ≤ m_{iG} + ∑_y P(X_T = y) m_{yx}`. -/
lemma sum_sv_comp (d : RandStationaryPolicy M) (i x : S) (G : Set S) :
    ∑' n, sv d {x} i n ≤ ∑' n, sv d G i n + ∑' y, (∑' m, fh d G i m y) * ∑' n, sv d {x} y n := by
  have hstep : ∀ n, sv d {x} i n ≤ sv d G i n +
      ∑ m ∈ Finset.range (n + 1), ∑' y, fh d G i m y * sv d {x} y (n - m) := by
    intro n
    calc sv d {x} i n = ∑' k, pw (kerG d {x}) n i k := rfl
      _ ≤ ∑' k, (pw (kerG d G) n i k + ∑ m ∈ Finset.range (n + 1), ∑' y,
            fh d G i m y * pw (kerG d {x}) (n - m) y k) := by
          refine ENNReal.tsum_le_tsum (fun k => ?_)
          refine (first_entrance_le d {x} G i n k).trans ?_
          gcongr with m hm y
          · exact pw_anti d Set.subset_union_right n i k
          · exact fh_mono_taboo d {x} G i m y
      _ = _ := by
          rw [ENNReal.tsum_add, sv]
          congr 1
          rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [ENNReal.tsum_comm]
          refine tsum_congr (fun y => ?_)
          rw [sv, ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_of_sum_range_le (fun N => ?_)
  calc ∑ n ∈ Finset.range N, sv d {x} i n
      ≤ ∑ n ∈ Finset.range N, (sv d G i n +
          ∑ m ∈ Finset.range (n + 1), ∑' y, fh d G i m y * sv d {x} y (n - m)) :=
        Finset.sum_le_sum (fun n _ => hstep n)
    _ = ∑ n ∈ Finset.range N, sv d G i n + ∑' y, ∑ n ∈ Finset.range N,
          ∑ m ∈ Finset.range (n + 1), fh d G i m y * sv d {x} y (n - m) := by
        rw [Finset.sum_add_distrib]
        congr 1
        symm
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    _ ≤ _ := by
        gcongr with y
        · exact ENNReal.sum_le_tsum _
        · refine (conv_le _ _ N).trans ?_
          gcongr
          exact ENNReal.sum_le_tsum _

lemma cst_toRand (e : StationaryPolicy M) (k : S) : cst e.toRand k = (M.C k (e.1 k) : ℝ≥0∞) := by
  unfold cst
  rw [Finset.sum_eq_single_of_mem (e.1 k) (e.2 k)]
  · simp [StationaryPolicy.toRand]
  · intro b _ hb; simp [StationaryPolicy.toRand, hb]

/-- Iterating `ψ + P w = J + w` along the chain killed at the first passage to `G`. -/
lemma iter_identity (d : RandStationaryPolicy M) (G : Set S) (ψ w : S → ℝ≥0∞) (Jn : ℝ≥0∞)
    (hid : ∀ k, ψ k + ∑' l, kerG d ∅ k l * w l = Jn + w k) (i : S) : ∀ n : ℕ,
    w i + Jn * ∑ t ∈ Finset.range n, sv d G i t =
      ∑ t ∈ Finset.range n, ∑' k, pw (kerG d G) t i k * ψ k +
      ∑ t ∈ Finset.range (n + 1), ∑' j, fh d G i t j * w j +
      ∑' k, pw (kerG d G) n i k * w k := by
  intro n
  induction n with
  | zero => simp [fh_zero, tsum_pw_zero]
  | succ n ih =>
    have hstep : Jn * sv d G i n + ∑' k, pw (kerG d G) n i k * w k =
        ∑' k, pw (kerG d G) n i k * ψ k + ∑' j, fh d G i (n+1) j * w j +
          ∑' k, pw (kerG d G) (n+1) i k * w k := by
      calc Jn * sv d G i n + ∑' k, pw (kerG d G) n i k * w k
          = ∑' k, pw (kerG d G) n i k * (Jn + w k) := by
            rw [sv, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
            exact tsum_congr (fun k => by ring)
        _ = ∑' k, pw (kerG d G) n i k * (ψ k + ∑' l, kerG d ∅ k l * w l) := by
            simp_rw [hid]
        _ = ∑' k, pw (kerG d G) n i k * ψ k +
              ∑' k, pw (kerG d G) n i k * ∑' l, kerG d ∅ k l * w l := by
            rw [← ENNReal.tsum_add]; exact tsum_congr (fun k => by ring)
        _ = _ := by rw [step_split, add_assoc]
    rw [Finset.sum_range_succ (fun t => sv d G i t) n, mul_add, ← add_assoc, ih]
    calc _ = ∑ t ∈ Finset.range n, ∑' k, pw (kerG d G) t i k * ψ k +
          ∑ t ∈ Finset.range (n + 1), ∑' j, fh d G i t j * w j +
          (Jn * sv d G i n + ∑' k, pw (kerG d G) n i k * w k) := by ring
      _ = _ := by rw [hstep]; simp only [Finset.sum_range_succ]; ring

lemma kerG_toRand (e : StationaryPolicy M) (i j : S) :
    kerG e.toRand ∅ i j = M.P i (e.1 i) j := by
  simp only [kerG, Set.mem_empty_iff_false, if_false]
  rw [tsum_eq_single (e.1 i)]
  · simp [StationaryPolicy.toRand]
  · intro a ha; simp [StationaryPolicy.toRand, ha]

lemma ofReal_split (x L : ℝ) (hL : 0 ≤ L) (hx : -L ≤ x) :
    ENNReal.ofReal (x + L) + ENNReal.ofReal (-x) = ENNReal.ofReal x + ENNReal.ofReal L := by
  rcases le_or_gt 0 x with h | h
  · rw [ENNReal.ofReal_of_nonpos (by linarith : -x ≤ 0), add_zero, ENNReal.ofReal_add h hL]
  · rw [ENNReal.ofReal_of_nonpos h.le, zero_add, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring

/-- The ingredients of `nextExp` for a function bounded below by `-L`. -/
lemma nextExp_parts (h : S → ℝ) (L : ℝ) (hL : 0 ≤ L) (hhL : ∀ j, -L ≤ h j) (p : S → ℝ≥0∞)
    (hp : ∑' j, p j = 1) :
    ∑' j, p j * ENNReal.ofReal (-h j) ≤ ENNReal.ofReal L ∧
    ∑' j, p j * ENNReal.ofReal (h j + L) + ∑' j, p j * ENNReal.ofReal (-h j) =
      ∑' j, p j * ENNReal.ofReal (h j) + ENNReal.ofReal L := by
  constructor
  · calc ∑' j, p j * ENNReal.ofReal (-h j) ≤ ∑' j, p j * ENNReal.ofReal L := by
          gcongr with j; linarith [hhL j]
      _ = ENNReal.ofReal L := by rw [ENNReal.tsum_mul_right, hp, one_mul]
  · rw [← ENNReal.tsum_add]
    calc ∑' j, (p j * ENNReal.ofReal (h j + L) + p j * ENNReal.ofReal (-h j))
        = ∑' j, (p j * ENNReal.ofReal (h j) + p j * ENNReal.ofReal L) := by
          refine tsum_congr (fun j => ?_)
          rw [← mul_add, ← mul_add, ofReal_split (h j) L hL (hhL j)]
      _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, hp, one_mul]

lemma ereal_parts (c : ℝ≥0) (A B : ℝ≥0∞) (hB : B ≠ ⊤) (r : ℝ)
    (h : (c : EReal) + ((A : EReal) - (B : EReal)) ≤ (r : EReal)) :
    A ≠ ⊤ ∧ (c : ℝ) + (A.toReal - B.toReal) ≤ r := by
  have hA : A ≠ ⊤ := by
    intro hA
    rw [hA] at h
    have : ((⊤ : ℝ≥0∞) : EReal) - (B : EReal) = ⊤ := by
      rw [← EReal.coe_ennreal_toReal hB]; simp
    rw [this] at h
    have h2 : (c : EReal) + ⊤ = ⊤ := by
      rw [show (c : EReal) = ((c : ℝ) : EReal) from rfl]; exact EReal.coe_add_top _
    rw [h2] at h
    exact absurd h (by simp)
  refine ⟨hA, ?_⟩
  rw [← EReal.coe_ennreal_toReal hA, ← EReal.coe_ennreal_toReal hB,
    show (c : EReal) = ((c : ℝ) : EReal) from rfl, ← EReal.coe_sub, ← EReal.coe_add] at h
  exact EReal.coe_le_coe_iff.1 h

/-- The ACOI for `h` at the action of `e` gives the inequality `c + P g ≤ J + g` for `g = h + L`. -/
lemma acoi_enn (h : S → ℝ) (L J : ℝ) (hL : 0 ≤ L) (hhL : ∀ j, -L ≤ h j) (hJ0 : 0 ≤ J)
    (e : StationaryPolicy M) (i : S)
    (hacoi : (M.C i (e.1 i) : EReal) + nextExp M h i (e.1 i) ≤ ((J + h i : ℝ) : EReal)) :
    cst e.toRand i + ∑' j, kerG e.toRand ∅ i j * ENNReal.ofReal (h j + L) ≤
      ENNReal.ofReal J + ENNReal.ofReal (h i + L) := by
  have hp : ∑' j, M.P i (e.1 i) j = 1 := M.P_sum i (e.1 i) (e.2 i)
  obtain ⟨hBL, hkey⟩ := nextExp_parts h L hL hhL (M.P i (e.1 i)) hp
  set A := ∑' j, M.P i (e.1 i) j * ENNReal.ofReal (h j)
  set B := ∑' j, M.P i (e.1 i) j * ENNReal.ofReal (-h j)
  have hB : B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBL
  obtain ⟨hA, hr⟩ := ereal_parts (M.C i (e.1 i)) A B hB (J + h i) hacoi
  simp_rw [kerG_toRand, cst_toRand]
  set Pg := ∑' j, M.P i (e.1 i) j * ENNReal.ofReal (h j + L)
  have hPg : Pg ≠ ⊤ := by
    intro h0; rw [h0, top_add] at hkey; exact (ENNReal.add_ne_top.2 ⟨hA, ENNReal.ofReal_ne_top⟩) hkey.symm
  have hkeyR : Pg.toReal + B.toReal = A.toReal + L := by
    have := congrArg ENNReal.toReal hkey
    rwa [ENNReal.toReal_add hPg hB, ENNReal.toReal_add hA ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hL] at this
  rw [← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, hPg⟩)
    (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩),
    ENNReal.toReal_add ENNReal.coe_ne_top hPg,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hJ0, ENNReal.toReal_ofReal (by linarith [hhL i])]
  simp only [ENNReal.coe_toReal]
  linarith

/-- Iteration bound: `∑_{t<n} E[c(X_t); T > t] ≤ g(i) + J ∑_{t<n} P(T > t)`. -/
lemma cost_bound (d : RandStationaryPolicy M) (G : Set S) (c g : S → ℝ≥0∞) (Jn : ℝ≥0∞)
    (hacoi : ∀ k, c k + ∑' l, kerG d ∅ k l * g l ≤ Jn + g k) (i : S) (n : ℕ) :
    ∑ t ∈ Finset.range n, ∑' k, pw (kerG d G) t i k * c k ≤
      g i + Jn * ∑ t ∈ Finset.range n, sv d G i t := by
  set Φ : S → ℝ≥0∞ := fun k => (Jn + g k) - (c k + ∑' l, kerG d ∅ k l * g l)
  have hid : ∀ k, (c k + Φ k) + ∑' l, kerG d ∅ k l * g l = Jn + g k := by
    intro k
    rw [add_right_comm, add_tsub_cancel_of_le (hacoi k)]
  rw [iter_identity d G (fun k => c k + Φ k) g Jn hid i n]
  calc ∑ t ∈ Finset.range n, ∑' k, pw (kerG d G) t i k * c k
      ≤ ∑ t ∈ Finset.range n, ∑' k, pw (kerG d G) t i k * (c k + Φ k) := by
        gcongr with t k; exact le_self_add
    _ ≤ _ := by rw [add_assoc]; exact le_self_add

lemma cost_bound_tsum (d : RandStationaryPolicy M) (G : Set S) (c g : S → ℝ≥0∞) (Jn : ℝ≥0∞)
    (hacoi : ∀ k, c k + ∑' l, kerG d ∅ k l * g l ≤ Jn + g k) (i : S) :
    ∑' t, ∑' k, pw (kerG d G) t i k * c k ≤ g i + Jn * ∑' t, sv d G i t := by
  refine ENNReal.tsum_le_of_sum_range_le (fun n => (cost_bound d G c g Jn hacoi i n).trans ?_)
  gcongr; exact ENNReal.sum_le_tsum _

/-- `θ = e ∈ ℜ*(i, D ∩ R)`: Theorem 7.5.6(iii), first claim, under the ACOI inequality
`c + P g ≤ J + g` and finiteness of the low-cost set `D`. -/
lemma inRStar_lowCost (d : RandStationaryPolicy M) (c g : S → ℝ≥0∞) (Jn : ℝ≥0∞) (hJn : Jn ≠ ⊤)
    (hg : ∀ k, g k ≠ ⊤) (hcd : ∀ k, cst d k = c k)
    (hacoi : ∀ k, c k + ∑' l, kerG d ∅ k l * g l ≤ Jn + g k)
    (D : Set S) (hD : D.Finite) (ε : ℝ≥0∞) (hε : ε ≠ 0) (hcD : ∀ k, k ∉ D → Jn + ε ≤ c k)
    (htrans : ∀ k ∈ D, ¬ PosRecurrent d.toPolicy k → hitProb d.toPolicy k {k} < 1) (i : S) :
    InRStar d.toPolicy i (D ∩ {j | PosRecurrent d.toPolicy j}) := by
  set G := D ∩ {j | PosRecurrent d.toPolicy j}
  set κ : S → ℝ≥0∞ := fun k => if PosRecurrent d.toPolicy k then 1 else (1 - hitProb d.toPolicy k {k})⁻¹
  set K := ∑ k ∈ hD.toFinset, κ k
  have hK : K ≠ ⊤ := by
    refine ENNReal.sum_ne_top.2 (fun k hk => ?_)
    simp only [κ]
    split_ifs with hp
    · exact ENNReal.one_ne_top
    · exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt (htrans k (hD.mem_toFinset.1 hk) hp)).ne'
  have hκ : ∀ k ∈ D, ∀ n, ∑ t ∈ Finset.range n, pw (kerG d G) t i k ≤ κ k := by
    intro k hk n
    by_cases hp : PosRecurrent d.toPolicy k
    · have hkG : k ∈ G := ⟨hk, hp⟩
      simp only [κ, if_pos hp]
      calc ∑ t ∈ Finset.range n, pw (kerG d G) t i k ≤ ∑' t, pw (kerG d G) t i k :=
            ENNReal.sum_le_tsum _
        _ = pw (kerG d G) 0 i k + ∑' t, pw (kerG d G) (t + 1) i k := ennreal_tsum_succ _
        _ = pw (kerG d G) 0 i k := by simp [pw_succ_mem d G _ _ _ hkG]
        _ ≤ 1 := by rw [pw_zero_apply]; split_ifs <;> simp
    · simp only [κ, if_neg hp]
      calc ∑ t ∈ Finset.range n, pw (kerG d G) t i k ≤ ∑' t, pw (kerG d ∅) t i k := by
            refine (ENNReal.sum_le_tsum _).trans (ENNReal.tsum_le_tsum (fun t => ?_))
            exact pw_anti d (Set.empty_subset G) t i k
        _ ≤ _ := sum_pw_le_of_transient d i k (htrans k hk hp)
  -- split survival into the part outside `D` and the part inside `D`
  set Nn : ℕ → ℝ≥0∞ := fun n => ∑ t ∈ Finset.range n, ∑' k, (if k ∈ D then 0 else pw (kerG d G) t i k)
  have hsplit : ∀ n, ∑ t ∈ Finset.range n, sv d G i t ≤ Nn n + K := by
    intro n
    have e1 : ∀ t, sv d G i t = ∑' k, (if k ∈ D then 0 else pw (kerG d G) t i k) +
        ∑ k ∈ hD.toFinset, pw (kerG d G) t i k := by
      intro t
      have e2 : ∑ k ∈ hD.toFinset, pw (kerG d G) t i k =
          ∑' k, (if k ∈ D then pw (kerG d G) t i k else 0) := by
        rw [tsum_eq_sum (s := hD.toFinset) (fun k hk => by rw [if_neg (by simpa using hk)])]
        exact Finset.sum_congr rfl (fun k hk => by rw [if_pos (hD.mem_toFinset.1 hk)])
      rw [e2, sv, ← ENNReal.tsum_add]
      exact tsum_congr (fun k => by split_ifs <;> simp)
    calc ∑ t ∈ Finset.range n, sv d G i t
        = Nn n + ∑ k ∈ hD.toFinset, ∑ t ∈ Finset.range n, pw (kerG d G) t i k := by
          simp_rw [e1]; rw [Finset.sum_add_distrib, Finset.sum_comm]
      _ ≤ Nn n + K :=
          add_le_add le_rfl (Finset.sum_le_sum (fun k hk => hκ k (hD.mem_toFinset.1 hk) n))
  have hNfin : ∀ n, Nn n ≠ ⊤ := by
    intro n
    refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) ?_
    calc Nn n ≤ ∑ t ∈ Finset.range n, sv d G i t :=
          Finset.sum_le_sum (fun t _ => ENNReal.tsum_le_tsum (fun k => by split_ifs <;> simp))
      _ ≤ ∑ t ∈ Finset.range n, (1 : ℝ≥0∞) := Finset.sum_le_sum (fun t _ => sv_le_one d G i t)
      _ = n := by simp
  have hNb : ∀ n, Nn n ≤ (g i + Jn * K) / ε := by
    intro n
    have h1 : (Jn + ε) * Nn n ≤ g i + Jn * (Nn n + K) := by
      calc (Jn + ε) * Nn n = ∑ t ∈ Finset.range n, ∑' k,
            (if k ∈ D then 0 else pw (kerG d G) t i k) * (Jn + ε) := by
            rw [mul_comm, Finset.sum_mul]
            exact Finset.sum_congr rfl (fun t _ => ENNReal.tsum_mul_right.symm)
        _ ≤ ∑ t ∈ Finset.range n, ∑' k, pw (kerG d G) t i k * c k := by
            refine Finset.sum_le_sum (fun t _ => ENNReal.tsum_le_tsum (fun k => ?_))
            by_cases hk : k ∈ D
            · simp [hk]
            · simp only [hk, if_false]; gcongr; exact hcD k hk
        _ ≤ g i + Jn * ∑ t ∈ Finset.range n, sv d G i t := cost_bound d G c g Jn hacoi i n
        _ ≤ g i + Jn * (Nn n + K) := by gcongr; exact hsplit n
    have h2 : Jn * Nn n + ε * Nn n ≤ Jn * Nn n + (g i + Jn * K) := by
      calc Jn * Nn n + ε * Nn n = (Jn + ε) * Nn n := by ring
        _ ≤ g i + Jn * (Nn n + K) := h1
        _ = Jn * Nn n + (g i + Jn * K) := by ring
    have h3 : ε * Nn n ≤ g i + Jn * K :=
      (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top hJn (hNfin n))).1 h2
    rw [ENNReal.le_div_iff_mul_le (Or.inl hε) (Or.inr (ENNReal.add_ne_top.2
      ⟨hg i, ENNReal.mul_ne_top hJn hK⟩)), mul_comm]
    exact h3
  have hsv : ∑' t, sv d G i t ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top (ENNReal.add_ne_top.2
      ⟨hg i, ENNReal.mul_ne_top hJn hK⟩) hε, hK⟩) ?_
    refine ENNReal.tsum_le_of_sum_range_le (fun n => (hsplit n).trans ?_)
    gcongr; exact hNb n
  refine ⟨inR_of_sum_sv d i G hsv, ?_⟩
  rw [passageCost_eq]
  simp_rw [hcd]
  refine lt_of_le_of_lt (cost_bound_tsum d G c g Jn hacoi i) ?_
  exact ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 (hg i),
    ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hJn) (lt_top_iff_ne_top.2 hsv)⟩

lemma passageCost_lt_of_inR (d : RandStationaryPolicy M) (c g : S → ℝ≥0∞) (Jn : ℝ≥0∞) (hJn : Jn ≠ ⊤)
    (hg : ∀ k, g k ≠ ⊤) (hcd : ∀ k, cst d k = c k)
    (hacoi : ∀ k, c k + ∑' l, kerG d ∅ k l * g l ≤ Jn + g k) (i : S) (G : Set S)
    (hR : InR d.toPolicy i G) : passageCost d.toPolicy i G < ⊤ := by
  rw [passageCost_eq]
  simp_rw [hcd]
  refine lt_of_le_of_lt (cost_bound_tsum d G c g Jn hacoi i) ?_
  exact ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 (hg i),
    ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hJn) (lt_top_iff_ne_top.2 (sum_sv_ne_top_of_inR d i G hR))⟩

lemma sum_sv_ne_top_of_comm' (d : RandStationaryPolicy M) (i x : S) (G : Set S) (hG : G.Finite)
    (hR : InR d.toPolicy i G) (hGx : ∀ y ∈ G, PosRecurrent d.toPolicy y ∧ LeadsTo d.toPolicy y x)
    (hx : PosRecurrent d.toPolicy x) : ∑' n, sv d {x} i n ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (sum_sv_comp d i x G)
  refine ENNReal.add_ne_top.2 ⟨sum_sv_ne_top_of_inR d i G hR, ?_⟩
  rw [tsum_eq_sum (s := hG.toFinset)]
  · refine ENNReal.sum_ne_top.2 (fun y hy => ?_)
    have hyG := hG.mem_toFinset.1 hy
    refine ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top ?_) ?_
    · calc ∑' m, fh d G i m y ≤ ∑' m, fp d G i m :=
            ENNReal.tsum_le_tsum (fun m => ENNReal.le_tsum (f := fun y => fh d G i m y) y)
        _ ≤ 1 := tsum_fp_le_one d G i
    · by_cases hyx : y = x
      · subst hyx; exact sum_sv_ne_top_of_inR d y {y} hx
      · exact sum_sv_ne_top_of_inR d y {x}
          (passage_finite_of_leads M d y x (Ne.symm hyx) (hGx y hyG).1 (hGx y hyG).2).1
  · intro y hy
    have : y ∉ G := by simpa using hy
    simp [fh_eq_zero_of_not_mem d G i _ y this]

theorem acoi_policy_core (h : S → ℝ) (L J ε : ℝ) (hL : 0 ≤ L) (hhL : ∀ j, -L ≤ h j)
    (hJ0 : 0 ≤ J) (hε : 0 < ε) (e : StationaryPolicy M)
    (hacoi_e : ∀ k, (M.C k (e.1 k) : EReal) + nextExp M h k (e.1 k) ≤ ((J + h k : ℝ) : EReal))
    (hfin : (lowCostSetOf M e (ENNReal.ofReal J + ENNReal.ofReal ε)).Finite)
    (hrec : ∀ j, Recurrent e.toPolicy j → PosRecurrent e.toPolicy j) :
    (∀ i, InRStar e.toPolicy i
      (lowCostSetOf M e (ENNReal.ofReal J + ENNReal.ofReal ε) ∩ {j | PosRecurrent e.toPolicy j})) ∧
    ((∀ x y, PosRecurrent e.toPolicy x → PosRecurrent e.toPolicy y →
          Communicate e.toPolicy x y) →
        ∀ x, PosRecurrent e.toPolicy x → IsZStandard e.toPolicy x) := by
  set D := lowCostSetOf M e (ENNReal.ofReal J + ENNReal.ofReal ε)
  set dd := e.toRand
  set g : S → ℝ≥0∞ := fun k => ENNReal.ofReal (h k + L)
  have hac : ∀ k, cst dd k + ∑' l, kerG dd ∅ k l * g l ≤ ENNReal.ofReal J + g k :=
    fun k => acoi_enn h L J hL hhL hJ0 e k (hacoi_e k)
  have hcD : ∀ k, k ∉ D → ENNReal.ofReal J + ENNReal.ofReal ε ≤ cst dd k := by
    intro k hk
    rw [cst_toRand]
    simp only [D, lowCostSetOf, Set.mem_setOf_eq, not_le] at hk
    exact hk.le
  have htrans : ∀ k ∈ D, ¬ PosRecurrent dd.toPolicy k → hitProb dd.toPolicy k {k} < 1 := by
    intro k _ hk
    have hnr : ¬ Recurrent e.toPolicy k := fun hr => hk (hrec k hr)
    exact lt_of_le_of_ne (hitProb_le_one dd k {k}) hnr
  have hstar : ∀ i, InRStar e.toPolicy i (D ∩ {j | PosRecurrent e.toPolicy j}) := fun i =>
    inRStar_lowCost dd (cst dd) g (ENNReal.ofReal J) ENNReal.ofReal_ne_top
      (fun _ => ENNReal.ofReal_ne_top) (fun _ => rfl) hac D hfin (ENNReal.ofReal ε)
      (ENNReal.ofReal_pos.2 hε).ne' hcD htrans i
  refine ⟨hstar, fun hcomm x hx => fun i => ?_⟩
  have hsv := sum_sv_ne_top_of_comm' dd i x (D ∩ {j | PosRecurrent e.toPolicy j})
    (hfin.subset Set.inter_subset_left) (hstar i).1
    (fun y hy => ⟨hy.2, (hcomm y x hy.2 hx).1⟩) hx
  have hR := inR_of_sum_sv dd i {x} hsv
  exact ⟨hR.2, passageCost_lt_of_inR dd (cst dd) g (ENNReal.ofReal J) ENNReal.ofReal_ne_top
    (fun _ => ENNReal.ofReal_ne_top) (fun _ => rfl) hac i {x} hR⟩

end Aux

end SennottDP.BOR

open SennottDP.BOR in
theorem solution {S Act : Type} [Countable S] (M : SennottDP.Discounted.MDC S Act)
    (h : S → ℝ) (L J ε : ℝ) (hL : 0 ≤ L) (hhL : ∀ j, -L ≤ h j) (hJ0 : 0 ≤ J) (hε : 0 < ε)
    (e : StationaryPolicy M)
    (hacoi : ∀ k, (M.C k (e.1 k) : EReal) + nextExp M h k (e.1 k) ≤ ((J + h k : ℝ) : EReal))
    (hfin : (lowCostSetOf M e (ENNReal.ofReal J + ENNReal.ofReal ε)).Finite)
    (hrec : ∀ j, Recurrent e.toPolicy j → PosRecurrent e.toPolicy j) :
    (∀ i, InRStar e.toPolicy i
      (lowCostSetOf M e (ENNReal.ofReal J + ENNReal.ofReal ε) ∩ {j | PosRecurrent e.toPolicy j})) ∧
    ((∀ x y, PosRecurrent e.toPolicy x → PosRecurrent e.toPolicy y →
          Communicate e.toPolicy x y) →
        ∀ x, PosRecurrent e.toPolicy x → IsZStandard e.toPolicy x) :=
  acoi_policy_core h L J ε hL hhL hJ0 hε e hacoi hfin hrec
