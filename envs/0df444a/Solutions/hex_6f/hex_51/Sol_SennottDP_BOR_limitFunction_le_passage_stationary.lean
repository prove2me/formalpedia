-- Prove2me | solution 1 for SennottDP.BOR.limitFunction_le_passage_stationary
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T08:41:23.452506+00:00
-- url     : https://prove2.me/submissions/f2b3ad13-aed4-43cb-b43e-1e2fcd02b577

import Mathlib
import Definitions.hex_1c.hex_42.Def_SennottDP_BOR_ChainMatrix
import Theorems.hex_be.hex_77.Thm_SennottDP_BOR_chain_bridges
import Theorems.hex_d4.hex_42.Thm_SennottDP_BOR_chain_first_passage
import Theorems.hex_fb.hex_32.Thm_SennottDP_Discounted_value_function_min_solution_doe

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

lemma pw_add (p : S → S → ℝ≥0∞) (n : ℕ) : ∀ u i k,
    pw p (n+u) i k = ∑' j, pw p n i j * pw p u j k := by
  intro u
  induction u with
  | zero =>
    intro i k
    simp only [pw, Nat.add_zero]
    rw [tsum_eq_single k]
    · simp
    · intro j hj; simp [hj]
  | succ u ih =>
    intro i k
    rw [← Nat.add_assoc]
    simp only [pw]
    simp_rw [ih, ENNReal.tsum_mul_right.symm, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine tsum_congr (fun j => tsum_congr (fun l => ?_))
    ring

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

lemma firstPassProb_eq_fp (d : RandStationaryPolicy M) (i : S) (G : Set S) (t : ℕ) :
    firstPassProb d.toPolicy i G t = fp d G i t := by
  simp [firstPassProb, fp, firstPassHit_eq_fh]

lemma hitDist_eq (d : RandStationaryPolicy M) (i : S) (G : Set S) (j : S) :
    hitDist d.toPolicy i G j = ∑' t, fh d G i t j := by
  simp [hitDist, firstPassHit_eq_fh]

lemma passageCost_eq (d : RandStationaryPolicy M) (i : S) (G : Set S) :
    passageCost d.toPolicy i G = ∑' t, ∑' j, pw (kerG d G) t i j * cst d j :=
  passageCost_eq_mc d i G

lemma expCost_eq (d : RandStationaryPolicy M) (i : S) (t : ℕ) :
    expCost d.toPolicy i t = ∑' j, pw (kerG d ∅) t i j * cst d j :=
  expCost_eq_mc d i t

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

/-- Discounted version (inequality) of the iteration, for `V ≤ c + r P V`. -/
lemma iter_disc (d : RandStationaryPolicy M) (G : Set S) (c V : S → ℝ≥0∞) (r : ℝ≥0∞)
    (hB : ∀ k, V k ≤ c k + r * ∑' l, kerG d ∅ k l * V l) (i : S) : ∀ n : ℕ,
    V i ≤ ∑ t ∈ Finset.range n, r ^ t * ∑' k, pw (kerG d G) t i k * c k +
      ∑ t ∈ Finset.range (n + 1), r ^ t * ∑' j, fh d G i t j * V j +
      r ^ n * ∑' k, pw (kerG d G) n i k * V k := by
  intro n
  induction n with
  | zero => simp [fh_zero, tsum_pw_zero]
  | succ n ih =>
    refine ih.trans ?_
    have hstep : ∑' k, pw (kerG d G) n i k * V k ≤
        ∑' k, pw (kerG d G) n i k * c k + r * (∑' j, fh d G i (n+1) j * V j +
          ∑' k, pw (kerG d G) (n+1) i k * V k) := by
      calc ∑' k, pw (kerG d G) n i k * V k
          ≤ ∑' k, pw (kerG d G) n i k * (c k + r * ∑' l, kerG d ∅ k l * V l) := by
            gcongr with k; exact hB k
        _ = ∑' k, pw (kerG d G) n i k * c k +
              r * ∑' k, pw (kerG d G) n i k * ∑' l, kerG d ∅ k l * V l := by
            rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]; exact tsum_congr (fun k => by ring)
        _ = _ := by rw [step_split]
    calc _ ≤ ∑ t ∈ Finset.range n, r ^ t * ∑' k, pw (kerG d G) t i k * c k +
          ∑ t ∈ Finset.range (n + 1), r ^ t * ∑' j, fh d G i t j * V j +
          r ^ n * (∑' k, pw (kerG d G) n i k * c k + r * (∑' j, fh d G i (n+1) j * V j +
            ∑' k, pw (kerG d G) (n+1) i k * V k)) := by gcongr
      _ = _ := by simp only [Finset.sum_range_succ]; ring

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

lemma passageCost_lt_of_inR (d : RandStationaryPolicy M) (c g : S → ℝ≥0∞) (Jn : ℝ≥0∞) (hJn : Jn ≠ ⊤)
    (hg : ∀ k, g k ≠ ⊤) (hcd : ∀ k, cst d k = c k)
    (hacoi : ∀ k, c k + ∑' l, kerG d ∅ k l * g l ≤ Jn + g k) (i : S) (G : Set S)
    (hR : InR d.toPolicy i G) : passageCost d.toPolicy i G < ⊤ := by
  rw [passageCost_eq]
  simp_rw [hcd]
  refine lt_of_le_of_lt (cost_bound_tsum d G c g Jn hacoi i) ?_
  exact ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 (hg i),
    ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hJn) (lt_top_iff_ne_top.2 (sum_sv_ne_top_of_inR d i G hR))⟩

/-- Abel limit for a summable nonnegative sequence. -/
lemma abel_tendsto (a : ℕ → ℝ≥0∞) (ha : ∑' t, a t ≠ ⊤) (β : ℕ → ℝ) (hβ0 : ∀ n, 0 ≤ β n)
    (hβ1 : ∀ n, β n ≤ 1) (hβ : Tendsto β atTop (𝓝 1)) :
    Tendsto (fun n => ∑' t, β n ^ t * (a t).toReal) atTop (𝓝 (∑' t, (a t).toReal)) := by
  have hs : Summable (fun t => (a t).toReal) := ENNReal.summable_toReal ha
  refine tendsto_tsum_of_dominated_convergence (bound := fun t => (a t).toReal) hs
    (fun t => ?_) (Eventually.of_forall (fun n t => ?_))
  · have : Tendsto (fun n => β n ^ t) atTop (𝓝 (1 ^ t)) := hβ.pow t
    simpa using this.mul_const (a t).toReal
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (hβ0 n) t) ENNReal.toReal_nonneg)]
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg (pow_le_one₀ (hβ0 n) (hβ1 n))

/-- `∑_t a_t (1 + β + ⋯ + β^{t-1}) → ∑_t t a_t` as `β → 1`. -/
lemma abel_mean_tendsto (a : ℕ → ℝ≥0∞) (ha : ∑' t : ℕ, (t : ℝ≥0∞) * a t ≠ ⊤) (β : ℕ → ℝ)
    (hβ0 : ∀ n, 0 ≤ β n) (hβ1 : ∀ n, β n ≤ 1) (hβ : Tendsto β atTop (𝓝 1)) :
    Tendsto (fun n => ∑' t, (a t).toReal * ∑ r ∈ Finset.range t, β n ^ r) atTop
      (𝓝 (∑' t, (a t).toReal * t)) := by
  have hs : Summable (fun t : ℕ => ((t : ℝ≥0∞) * a t).toReal) := ENNReal.summable_toReal ha
  have hs' : Summable (fun t => (a t).toReal * t) := by
    refine hs.congr (fun t => ?_)
    rw [ENNReal.toReal_mul, mul_comm]; simp
  refine tendsto_tsum_of_dominated_convergence (bound := fun t => (a t).toReal * t) hs'
    (fun t => ?_) (Eventually.of_forall (fun n t => ?_))
  · have : Tendsto (fun n => ∑ r ∈ Finset.range t, β n ^ r) atTop (𝓝 (∑ r ∈ Finset.range t, 1 ^ r)) :=
      tendsto_finset_sum _ (fun r _ => hβ.pow r)
    simpa using this.const_mul (a t).toReal
  · have hnn : 0 ≤ ∑ r ∈ Finset.range t, β n ^ r :=
      Finset.sum_nonneg (fun r _ => pow_nonneg (hβ0 n) r)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg hnn)]
    gcongr
    calc ∑ r ∈ Finset.range t, β n ^ r ≤ ∑ r ∈ Finset.range t, (1 : ℝ) :=
          Finset.sum_le_sum (fun r _ => pow_le_one₀ (hβ0 n) (hβ1 n))
      _ = t := by simp

/-- `1 - ∑ β^t a_t = (1 - β) ∑ a_t (1 + ⋯ + β^{t-1})` when `∑ a_t = 1`. -/
lemma one_sub_abel (a : ℕ → ℝ) (hs : Summable a) (h1 : ∑' t, a t = 1) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) :
    1 - ∑' t, β ^ t * a t = (1 - β) * ∑' t, a t * ∑ r ∈ Finset.range t, β ^ r := by
  have hs2 : Summable (fun t => β ^ t * a t) := by
    refine Summable.of_norm_bounded hs.norm (fun t => ?_)
    rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg hβ0]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hβ0 hβ1)
  have e1 : (1 : ℝ) - ∑' t, β ^ t * a t = ∑' t, (a t - β ^ t * a t) := by
    rw [hs.tsum_sub hs2, h1]
  rw [e1, ← tsum_mul_left]
  refine tsum_congr (fun t => ?_)
  have := geom_sum_mul β t
  linear_combination (a t) * this

lemma tsum_pow_mul_succ_ne_top (α : ℝ) (h0 : 0 ≤ α) (h1 : α < 1) :
    ∑' t : ℕ, ENNReal.ofReal α ^ t * ((t : ℝ≥0∞) + 1) ≠ ⊤ := by
  have hs : Summable (fun t : ℕ => α ^ t * ((t : ℝ) + 1)) := by
    have h1' : ‖α‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
    have := (summable_pow_mul_geometric_of_norm_lt_one 1 h1').add (summable_geometric_of_lt_one h0 h1)
    refine this.congr (fun t => ?_)
    simp; ring
  have e : ∀ t : ℕ, ENNReal.ofReal α ^ t * ((t : ℝ≥0∞) + 1) = ENNReal.ofReal (α ^ t * ((t : ℝ) + 1)) := by
    intro t
    rw [ENNReal.ofReal_mul (pow_nonneg h0 t), ENNReal.ofReal_pow h0,
      ENNReal.ofReal_add (Nat.cast_nonneg t) zero_le_one]
    simp
  simp_rw [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => mul_nonneg (pow_nonneg h0 t) (by positivity)) hs]
  exact ENNReal.ofReal_ne_top

lemma discCost_ne_top (d : RandStationaryPolicy M) (g : S → ℝ≥0∞) (Jn : ℝ≥0∞) (hJn : Jn ≠ ⊤)
    (hg : ∀ k, g k ≠ ⊤) (hacoi : ∀ k, cst d k + ∑' l, kerG d ∅ k l * g l ≤ Jn + g k)
    (α : ℝ) (h0 : 0 ≤ α) (h1 : α < 1) (i : S) : discCost d.toPolicy α i ≠ ⊤ := by
  have hexp : ∀ t, expCost d.toPolicy i t ≤ g i + Jn * ((t : ℝ≥0∞) + 1) := by
    intro t
    have hb := cost_bound d ∅ (cst d) g Jn hacoi i (t+1)
    simp only [sv, pw_sum_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hb
    rw [expCost_eq]
    refine le_trans ?_ (hb.trans (by push_cast; rfl))
    exact Finset.single_le_sum (f := fun s => ∑' k, pw (kerG d ∅) s i k * cst d k)
      (fun _ _ => zero_le) (Finset.self_mem_range_succ t)
  unfold discCost
  have hle : ∑' t, ENNReal.ofReal α ^ t * expCost d.toPolicy i t ≤
      ∑' t : ℕ, ENNReal.ofReal α ^ t * (g i + Jn * ((t : ℝ≥0∞) + 1)) :=
    ENNReal.tsum_le_tsum (fun t => by gcongr; exact hexp t)
  refine ne_top_of_le_ne_top ?_ hle
  have e : ∀ t : ℕ, ENNReal.ofReal α ^ t * (g i + Jn * ((t : ℝ≥0∞) + 1)) =
      ENNReal.ofReal α ^ t * g i + Jn * (ENNReal.ofReal α ^ t * ((t : ℝ≥0∞) + 1)) :=
    fun t => by ring
  rw [tsum_congr e, ENNReal.tsum_add]
  refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
  · rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt ?_).ne') (hg i)
    exact ENNReal.ofReal_lt_one.2 h1
  · rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top hJn (tsum_pow_mul_succ_ne_top α h0 h1)

lemma tsum_fin_support {G : Set S} (hG : G.Finite) (f : S → ℝ≥0∞) (hf : ∀ j, j ∉ G → f j = 0) :
    ∑' j, f j = ∑ j ∈ hG.toFinset, f j :=
  tsum_eq_sum (fun j hj => hf j (by simpa using hj))

lemma valueFn_le_of_sen2 (z : S) (Mf : S → ℝ) (hM2 : SEN2 M z Mf) (α : ℝ) (h0 : 0 < α) (h1 : α < 1)
    (hz : valueFn M α z ≠ ⊤) (j : S) : valueFn M α j ≤ valueFn M α z + ENNReal.ofReal (Mf j) := by
  have h := hM2.2 α h0 h1 j
  unfold relValue at h
  by_contra hlt
  push_neg at hlt
  rcases ne_or_eq (valueFn M α j) ⊤ with hj | hj
  · rw [← EReal.coe_ennreal_toReal hj, ← EReal.coe_ennreal_toReal hz, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at h
    have := (ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.2 ⟨hz, ENNReal.ofReal_ne_top⟩) hj).2 hlt
    rw [ENNReal.toReal_add hz ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (hM2.1 j)] at this
    linarith
  · rw [hj, ← EReal.coe_ennreal_toReal hz] at h
    simp at h

lemma relValue_eq_coe (z : S) (α : ℝ) (k : S) (hk : valueFn M α k ≠ ⊤) (hz : valueFn M α z ≠ ⊤) :
    relValue M z α k = (((valueFn M α k).toReal - (valueFn M α z).toReal : ℝ) : EReal) := by
  unfold relValue
  rw [← EReal.coe_ennreal_toReal hk, ← EReal.coe_ennreal_toReal hz, ← EReal.coe_sub]

lemma histProb_eq_disc (θ : SennottDP.Discounted.Policy M) (i : S) : ∀ n s as,
    histProb θ i n s as = SennottDP.Discounted.histProb M θ i n s as := by
  intro n
  induction n with
  | zero => intro s as; rfl
  | succ n ih =>
    intro s as
    simp only [histProb, SennottDP.Discounted.histProb, ih]

lemma expCost_eq_disc (θ : SennottDP.Discounted.Policy M) (i : S) (t : ℕ) :
    expCost θ i t = SennottDP.Discounted.expCost M θ i t := by
  unfold expCost SennottDP.Discounted.expCost stepCost
  simp_rw [histProb_eq_disc]

lemma valueFn_eq_disc (α : ℝ) (i : S) :
    valueFn M α i = SennottDP.Discounted.valueFn M α.toNNReal i := by
  unfold valueFn SennottDP.Discounted.valueFn discCost SennottDP.Discounted.discountedCost
  simp_rw [expCost_eq_disc]
  rfl

lemma valueFn_bellman_stat (e : StationaryPolicy M) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (k : S) :
    valueFn M α k ≤ cst e.toRand k + ENNReal.ofReal α * ∑' l, kerG e.toRand ∅ k l * valueFn M α l := by
  have hα0 : (0 : ℝ≥0) < α.toNNReal := Real.toNNReal_pos.2 h0
  have hα1 : α.toNNReal < 1 := by rw [Real.toNNReal_lt_one]; exact h1
  have hdoe := (SennottDP.Discounted.value_function_min_solution_doe M α.toNNReal hα0 hα1).1 k
  rw [valueFn_eq_disc, hdoe]
  refine (Finset.inf'_le _ (e.2 k)).trans (le_of_eq ?_)
  unfold SennottDP.Discounted.bellmanQ
  rw [cst_toRand]
  simp_rw [kerG_toRand, valueFn_eq_disc]
  rfl

/-- Lemma 7.4.2 (discounted form) for a stationary policy: `V_α(i) ≤ E[∑_{t<T} α^t C] + E[α^T V_α(X_T)]`. -/
lemma valueFn_le_passage_disc2 (d : RandStationaryPolicy M) (G : Set S) (α : ℝ) (h0 : 0 ≤ α)
    (h1 : α < 1) (i : S) (hdisc : discCost d.toPolicy α i ≠ ⊤)
    (hB : ∀ k, valueFn M α k ≤ cst d k + ENNReal.ofReal α * ∑' l, kerG d ∅ k l * valueFn M α l) :
    valueFn M α i ≤ ∑' t, ENNReal.ofReal α ^ t * ∑' k, pw (kerG d G) t i k * cst d k +
      ∑' t, ENNReal.ofReal α ^ t * ∑' j, fh d G i t j * valueFn M α j := by
  set r := ENNReal.ofReal α
  set V := valueFn M α
  set f : ℕ → ℝ≥0∞ := fun t => r ^ t * expCost d.toPolicy i t
  have hf : ∑' t, f t ≠ ⊤ := hdisc
  have hn : ∀ n, V i ≤ (∑' t, r ^ t * ∑' k, pw (kerG d G) t i k * cst d k +
      ∑' t, r ^ t * ∑' j, fh d G i t j * V j) + ∑' u, f (u + n) := by
    intro n
    refine (iter_disc d G (cst d) V r hB i n).trans ?_
    gcongr ?_ + ?_ + ?_
    · exact ENNReal.sum_le_tsum _
    · exact ENNReal.sum_le_tsum _
    · calc r ^ n * ∑' j, pw (kerG d G) n i j * V j
          ≤ r ^ n * ∑' j, pw (kerG d ∅) n i j *
              ∑' u, r ^ u * ∑' k, pw (kerG d ∅) u j k * cst d k := by
            gcongr with j
            · exact pw_anti d (Set.empty_subset G) n i j
            · calc V j ≤ discCost d.toPolicy α j := iInf_le _ _
                _ = _ := by unfold discCost; simp_rw [expCost_eq_mc]; rfl
        _ = ∑' u, f (u + n) := by
            simp only [f, expCost_eq_mc]
            simp_rw [add_comm _ n, pw_add, pow_add]
            simp_rw [ENNReal.tsum_mul_right.symm, ← ENNReal.tsum_mul_left]
            rw [ENNReal.tsum_comm]
            refine tsum_congr (fun u => ?_)
            rw [ENNReal.tsum_comm]
            refine tsum_congr (fun k => tsum_congr (fun j => ?_))
            ring
  have hlim : Tendsto (fun n => (∑' t, r ^ t * ∑' k, pw (kerG d G) t i k * cst d k +
      ∑' t, r ^ t * ∑' j, fh d G i t j * V j) + ∑' u, f (u + n)) atTop
      (𝓝 ((∑' t, r ^ t * ∑' k, pw (kerG d G) t i k * cst d k +
      ∑' t, r ^ t * ∑' j, fh d G i t j * V j) + 0)) :=
    tendsto_const_nhds.add (ENNReal.tendsto_sum_nat_add f hf)
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim hn

/-- Lemma 7.4.2 for a stationary policy and a finite target set. -/
theorem upper_core (z : S) (Mf : S → ℝ) (hM2 : SEN2 M z Mf) (L : ℝ) (hL : 0 ≤ L) (J : ℝ)
    (hJ0 : 0 ≤ J)
    (hJ : ∀ i, Tendsto (fun α : ℝ => ENNReal.ofReal (1 - α) * valueFn M α i) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal J)))
    (h : S → ℝ) (hh : IsLimitFunction M z h) (hhL : ∀ j, -L ≤ h j) (e : StationaryPolicy M)
    (hacoi : ∀ k, (M.C k (e.1 k) : EReal) + nextExp M h k (e.1 k) ≤ ((J + h k : ℝ) : EReal))
    (i : S) (G : Set S) (hG : G.Finite) (hR : InR e.toPolicy i G) :
    h i ≤ (passageCost e.toPolicy i G).toReal +
      (∑ j ∈ hG.toFinset, (hitDist e.toPolicy i G j).toReal * h j) -
      J * (meanPassage e.toPolicy i G).toReal := by
  set d := e.toRand
  set g : S → ℝ≥0∞ := fun k => ENNReal.ofReal (h k + L)
  set Jn := ENNReal.ofReal J
  have hac : ∀ k, cst d k + ∑' l, kerG d ∅ k l * g l ≤ Jn + g k :=
    fun k => acoi_enn h L J hL hhL hJ0 e k (hacoi k)
  have hg : ∀ k, g k ≠ ⊤ := fun k => ENNReal.ofReal_ne_top
  have hJn : Jn ≠ ⊤ := ENNReal.ofReal_ne_top
  have hR' : InR d.toPolicy i G := hR
  -- basic finite quantities
  set cE := passageCost d.toPolicy i G
  have hcE : cE ≠ ⊤ := (passageCost_lt_of_inR d (cst d) g Jn hJn hg (fun _ => rfl) hac i G hR').ne
  have hcE' : cE = ∑' t, ∑' k, pw (kerG d G) t i k * cst d k := passageCost_eq d i G
  set mE := ∑' t, sv d G i t
  have hmE : mE ≠ ⊤ := sum_sv_ne_top_of_inR d i G hR'
  have hhit : ∑' t, fp d G i t = 1 := by rw [← hitProb_eq]; exact hR'.1
  have hmean : ∑' t : ℕ, (t : ℝ≥0∞) * fp d G i t = mE := by
    rw [show mE = meanPassage d.toPolicy i G from (meanPassage_eq_sum_sv d i G hR'.1).symm,
      meanPassage, if_pos hR'.1]
    simp_rw [firstPassProb_eq_fp]
  set hd : S → ℝ≥0∞ := fun j => ∑' t, fh d G i t j
  have hd0 : ∀ j, j ∉ G → hd j = 0 := by
    intro j hj; simp [hd, fh_eq_zero_of_not_mem d G i _ j hj]
  have hdsum : ∑ j ∈ hG.toFinset, hd j = 1 := by
    rw [← tsum_fin_support hG hd hd0, ← hhit]
    simp only [hd, fp]
    exact ENNReal.tsum_comm
  have hdle : ∀ j, hd j ≠ ⊤ := by
    intro j
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [← hdsum]
    by_cases hj : j ∈ G
    · exact Finset.single_le_sum (f := hd) (fun _ _ => zero_le) (hG.mem_toFinset.2 hj)
    · rw [hd0 j hj]; exact zero_le
  have hUB : h i ≤ cE.toReal + (∑ j ∈ hG.toFinset, (hd j).toReal * h j) - J * mE.toReal := by
    obtain ⟨hVz, β, hβ01, hβ1, hβrel⟩ := hh
    have hz : ∀ n, valueFn M (β n) z ≠ ⊤ := fun n => (hVz (β n) (hβ01 n).1 (hβ01 n).2).ne
    have hVj : ∀ n j, valueFn M (β n) j ≠ ⊤ := by
      intro n j
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hz n, ENNReal.ofReal_ne_top⟩)
        (valueFn_le_of_sen2 z Mf hM2 (β n) (hβ01 n).1 (hβ01 n).2 (hz n) j)
    set φ : ℕ → S → ℝ≥0∞ := fun n j => ∑' t, ENNReal.ofReal (β n) ^ t * fh d G i t j
    have hφ0 : ∀ n j, j ∉ G → φ n j = 0 := by
      intro n j hj; simp [φ, fh_eq_zero_of_not_mem d G i _ j hj]
    have hφle : ∀ n j, φ n j ≤ hd j := by
      intro n j
      refine ENNReal.tsum_le_tsum (fun t => mul_le_of_le_one_left zero_le ?_)
      exact pow_le_one₀ zero_le (ENNReal.ofReal_le_one.2 (hβ01 n).2.le)
    have hφfin : ∀ n j, φ n j ≠ ⊤ := fun n j => ne_top_of_le_ne_top (hdle j) (hφle n j)
    -- the discounted inequality for each `n`
    have hUBn : ∀ n, valueFn M (β n) i ≤ cE + ∑ j ∈ hG.toFinset, φ n j * valueFn M (β n) j := by
      intro n
      have hdisc := discCost_ne_top d g Jn hJn hg hac (β n) (hβ01 n).1.le (hβ01 n).2 i
      refine (valueFn_le_passage_disc2 d G (β n) (hβ01 n).1.le (hβ01 n).2 i hdisc
        (fun k => valueFn_bellman_stat e (β n) (hβ01 n).1 (hβ01 n).2 k)).trans ?_
      gcongr
      · rw [hcE']
        refine ENNReal.tsum_le_tsum (fun t => mul_le_of_le_one_left zero_le ?_)
        exact pow_le_one₀ zero_le (ENNReal.ofReal_le_one.2 (hβ01 n).2.le)
      · rw [← tsum_fin_support hG (fun j => φ n j * valueFn M (β n) j)
          (fun j hj => by rw [hφ0 n j hj, zero_mul])]
        simp only [φ]
        simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        exact le_of_eq (tsum_congr (fun j => tsum_congr (fun t => by ring)))
    set v : ℕ → S → ℝ := fun n k => (valueFn M (β n) k).toReal
    have hvi : ∀ n, valueFn M (β n) i ≠ ⊤ := by
      intro n
      refine ne_top_of_le_ne_top ?_ (hUBn n)
      exact ENNReal.add_ne_top.2 ⟨hcE, ENNReal.sum_ne_top.2
        (fun j _ => ENNReal.mul_ne_top (hφfin n j) (hVj n j))⟩
    have hrealn : ∀ n, v n i ≤ cE.toReal + ∑ j ∈ hG.toFinset, (φ n j).toReal * v n j := by
      intro n
      have := (ENNReal.toReal_le_toReal (hvi n) (ENNReal.add_ne_top.2 ⟨hcE, ENNReal.sum_ne_top.2
        (fun j _ => ENNReal.mul_ne_top (hφfin n j) (hVj n j))⟩)).2 (hUBn n)
      rw [ENNReal.toReal_add hcE (ENNReal.sum_ne_top.2
        (fun j _ => ENNReal.mul_ne_top (hφfin n j) (hVj n j))),
        ENNReal.toReal_sum (fun j _ => ENNReal.mul_ne_top (hφfin n j) (hVj n j))] at this
      simpa [v, ENNReal.toReal_mul] using this
    -- sums of `φ`
    set fR : ℕ → ℝ := fun t => (fp d G i t).toReal
    have hfpfin : ∀ t, fp d G i t ≠ ⊤ := fun t => ne_top_of_le_ne_top ENNReal.one_ne_top
      (le_trans (ENNReal.le_tsum (f := fun t => fp d G i t) t) hhit.le)
    have hfRs : Summable fR := ENNReal.summable_toReal (by rw [hhit]; exact ENNReal.one_ne_top)
    have hfR1 : ∑' t, fR t = 1 := by
      rw [← ENNReal.tsum_toReal_eq hfpfin, hhit, ENNReal.toReal_one]
    have hσ : ∀ n, ∑ j ∈ hG.toFinset, (φ n j).toReal = ∑' t, β n ^ t * fR t := by
      intro n
      rw [← ENNReal.toReal_sum (fun j _ => hφfin n j), ← tsum_fin_support hG (φ n) (hφ0 n)]
      have e5 : ∑' j, φ n j = ∑' t, ENNReal.ofReal (β n) ^ t * fp d G i t := by
        simp only [φ, fp]
        rw [ENNReal.tsum_comm]
        exact tsum_congr (fun t => ENNReal.tsum_mul_left)
      rw [e5, ENNReal.tsum_toReal_eq (fun t => ENNReal.mul_ne_top (by simp) (hfpfin t))]
      refine tsum_congr (fun t => ?_)
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (hβ01 n).1.le]
    set F : ℕ → ℝ := fun n => ∑' t, fR t * ∑ r ∈ Finset.range t, β n ^ r
    have hF : ∀ n, 1 - ∑ j ∈ hG.toFinset, (φ n j).toReal = (1 - β n) * F n := by
      intro n
      rw [hσ n]
      exact one_sub_abel fR hfRs hfR1 (β n) (hβ01 n).1.le (hβ01 n).2.le
    -- the rearranged inequality
    have hineq : ∀ n, v n i - v n z ≤ cE.toReal +
        ∑ j ∈ hG.toFinset, (φ n j).toReal * (v n j - v n z) - F n * ((1 - β n) * v n z) := by
      intro n
      have h1 := hrealn n
      have h2 : ∑ j ∈ hG.toFinset, (φ n j).toReal * v n j =
          ∑ j ∈ hG.toFinset, (φ n j).toReal * (v n j - v n z) +
            (∑ j ∈ hG.toFinset, (φ n j).toReal) * v n z := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      have h3 := hF n
      have h4 : F n * ((1 - β n) * v n z) = (1 - ∑ j ∈ hG.toFinset, (φ n j).toReal) * v n z := by
        rw [h3]; ring
      rw [h4]
      linarith
    -- limits
    have hβ0 : ∀ n, 0 ≤ β n := fun n => (hβ01 n).1.le
    have hβle : ∀ n, β n ≤ 1 := fun n => (hβ01 n).2.le
    have hT : ∀ k, Tendsto (fun n => v n k - v n z) atTop (𝓝 (h k)) := by
      intro k
      have := hβrel k
      simp_rw [relValue_eq_coe z _ k (hVj _ k) (hz _)] at this
      exact EReal.tendsto_coe.1 this
    have hφlim : ∀ j, Tendsto (fun n => (φ n j).toReal) atTop (𝓝 (hd j).toReal) := by
      intro j
      have := abel_tendsto (fun t => fh d G i t j) (hdle j) β hβ0 hβle hβ1
      have hfin : ∀ t, fh d G i t j ≠ ⊤ := fun t => ne_top_of_le_ne_top (hdle j)
        (ENNReal.le_tsum (f := fun t => fh d G i t j) t)
      rw [show (hd j).toReal = ∑' t, (fh d G i t j).toReal from ENNReal.tsum_toReal_eq hfin]
      refine this.congr (fun n => ?_)
      simp only [φ]
      rw [ENNReal.tsum_toReal_eq (fun t => ENNReal.mul_ne_top (by simp) (hfin t))]
      refine tsum_congr (fun t => ?_)
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (hβ0 n)]
    have hFlim : Tendsto F atTop (𝓝 mE.toReal) := by
      have := abel_mean_tendsto (fp d G i) (by rw [hmean]; exact hmE) β hβ0 hβle hβ1
      have e6 : mE.toReal = ∑' t, (fp d G i t).toReal * t := by
        rw [← hmean, ENNReal.tsum_toReal_eq (fun t => ENNReal.mul_ne_top (by simp) (hfpfin t))]
        refine tsum_congr (fun t => ?_)
        rw [ENNReal.toReal_mul, mul_comm]; simp
      rw [e6]
      exact this
    have hJlim : Tendsto (fun n => (1 - β n) * v n z) atTop (𝓝 J) := by
      have hβw : Tendsto β atTop (𝓝[<] 1) :=
        tendsto_nhdsWithin_iff.2 ⟨hβ1, Eventually.of_forall (fun n => (hβ01 n).2)⟩
      have h1 := (ENNReal.tendsto_toReal hJn).comp ((hJ z).comp hβw)
      rw [ENNReal.toReal_ofReal hJ0] at h1
      refine h1.congr (fun n => ?_)
      simp only [Function.comp, v]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [(hβ01 n).2])]
    have hRlim : Tendsto (fun n => cE.toReal + ∑ j ∈ hG.toFinset, (φ n j).toReal * (v n j - v n z) -
        F n * ((1 - β n) * v n z)) atTop
        (𝓝 (cE.toReal + ∑ j ∈ hG.toFinset, (hd j).toReal * h j - mE.toReal * J)) := by
      refine (tendsto_const_nhds.add (tendsto_finset_sum _ (fun j _ => (hφlim j).mul (hT j)))).sub
        (hFlim.mul hJlim)
    have := le_of_tendsto_of_tendsto' (hT i) hRlim hineq
    linarith
  have e1 : meanPassage e.toPolicy i G = mE :=
    meanPassage_eq_sum_sv d i G hR'.1
  have e2 : ∀ j, hitDist e.toPolicy i G j = hd j := fun j => hitDist_eq d i G j
  rw [e1]
  simp_rw [e2]
  exact hUB

end Aux

end SennottDP.BOR

open SennottDP.BOR in
theorem solution {S Act : Type} [Countable S]
    (M : SennottDP.Discounted.MDC S Act) (z : S) (Mf : S → ℝ) (hM2 : SEN2 M z Mf) (L : ℝ)
    (hL : 0 ≤ L) (J : ℝ) (hJ0 : 0 ≤ J)
    (hJ : ∀ i, Tendsto (fun α : ℝ => ENNReal.ofReal (1 - α) * valueFn M α i) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal J)))
    (h : S → ℝ) (hh : IsLimitFunction M z h) (hhL : ∀ j, -L ≤ h j) (e : StationaryPolicy M)
    (hacoi : ∀ k, (M.C k (e.1 k) : EReal) + nextExp M h k (e.1 k) ≤ ((J + h k : ℝ) : EReal))
    (i : S) (G : Set S) (hG : G.Finite) (hR : InR e.toPolicy i G) :
    h i ≤ (passageCost e.toPolicy i G).toReal +
      (∑ j ∈ hG.toFinset, (hitDist e.toPolicy i G j).toReal * h j) -
      J * (meanPassage e.toPolicy i G).toReal :=
  upper_core z Mf hM2 L hL J hJ0 hJ h hh hhL e hacoi i G hG hR
