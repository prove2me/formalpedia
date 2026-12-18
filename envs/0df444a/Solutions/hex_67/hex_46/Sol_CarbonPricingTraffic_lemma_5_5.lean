-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:46:31.724982+00:00
-- url     : https://prove2.me/submissions/a84b57ba-953e-4c00-b04f-7480ee934410

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic.L55

open PANetwork

variable {N : PANetwork}

/-- Telescoping lower bound along a walk for a feasible potential. -/
theorem walk_ge (π : Fin N.nV → ℝ) (c : Fin N.nE → ℝ)
    (hπ : ∀ e, π (N.head e) - π (N.tail e) ≤ c e) :
    ∀ (l : List (Fin N.nE)) (v w : Fin N.nV), N.IsWalk v l w → π w - π v ≤ (l.map c).sum := by
  intro l
  induction l with
  | nil => intro v w h; simp only [PANetwork.IsWalk] at h; subst h; simp
  | cons e l ih =>
    intro v w h
    obtain ⟨h1, h2⟩ := h
    have := ih _ _ h2
    have := hπ e
    simp only [List.map_cons, List.sum_cons]
    rw [← h1]; linarith

/-- Telescoping equality along a walk of tight edges. -/
theorem walk_eq (π : Fin N.nV → ℝ) (c : Fin N.nE → ℝ) :
    ∀ (l : List (Fin N.nE)) (v w : Fin N.nV), N.IsWalk v l w →
      (∀ e ∈ l, c e = π (N.head e) - π (N.tail e)) → (l.map c).sum = π w - π v := by
  intro l
  induction l with
  | nil => intro v w h _; simp only [PANetwork.IsWalk] at h; subst h; simp
  | cons e l ih =>
    intro v w h ht
    obtain ⟨h1, h2⟩ := h
    have := ih _ _ h2 (fun e' he' => ht e' (List.mem_cons_of_mem _ he'))
    have := ht e List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    rw [← h1]; linarith

theorem walkNodes_eq : ∀ (l : List (Fin N.nE)) (v w : Fin N.nV), N.IsWalk v l w →
    N.walkNodes v l = l.map N.tail ++ [w] := by
  intro l
  induction l with
  | nil => intro v w h; simp only [PANetwork.IsWalk] at h; subst h; simp [PANetwork.walkNodes]
  | cons e l ih =>
    intro v w h
    obtain ⟨h1, h2⟩ := h
    simp only [PANetwork.walkNodes, ih _ _ h2, List.map_cons, List.cons_append, h1]

/-- In a DAG (tails before heads), the node list of a walk is strictly increasing. -/
theorem walkNodes_sorted (hdag : ∀ e, N.tail e < N.head e) :
    ∀ (l : List (Fin N.nE)) (v w : Fin N.nV), N.IsWalk v l w →
      (N.walkNodes v l).Pairwise (· < ·) ∧ ∀ u ∈ N.walkNodes v l, v ≤ u := by
  intro l
  induction l with
  | nil => intro v w _; simp [PANetwork.walkNodes]
  | cons e l ih =>
    intro v w h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨ih1, ih2⟩ := ih _ _ h2
    have hv : v < N.head e := h1 ▸ hdag e
    simp only [PANetwork.walkNodes, List.pairwise_cons, List.mem_cons]
    refine ⟨⟨fun u hu => lt_of_lt_of_le hv (ih2 u hu), ih1⟩, fun u hu => ?_⟩
    rcases hu with hu | hu
    · exact hu ▸ le_rfl
    · exact hv.le.trans (ih2 u hu)

/-- In a DAG every walk is a simple path. -/
def toSPath (hdag : ∀ e, N.tail e < N.head e) {v w : Fin N.nV} (l : List (Fin N.nE))
    (h : N.IsWalk v l w) : N.SPathBetween v w :=
  ⟨l, by
    have hs := (walkNodes_sorted hdag l v w h).1
    have hnd : (N.walkNodes v l).Nodup := hs.imp (fun h => ne_of_lt h)
    rw [walkNodes_eq l v w h] at hnd
    exact (List.nodup_append.1 hnd).1.of_map _, h, by
    have hs := (walkNodes_sorted hdag l v w h).1
    exact hs.imp (fun h => ne_of_lt h)⟩

/-- The shortest-path distance equals a feasible potential if a tight walk exists. -/
theorem dist_eq (hdag : ∀ e, N.tail e < N.head e) (x : N.PFlow) (t : ℝ) (i : Fin N.nI)
    (π : Fin N.nV → ℝ) (hπ : ∀ e, π (N.head e) - π (N.tail e) ≤ N.edgeCost e t (N.load x e))
    (v : Fin N.nV) (l : List (Fin N.nE)) (hl : N.IsWalk (N.src i) l v)
    (ht : ∀ e ∈ l, N.edgeCost e t (N.load x e) = π (N.head e) - π (N.tail e)) :
    N.dist x t i v = π v - π (N.src i) := by
  classical
  have hne : Nonempty (N.SPathBetween (N.src i) v) := ⟨toSPath hdag l hl⟩
  apply le_antisymm
  · have := ciInf_le (Finite.bddBelow_range
      (fun p : N.SPathBetween (N.src i) v => (p.1.map (fun e => N.edgeCost e t (N.load x e))).sum))
      (toSPath hdag l hl)
    have h2 : ((toSPath hdag l hl).1.map (fun e => N.edgeCost e t (N.load x e))).sum = π v - π (N.src i) :=
      walk_eq π _ l _ _ hl ht
    rw [h2] at this
    exact this
  · exact le_ciInf fun p => walk_ge π _ hπ p.1 _ _ p.2.2.1

end CarbonPricingTraffic.L55
namespace CarbonPricingTraffic.L55

/-- The recursion of the nested Braess construction: state `(q, Λ)` (demand and latency of the
level-`n` subnetwork), with the bit `B (n+1)` choosing the phase of level `n+1`. -/
noncomputable def st (B : ℕ → Bool) : ℕ → ℝ × ℝ
  | 0 => (1 / 2, 1 / 4)
  | n + 1 =>
    let u := if B (n + 1) then 2 * ((10 : ℝ) ^ n - (st B n).1 - (st B n).2) else 0
    (2 * u + (st B n).1, (st B n).2 + 2 * (u + (st B n).1))

/-- The flow on each outer path of level `g ≥ 1`. -/
noncomputable def uu (B : ℕ → Bool) (g : ℕ) : ℝ :=
  if B g then 2 * ((10 : ℝ) ^ (g - 1) - (st B (g - 1)).1 - (st B (g - 1)).2) else 0

theorem st_succ (B : ℕ → Bool) (n : ℕ) :
    st B (n + 1) = (2 * uu B (n + 1) + (st B n).1, (st B n).2 + 2 * (uu B (n + 1) + (st B n).1)) := by
  simp [st, uu]

theorem st_inv (B : ℕ → Bool) : ∀ n, 0 < (st B n).1 ∧ 1 / 4 ≤ (st B n).2 ∧
    (st B n).1 + (st B n).2 < (10 : ℝ) ^ n := by
  intro n
  induction n with
  | zero => simp [st]; norm_num
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [st_succ]
    simp only [uu, Nat.add_sub_cancel]
    have h10 : (0 : ℝ) < 10 ^ n := by positivity
    have : (10 : ℝ) ^ (n + 1) = 10 * 10 ^ n := by ring
    rw [this]
    split_ifs <;> refine ⟨by linarith, by linarith, by linarith⟩

theorem uu_nonneg (B : ℕ → Bool) (g : ℕ) (hg : 1 ≤ g) : 0 ≤ uu B g := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  have := (st_inv B n).2.2
  simp only [uu, Nat.add_sub_cancel]
  split_ifs <;> linarith

/-- Phase 2 at level `g`: the outer and inner routes cost the same. -/
theorem uu_eq (B : ℕ → Bool) (n : ℕ) (hB : B (n + 1) = true) :
    (10 : ℝ) ^ n + uu B (n + 1) / 2 = (st B n).2 + uu B (n + 1) + (st B n).1 := by
  simp only [uu, hB, if_true, Nat.add_sub_cancel]; ring

theorem uu_pos (B : ℕ → Bool) (n : ℕ) (hB : B (n + 1) = true) : 0 < uu B (n + 1) := by
  have := (st_inv B n).2.2
  simp only [uu, hB, if_true, Nat.add_sub_cancel]; linarith

/-- Phase 1 at level `g`: the outer routes are strictly more expensive. -/
theorem uu_zero (B : ℕ → Bool) (n : ℕ) (hB : B (n + 1) = false) :
    uu B (n + 1) = 0 ∧ (st B n).2 + (st B n).1 < (10 : ℝ) ^ n := by
  have := (st_inv B n).2.2
  simp only [uu, hB, Bool.false_eq_true, if_false]
  exact ⟨trivial, by linarith⟩

end CarbonPricingTraffic.L55
namespace CarbonPricingTraffic.L55

/-- Tail of edge number `e` (as a natural number). Edge `4h + r` (`h < k`) belongs to level
`g = h + 1`: `r = 0` is the left chain edge, `r = 1` the right chain edge, `r = 2` the lower cross
edge, `r = 3` the upper cross edge; `4k` is the middle edge and `4k + 1` the priced edge `s → t`. -/
def tailN (k e : ℕ) : ℕ :=
  if e < 4 * k then
    (if e % 4 = 0 then k - (e / 4 + 1) else if e % 4 = 1 then k + (e / 4 + 1)
      else if e % 4 = 2 then k - (e / 4 + 1) else k - (e / 4 + 1) + 1)
  else if e = 4 * k then k else 0

def headN (k e : ℕ) : ℕ :=
  if e < 4 * k then
    (if e % 4 = 0 then k - (e / 4 + 1) + 1 else if e % 4 = 1 then k + (e / 4 + 1) + 1
      else if e % 4 = 2 then k + (e / 4 + 1) else k + (e / 4 + 1) + 1)
  else if e = 4 * k then k + 1 else 2 * k + 1

theorem tailN_lt (k e : ℕ) (he : e < 4 * k + 2) : tailN k e < 2 * k + 2 := by
  unfold tailN; split_ifs <;> omega

theorem headN_lt (k e : ℕ) (he : e < 4 * k + 2) : headN k e < 2 * k + 2 := by
  unfold headN; split_ifs <;> omega

theorem tailN_lt_headN (k e : ℕ) (he : e < 4 * k + 2) : tailN k e < headN k e := by
  unfold tailN headN; split_ifs <;> omega

/-- The nested Braess network of depth `k` with the priced edge, demand `D` and slope `δ` on the
priced edge. -/
noncomputable def net (k : ℕ) (D δ : ℝ) : PANetwork where
  nV := 2 * k + 2
  nE := 4 * k + 2
  nI := 1
  K := 0
  tail := fun e => ⟨tailN k e, tailN_lt k e e.2⟩
  head := fun e => ⟨headN k e, headN_lt k e e.2⟩
  src := fun _ => ⟨0, by omega⟩
  snk := fun _ => ⟨2 * k + 1, by omega⟩
  dem := fun _ => D
  bp := fun _ k => k.elim0
  slope := fun e _ => if (e : ℕ) < 4 * k then (if (e : ℕ) % 4 ≤ 1 then 1 else 1 / 2)
    else if (e : ℕ) = 4 * k then 1 / 2 else δ
  offset := fun e _ => if (e : ℕ) < 4 * k ∧ 2 ≤ (e : ℕ) % 4 then (10 : ℝ) ^ ((e : ℕ) / 4) else 0
  ext := fun e => if (e : ℕ) = 4 * k + 1 then 1 else 0

variable {k : ℕ} {D δ : ℝ}

theorem net_dag (e : Fin (net k D δ).nE) : (net k D δ).tail e < (net k D δ).head e :=
  Fin.mk_lt_mk.2 (tailN_lt_headN k e e.2)

theorem net_piece (e : Fin (net k D δ).nE) (z : ℝ) : (net k D δ).piece e z = 0 :=
  Fin.ext (by simp [PANetwork.piece, net])

theorem net_travelCost (e : Fin (net k D δ).nE) (z : ℝ) :
    (net k D δ).travelCost e z = (net k D δ).slope e 0 * z + (net k D δ).offset e 0 := by
  simp [PANetwork.travelCost, net_piece]

/-- Edge constructors. -/
def eL (h : Fin k) : Fin (net k D δ).nE := ⟨4 * h, by simp [net] <;> omega⟩
def eR (h : Fin k) : Fin (net k D δ).nE := ⟨4 * h + 1, by simp [net] <;> omega⟩
def eE2 (h : Fin k) : Fin (net k D δ).nE := ⟨4 * h + 2, by simp [net] <;> omega⟩
def eE3 (h : Fin k) : Fin (net k D δ).nE := ⟨4 * h + 3, by simp [net] <;> omega⟩
def eMid : Fin (net k D δ).nE := ⟨4 * k, by simp [net]; try omega⟩
def eStar : Fin (net k D δ).nE := ⟨4 * k + 1, by simp [net]; try omega⟩

theorem edge_cases (e : Fin (net k D δ).nE) :
    (∃ h, e = eL h) ∨ (∃ h, e = eR h) ∨ (∃ h, e = eE2 h) ∨ (∃ h, e = eE3 h) ∨
      e = eMid ∨ e = eStar := by
  obtain ⟨e, he⟩ := e
  simp only [net] at he
  by_cases h1 : e < 4 * k
  · have hh : e / 4 < k := by omega
    have : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3 := by omega
    rcases this with h | h | h | h
    · exact Or.inl ⟨⟨e / 4, hh⟩, Fin.ext (by simp [eL]; omega)⟩
    · exact Or.inr (Or.inl ⟨⟨e / 4, hh⟩, Fin.ext (by simp [eR]; omega)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨e / 4, hh⟩, Fin.ext (by simp [eE2]; omega)⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨e / 4, hh⟩, Fin.ext (by simp [eE3]; omega)⟩)))
  · by_cases h2 : e = 4 * k
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simp [eMid, h2]; try omega))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext (by simp [eStar]; try omega))))))

/-- Node `n` as a vertex. -/
def nd (n : ℕ) (hn : n < 2 * k + 2) : Fin (net k D δ).nV := ⟨n, hn⟩

theorem tail_eL (h : Fin k) : (net k D δ).tail (eL h) = ⟨k - (h + 1), by simp [net] <;> omega⟩ :=
  Fin.ext (by simp [net, eL, tailN] <;> split_ifs <;> omega)
theorem head_eL (h : Fin k) : (net k D δ).head (eL h) = ⟨k - (h + 1) + 1, by simp [net] <;> omega⟩ :=
  Fin.ext (by simp [net, eL, headN] <;> split_ifs <;> omega)
theorem tail_eR (h : Fin k) : (net k D δ).tail (eR h) = ⟨k + (h + 1), by simp [net] <;> omega⟩ :=
  Fin.ext (by simp [net, eR, tailN] <;> split_ifs <;> omega)
theorem head_eR (h : Fin k) : (net k D δ).head (eR h) = ⟨k + (h + 1) + 1, by simp [net] <;> omega⟩ :=
  Fin.ext (by simp [net, eR, headN] <;> split_ifs <;> omega)
theorem tail_eE2 (h : Fin k) : (net k D δ).tail (eE2 h) = ⟨k - (h + 1), by simp [net] <;> omega⟩ :=
  Fin.ext (by simp [net, eE2, tailN] <;> split_ifs <;> omega)
theorem head_eE2 (h : Fin k) : (net k D δ).head (eE2 h) = ⟨k + (h + 1), by simp [net] <;> omega⟩ :=
  Fin.ext (by simp [net, eE2, headN] <;> split_ifs <;> omega)
theorem tail_eE3 (h : Fin k) : (net k D δ).tail (eE3 h) = ⟨k - (h + 1) + 1, by simp [net] <;> omega⟩ :=
  Fin.ext (by simp [net, eE3, tailN] <;> split_ifs <;> omega)
theorem head_eE3 (h : Fin k) : (net k D δ).head (eE3 h) = ⟨k + (h + 1) + 1, by simp [net] <;> omega⟩ :=
  Fin.ext (by simp [net, eE3, headN] <;> split_ifs <;> omega)
theorem tail_eMid : (net k D δ).tail eMid = ⟨k, by simp [net] <;> omega⟩ :=
  Fin.ext (by simp [net, eMid, tailN])
theorem head_eMid : (net k D δ).head eMid = ⟨k + 1, by simp [net] <;> omega⟩ :=
  Fin.ext (by simp [net, eMid, headN])
theorem tail_eStar : (net k D δ).tail eStar = ⟨0, by simp [net]; try omega⟩ :=
  Fin.ext (by simp [net, eStar, tailN])
theorem head_eStar : (net k D δ).head eStar = ⟨2 * k + 1, by simp [net]; try omega⟩ :=
  Fin.ext (by simp [net, eStar, headN])

end CarbonPricingTraffic.L55
namespace CarbonPricingTraffic.L55

open PANetwork

theorem isWalk_append {N : PANetwork} : ∀ (l1 l2 : List (Fin N.nE)) (v m w : Fin N.nV),
    N.IsWalk v l1 m → N.IsWalk m l2 w → N.IsWalk v (l1 ++ l2) w := by
  intro l1
  induction l1 with
  | nil => intro l2 v m w h1 h2; simp only [PANetwork.IsWalk] at h1; subst h1; simpa using h2
  | cons e l ih =>
    intro l2 v m w h1 h2
    exact ⟨h1.1, ih l2 _ m w h1.2 h2⟩

variable {k : ℕ} {D δ : ℝ}

theorem slope_eL (h : Fin k) : (net k D δ).slope (eL h) 0 = 1 := by
  simp [net, eL] <;> omega
theorem slope_eR (h : Fin k) : (net k D δ).slope (eR h) 0 = 1 := by
  simp [net, eR] <;> omega
theorem slope_eE2 (h : Fin k) : (net k D δ).slope (eE2 h) 0 = 1 / 2 := by
  simp only [net, eE2]; rw [if_pos (by omega), if_neg (by omega)]
theorem slope_eE3 (h : Fin k) : (net k D δ).slope (eE3 h) 0 = 1 / 2 := by
  simp only [net, eE3]; rw [if_pos (by omega), if_neg (by omega)]
theorem slope_eMid : (net k D δ).slope eMid 0 = 1 / 2 := by simp [net, eMid]
theorem slope_eStar : (net k D δ).slope eStar 0 = δ := by simp [net, eStar]
theorem offset_eL (h : Fin k) : (net k D δ).offset (eL h) 0 = 0 := by
  simp [net, eL] <;> omega
theorem offset_eR (h : Fin k) : (net k D δ).offset (eR h) 0 = 0 := by
  simp [net, eR] <;> omega
theorem offset_eE2 (h : Fin k) : (net k D δ).offset (eE2 h) 0 = 10 ^ (h : ℕ) := by
  simp only [net, eE2]
  rw [if_pos ⟨by omega, by omega⟩]; congr 1; omega
theorem offset_eE3 (h : Fin k) : (net k D δ).offset (eE3 h) 0 = 10 ^ (h : ℕ) := by
  simp only [net, eE3]
  rw [if_pos ⟨by omega, by omega⟩]; congr 1; omega
theorem offset_eMid : (net k D δ).offset eMid 0 = 0 := by simp [net, eMid]
theorem offset_eStar : (net k D δ).offset eStar 0 = 0 := by simp [net, eStar]
theorem ext_eStar : (net k D δ).ext eStar = 1 := by simp [net, eStar]
theorem ext_ne (e : Fin (net k D δ).nE) (he : e ≠ eStar) : (net k D δ).ext e = 0 := by
  have : (e : ℕ) ≠ 4 * k + 1 := fun h => he (Fin.ext (by simp [eStar, h]))
  simp [net, this]

theorem slope_pos (hδ : 0 < δ) (e : Fin (net k D δ).nE) : 0 < (net k D δ).slope e 0 := by
  simp only [net]; split_ifs <;> norm_num; exact hδ
theorem offset_nonneg (e : Fin (net k D δ).nE) : 0 ≤ (net k D δ).offset e 0 := by
  simp only [net]; split_ifs <;> positivity

/-- The left chain `v_0 → v_1 → … → v_n`. -/
def eLN (h : ℕ) : Fin (net k D δ).nE := if hh : h < k then eL ⟨h, hh⟩ else eStar
def eRN (h : ℕ) : Fin (net k D δ).nE := if hh : h < k then eR ⟨h, hh⟩ else eStar

def chainL : ℕ → List (Fin (net k D δ).nE)
  | 0 => []
  | n + 1 => chainL n ++ [eLN (k - 1 - n)]

/-- The right chain from `v_{k+g+1}` through `n` right chain edges. -/
def chainR (g : ℕ) : ℕ → List (Fin (net k D δ).nE)
  | 0 => []
  | n + 1 => chainR g n ++ [eRN (g + n)]

theorem chainL_walk : ∀ n (hn : n ≤ k),
    (net k D δ).IsWalk ⟨0, by simp [net]⟩ (chainL n) ⟨n, by simp [net]; omega⟩ := by
  intro n
  induction n with
  | zero => intro _; simp [chainL, PANetwork.IsWalk]
  | succ n ih =>
    intro hn
    refine isWalk_append _ _ _ _ _ (ih (by omega)) ?_
    have hh : k - 1 - n < k := by omega
    simp only [eLN, dif_pos hh]
    refine ⟨?_, ?_⟩
    · rw [tail_eL]; exact Fin.ext (by simp; omega)
    · show (net k D δ).IsWalk _ [] _
      simp only [PANetwork.IsWalk]
      rw [head_eL]; exact Fin.ext (by simp; omega)

theorem chainR_walk (g : ℕ) : ∀ n (hn : g + n ≤ k),
    (net k D δ).IsWalk ⟨k + g + 1, by simp [net]; omega⟩ (chainR g n)
      ⟨k + g + n + 1, by simp [net]; omega⟩ := by
  intro n
  induction n with
  | zero => intro _; simp [chainR, PANetwork.IsWalk]
  | succ n ih =>
    intro hn
    refine isWalk_append _ _ _ _ _ (ih (by omega)) ?_
    have hh : g + n < k := by omega
    simp only [eRN, dif_pos hh]
    refine ⟨?_, ?_⟩
    · rw [tail_eR]; exact Fin.ext (by simp; omega)
    · show (net k D δ).IsWalk _ [] _
      simp only [PANetwork.IsWalk]
      rw [head_eR]; exact Fin.ext (by simp; omega)

theorem mem_chainL (e : Fin (net k D δ).nE) (n : ℕ) :
    e ∈ chainL n ↔ ∃ j < n, e = eLN (k - 1 - j) := by
  induction n with
  | zero => simp [chainL]
  | succ n ih =>
    simp only [chainL, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨j, hj, rfl⟩ | rfl)
      · exact ⟨j, by omega, rfl⟩
      · exact ⟨n, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
      · exact Or.inl ⟨j, h, rfl⟩
      · exact Or.inr (h ▸ rfl)

theorem mem_chainR (e : Fin (net k D δ).nE) (g n : ℕ) :
    e ∈ chainR g n ↔ ∃ j < n, e = eRN (g + j) := by
  induction n with
  | zero => simp [chainR]
  | succ n ih =>
    simp only [chainR, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨j, hj, rfl⟩ | rfl)
      · exact ⟨j, by omega, rfl⟩
      · exact ⟨n, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
      · exact Or.inl ⟨j, h, rfl⟩
      · exact Or.inr (h ▸ rfl)

end CarbonPricingTraffic.L55
namespace CarbonPricingTraffic.L55

open PANetwork

variable {k : ℕ} {D δ : ℝ}

theorem net_wf (hk : 1 ≤ k) (hD : 0 < D) (hδ : 0 < δ) : (net k D δ).WellFormed := by
  have hstar : (net k D δ).IsWalk ⟨0, by simp [net]⟩ [eStar] ⟨2 * k + 1, by simp [net]⟩ :=
    ⟨tail_eStar, by show (net k D δ).IsWalk _ [] _; simp only [PANetwork.IsWalk]; exact head_eStar⟩
  refine ⟨fun _ => hD, fun i => ⟨toSPath net_dag [eStar] hstar⟩, fun e j => j.elim0,
    fun e a => a.elim0, fun e j => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e z hz => ?_⟩
  · have : j = 0 := Fin.ext (by have h := j.isLt; change (j : ℕ) < 0 + 1 at h; show (j : ℕ) = 0; omega)
    rw [this]; exact slope_pos hδ e
  · simp only [net]; split_ifs <;> norm_num
  · have : (net k D δ).travelCost e = fun z => (net k D δ).slope e 0 * z + (net k D δ).offset e 0 :=
      funext fun z => net_travelCost e z
    rw [this]; exact (continuous_const.mul continuous_id).add continuous_const |>.continuousOn
  · intro a _ b _ hab
    rw [net_travelCost, net_travelCost]
    have := slope_pos hδ e
    nlinarith
  · rw [net_travelCost]
    have h1 := slope_pos hδ e
    have h2 := offset_nonneg e
    have h3 : 0 ≤ (net k D δ).slope e 0 * z := mul_nonneg h1.le hz
    linarith

theorem val_eL (h : Fin k) : ((eL h : Fin (net k D δ).nE) : ℕ) = 4 * h := rfl
theorem val_eR (h : Fin k) : ((eR h : Fin (net k D δ).nE) : ℕ) = 4 * h + 1 := rfl
theorem val_eE2 (h : Fin k) : ((eE2 h : Fin (net k D δ).nE) : ℕ) = 4 * h + 2 := rfl
theorem val_eE3 (h : Fin k) : ((eE3 h : Fin (net k D δ).nE) : ℕ) = 4 * h + 3 := rfl
theorem val_eMid : ((eMid : Fin (net k D δ).nE) : ℕ) = 4 * k := rfl
theorem val_eStar : ((eStar : Fin (net k D δ).nE) : ℕ) = 4 * k + 1 := rfl
theorem val_eLN (j : ℕ) : ((eLN j : Fin (net k D δ).nE) : ℕ) = if j < k then 4 * j else 4 * k + 1 := by
  unfold eLN; split_ifs <;> rfl
theorem val_eRN (j : ℕ) : ((eRN j : Fin (net k D δ).nE) : ℕ) = if j < k then 4 * j + 1 else 4 * k + 1 := by
  unfold eRN; split_ifs <;> rfl

/-- Membership in the left chain, in terms of edge numbers. -/
theorem mem_chainL_val (e : Fin (net k D δ).nE) (n : ℕ) (hn : n ≤ k) :
    e ∈ chainL n ↔ ∃ j < n, (e : ℕ) = 4 * (k - 1 - j) := by
  rw [mem_chainL]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, by rw [val_eLN, if_pos (by omega)]⟩
  · rintro ⟨j, hj, he⟩; exact ⟨j, hj, Fin.ext (by rw [val_eLN, if_pos (by omega)]; exact he)⟩

theorem mem_chainR_val (e : Fin (net k D δ).nE) (g n : ℕ) (hn : g + n ≤ k) :
    e ∈ chainR g n ↔ ∃ j < n, (e : ℕ) = 4 * (g + j) + 1 := by
  rw [mem_chainR]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, by rw [val_eRN, if_pos (by omega)]⟩
  · rintro ⟨j, hj, he⟩; exact ⟨j, hj, Fin.ext (by rw [val_eRN, if_pos (by omega)]; exact he)⟩

/-- The canonical paths: index `inl (h, true)` is the upper outer path of level `h + 1`,
`inl (h, false)` the lower one, `inr true` the innermost path and `inr false` the priced edge. -/
def pathOf : (Fin k × Bool) ⊕ Bool → List (Fin (net k D δ).nE)
  | Sum.inl (h, true) => chainL (k - (h + 1)) ++ [eL h, eE3 h] ++ chainR (h + 1) (k - (h + 1))
  | Sum.inl (h, false) => chainL (k - (h + 1)) ++ [eE2 h, eR h] ++ chainR (h + 1) (k - (h + 1))
  | Sum.inr true => chainL k ++ [eMid] ++ chainR 0 k
  | Sum.inr false => [eStar]

theorem pathOf_walk (c : (Fin k × Bool) ⊕ Bool) :
    (net k D δ).IsWalk ⟨0, by simp [net]⟩ (pathOf c) ⟨2 * k + 1, by simp [net]⟩ := by
  rcases c with ⟨h, b⟩ | b
  · have hL := chainL_walk (k := k) (D := D) (δ := δ) (k - (h + 1)) (by omega)
    have hR := chainR_walk (k := k) (D := D) (δ := δ) (h + 1) (k - (h + 1)) (by omega)
    cases b
    · refine isWalk_append _ _ _ _ _ (isWalk_append _ _ _ _ _ hL ?_) (by convert hR using 2; omega)
      refine ⟨?_, ?_, ?_⟩
      · (rw [tail_eE2]) <;> exact Fin.ext (by simp)
      · rw [tail_eR, head_eE2]
      · show (net k D δ).IsWalk _ [] _
        simp only [PANetwork.IsWalk]; (rw [head_eR]) <;> exact Fin.ext (by simp <;> omega)
    · refine isWalk_append _ _ _ _ _ (isWalk_append _ _ _ _ _ hL ?_) (by convert hR using 2; omega)
      refine ⟨?_, ?_, ?_⟩
      · (rw [tail_eL]) <;> exact Fin.ext (by simp)
      · rw [tail_eE3, head_eL]
      · show (net k D δ).IsWalk _ [] _
        simp only [PANetwork.IsWalk]; (rw [head_eE3]) <;> exact Fin.ext (by simp <;> omega)
  · cases b
    · exact ⟨tail_eStar, by show (net k D δ).IsWalk _ [] _; simp only [PANetwork.IsWalk]; exact head_eStar⟩
    · have hL := chainL_walk (k := k) (D := D) (δ := δ) k le_rfl
      have hR := chainR_walk (k := k) (D := D) (δ := δ) 0 k (by omega)
      refine isWalk_append _ _ _ _ _ (isWalk_append _ _ _ _ _ hL ?_) (by convert hR using 2; omega)
      refine ⟨tail_eMid, ?_⟩
      show (net k D δ).IsWalk _ [] _
      simp only [PANetwork.IsWalk]; (rw [head_eMid]) <;> exact Fin.ext (by simp)

end CarbonPricingTraffic.L55
namespace CarbonPricingTraffic.L55

open PANetwork

variable {k : ℕ} {D δ : ℝ}

theorem mem_chainL_iff (e : Fin (net k D δ).nE) (n : ℕ) (hn : n ≤ k) :
    e ∈ chainL n ↔ (e : ℕ) % 4 = 0 ∧ k - n ≤ (e : ℕ) / 4 ∧ (e : ℕ) / 4 < k := by
  rw [mem_chainL_val e n hn]
  constructor
  · rintro ⟨j, hj, he⟩; omega
  · rintro ⟨h1, h2, h3⟩; exact ⟨k - 1 - (e : ℕ) / 4, by omega, by omega⟩

theorem mem_chainR_iff (e : Fin (net k D δ).nE) (g n : ℕ) (hn : g + n ≤ k) :
    e ∈ chainR g n ↔ (e : ℕ) % 4 = 1 ∧ g ≤ (e : ℕ) / 4 ∧ (e : ℕ) / 4 < g + n := by
  rw [mem_chainR_val e g n hn]
  constructor
  · rintro ⟨j, hj, he⟩; omega
  · rintro ⟨h1, h2, h3⟩; exact ⟨(e : ℕ) / 4 - g, by omega, by omega⟩

/-- Membership in a canonical path, as an arithmetic condition on the edge number. -/
theorem mem_pathOf (e : Fin (net k D δ).nE) (c : (Fin k × Bool) ⊕ Bool) :
    e ∈ pathOf c ↔
      match c with
      | Sum.inl (h, true) => ((e : ℕ) % 4 = 0 ∧ (h : ℕ) ≤ (e : ℕ) / 4 ∧ (e : ℕ) / 4 < k) ∨
          (e : ℕ) = 4 * h + 3 ∨ ((e : ℕ) % 4 = 1 ∧ (h : ℕ) < (e : ℕ) / 4 ∧ (e : ℕ) / 4 < k)
      | Sum.inl (h, false) => ((e : ℕ) % 4 = 0 ∧ (h : ℕ) < (e : ℕ) / 4 ∧ (e : ℕ) / 4 < k) ∨
          (e : ℕ) = 4 * h + 2 ∨ ((e : ℕ) % 4 = 1 ∧ (h : ℕ) ≤ (e : ℕ) / 4 ∧ (e : ℕ) / 4 < k)
      | Sum.inr true => ((e : ℕ) % 4 = 0 ∧ (e : ℕ) / 4 < k) ∨ (e : ℕ) = 4 * k ∨
          ((e : ℕ) % 4 = 1 ∧ (e : ℕ) / 4 < k)
      | Sum.inr false => (e : ℕ) = 4 * k + 1 := by
  rcases c with ⟨h, b⟩ | b
  · have h1 := mem_chainL_iff e (k - (h + 1)) (by omega)
    have h2 := mem_chainR_iff e (h + 1) (k - (h + 1)) (by omega)
    cases b <;> simp only [pathOf, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      h1, h2, Fin.ext_iff, val_eL, val_eR, val_eE2, val_eE3] <;> omega
  · cases b
    · simp only [pathOf, List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, val_eStar]
    · have h1 := mem_chainL_iff e k le_rfl
      have h2 := mem_chainR_iff e 0 k (by omega)
      simp only [pathOf, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, h1, h2,
        Fin.ext_iff, val_eMid]
      omega

/-- The single commodity. -/
def i0 : Fin (net k D δ).nI := ⟨0, by simp [net]⟩

/-- The canonical path as a simple path of the (single) commodity. -/
noncomputable def spOf (c : (Fin k × Bool) ⊕ Bool) : (net k D δ).SPath i0 :=
  toSPath net_dag (pathOf c) (pathOf_walk c)

/-- The path flow putting `f c` on the canonical path `c`. -/
noncomputable def yF (f : (Fin k × Bool) ⊕ Bool → ℝ) : (net k D δ).PFlow :=
  fun ip => ∑ c, f c * (if ip.2.1 = pathOf c then 1 else 0)

theorem fin_nI_eq (i : Fin (net k D δ).nI) : i = i0 :=
  Fin.ext (by have h := i.isLt; change (i : ℕ) < 1 at h; show (i : ℕ) = 0; omega)

theorem sum_single (c : (Fin k × Bool) ⊕ Bool) (g : List (Fin (net k D δ).nE) → ℝ) :
    ∑ ip : (Σ i : Fin (net k D δ).nI, (net k D δ).SPath i),
      (if ip.2.1 = pathOf c then g ip.2.1 else 0) = g (pathOf c) := by
  classical
  rw [Finset.sum_eq_single ⟨i0, spOf c⟩]
  · simp [spOf, toSPath]
  · rintro ⟨i, p⟩ _ hne
    obtain rfl := fin_nI_eq i
    rw [if_neg]
    intro hp
    exact hne (by congr 1; exact Subtype.ext hp)
  · intro h; exact absurd (Finset.mem_univ _) h

theorem yF_sum (f : (Fin k × Bool) ⊕ Bool → ℝ) :
    ∑ ip : (Σ i : Fin (net k D δ).nI, (net k D δ).SPath i), yF f ip = ∑ c, f c := by
  classical
  simp only [yF]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have := sum_single (D := D) (δ := δ) c (fun _ => f c)
  refine Eq.trans (Finset.sum_congr rfl fun ip _ => ?_) this
  split_ifs <;> simp

theorem yF_load (f : (Fin k × Bool) ⊕ Bool → ℝ) (e : Fin (net k D δ).nE) :
    (net k D δ).load (yF f) e = ∑ c, f c * (if e ∈ pathOf c then 1 else 0) := by
  classical
  simp only [PANetwork.load, yF]
  have : ∀ ip : (Σ i : Fin (net k D δ).nI, (net k D δ).SPath i),
      (if e ∈ ip.2.1 then ∑ c, f c * (if ip.2.1 = pathOf c then (1 : ℝ) else 0) else 0) =
      ∑ c, (if ip.2.1 = pathOf c then f c * (if e ∈ pathOf c then 1 else 0) else 0) := by
    intro ip
    split_ifs with h
    · refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h1 : ip.2.1 = pathOf c
      · rw [h1] at h; simp [h1, h]
      · simp [h1]
    · symm; refine Finset.sum_eq_zero fun c _ => ?_
      by_cases h1 : ip.2.1 = pathOf c
      · rw [h1] at h; simp [h1, h]
      · simp [h1]
  rw [Finset.sum_congr rfl fun ip _ => this ip, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact sum_single c (fun _ => f c * (if e ∈ pathOf c then 1 else 0))

end CarbonPricingTraffic.L55
namespace CarbonPricingTraffic.L55

open PANetwork

variable {k : ℕ} {D δ : ℝ}

theorem st_fst (B : ℕ → Bool) : ∀ n, (st B n).1 = 1 / 2 + 2 * ∑ g ∈ Finset.range n, uu B (g + 1) := by
  intro n
  induction n with
  | zero => simp [st]
  | succ n ih => rw [st_succ, Finset.sum_range_succ]; simp only; rw [ih]; ring

theorem sum_fin_lt (a : ℕ → ℝ) (h : ℕ) (hk : h ≤ k) :
    ∑ h' : Fin k, (if (h' : ℕ) < h then a h' else 0) = ∑ g ∈ Finset.range h, a g := by
  rw [Fin.sum_univ_eq_sum_range (fun g => if g < h then a g else 0) k, ← Finset.sum_filter]
  congr 1; ext g; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- The flows on the canonical paths for the bit pattern `B`. -/
noncomputable def fB (B : ℕ → Bool) (D : ℝ) : (Fin k × Bool) ⊕ Bool → ℝ
  | Sum.inl (h, _) => uu B (h + 1)
  | Sum.inr true => 1 / 2
  | Sum.inr false => D - (st B k).1

theorem sum_C (B : ℕ → Bool) (P : (Fin k × Bool) ⊕ Bool → Prop) [DecidablePred P] :
    ∑ c, fB B D c * (if P c then 1 else 0) =
      ∑ h : Fin k, (uu B (h + 1) * (if P (Sum.inl (h, true)) then 1 else 0) +
        uu B (h + 1) * (if P (Sum.inl (h, false)) then 1 else 0)) +
      (1 / 2 * (if P (Sum.inr true) then 1 else 0) +
        (D - (st B k).1) * (if P (Sum.inr false) then 1 else 0)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, fB]

theorem load_eL (B : ℕ → Bool) (h : Fin k) :
    (net k D δ).load (yF (fB B D)) (eL h) = uu B (h + 1) + (st B h).1 := by
  classical
  rw [yF_load, sum_C]
  simp only [mem_pathOf, val_eL]
  have e1 : ∀ h' : Fin k, ((4 * (h : ℕ)) % 4 = 0 ∧ (h' : ℕ) ≤ 4 * (h : ℕ) / 4 ∧ 4 * (h : ℕ) / 4 < k ∨
      4 * (h : ℕ) = 4 * h' + 3 ∨ (4 * (h : ℕ) % 4 = 1 ∧ (h' : ℕ) < 4 * (h : ℕ) / 4 ∧ 4 * (h : ℕ) / 4 < k))
      ↔ (h' : ℕ) < h + 1 := fun h' => by omega
  have e2 : ∀ h' : Fin k, ((4 * (h : ℕ)) % 4 = 0 ∧ (h' : ℕ) < 4 * (h : ℕ) / 4 ∧ 4 * (h : ℕ) / 4 < k ∨
      4 * (h : ℕ) = 4 * h' + 2 ∨ (4 * (h : ℕ) % 4 = 1 ∧ (h' : ℕ) ≤ 4 * (h : ℕ) / 4 ∧ 4 * (h : ℕ) / 4 < k))
      ↔ (h' : ℕ) < h := fun h' => by omega
  have e3 : ((4 * (h : ℕ)) % 4 = 0 ∧ 4 * (h : ℕ) / 4 < k ∨ 4 * (h : ℕ) = 4 * k ∨
      (4 * (h : ℕ) % 4 = 1 ∧ 4 * (h : ℕ) / 4 < k)) := by omega
  have e4 : ¬ (4 * (h : ℕ) = 4 * k + 1) := by omega
  simp only [e1, e2, e3, e4, if_true, if_false, mul_one, mul_zero, add_zero, Finset.sum_add_distrib]
  rw [show (∑ x : Fin k, uu B (↑x + 1) * if (x : ℕ) < h + 1 then 1 else 0) =
      ∑ x : Fin k, (if (x : ℕ) < h + 1 then uu B (x + 1) else 0) from
      Finset.sum_congr rfl fun x _ => by split_ifs <;> simp,
    show (∑ x : Fin k, uu B (↑x + 1) * if (x : ℕ) < h then 1 else 0) =
      ∑ x : Fin k, (if (x : ℕ) < h then uu B (x + 1) else 0) from
      Finset.sum_congr rfl fun x _ => by split_ifs <;> simp,
    sum_fin_lt (fun g => uu B (g + 1)) (h + 1) (by omega),
    sum_fin_lt (fun g => uu B (g + 1)) h (by omega), Finset.sum_range_succ, st_fst]
  ring

theorem load_eR (B : ℕ → Bool) (h : Fin k) :
    (net k D δ).load (yF (fB B D)) (eR h) = uu B (h + 1) + (st B h).1 := by
  classical
  rw [yF_load, sum_C]
  simp only [mem_pathOf, val_eR]
  have e1 : ∀ h' : Fin k, ((4 * (h : ℕ) + 1) % 4 = 0 ∧ (h' : ℕ) ≤ (4 * (h : ℕ) + 1) / 4 ∧
      (4 * (h : ℕ) + 1) / 4 < k ∨ 4 * (h : ℕ) + 1 = 4 * h' + 3 ∨
      ((4 * (h : ℕ) + 1) % 4 = 1 ∧ (h' : ℕ) < (4 * (h : ℕ) + 1) / 4 ∧ (4 * (h : ℕ) + 1) / 4 < k))
      ↔ (h' : ℕ) < h := fun h' => by omega
  have e2 : ∀ h' : Fin k, ((4 * (h : ℕ) + 1) % 4 = 0 ∧ (h' : ℕ) < (4 * (h : ℕ) + 1) / 4 ∧
      (4 * (h : ℕ) + 1) / 4 < k ∨ 4 * (h : ℕ) + 1 = 4 * h' + 2 ∨
      ((4 * (h : ℕ) + 1) % 4 = 1 ∧ (h' : ℕ) ≤ (4 * (h : ℕ) + 1) / 4 ∧ (4 * (h : ℕ) + 1) / 4 < k))
      ↔ (h' : ℕ) < h + 1 := fun h' => by omega
  have e3 : ((4 * (h : ℕ) + 1) % 4 = 0 ∧ (4 * (h : ℕ) + 1) / 4 < k ∨ 4 * (h : ℕ) + 1 = 4 * k ∨
      ((4 * (h : ℕ) + 1) % 4 = 1 ∧ (4 * (h : ℕ) + 1) / 4 < k)) := by omega
  have e4 : ¬ (4 * (h : ℕ) + 1 = 4 * k + 1) := by omega
  simp only [e1, e2, e3, e4, if_true, if_false, mul_one, mul_zero, add_zero, Finset.sum_add_distrib]
  rw [show (∑ x : Fin k, uu B (↑x + 1) * if (x : ℕ) < h + 1 then 1 else 0) =
      ∑ x : Fin k, (if (x : ℕ) < h + 1 then uu B (x + 1) else 0) from
      Finset.sum_congr rfl fun x _ => by split_ifs <;> simp,
    show (∑ x : Fin k, uu B (↑x + 1) * if (x : ℕ) < h then 1 else 0) =
      ∑ x : Fin k, (if (x : ℕ) < h then uu B (x + 1) else 0) from
      Finset.sum_congr rfl fun x _ => by split_ifs <;> simp,
    sum_fin_lt (fun g => uu B (g + 1)) (h + 1) (by omega),
    sum_fin_lt (fun g => uu B (g + 1)) h (by omega), Finset.sum_range_succ, st_fst]
  ring

theorem sum_fin_eq (a : Fin k → ℝ) (h : Fin k) :
    ∑ h' : Fin k, a h' * (if (h' : ℕ) = h then 1 else 0) = a h := by
  rw [Finset.sum_eq_single h]
  · simp
  · intro b _ hb; rw [if_neg (fun e => hb (Fin.ext e))]; simp
  · intro hh; exact absurd (Finset.mem_univ _) hh

theorem load_eE2 (B : ℕ → Bool) (h : Fin k) :
    (net k D δ).load (yF (fB B D)) (eE2 h) = uu B (h + 1) := by
  classical
  rw [yF_load, sum_C]
  simp only [mem_pathOf, val_eE2]
  have e1 : ∀ h' : Fin k, ¬ ((4 * (h : ℕ) + 2) % 4 = 0 ∧ (h' : ℕ) ≤ (4 * (h : ℕ) + 2) / 4 ∧
      (4 * (h : ℕ) + 2) / 4 < k ∨ 4 * (h : ℕ) + 2 = 4 * h' + 3 ∨
      ((4 * (h : ℕ) + 2) % 4 = 1 ∧ (h' : ℕ) < (4 * (h : ℕ) + 2) / 4 ∧ (4 * (h : ℕ) + 2) / 4 < k)) :=
    fun h' => by omega
  have e2 : ∀ h' : Fin k, ((4 * (h : ℕ) + 2) % 4 = 0 ∧ (h' : ℕ) < (4 * (h : ℕ) + 2) / 4 ∧
      (4 * (h : ℕ) + 2) / 4 < k ∨ 4 * (h : ℕ) + 2 = 4 * h' + 2 ∨
      ((4 * (h : ℕ) + 2) % 4 = 1 ∧ (h' : ℕ) ≤ (4 * (h : ℕ) + 2) / 4 ∧ (4 * (h : ℕ) + 2) / 4 < k))
      ↔ (h' : ℕ) = h := fun h' => by omega
  have e3 : ¬ ((4 * (h : ℕ) + 2) % 4 = 0 ∧ (4 * (h : ℕ) + 2) / 4 < k ∨ 4 * (h : ℕ) + 2 = 4 * k ∨
      ((4 * (h : ℕ) + 2) % 4 = 1 ∧ (4 * (h : ℕ) + 2) / 4 < k)) := by omega
  have e4 : ¬ (4 * (h : ℕ) + 2 = 4 * k + 1) := by omega
  simp only [e1, e2, e3, e4, if_false, mul_zero, zero_add, add_zero]
  exact sum_fin_eq (fun h' => uu B (h' + 1)) h

theorem load_eE3 (B : ℕ → Bool) (h : Fin k) :
    (net k D δ).load (yF (fB B D)) (eE3 h) = uu B (h + 1) := by
  classical
  rw [yF_load, sum_C]
  simp only [mem_pathOf, val_eE3]
  have e1 : ∀ h' : Fin k, ((4 * (h : ℕ) + 3) % 4 = 0 ∧ (h' : ℕ) ≤ (4 * (h : ℕ) + 3) / 4 ∧
      (4 * (h : ℕ) + 3) / 4 < k ∨ 4 * (h : ℕ) + 3 = 4 * h' + 3 ∨
      ((4 * (h : ℕ) + 3) % 4 = 1 ∧ (h' : ℕ) < (4 * (h : ℕ) + 3) / 4 ∧ (4 * (h : ℕ) + 3) / 4 < k))
      ↔ (h' : ℕ) = h := fun h' => by omega
  have e2 : ∀ h' : Fin k, ¬ ((4 * (h : ℕ) + 3) % 4 = 0 ∧ (h' : ℕ) < (4 * (h : ℕ) + 3) / 4 ∧
      (4 * (h : ℕ) + 3) / 4 < k ∨ 4 * (h : ℕ) + 3 = 4 * h' + 2 ∨
      ((4 * (h : ℕ) + 3) % 4 = 1 ∧ (h' : ℕ) ≤ (4 * (h : ℕ) + 3) / 4 ∧ (4 * (h : ℕ) + 3) / 4 < k)) :=
    fun h' => by omega
  have e3 : ¬ ((4 * (h : ℕ) + 3) % 4 = 0 ∧ (4 * (h : ℕ) + 3) / 4 < k ∨ 4 * (h : ℕ) + 3 = 4 * k ∨
      ((4 * (h : ℕ) + 3) % 4 = 1 ∧ (4 * (h : ℕ) + 3) / 4 < k)) := by omega
  have e4 : ¬ (4 * (h : ℕ) + 3 = 4 * k + 1) := by omega
  simp only [e1, e2, e3, e4, if_false, mul_zero, add_zero]
  exact sum_fin_eq (fun h' => uu B (h' + 1)) h

theorem load_eMid (B : ℕ → Bool) : (net k D δ).load (yF (fB B D)) eMid = 1 / 2 := by
  classical
  rw [yF_load, sum_C]
  simp only [mem_pathOf, val_eMid]
  have e1 : ∀ h' : Fin k, ¬ ((4 * k) % 4 = 0 ∧ (h' : ℕ) ≤ 4 * k / 4 ∧ 4 * k / 4 < k ∨
      4 * k = 4 * h' + 3 ∨ (4 * k % 4 = 1 ∧ (h' : ℕ) < 4 * k / 4 ∧ 4 * k / 4 < k)) :=
    fun h' => by omega
  have e2 : ∀ h' : Fin k, ¬ ((4 * k) % 4 = 0 ∧ (h' : ℕ) < 4 * k / 4 ∧ 4 * k / 4 < k ∨
      4 * k = 4 * h' + 2 ∨ (4 * k % 4 = 1 ∧ (h' : ℕ) ≤ 4 * k / 4 ∧ 4 * k / 4 < k)) :=
    fun h' => by omega
  have e3 : ((4 * k) % 4 = 0 ∧ 4 * k / 4 < k ∨ 4 * k = 4 * k ∨ (4 * k % 4 = 1 ∧ 4 * k / 4 < k)) :=
    Or.inr (Or.inl rfl)
  have e4 : ¬ (4 * k = 4 * k + 1) := by omega
  simp only [e1, e2, e4, if_false, mul_zero, add_zero, Finset.sum_const_zero, zero_add]
  simp

theorem load_eStar (B : ℕ → Bool) :
    (net k D δ).load (yF (fB B D)) eStar = D - (st B k).1 := by
  classical
  rw [yF_load, sum_C]
  simp only [mem_pathOf, val_eStar]
  have e1 : ∀ h' : Fin k, ¬ ((4 * k + 1) % 4 = 0 ∧ (h' : ℕ) ≤ (4 * k + 1) / 4 ∧ (4 * k + 1) / 4 < k ∨
      4 * k + 1 = 4 * h' + 3 ∨ ((4 * k + 1) % 4 = 1 ∧ (h' : ℕ) < (4 * k + 1) / 4 ∧ (4 * k + 1) / 4 < k)) :=
    fun h' => by omega
  have e2 : ∀ h' : Fin k, ¬ ((4 * k + 1) % 4 = 0 ∧ (h' : ℕ) < (4 * k + 1) / 4 ∧ (4 * k + 1) / 4 < k ∨
      4 * k + 1 = 4 * h' + 2 ∨ ((4 * k + 1) % 4 = 1 ∧ (h' : ℕ) ≤ (4 * k + 1) / 4 ∧ (4 * k + 1) / 4 < k)) :=
    fun h' => by omega
  have e3 : ¬ ((4 * k + 1) % 4 = 0 ∧ (4 * k + 1) / 4 < k ∨ 4 * k + 1 = 4 * k ∨
      ((4 * k + 1) % 4 = 1 ∧ (4 * k + 1) / 4 < k)) := by omega
  simp only [e1, e2, e3, if_true, if_false, mul_zero, mul_one, add_zero,
    Finset.sum_const_zero, zero_add]

end CarbonPricingTraffic.L55
namespace CarbonPricingTraffic.L55

open PANetwork

variable {k : ℕ} {D δ : ℝ}

/-- Potential of the left node `v_{k-n}`: the cost of the left chain from `s`. -/
noncomputable def PL (B : ℕ → Bool) (k n : ℕ) : ℝ :=
  ∑ g ∈ Finset.Ico n k, (uu B (g + 1) + (st B g).1)

theorem PL_succ (B : ℕ → Bool) (n : ℕ) (hn : n < k) :
    PL B k n = uu B (n + 1) + (st B n).1 + PL B k (n + 1) := by
  simp only [PL]; rw [Finset.sum_eq_sum_Ico_succ_bot hn]

theorem PL_k (B : ℕ → Bool) : PL B k k = 0 := by simp [PL]

/-- Node potentials. -/
noncomputable def pot (B : ℕ → Bool) (v : Fin (net k D δ).nV) : ℝ :=
  if (v : ℕ) ≤ k then PL B k (k - v) else PL B k (v - k - 1) + (st B (v - k - 1)).2

/-- The price at which the construction for `B` is an equilibrium. -/
noncomputable def tB (B : ℕ → Bool) (D δ : ℝ) : ℝ := (st B k).2 - δ * (D - (st B k).1)

theorem edgeCost_eq (e : Fin (net k D δ).nE) (t z : ℝ) :
    (net k D δ).edgeCost e t z =
      (net k D δ).slope e 0 * z + (net k D δ).offset e 0 + (net k D δ).ext e * t := by
  simp only [PANetwork.edgeCost, net_travelCost]

theorem Lambda_succ (B : ℕ → Bool) (n : ℕ) :
    (st B (n + 1)).2 = (st B n).2 + 2 * (uu B (n + 1) + (st B n).1) := by
  rw [st_succ]

section
variable (B : ℕ → Bool)

local notation "y" => yF (k := k) (D := D) (δ := δ) (fB B D)

theorem cost_eL (h : Fin k) : (net k D δ).edgeCost (eL h) (tB (k := k) B D δ) ((net k D δ).load y (eL h)) =
    pot B ((net k D δ).head (eL h)) - pot B ((net k D δ).tail (eL h)) := by
  have hne : eL h ≠ (eStar : Fin (net k D δ).nE) := fun e => by
    have := congrArg Fin.val e; simp [val_eL, val_eStar] at this; omega
  rw [edgeCost_eq, slope_eL, offset_eL, ext_ne _ hne, load_eL, head_eL, tail_eL]
  simp only [pot]
  rw [if_pos (by omega), if_pos (by omega), show k - (k - (h + 1) + 1) = h by omega,
    show k - (k - (h + 1)) = h + 1 by omega, PL_succ B h h.isLt]
  ring

theorem cost_eR (h : Fin k) : (net k D δ).edgeCost (eR h) (tB (k := k) B D δ) ((net k D δ).load y (eR h)) =
    pot B ((net k D δ).head (eR h)) - pot B ((net k D δ).tail (eR h)) := by
  have hne : eR h ≠ (eStar : Fin (net k D δ).nE) := fun e => by
    have := congrArg Fin.val e; simp [val_eR, val_eStar] at this; omega
  rw [edgeCost_eq, slope_eR, offset_eR, ext_ne _ hne, load_eR, head_eR, tail_eR]
  simp only [pot]
  rw [if_neg (by omega), if_neg (by omega), show k + (h + 1) + 1 - k - 1 = h + 1 by omega,
    show k + (h + 1) - k - 1 = h by omega, PL_succ B h h.isLt, Lambda_succ]
  ring

/-- The cross edges: cost minus potential difference. -/
theorem cost_eE2 (h : Fin k) : (net k D δ).edgeCost (eE2 h) (tB (k := k) B D δ) ((net k D δ).load y (eE2 h)) -
    (pot B ((net k D δ).head (eE2 h)) - pot B ((net k D δ).tail (eE2 h))) =
      (10 : ℝ) ^ (h : ℕ) + uu B (h + 1) / 2 - ((st B h).2 + uu B (h + 1) + (st B h).1) := by
  have hne : eE2 h ≠ (eStar : Fin (net k D δ).nE) := fun e => by
    have := congrArg Fin.val e; simp [val_eE2, val_eStar] at this; omega
  rw [edgeCost_eq, slope_eE2, offset_eE2, ext_ne _ hne, load_eE2, head_eE2, tail_eE2]
  simp only [pot]
  rw [if_neg (by omega), if_pos (by omega), show k + (h + 1) - k - 1 = h by omega,
    show k - (k - (h + 1)) = h + 1 by omega, PL_succ B h h.isLt]
  ring

theorem cost_eE3 (h : Fin k) : (net k D δ).edgeCost (eE3 h) (tB (k := k) B D δ) ((net k D δ).load y (eE3 h)) -
    (pot B ((net k D δ).head (eE3 h)) - pot B ((net k D δ).tail (eE3 h))) =
      (10 : ℝ) ^ (h : ℕ) + uu B (h + 1) / 2 - ((st B h).2 + uu B (h + 1) + (st B h).1) := by
  have hne : eE3 h ≠ (eStar : Fin (net k D δ).nE) := fun e => by
    have := congrArg Fin.val e; simp [val_eE3, val_eStar] at this; omega
  rw [edgeCost_eq, slope_eE3, offset_eE3, ext_ne _ hne, load_eE3, head_eE3, tail_eE3]
  simp only [pot]
  rw [if_neg (by omega), if_pos (by omega), show k + (h + 1) + 1 - k - 1 = h + 1 by omega,
    show k - (k - (h + 1) + 1) = h by omega, PL_succ B h h.isLt, Lambda_succ]
  ring

theorem cost_eMid : (net k D δ).edgeCost eMid (tB (k := k) B D δ) ((net k D δ).load y eMid) =
    pot B ((net k D δ).head eMid) - pot B ((net k D δ).tail eMid) := by
  have hne : (eMid : Fin (net k D δ).nE) ≠ eStar := fun e => by
    have := congrArg Fin.val e; simp [val_eMid, val_eStar] at this
  rw [edgeCost_eq, slope_eMid, offset_eMid, ext_ne _ hne, load_eMid, head_eMid, tail_eMid]
  simp only [pot]
  rw [if_neg (by omega), if_pos le_rfl, show k + 1 - k - 1 = 0 by omega, Nat.sub_self]
  simp [st]; norm_num

theorem cost_eStar : (net k D δ).edgeCost eStar (tB (k := k) B D δ) ((net k D δ).load y eStar) =
    pot B ((net k D δ).head eStar) - pot B ((net k D δ).tail eStar) := by
  rw [edgeCost_eq, slope_eStar, offset_eStar, ext_eStar, load_eStar, head_eStar, tail_eStar]
  simp only [pot, tB]
  rw [if_neg (by omega), if_pos (by omega), show 2 * k + 1 - k - 1 = k by omega, Nat.sub_zero, PL_k]
  ring

end

end CarbonPricingTraffic.L55
namespace CarbonPricingTraffic.L55

open PANetwork

variable {k : ℕ} {D δ : ℝ}

section
variable (B : ℕ → Bool)

local notation "y" => yF (k := k) (D := D) (δ := δ) (fB B D)
local notation "tt" => tB (k := k) B D δ

theorem cross_nonneg (h : Fin k) :
    0 ≤ (10 : ℝ) ^ (h : ℕ) + uu B (h + 1) / 2 - ((st B h).2 + uu B (h + 1) + (st B h).1) := by
  cases hb : B (h + 1)
  · obtain ⟨h1, h2⟩ := uu_zero B h hb; rw [h1]; linarith
  · rw [uu_eq B h hb]; simp

theorem cross_zero_iff (h : Fin k) :
    (10 : ℝ) ^ (h : ℕ) + uu B (h + 1) / 2 - ((st B h).2 + uu B (h + 1) + (st B h).1) = 0 ↔
      B (h + 1) = true := by
  cases hb : B (h + 1)
  · obtain ⟨h1, h2⟩ := uu_zero B h hb; rw [h1]; simp; linarith
  · rw [uu_eq B h hb]; simp

theorem feas (e : Fin (net k D δ).nE) :
    pot B ((net k D δ).head e) - pot B ((net k D δ).tail e) ≤
      (net k D δ).edgeCost e tt ((net k D δ).load y e) := by
  rcases edge_cases e with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | rfl | rfl
  · rw [cost_eL]
  · rw [cost_eR]
  · have := cost_eE2 (D := D) (δ := δ) B h; have := cross_nonneg B h; linarith
  · have := cost_eE3 (D := D) (δ := δ) B h; have := cross_nonneg B h; linarith
  · rw [cost_eMid]
  · rw [cost_eStar]

theorem uu_pos_imp (h : ℕ) (hu : 0 < uu B (h + 1)) : B (h + 1) = true := by
  cases hb : B (h + 1)
  · rw [(uu_zero B h hb).1] at hu; exact absurd hu (lt_irrefl 0)
  · rfl

/-- Edges of a used canonical path are tight. -/
theorem tight_of_mem (c : (Fin k × Bool) ⊕ Bool) (hc : 0 < fB B D c) (e : Fin (net k D δ).nE)
    (he : e ∈ pathOf c) :
    (net k D δ).edgeCost e tt ((net k D δ).load y e) =
      pot B ((net k D δ).head e) - pot B ((net k D δ).tail e) := by
  rcases edge_cases e with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | rfl | rfl
  · rw [cost_eL]
  · rw [cost_eR]
  · rw [mem_pathOf, val_eE2] at he
    rcases c with ⟨h', b⟩ | b
    · cases b
      · simp only at he
        have hh : (h' : ℕ) = h := by omega
        have hh' : h' = h := Fin.ext hh
        subst hh'
        have hB := uu_pos_imp B h' hc
        have := cost_eE2 (D := D) (δ := δ) B h'
        rw [(cross_zero_iff B h').2 hB] at this; linarith
      · simp only at he; omega
    · cases b <;> simp only at he <;> omega
  · rw [mem_pathOf, val_eE3] at he
    rcases c with ⟨h', b⟩ | b
    · cases b
      · simp only at he; omega
      · simp only at he
        have hh : (h' : ℕ) = h := by omega
        have hh' : h' = h := Fin.ext hh
        subst hh'
        have hB := uu_pos_imp B h' hc
        have := cost_eE3 (D := D) (δ := δ) B h'
        rw [(cross_zero_iff B h').2 hB] at this; linarith
    · cases b <;> simp only at he <;> omega
  · rw [cost_eMid]
  · rw [cost_eStar]

end

end CarbonPricingTraffic.L55
namespace CarbonPricingTraffic.L55

open PANetwork

variable {k : ℕ} {D δ : ℝ}

theorem pricedCost_eq' {N : PANetwork} (hN : N.WellFormed) (t : ℝ) (x : N.PFlow)
    (ip : (N.toInst hN).Path) :
    Inst.pricedCost N.tau ((N.toInst hN).single N.pathExt) (fun _ => t) x ip =
      (ip.2.1.map fun e => N.edgeCost e t (N.load x e)).sum := by
  simp only [Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton,
    PANetwork.tau, PANetwork.pathExt, PANetwork.edgeCost]
  rw [List.sum_map_add, List.sum_map_mul_right, mul_comm]

section
variable (B : ℕ → Bool)

local notation "y" => yF (k := k) (D := D) (δ := δ) (fB B D)
local notation "tt" => tB (k := k) B D δ

theorem fB_nonneg (hq : (st B k).1 ≤ D) (c : (Fin k × Bool) ⊕ Bool) : 0 ≤ fB B D c := by
  rcases c with ⟨h, b⟩ | b
  · exact uu_nonneg B _ (by omega)
  · cases b
    · show 0 ≤ D - (st B k).1; linarith
    · show (0 : ℝ) ≤ 1 / 2; norm_num

theorem fB_sum : ∑ c, fB (k := k) B D c = D := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, fB]
  rw [st_fst B k, ← Fin.sum_univ_eq_sum_range (fun g => uu B (g + 1)) k, Finset.mul_sum]
  have : ∀ h : Fin k, uu B (h + 1) + uu B (h + 1) = 2 * uu B (h + 1) := fun h => by ring
  simp only [this]; ring

theorem tight_chainL (n : ℕ) (e : Fin (net k D δ).nE) (he : e ∈ chainL n) :
    (net k D δ).edgeCost e tt ((net k D δ).load y e) =
      pot B ((net k D δ).head e) - pot B ((net k D δ).tail e) := by
  obtain ⟨j, _, rfl⟩ := (mem_chainL e n).1 he
  unfold eLN; split_ifs
  · exact cost_eL B _
  · exact cost_eStar B

theorem tight_chainR (g n : ℕ) (e : Fin (net k D δ).nE) (he : e ∈ chainR g n) :
    (net k D δ).edgeCost e tt ((net k D δ).load y e) =
      pot B ((net k D δ).head e) - pot B ((net k D δ).tail e) := by
  obtain ⟨j, _, rfl⟩ := (mem_chainR e g n).1 he
  unfold eRN; split_ifs
  · exact cost_eR B _
  · exact cost_eStar B

theorem exists_pos_of_yF {ip : (Σ i : Fin (net k D δ).nI, (net k D δ).SPath i)} (hp : 0 < y ip) :
    ∃ c, ip.2.1 = pathOf c ∧ 0 < fB B D c := by
  by_contra hne
  push Not at hne
  have : y ip ≤ 0 := by
    simp only [yF]
    refine Finset.sum_nonpos fun c _ => ?_
    split_ifs with h
    · simpa using hne c h
    · simp
  linarith

theorem mem_WEq (hD : 0 < D) (hδ : 0 < δ) (hk : 1 ≤ k) (hq : (st B k).1 ≤ D) :
    y ∈ (net k D δ).WEq (net_wf hk hD hδ) tt := by
  classical
  simp only [PANetwork.WEq, Inst.WE1, Inst.WE, Inst.IsWardrop]
  show _ ∧ _
  refine ⟨⟨fun ip => ?_, fun i => ?_⟩, fun i p q hp => ?_⟩
  · simp only [yF]
    exact Finset.sum_nonneg fun c _ => mul_nonneg (fB_nonneg B hq c) (by split_ifs <;> norm_num)
  · obtain rfl := fin_nI_eq i
    have h1 := yF_sum (k := k) (D := D) (δ := δ) (fB B D)
    rw [fB_sum, Fintype.sum_sigma, Finset.sum_eq_single (i0 (k := k) (D := D) (δ := δ))] at h1
    · exact h1
    · intro b _ hb; exact absurd (fin_nI_eq b) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [pricedCost_eq', pricedCost_eq']
    obtain ⟨c, hc, hfc⟩ := exists_pos_of_yF B hp
    have h1 := walk_eq (pot B) (fun e => (net k D δ).edgeCost e tt ((net k D δ).load y e))
      p.1 _ _ p.2.2.1 (fun e he => by rw [hc] at he; exact tight_of_mem B c hfc e he)
    have h2 := walk_ge (pot B) (fun e => (net k D δ).edgeCost e tt ((net k D δ).load y e))
      (feas B) q.1 _ _ q.2.2.1
    show (List.map _ p.1).sum ≤ (List.map _ q.1).sum
    linarith

/-- Distances equal potential differences. -/
theorem dist_pot (v : Fin (net k D δ).nV) (l : List (Fin (net k D δ).nE))
    (hl : (net k D δ).IsWalk ((net k D δ).src i0) l v)
    (ht : ∀ e ∈ l, (net k D δ).edgeCost e tt ((net k D δ).load y e) =
      pot B ((net k D δ).head e) - pot B ((net k D δ).tail e)) :
    (net k D δ).dist y tt i0 v = pot B v - pot B ((net k D δ).src i0) :=
  dist_eq net_dag y tt i0 (pot B) (feas B) v l hl ht

theorem eE2_mem_iff (h : Fin k) :
    (i0, eE2 h) ∈ (net k D δ).activeSupport y tt ↔ B (h + 1) = true := by
  classical
  have hsrc : (net k D δ).src i0 = ⟨0, by simp [net]⟩ := rfl
  -- walk to the tail
  have hL := chainL_walk (k := k) (D := D) (δ := δ) (k - (h + 1)) (by omega)
  have hT : (net k D δ).IsWalk ((net k D δ).src i0) (chainL (k - (h + 1)))
      ((net k D δ).tail (eE2 h)) := by
    rw [hsrc, tail_eE2]; exact hL
  -- walk to the head
  have hL' := chainL_walk (k := k) (D := D) (δ := δ) k le_rfl
  have hR := chainR_walk (k := k) (D := D) (δ := δ) 0 h (by omega)
  have hH : (net k D δ).IsWalk ((net k D δ).src i0) (chainL k ++ [eMid] ++ chainR 0 h)
      ((net k D δ).head (eE2 h)) := by
    rw [hsrc, head_eE2]
    refine isWalk_append _ _ _ _ _ (isWalk_append _ _ _ _ _ hL' ?_) (by convert hR using 2; omega)
    refine ⟨tail_eMid, ?_⟩
    show (net k D δ).IsWalk _ [] _
    simp only [PANetwork.IsWalk]; rw [head_eMid]
  have dT := dist_pot B _ _ hT (fun e he => tight_chainL B _ e he)
  have dH := dist_pot B _ _ hH (fun e he => by
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with (he | rfl) | he
    · exact tight_chainL B _ e he
    · exact cost_eMid B
    · exact tight_chainR B _ _ e he)
  simp only [PANetwork.activeSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [dT, dH, ← cross_zero_iff B h]
  have hc := cost_eE2 (D := D) (δ := δ) B h
  constructor
  · rintro ⟨_, he⟩; rw [he] at hc; linarith
  · intro h0
    exact ⟨⟨toSPath net_dag _ hT⟩, by linarith⟩

end

end CarbonPricingTraffic.L55
namespace CarbonPricingTraffic.L55

open PANetwork

/-- The bit pattern of a word `w`: bit `g` (for `1 ≤ g ≤ k`) is `w (g - 1)`. -/
def Bw {k : ℕ} (w : Fin k → Bool) (g : ℕ) : Bool :=
  if h : 1 ≤ g ∧ g - 1 < k then w ⟨g - 1, h.2⟩ else false

theorem Bw_succ {k : ℕ} (w : Fin k → Bool) (h : Fin k) : Bw w (h + 1) = w h := by
  simp only [Bw]
  rw [dif_pos ⟨by omega, by simp⟩]
  congr 1

theorem tB_pos {D : ℝ} (k : ℕ) (B : ℕ → Bool) (hD : (10 : ℝ) ^ k = D) :
    0 < tB (k := k) B D (1 / (8 * D)) := by
  obtain ⟨hq, hL, hs⟩ := st_inv B k
  have hDp : 0 < D := hD ▸ pow_pos (by norm_num) k
  simp only [tB]
  have h1 : 1 / (8 * D) * (D - (st B k).1) ≤ 1 / 8 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

theorem main :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
      ∃ (N : PANetwork) (hN : N.WellFormed), N.nI = 1 ∧ N.K = 0 ∧
        (N.nV : ℝ) ≤ C * k ∧ (N.nE : ℝ) ≤ C * k ∧
        (2 : ℝ) ^ (c * k) ≤
          ({st | ∃ s : ℝ, 0 < s ∧ ∃ y ∈ N.WEq hN s, st = N.edgeState y s}.ncard : ℝ) := by
  classical
  refine ⟨6, 1, by norm_num, by norm_num, fun k hk => ?_⟩
  set D : ℝ := 10 ^ k with hDdef
  have hDp : 0 < D := pow_pos (by norm_num) k
  set δ : ℝ := 1 / (8 * D) with hδdef
  have hδ : 0 < δ := by positivity
  refine ⟨net k D δ, net_wf hk hDp hδ, rfl, rfl, ?_, ?_, ?_⟩
  · show ((2 * k + 2 : ℕ) : ℝ) ≤ 6 * k
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast; linarith
  · show ((4 * k + 2 : ℕ) : ℝ) ≤ 6 * k
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast; linarith
  · set S := {st | ∃ s : ℝ, 0 < s ∧ ∃ y ∈ (net k D δ).WEq (net_wf hk hDp hδ) s,
      st = (net k D δ).edgeState y s}
    let F : (Fin k → Bool) → Finset (Fin (net k D δ).nI × Fin (net k D δ).nE) ×
        (Fin (net k D δ).nE → Fin ((net k D δ).K + 1)) := fun w =>
      (net k D δ).edgeState (yF (k := k) (D := D) (δ := δ) (fB (Bw w) D)) (tB (k := k) (Bw w) D δ)
    have hF : Function.Injective F := by
      intro w w' hww
      funext h
      have h1 := congrArg Prod.fst hww
      simp only [F, PANetwork.edgeState] at h1
      have e1 := eE2_mem_iff (D := D) (δ := δ) (Bw w) h
      have e2 := eE2_mem_iff (D := D) (δ := δ) (Bw w') h
      rw [h1, e2, Bw_succ, Bw_succ] at e1
      cases hw : w h <;> cases hw' : w' h <;> simp_all
    have hsub : Set.range F ⊆ S := by
      rintro _ ⟨w, rfl⟩
      refine ⟨tB (k := k) (Bw w) D δ, tB_pos k (Bw w) hDdef.symm, _, mem_WEq (Bw w) hDp hδ hk ?_, rfl⟩
      obtain ⟨hq, hL, hs⟩ := st_inv (Bw w) k
      linarith
    have hcard : (Set.range F).ncard = 2 ^ k := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hF, Set.ncard_univ, Nat.card_eq_fintype_card]
      simp
    have := Set.ncard_le_ncard hsub (Set.toFinite S)
    rw [hcard] at this
    rw [one_mul, Real.rpow_natCast]
    exact_mod_cast this

end CarbonPricingTraffic.L55

open CarbonPricingTraffic in
theorem solution :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
      ∃ (N : PANetwork) (hN : N.WellFormed), N.nI = 1 ∧ N.K = 0 ∧
        (N.nV : ℝ) ≤ C * k ∧ (N.nE : ℝ) ≤ C * k ∧
        (2 : ℝ) ^ (c * k) ≤
          ({st | ∃ s : ℝ, 0 < s ∧ ∃ y ∈ N.WEq hN s, st = N.edgeState y s}.ncard : ℝ) :=
  CarbonPricingTraffic.L55.main
