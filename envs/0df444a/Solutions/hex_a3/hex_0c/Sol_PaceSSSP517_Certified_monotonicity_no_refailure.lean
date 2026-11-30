-- Prove2me | solution 1 for PaceSSSP517.Certified.monotonicity_no_refailure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:52:08.001624+00:00
-- url     : https://prove2.me/submissions/32dd0de3-434b-4813-a735-22c33ed171dd

import Theorems.hex_be.hex_37.Thm_PaceSSSP517_Certified_local_exact
import Theorems.hex_cb.hex_6c.Thm_PaceSSSP517_Certified_advance_spec
import Theorems.hex_14.hex_56.Thm_PaceSSSP517_Certified_traj_structure2
import Definitions.hex_72.hex_80.Def_PaceSSSP517_Certified_Resources
set_option autoImplicit false
open scoped ENNReal NNReal
open Classical
namespace PaceSSSP517.Certified
theorem mono31_walk_mono {n : ℕ} {K K' : Finset (Edge n)} (hKK : K ⊆ K') {u v : Fin n}
    {p : List (Fin n)} (hp : IsWalk K u v p) : IsWalk K' u v p :=
  ⟨hp.1, hp.2.1, hp.2.2.imp (fun _ _ h => hKK h)⟩
theorem mono31_edist_mono {n : ℕ} (G : WeightedGraph n) {K K' : Finset (Edge n)} (hKK : K ⊆ K')
    (u v : Fin n) : edistance G K' u v ≤ edistance G K u v := by
  unfold edistance
  exact iInf_mono fun p => iInf_mono' fun hp => ⟨mono31_walk_mono hKK hp, le_rfl⟩
theorem mono31_connected_mono {n : ℕ} {K K' : Finset (Edge n)} (hKK : K ⊆ K')
    (hK : Connected K) : Connected K' := fun u v => by
  obtain ⟨p, hp⟩ := hK u v
  exact ⟨p, mono31_walk_mono hKK hp⟩
theorem mono31_dist_edge_le {n : ℕ} (G : WeightedGraph n) (K : Finset (Edge n)) (u v : Fin n)
    (he : edge u v ∈ K) (hw : 0 ≤ G.weight (edge u v)) :
    distance G K u v ≤ G.weight (edge u v) := by
  have hwalk : IsWalk K u v [u, v] := by
    refine ⟨rfl, rfl, ?_⟩
    simp [List.isChain_cons_cons, Adj, he]
  have h1 : edistance G K u v ≤ ENNReal.ofReal (pathCost G [u, v]) := by
    unfold edistance
    exact iInf₂_le [u, v] hwalk
  have hc : pathCost G [u, v] = G.weight (edge u v) := by
    simp [pathCost]
  rw [hc] at h1
  unfold distance
  calc (edistance G K u v).toReal ≤ (ENNReal.ofReal (G.weight (edge u v))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    _ = G.weight (edge u v) := ENNReal.toReal_ofReal hw
theorem mono31_edge_self {n : ℕ} (e : Edge n) (h : e.1 < e.2) : edge e.1 e.2 = e := by
  unfold edge; simp [le_of_lt h]
theorem mono31_edge_swap {n : ℕ} (e : Edge n) (h : e.1 < e.2) : edge e.2 e.1 = e := by
  unfold edge; simp [not_le.mpr h]
theorem mono31_nofail {n : ℕ} (G : WeightedGraph n) (K : Finset (Edge n)) (s₀ : Fin n)
    (hK : K ⊆ G.edges) (hc : Connected K) :
    ∀ e ∈ K, ¬ fails G (localProfile G K s₀) e := by
  intro e he
  obtain ⟨-, -, -, htri, -⟩ := local_exact G K s₀ hK hc
  have hord := G.ordered e (hK he)
  have hpos := G.positive e (hK he)
  have h12 := mono31_dist_edge_le G K e.1 e.2 (by rw [mono31_edge_self e hord]; exact he)
    (by rw [mono31_edge_self e hord]; exact hpos.le)
  have h21 := mono31_dist_edge_le G K e.2 e.1 (by rw [mono31_edge_swap e hord]; exact he)
    (by rw [mono31_edge_swap e hord]; exact hpos.le)
  rw [mono31_edge_self e hord] at h12
  rw [mono31_edge_swap e hord] at h21
  have t1 := htri e.1 e.2
  have t2 := htri e.2 e.1
  unfold fails
  rw [not_lt, abs_le]
  constructor <;> linarith
theorem mono31_roundAt {n : ℕ} (ts : List (Round n)) (i : ℕ) (hi : i < ts.length) :
    roundAt ts (i + 1) = ts[i] := by
  unfold roundAt
  simp [List.getElem?_eq_getElem hi]
theorem mono31_profile {n : ℕ} (ts : List (Round n)) (i : ℕ) (hi : i < ts.length) :
    profile ts (i + 1) = ts[i].d := by
  funext x
  unfold profile
  simp [List.getElem?_eq_getElem hi]
theorem mono31_round {n : ℕ} (G : WeightedGraph n) (H : Finset (Edge n)) (s₀ : Fin n)
    (k : ℕ) (ε : ℝ) (Fs : List (Finset (Edge n))) (i : ℕ) (hi : i < Fs.length) :
    (roundAt (trajectory G H s₀ k ε Fs).rounds (i+1)).d =
        localProfile G (roundGraph G H (trajectory G H s₀ k ε (Fs.take i)) (Fs.getD i ∅)) s₀ ∧
    (roundAt (trajectory G H s₀ k ε Fs).rounds (i+1)).tree =
        shortestTree G (roundGraph G H (trajectory G H s₀ k ε (Fs.take i)) (Fs.getD i ∅)) s₀ ∧
    (roundAt (trajectory G H s₀ k ε Fs).rounds (i+1)).bulkPins =
      (if (roundAt (trajectory G H s₀ k ε Fs).rounds (i+1)).bulk then
        violators G (roundAt (trajectory G H s₀ k ε Fs).rounds (i+1)).d else ∅) := by
  have hT := traj_structure2 G H s₀ k ε Fs
  dsimp only at hT
  obtain ⟨hlen, htake, hstep, -⟩ := hT
  have hA := advance_spec G H s₀ k ε (trajectory G H s₀ k ε (Fs.take i)) (Fs.getD i ∅)
  dsimp only at hA
  obtain ⟨t', hadv, -, hd, htr, -, hpins, -⟩ := hA
  have hlen_a : (trajectory G H s₀ k ε (Fs.take i)).rounds.length = i := by
    have h := traj_structure2 G H s₀ k ε (Fs.take i)
    dsimp only at h
    rw [h.1]; simp; omega
  have h1 : (trajectory G H s₀ k ε (Fs.take (i+1))).rounds =
      (trajectory G H s₀ k ε (Fs.take i)).rounds ++ [t'] := by
    rw [hstep i hi, hadv]
  rw [htake (i+1) (by omega)] at h1
  have h2 := congrArg (fun l => l[i]?) h1
  simp only [List.getElem?_take] at h2
  simp [hlen_a] at h2
  have ht : roundAt (trajectory G H s₀ k ε Fs).rounds (i+1) = t' := by
    unfold roundAt; simp [h2]
  rw [ht]
  refine ⟨hd, htr, ?_⟩
  rw [hpins, hd]
theorem mono31_K {n : ℕ} (G : WeightedGraph n) (H : Finset (Edge n)) (s₀ : Fin n)
    (k : ℕ) (ε : ℝ) (α : ℝ) (hH : IsSpanner G H α) (L : List (Finset (Edge n)))
    (F : Finset (Edge n)) :
    roundGraph G H (trajectory G H s₀ k ε L) F ⊆ G.edges ∧
      Connected (roundGraph G H (trajectory G H s₀ k ε L) F) := by
  have hT := traj_structure2 G H s₀ k ε L
  dsimp only at hT
  have hp := hT.2.2.2.2.2.1 hH.1 hH.2.1
  constructor
  · intro e he
    unfold roundGraph at he
    simp only [Finset.mem_union, Finset.mem_inter] at he
    rcases he with (he | he) | he
    · exact hH.1 he
    · exact hp he
    · exact he.2
  · refine mono31_connected_mono ?_ hH.2.1
    intro e he
    unfold roundGraph
    simp [he]
theorem mono31_nofail_round {n : ℕ} (G : WeightedGraph n) (H : Finset (Edge n)) (s₀ : Fin n)
    (k : ℕ) (ε : ℝ) (α : ℝ) (hH : IsSpanner G H α) (Fs : List (Finset (Edge n)))
    (j : ℕ) (hj : j < Fs.length) :
    ∀ e ∈ roundGraph G H (trajectory G H s₀ k ε (Fs.take j)) (Fs.getD j ∅),
      ¬ fails G (profile (trajectory G H s₀ k ε Fs).rounds (j+1)) e := by
  have hlen := (traj_structure2 G H s₀ k ε Fs).1
  have hlt : j < (trajectory G H s₀ k ε Fs).rounds.length := by rw [hlen]; exact hj
  rw [mono31_profile _ j hlt, ← mono31_roundAt _ j hlt, (mono31_round G H s₀ k ε Fs j hj).1]
  obtain ⟨hKE, hKc⟩ := mono31_K G H s₀ k ε α hH (Fs.take j) (Fs.getD j ∅)
  exact mono31_nofail G _ s₀ hKE hKc
end PaceSSSP517.Certified
open PaceSSSP517.Certified in
theorem solution
    (n k : ℕ) (ε : ℝ) (G : WeightedGraph n) (H : Finset (Edge n))
    (s₀ : Fin n)
    (hparams : Parameters n k ε) (hG : Connected G.edges)
    (hH : IsSpanner G H (2 * (k : ℝ) - 1 + ε))
    (Fs : List (Finset (Edge n))) (hFs : SampleTrace G H s₀ k ε Fs)
    (hexecuted : execution (trajectory G H s₀ k ε Fs).rounds =
      (trajectory G H s₀ k ε Fs).rounds) :
    let ts := (trajectory G H s₀ k ε Fs).rounds
    ∀ r ∈ past Fs.length,
      let a := trajectory G H s₀ k ε (Fs.take (r - 1))
      let t := roundAt ts r
      let K := roundGraph G H a (Fs.getD (r - 1) ∅)
      IsShortestTree G K s₀ t.tree ∧
      (∀ x, t.d x = distance G K s₀ x) ∧
      (∀ x, edistance G K s₀ x ≠ ⊤ ∧
        ∃ p, IsWalk K s₀ x p ∧ pathCost G p = t.d x) ∧
      (∀ e ∈ K, ¬ fails G t.d e) ∧
      (r + 1 ≤ Fs.length →
        t.tree ⊆ roundGraph G H (trajectory G H s₀ k ε (Fs.take r)) (Fs.getD r ∅) ∧
        ∀ x, distance G G.edges s₀ x ≤ profile ts (r + 1) x ∧
          profile ts (r + 1) x ≤ t.d x) ∧
      (∀ e ∈ pinned G (trajectory G H s₀ k ε (Fs.take r)),
        ∀ r' ∈ past Fs.length, r < r' → ¬ fails G (profile ts r') e) ∧
      (t.bulk = true → t.stopping = false → ∀ e ∈ violators G t.d,
        ∀ r' ∈ past Fs.length, r < r' → ¬ fails G (profile ts r') e) := by
  dsimp only
  intro r hr
  have hrp := Finset.mem_Icc.mp hr
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hi : i < Fs.length := by omega
  have hT := traj_structure2 G H s₀ k ε Fs
  dsimp only at hT
  obtain ⟨hlen, -, -, hpeq, hpmono, -⟩ := hT
  obtain ⟨hd, htr, hpins⟩ := mono31_round G H s₀ k ε Fs i hi
  obtain ⟨hKE, hKc⟩ := mono31_K G H s₀ k ε _ hH (Fs.take i) (Fs.getD i ∅)
  obtain ⟨hdist, hloc, -, -, hshort⟩ := local_exact G _ s₀ hKE hKc
  have h6 : ∀ e ∈ pinned G (trajectory G H s₀ k ε (Fs.take (i+1))),
      ∀ r' ∈ past Fs.length, i + 1 < r' →
        ¬ fails G (profile (trajectory G H s₀ k ε Fs).rounds r') e := by
    intro e he r' hr' hlt
    have hr'p := Finset.mem_Icc.mp hr'
    obtain ⟨j, rfl⟩ : ∃ j, r' = j + 1 := ⟨r' - 1, by omega⟩
    have hj : j < Fs.length := by omega
    apply mono31_nofail_round G H s₀ k ε _ hH Fs j hj
    unfold roundGraph
    have : e ∈ pinned G (trajectory G H s₀ k ε (Fs.take j)) := hpmono (i+1) j (by omega) he
    simp [this]
  refine ⟨?_, ?_, ?_, ?_, ?_, h6, ?_⟩
  · rw [htr]; exact hshort
  · rw [hd]; exact hloc
  · intro x
    obtain ⟨hne, -, p, hp, hc⟩ := hdist s₀ x
    rw [hd, hloc x]
    exact ⟨hne, p, hp, hc⟩
  · rw [hd]; exact mono31_nofail G _ s₀ hKE hKc
  · intro hnext
    have hi1 : i + 1 < Fs.length := by omega
    have htreeK' : (roundAt (trajectory G H s₀ k ε Fs).rounds (i + 1)).tree ⊆
        roundGraph G H (trajectory G H s₀ k ε (Fs.take (i+1))) (Fs.getD (i+1) ∅) := by
      intro e he
      unfold roundGraph
      rw [hpeq i hi]
      simp [he]
    refine ⟨htreeK', ?_⟩
    intro x
    obtain ⟨hd', -, -⟩ := mono31_round G H s₀ k ε Fs (i+1) hi1
    obtain ⟨hK'E, hK'c⟩ := mono31_K G H s₀ k ε _ hH (Fs.take (i+1)) (Fs.getD (i+1) ∅)
    obtain ⟨hdist', hloc', -, -, -⟩ := local_exact G _ s₀ hK'E hK'c
    have hlt : i + 1 < (trajectory G H s₀ k ε Fs).rounds.length := by rw [hlen]; exact hi1
    rw [mono31_profile _ (i+1) hlt, ← mono31_roundAt _ (i+1) hlt, hd', hloc' x]
    constructor
    · exact ENNReal.toReal_mono (hdist' s₀ x).1 (mono31_edist_mono G hK'E s₀ x)
    · rw [hd, hloc x]
      rw [htr] at htreeK'
      exact ENNReal.toReal_mono (hdist s₀ x).1
        (le_trans (mono31_edist_mono G htreeK' s₀ x) (hshort.2.2.2 x).le)
  · intro hb _ e he r' hr' hlt
    apply h6 e _ r' hr' hlt
    rw [hpeq i hi]
    rw [hpins, hb] at *
    simp only [if_true] at *
    simp [he]
