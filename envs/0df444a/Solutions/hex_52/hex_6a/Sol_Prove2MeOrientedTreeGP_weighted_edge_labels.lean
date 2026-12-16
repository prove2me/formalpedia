-- Prove2me | solution 1 for Prove2MeOrientedTreeGP.weighted_edge_labels
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T21:27:15.157585+00:00
-- url     : https://prove2.me/submissions/b38c11b8-cc08-4879-8459-1daad1227170

import Definitions.hex_17.hex_18.Def_Prove2MeOrientedTreeGP
import Mathlib

namespace OTGSol

open Prove2MeOrientedTreeGP Finset

variable {V : Type*} {G : SimpleGraph V} {E : V → V → Prop}

theorem no_cycle (hG : G.IsAcyclic) (hE : Orientation G E) (f : ℕ → V) (j m : ℕ) (hjm : j ≤ m)
    (hinj : ∀ a ≤ m, ∀ b ≤ m, f a = f b → a = b) (hstep : ∀ i, i < m → E (f i) (f (i + 1)))
    (hback : E (f m) (f j)) : False := by
  have hadj : ∀ u v, E u v → G.Adj u v := fun u v h => ((hE u v).1).2 (Or.inl h)
  rcases Nat.lt_or_ge j m with hlt | hge
  · rcases Nat.lt_or_ge (j + 1) m with hlt2 | hge2
    · have hbr := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hG) (hadj _ _ hback)
      rw [SimpleGraph.isBridge_iff] at hbr
      apply hbr
      have : ∀ i, j ≤ i → i ≤ m →
          (G.deleteEdges {s(f m, f j)}).Reachable (f j) (f i) := by
        intro i hji him
        induction i with
        | zero =>
          have : j = 0 := by omega
          subst this; exact SimpleGraph.Reachable.refl _
        | succ i ih =>
          rcases Nat.eq_or_lt_of_le hji with h | h
          · rw [← h]
          · have ih' := ih (by omega) (by omega)
            refine ih'.trans (SimpleGraph.Adj.reachable ?_)
            rw [SimpleGraph.deleteEdges_adj]
            refine ⟨hadj _ _ (hstep i (by omega)), ?_⟩
            rw [Set.mem_singleton_iff, Sym2.eq_iff]
            rintro (⟨h1, -⟩ | ⟨h1, h2⟩)
            · have := hinj i (by omega) m le_rfl h1; omega
            · have e1 := hinj i (by omega) j (by omega) h1
              have e2 := hinj (i + 1) (by omega) m le_rfl h2
              omega
      exact (this m (by omega) le_rfl).symm
    · have hm : m = j + 1 := by omega
      subst hm
      exact (hE _ _).2 ⟨hstep j (by omega), hback⟩
  · have hm : m = j := by omega
    subst hm
    exact G.irrefl (hadj _ _ hback)

theorem pc_of_labels [Fintype V] {k : ℕ} {a b : V → ℕ} (hL : EdgeLabels E k a b) :
    PathCapacity E k (univ.filter (fun v => a v < b v)) := by
  intro n p _ hstep I hI
  let g : ℕ → V := fun i => if h : i < n + 1 then p ⟨i, h⟩ else p 0
  have hg : ∀ i : Fin (n + 1), g i = p i := fun i => by
    show (if h : (i : ℕ) < n + 1 then p ⟨i, h⟩ else p 0) = p i
    rw [dif_pos i.2]
  have tele : ∀ m ≤ n, ∑ i ∈ range (m + 1), ((b (g i) : ℤ) - a (g i)) ≤ b (g m) - a (g 0) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      have h1 := ih (by omega)
      have h2 : b (g m) ≤ a (g (m + 1)) := by
        have := hstep ⟨m, by omega⟩
        have e1 : g m = p (Fin.castSucc ⟨m, by omega⟩) := hg ⟨m, by omega⟩
        have e2 : g (m + 1) = p (Fin.succ ⟨m, by omega⟩) := hg ⟨m + 1, by omega⟩
        rw [e1, e2]
        exact hL.2 _ _ this
      have h2' : (b (g m) : ℤ) ≤ a (g (m + 1)) := by exact_mod_cast h2
      linarith
  have hIc : (I.card : ℤ) ≤ ∑ i : Fin (n + 1), ((b (p i) : ℤ) - a (p i)) := by
    calc (I.card : ℤ) = ∑ i ∈ I, (1 : ℤ) := by simp
      _ ≤ ∑ i ∈ I, ((b (p i) : ℤ) - a (p i)) := sum_le_sum (fun i hi => by
          have := hI i hi
          simp only [mem_filter, mem_univ, true_and] at this
          omega)
      _ ≤ ∑ i : Fin (n + 1), ((b (p i) : ℤ) - a (p i)) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => by
            have := (hL.1 (p i)).1; omega)
  have hsum : ∑ i : Fin (n + 1), ((b (p i) : ℤ) - a (p i)) =
      ∑ i ∈ range (n + 1), ((b (g i) : ℤ) - a (g i)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => ((b (g i) : ℤ) - a (g i)))]
    exact sum_congr rfl (fun i _ => by rw [hg i])
  have h3 := tele n le_rfl
  have h4 := (hL.1 (g n)).2.1
  have h4' : (b (g n) : ℤ) ≤ k := by exact_mod_cast h4
  have h5 : (0 : ℤ) ≤ a (g 0) := by positivity
  have : (I.card : ℤ) ≤ k := by linarith
  exact_mod_cast this

section paths

variable (E)

def PathTo (v : V) (f : ℕ → V) (n : ℕ) : Prop :=
  (∀ a ≤ n, ∀ b ≤ n, f a = f b → a = b) ∧ (∀ i, i < n → E (f i) (f (i + 1))) ∧ f n = v

open Classical in
noncomputable def Cnt (S : Finset V) (f : ℕ → V) (n : ℕ) : ℕ :=
  ((range (n + 1)).filter (fun i => f i ∈ S)).card

def vals (S : Finset V) (v : V) : Set ℕ := {c | ∃ f n, PathTo E v f n ∧ c = Cnt S f n}

noncomputable def bS (S : Finset V) (v : V) : ℕ := sSup (vals E S v)

variable {E}

theorem cnt_le {k : ℕ} {S : Finset V} (hS : PathCapacity E k S) {v : V} {f : ℕ → V} {n : ℕ}
    (hp : PathTo E v f n) : Cnt S f n ≤ k := by
  classical
  have h := hS n (fun i => f i) (fun i j hij => Fin.ext (hp.1 i (by omega) j (by omega) hij))
    (fun i => hp.2.1 i i.2) ((univ : Finset (Fin (n + 1))).filter (fun i : Fin (n + 1) => f (i : ℕ) ∈ S))
    (fun i hi => (mem_filter.1 hi).2)
  have e : ((univ : Finset (Fin (n + 1))).filter (fun i : Fin (n + 1) => f (i : ℕ) ∈ S)).map Fin.valEmbedding =
      (range (n + 1)).filter (fun i => f i ∈ S) := by
    ext i
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j.2, hj⟩
    · rintro ⟨hi, hS⟩; exact ⟨⟨i, hi⟩, hS, rfl⟩
  unfold Cnt
  rw [← e, card_map]
  convert h

theorem triv_path (v : V) : PathTo E v (fun _ => v) 0 :=
  ⟨fun a ha b hb _ => by omega, fun i hi => absurd hi (Nat.not_lt_zero _), rfl⟩

theorem vals_bdd {k : ℕ} {S : Finset V} (hS : PathCapacity E k S) (v : V) :
    BddAbove (vals E S v) := ⟨k, by rintro c ⟨f, n, hp, rfl⟩; exact cnt_le hS hp⟩

theorem vals_ne (S : Finset V) (v : V) : (vals E S v).Nonempty :=
  ⟨_, fun _ => v, 0, triv_path v, rfl⟩

theorem bS_le {k : ℕ} {S : Finset V} (hS : PathCapacity E k S) (v : V) : bS E S v ≤ k := by
  obtain ⟨f, n, hp, he⟩ := Nat.sSup_mem (vals_ne S v) (vals_bdd hS v)
  rw [bS, he]; exact cnt_le hS hp

open Classical in
theorem ind_le_bS {k : ℕ} {S : Finset V} (hS : PathCapacity E k S) (v : V) :
    (if v ∈ S then 1 else 0) ≤ bS E S v := by
  have := le_csSup (vals_bdd hS v) ⟨fun _ => v, 0, triv_path v, rfl⟩
  refine le_trans ?_ this
  unfold Cnt
  split_ifs with h
  · exact card_pos.2 ⟨0, by simp [h]⟩
  · exact Nat.zero_le _

open Classical in
theorem extend (hG : G.IsAcyclic) (hE : Orientation G E) {k : ℕ} {S : Finset V}
    (hS : PathCapacity E k S) {u v : V} (huv : E u v) :
    bS E S u + (if v ∈ S then 1 else 0) ≤ bS E S v := by
  obtain ⟨f, n, hp, he⟩ := Nat.sSup_mem (vals_ne (E := E) S u) (vals_bdd hS u)
  let f' : ℕ → V := fun i => if i = n + 1 then v else f i
  have hf'1 : ∀ i ≤ n, f' i = f i := fun i hi => by simp [f']; omega
  have hf'2 : f' (n + 1) = v := by simp [f']
  have hvnot : ∀ b ≤ n, f b ≠ v := by
    intro b hb hfb
    apply no_cycle hG hE f b n hb hp.1 hp.2.1
    rw [hp.2.2, hfb]; exact huv
  have hp' : PathTo E v f' (n + 1) := by
    refine ⟨?_, ?_, hf'2⟩
    · intro a ha b hb hab
      rcases Nat.lt_or_ge a (n + 1) with ha' | ha' <;> rcases Nat.lt_or_ge b (n + 1) with hb' | hb'
      · rw [hf'1 a (by omega), hf'1 b (by omega)] at hab
        exact hp.1 a (by omega) b (by omega) hab
      · rw [hf'1 a (by omega), show b = n + 1 by omega, hf'2] at hab
        exact absurd hab (hvnot a (by omega))
      · rw [hf'1 b (by omega), show a = n + 1 by omega, hf'2] at hab
        exact absurd hab.symm (hvnot b (by omega))
      · omega
    · intro i hi
      rcases Nat.lt_or_ge i n with hi' | hi'
      · rw [hf'1 i (by omega), hf'1 (i + 1) (by omega)]; exact hp.2.1 i hi'
      · rw [show i = n by omega, hf'1 n le_rfl, hf'2, hp.2.2]; exact huv
  have hc : Cnt S f' (n + 1) = Cnt S f n + (if v ∈ S then 1 else 0) := by
    unfold Cnt
    rw [range_add_one, filter_insert, hf'2]
    have e : (range (n + 1)).filter (fun i => f' i ∈ S) = (range (n + 1)).filter (fun i => f i ∈ S) :=
      filter_congr (fun i hi => by rw [hf'1 i (by simp at hi; omega)])
    split_ifs with h
    · rw [card_insert_of_notMem (by simp), e]
    · rw [e, add_zero]
  have := le_csSup (vals_bdd hS v) ⟨f', n + 1, hp', rfl⟩
  rw [hc, ← he] at this
  exact this

end paths

end OTGSol

theorem solution {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree)
    (E : V → V → Prop) (hE : Prove2MeOrientedTreeGP.Orientation G E) (k : ℕ) (_hk : 1 ≤ k)
    (w : V → ℝ) :
    sSup {x | ∃ S : Finset V, Prove2MeOrientedTreeGP.PathCapacity E k S ∧ x=∑ v ∈ S, w v} =
    sSup {x | ∃ a b : V → ℕ, Prove2MeOrientedTreeGP.EdgeLabels E k a b ∧
      x=∑ v, w v*((b v-a v : ℕ) : ℝ)} := by
  classical
  congr 1
  ext x
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨fun v => OTGSol.bS E S v - (if v ∈ S then 1 else 0), fun v => OTGSol.bS E S v,
      ⟨fun v => ⟨Nat.sub_le _ _, OTGSol.bS_le hS v, by simp only []; split_ifs <;> omega⟩,
        fun u v huv => ?_⟩, ?_⟩
    · have := OTGSol.extend hG.isAcyclic hE hS huv
      simp only
      omega
    · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ S)]
      have h1 : Finset.univ.filter (fun v => v ∈ S) = S := by ext v; simp
      rw [h1]
      have h2 : ∑ v ∈ Finset.univ.filter (fun v => v ∉ S),
          w v * ((OTGSol.bS E S v - (OTGSol.bS E S v - if v ∈ S then 1 else 0) : ℕ) : ℝ) = 0 :=
        Finset.sum_eq_zero (fun v hv => by
          rw [Finset.mem_filter] at hv
          simp [hv.2])
      rw [h2, add_zero]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      have := OTGSol.ind_le_bS hS v
      simp only [hv, if_true] at this ⊢
      have e : OTGSol.bS E S v - (OTGSol.bS E S v - 1) = 1 := by omega
      rw [e]; simp
  · rintro ⟨a, b, hL, rfl⟩
    refine ⟨Finset.univ.filter (fun v => a v < b v), OTGSol.pc_of_labels hL, ?_⟩
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have := (hL.1 v).2.2
    split_ifs with h
    · have e : b v - a v = 1 := by omega
      rw [e]; simp
    · have e : b v - a v = 0 := by omega
      rw [e]; simp
