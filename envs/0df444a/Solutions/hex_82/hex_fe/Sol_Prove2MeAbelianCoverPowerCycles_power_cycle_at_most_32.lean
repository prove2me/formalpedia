-- Prove2me | solution 1 for Prove2MeAbelianCoverPowerCycles.power_cycle_at_most_32
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:42:20.907814+00:00
-- url     : https://prove2.me/submissions/ac688614-8b28-4a72-9268-ccd7f9efea3a

import Definitions.hex_47.hex_a0.Def_Prove2MeAbelianCoverPowerCycles

open Prove2MeAbelianCoverPowerCycles

open scoped BigOperators

namespace P2M_82febcd2

theorem cycle_of_fun {V : Type*} {G : SimpleGraph V} {n : ℕ} (f : Fin (n+3) → V)
    (hinj : Function.Injective f) (hadj : ∀ i : Fin (n+3), G.Adj (f i) (f (i+1))) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = n + 3 := by
  have hc : SimpleGraph.IsContained (SimpleGraph.cycleGraph (n+3)) G := by
    refine ⟨⟨⟨f, fun {u v} huv => ?_⟩, hinj⟩⟩
    rw [SimpleGraph.cycleGraph_adj] at huv
    rcases huv with h | h
    · have : u = v + 1 := by rw [← h]; abel
      subst this; exact (hadj v).symm
    · have : v = u + 1 := by rw [← h]; abel
      subst this; exact hadj u
  exact (SimpleGraph.cycleGraph_isContained_iff (by omega)).mp hc

section Generic

variable {A : Type*} [AddCommGroup A]

def ev (X Y : A) (v : ℤ × ℤ) : A := v.1 • X + v.2 • Y

lemma ev_add (X Y : A) (u v : ℤ × ℤ) : ev X Y (u + v) = ev X Y u + ev X Y v := by
  simp only [ev, Prod.fst_add, Prod.snd_add, add_smul]; abel

lemma ev_neg (X Y : A) (u : ℤ × ℤ) : ev X Y (-u) = -ev X Y u := by
  simp only [ev, Prod.fst_neg, Prod.snd_neg, neg_smul]; abel

lemma ev_sub (X Y : A) (u v : ℤ × ℤ) : ev X Y (u - v) = ev X Y u - ev X Y v := by
  rw [sub_eq_add_neg, ev_add, ev_neg, ← sub_eq_add_neg]

lemma ev_smul (X Y : A) (m : ℤ) (u : ℤ × ℤ) : ev X Y (m • u) = m • ev X Y u := by
  simp only [ev, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, smul_add]

def stepShift (b b' : Fin 5) : Option (ℤ × ℤ) :=
  match b.val, b'.val with
  | 1, 4 => some (0, 0)
  | 4, 1 => some (0, 0)
  | 4, 0 => some (0, 0)
  | 0, 4 => some (0, 0)
  | 1, 2 => some (1, 0)
  | 2, 1 => some (-1, 0)
  | 2, 0 => some (0, 0)
  | 0, 2 => some (0, 0)
  | 1, 3 => some (0, 1)
  | 3, 1 => some (0, -1)
  | 3, 0 => some (0, 0)
  | 0, 3 => some (0, 0)
  | _, _ => none

def stepOKb (net : ℤ × ℤ) (b b' : Fin 5) (p p' : ℤ × ℤ) : Bool :=
  match stepShift b b' with
  | some δ => decide (p' = p + δ) || decide (p' = p + δ - net)
  | none => false

def certOKb (net : ℤ × ℤ) (Bad : List (ℤ × ℤ)) (c : ℤ × ℤ) : Bool :=
  ([0, 1, -1] : List ℤ).any (fun m => Bad.contains (c + m • net) || Bad.contains (-(c + m • net)))

theorem generic_cycle {V : Type*} (G : SimpleGraph V) (ψ : Fin 5 × A → V)
    (hψ : Function.Injective ψ) (X Y : A)
    (hadj : ∀ (b b' : Fin 5) (δ : ℤ × ℤ) (a : A), stepShift b b' = some δ →
      G.Adj (ψ (b, a)) (ψ (b', a + ev X Y δ)))
    (n : ℕ) (base : Fin (n+3) → Fin 5) (P : Fin (n+3) → ℤ × ℤ) (net : ℤ × ℤ)
    (hnet : ev X Y net = 0)
    (hstep : ∀ i : Fin (n+3), stepOKb net (base i) (base (i+1)) (P i) (P (i+1)) = true)
    (Bad : List (ℤ × ℤ)) (hBad : ∀ v ∈ Bad, ev X Y v ≠ 0)
    (hcert : ∀ i j : Fin (n+3), i ≠ j → base i = base j → certOKb net Bad (P i - P j) = true) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = n + 3 := by
  refine cycle_of_fun (fun i => ψ (base i, ev X Y (P i))) ?_ ?_
  · intro i j hij
    by_contra hne
    have h1 := hψ hij
    simp only [Prod.mk.injEq] at h1
    obtain ⟨hb, hv⟩ := h1
    have hc := hcert i j hne hb
    simp only [certOKb, List.any_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hc
    obtain ⟨m, -, hmem⟩ := hc
    have h0 : ev X Y (P i - P j + m • net) = 0 := by
      rw [ev_add, ev_sub, ev_smul, hnet, hv, sub_self, smul_zero, add_zero]
    rcases hmem with hmem | hmem
    · exact hBad _ hmem h0
    · exact hBad _ hmem (by rw [ev_neg, h0, neg_zero])
  · intro i
    have h := hstep i
    unfold stepOKb at h
    rcases hs : stepShift (base i) (base (i+1)) with _ | δ
    · rw [hs] at h; exact absurd h (by simp)
    · rw [hs] at h
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      have hev : ev X Y (P (i+1)) = ev X Y (P i) + ev X Y δ := by
        rcases h with h | h
        · rw [h, ev_add]
        · rw [h, ev_sub, ev_add, hnet, sub_zero]
      show G.Adj (ψ (base i, ev X Y (P i))) (ψ (base (i+1), ev X Y (P (i+1))))
      rw [hev]
      exact hadj _ _ _ _ hs

theorem leaf0 {V : Type*} (G : SimpleGraph V) (ψ : Fin 5 × A → V)
    (hψ : Function.Injective ψ) (X Y : A)
    (hadj : ∀ (b b' : Fin 5) (δ : ℤ × ℤ) (a : A), stepShift b b' = some δ →
      G.Adj (ψ (b, a)) (ψ (b', a + ev X Y δ)))
    (hpos : ev X Y (0, 1) = 0) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 4 :=
  generic_cycle G ψ hψ X Y hadj 1 ![1, 4, 0, 3]
    ![(0, 0), (0, 0), (0, 0), (0, 0)]
    (0, -1) (by rw [show ((0, -1) : ℤ × ℤ) = (-1 : ℤ) • (0, 1) by decide, ev_smul, hpos, smul_zero])
    (by decide) []
    (by simp)
    (by decide)

theorem leaf1 {V : Type*} (G : SimpleGraph V) (ψ : Fin 5 × A → V)
    (hψ : Function.Injective ψ) (X Y : A)
    (hadj : ∀ (b b' : Fin 5) (δ : ℤ × ℤ) (a : A), stepShift b b' = some δ →
      G.Adj (ψ (b, a)) (ψ (b', a + ev X Y δ)))
    (hpos : ev X Y (1, -1) = 0) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 4 :=
  generic_cycle G ψ hψ X Y hadj 1 ![1, 2, 0, 3]
    ![(0, 0), (1, 0), (1, 0), (1, 0)]
    (1, -1) (by rw [show ((1, -1) : ℤ × ℤ) = (1 : ℤ) • (1, -1) by decide, ev_smul, hpos, smul_zero])
    (by decide) []
    (by simp)
    (by decide)

theorem leaf2 {V : Type*} (G : SimpleGraph V) (ψ : Fin 5 × A → V)
    (hψ : Function.Injective ψ) (X Y : A)
    (hadj : ∀ (b b' : Fin 5) (δ : ℤ × ℤ) (a : A), stepShift b b' = some δ →
      G.Adj (ψ (b, a)) (ψ (b', a + ev X Y δ)))
    (hpos : ev X Y (1, 0) = 0) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 4 :=
  generic_cycle G ψ hψ X Y hadj 1 ![1, 4, 0, 2]
    ![(0, 0), (0, 0), (0, 0), (0, 0)]
    (-1, 0) (by rw [show ((-1, 0) : ℤ × ℤ) = (-1 : ℤ) • (1, 0) by decide, ev_smul, hpos, smul_zero])
    (by decide) []
    (by simp)
    (by decide)

theorem leaf3 {V : Type*} (G : SimpleGraph V) (ψ : Fin 5 × A → V)
    (hψ : Function.Injective ψ) (X Y : A)
    (hadj : ∀ (b b' : Fin 5) (δ : ℤ × ℤ) (a : A), stepShift b b' = some δ →
      G.Adj (ψ (b, a)) (ψ (b', a + ev X Y δ)))
    (hpos : ev X Y (2, -1) = 0)
    (hb0 : ev X Y (1, 0) ≠ 0) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8 :=
  generic_cycle G ψ hψ X Y hadj 5 ![1, 2, 0, 4, 1, 2, 0, 3]
    ![(0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (2, 0), (2, 0), (2, 0)]
    (2, -1) (by rw [show ((2, -1) : ℤ × ℤ) = (1 : ℤ) • (2, -1) by decide, ev_smul, hpos, smul_zero])
    (by decide) [(1, 0)]
    (by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl; assumption)
    (by decide)

theorem leaf4 {V : Type*} (G : SimpleGraph V) (ψ : Fin 5 × A → V)
    (hψ : Function.Injective ψ) (X Y : A)
    (hadj : ∀ (b b' : Fin 5) (δ : ℤ × ℤ) (a : A), stepShift b b' = some δ →
      G.Adj (ψ (b, a)) (ψ (b', a + ev X Y δ)))
    (hpos : ev X Y (2, -2) = 0)
    (hb0 : ev X Y (1, -1) ≠ 0) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8 :=
  generic_cycle G ψ hψ X Y hadj 5 ![1, 2, 0, 3, 1, 2, 0, 3]
    ![(0, 0), (1, 0), (1, 0), (1, 0), (1, -1), (2, -1), (2, -1), (2, -1)]
    (2, -2) (by rw [show ((2, -2) : ℤ × ℤ) = (1 : ℤ) • (2, -2) by decide, ev_smul, hpos, smul_zero])
    (by decide) [(1, -1)]
    (by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl; assumption)
    (by decide)

theorem leaf5 {V : Type*} (G : SimpleGraph V) (ψ : Fin 5 × A → V)
    (hψ : Function.Injective ψ) (X Y : A)
    (hadj : ∀ (b b' : Fin 5) (δ : ℤ × ℤ) (a : A), stepShift b b' = some δ →
      G.Adj (ψ (b, a)) (ψ (b', a + ev X Y δ)))
    (hpos : ev X Y (1, 1) = 0)
    (hb0 : ev X Y (1, 0) ≠ 0) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8 :=
  generic_cycle G ψ hψ X Y hadj 5 ![1, 4, 0, 2, 1, 4, 0, 3]
    ![(0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)]
    (-1, -1) (by rw [show ((-1, -1) : ℤ × ℤ) = (-1 : ℤ) • (1, 1) by decide, ev_smul, hpos, smul_zero])
    (by decide) [(1, 0)]
    (by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl; assumption)
    (by decide)

theorem leaf6 {V : Type*} (G : SimpleGraph V) (ψ : Fin 5 × A → V)
    (hψ : Function.Injective ψ) (X Y : A)
    (hadj : ∀ (b b' : Fin 5) (δ : ℤ × ℤ) (a : A), stepShift b b' = some δ →
      G.Adj (ψ (b, a)) (ψ (b', a + ev X Y δ)))
    (hpos : ev X Y (2, 0) = 0)
    (hb0 : ev X Y (1, 0) ≠ 0) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8 :=
  generic_cycle G ψ hψ X Y hadj 5 ![1, 4, 0, 2, 1, 4, 0, 2]
    ![(0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)]
    (-2, 0) (by rw [show ((-2, 0) : ℤ × ℤ) = (-1 : ℤ) • (2, 0) by decide, ev_smul, hpos, smul_zero])
    (by decide) [(1, 0)]
    (by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl; assumption)
    (by decide)

theorem leaf7 {V : Type*} (G : SimpleGraph V) (ψ : Fin 5 × A → V)
    (hψ : Function.Injective ψ) (X Y : A)
    (hadj : ∀ (b b' : Fin 5) (δ : ℤ × ℤ) (a : A), stepShift b b' = some δ →
      G.Adj (ψ (b, a)) (ψ (b', a + ev X Y δ)))
    (hpos : ev X Y (1, -2) = 0)
    (hb0 : ev X Y (0, 1) ≠ 0) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8 :=
  generic_cycle G ψ hψ X Y hadj 5 ![1, 3, 0, 4, 1, 3, 0, 2]
    ![(0, 0), (0, 1), (0, 1), (0, 1), (0, 1), (0, 2), (0, 2), (0, 2)]
    (-1, 2) (by rw [show ((-1, 2) : ℤ × ℤ) = (-1 : ℤ) • (1, -2) by decide, ev_smul, hpos, smul_zero])
    (by decide) [(0, 1)]
    (by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl; assumption)
    (by decide)

theorem leaf8 {V : Type*} (G : SimpleGraph V) (ψ : Fin 5 × A → V)
    (hψ : Function.Injective ψ) (X Y : A)
    (hadj : ∀ (b b' : Fin 5) (δ : ℤ × ℤ) (a : A), stepShift b b' = some δ →
      G.Adj (ψ (b, a)) (ψ (b', a + ev X Y δ)))
    (hpos : ev X Y (0, 2) = 0)
    (hb0 : ev X Y (0, 1) ≠ 0) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8 :=
  generic_cycle G ψ hψ X Y hadj 5 ![1, 4, 0, 3, 1, 4, 0, 3]
    ![(0, 0), (0, 0), (0, 0), (0, 0), (0, -1), (0, -1), (0, -1), (0, -1)]
    (0, -2) (by rw [show ((0, -2) : ℤ × ℤ) = (-1 : ℤ) • (0, 2) by decide, ev_smul, hpos, smul_zero])
    (by decide) [(0, 1)]
    (by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl; assumption)
    (by decide)

theorem leaf9 {V : Type*} (G : SimpleGraph V) (ψ : Fin 5 × A → V)
    (hψ : Function.Injective ψ) (X Y : A)
    (hadj : ∀ (b b' : Fin 5) (δ : ℤ × ℤ) (a : A), stepShift b b' = some δ →
      G.Adj (ψ (b, a)) (ψ (b', a + ev X Y δ)))
    (hpos : ev X Y (1, 2) = 0)
    (hb0 : ev X Y (0, 1) ≠ 0)
    (hb1 : ev X Y (0, 2) ≠ 0)
    (hb2 : ev X Y (1, -2) ≠ 0)
    (hb3 : ev X Y (1, -1) ≠ 0)
    (hb4 : ev X Y (1, 0) ≠ 0) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 16 :=
  generic_cycle G ψ hψ X Y hadj 13 ![1, 2, 0, 4, 1, 3, 0, 2, 1, 3, 0, 4, 1, 2, 0, 4]
    ![(0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 1), (1, 1), (1, 1), (0, 1), (0, 2), (0, 2), (0, 2), (0, 2), (1, 2), (1, 2), (1, 2)]
    (1, 2) (by rw [show ((1, 2) : ℤ × ℤ) = (1 : ℤ) • (1, 2) by decide, ev_smul, hpos, smul_zero])
    (by decide) [(0, 1), (0, 2), (1, -2), (1, -1), (1, 0)]
    (by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
    (by decide)

theorem leaf10 {V : Type*} (G : SimpleGraph V) (ψ : Fin 5 × A → V)
    (hψ : Function.Injective ψ) (X Y : A)
    (hadj : ∀ (b b' : Fin 5) (δ : ℤ × ℤ) (a : A), stepShift b b' = some δ →
      G.Adj (ψ (b, a)) (ψ (b', a + ev X Y δ)))
    (hpos : ev X Y (3, -1) = 0)
    (hb0 : ev X Y (0, 1) ≠ 0)
    (hb1 : ev X Y (1, -1) ≠ 0)
    (hb2 : ev X Y (1, 0) ≠ 0)
    (hb3 : ev X Y (2, -2) ≠ 0)
    (hb4 : ev X Y (2, -1) ≠ 0) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 16 :=
  generic_cycle G ψ hψ X Y hadj 13 ![1, 4, 0, 2, 1, 3, 0, 2, 1, 3, 0, 2, 1, 4, 0, 3]
    ![(0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (-1, 1), (-1, 1), (-1, 1), (-2, 1), (-2, 2), (-2, 2), (-2, 2), (-3, 2), (-3, 2), (-3, 2), (-3, 2)]
    (-3, 1) (by rw [show ((-3, 1) : ℤ × ℤ) = (-1 : ℤ) • (3, -1) by decide, ev_smul, hpos, smul_zero])
    (by decide) [(0, 1), (1, -1), (1, 0), (2, -2), (2, -1)]
    (by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
    (by decide)

theorem leaf11 {V : Type*} (G : SimpleGraph V) (ψ : Fin 5 × A → V)
    (hψ : Function.Injective ψ) (X Y : A)
    (hadj : ∀ (b b' : Fin 5) (δ : ℤ × ℤ) (a : A), stepShift b b' = some δ →
      G.Adj (ψ (b, a)) (ψ (b', a + ev X Y δ)))
    (hpos : ev X Y (2, 1) = 0)
    (hb0 : ev X Y (0, 1) ≠ 0)
    (hb1 : ev X Y (0, 2) ≠ 0)
    (hb2 : ev X Y (1, 0) ≠ 0)
    (hb3 : ev X Y (1, 1) ≠ 0)
    (hb4 : ev X Y (1, 2) ≠ 0) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 16 :=
  generic_cycle G ψ hψ X Y hadj 13 ![1, 2, 0, 4, 1, 3, 0, 4, 1, 3, 0, 4, 1, 2, 0, 3]
    ![(0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 1), (1, 1), (1, 1), (1, 1), (1, 2), (1, 2), (1, 2), (1, 2), (2, 2), (2, 2), (2, 2)]
    (2, 1) (by rw [show ((2, 1) : ℤ × ℤ) = (1 : ℤ) • (2, 1) by decide, ev_smul, hpos, smul_zero])
    (by decide) [(0, 1), (0, 2), (1, 0), (1, 1), (1, 2)]
    (by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
    (by decide)

theorem leaf12 {V : Type*} (G : SimpleGraph V) (ψ : Fin 5 × A → V)
    (hψ : Function.Injective ψ) (X Y : A)
    (hadj : ∀ (b b' : Fin 5) (δ : ℤ × ℤ) (a : A), stepShift b b' = some δ →
      G.Adj (ψ (b, a)) (ψ (b', a + ev X Y δ)))
    (hpos : ev X Y (3, 0) = 0)
    (hb0 : ev X Y (1, -1) ≠ 0)
    (hb1 : ev X Y (1, 0) ≠ 0)
    (hb2 : ev X Y (2, -1) ≠ 0)
    (hb3 : ev X Y (2, 0) ≠ 0)
    (hb4 : ev X Y (3, -1) ≠ 0) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 16 :=
  generic_cycle G ψ hψ X Y hadj 13 ![1, 4, 0, 2, 1, 4, 0, 2, 1, 3, 0, 2, 1, 4, 0, 3]
    ![(0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 1), (-2, 1), (-2, 1), (-3, 1), (-3, 1), (-3, 1), (-3, 1)]
    (-3, 0) (by rw [show ((-3, 0) : ℤ × ℤ) = (-1 : ℤ) • (3, 0) by decide, ev_smul, hpos, smul_zero])
    (by decide) [(1, -1), (1, 0), (2, -1), (2, 0), (3, -1)]
    (by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
    (by decide)

theorem leaf13 {V : Type*} (G : SimpleGraph V) (ψ : Fin 5 × A → V)
    (hψ : Function.Injective ψ) (X Y : A)
    (hadj : ∀ (b b' : Fin 5) (δ : ℤ × ℤ) (a : A), stepShift b b' = some δ →
      G.Adj (ψ (b, a)) (ψ (b', a + ev X Y δ)))
    (hb0 : ev X Y (0, 1) ≠ 0)
    (hb1 : ev X Y (0, 2) ≠ 0)
    (hb2 : ev X Y (1, -2) ≠ 0)
    (hb3 : ev X Y (1, -1) ≠ 0)
    (hb4 : ev X Y (1, 0) ≠ 0)
    (hb5 : ev X Y (1, 1) ≠ 0)
    (hb6 : ev X Y (1, 2) ≠ 0)
    (hb7 : ev X Y (2, -2) ≠ 0)
    (hb8 : ev X Y (2, -1) ≠ 0)
    (hb9 : ev X Y (2, 0) ≠ 0)
    (hb10 : ev X Y (2, 1) ≠ 0)
    (hb11 : ev X Y (3, -1) ≠ 0)
    (hb12 : ev X Y (3, 0) ≠ 0) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 32 :=
  generic_cycle G ψ hψ X Y hadj 29 ![1, 4, 0, 2, 1, 4, 0, 2, 1, 4, 0, 2, 1, 3, 0, 4, 1, 2, 0, 4, 1, 3, 0, 4, 1, 2, 0, 3, 1, 2, 0, 3]
    ![(0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-2, 0), (-3, 0), (-3, 1), (-3, 1), (-3, 1), (-3, 1), (-2, 1), (-2, 1), (-2, 1), (-2, 1), (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-1, 2), (-1, 2), (-1, 2), (-1, 1), (0, 1), (0, 1), (0, 1)]
    (0, 0) (by simp [ev])
    (by decide) [(0, 1), (0, 2), (1, -2), (1, -1), (1, 0), (1, 1), (1, 2), (2, -2), (2, -1), (2, 0), (2, 1), (3, -1), (3, 0)]
    (by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    (by decide)

theorem main_comb {V : Type*} (G : SimpleGraph V) (ψ : Fin 5 × A → V)
    (hψ : Function.Injective ψ) (X Y : A)
    (hadj : ∀ (b b' : Fin 5) (δ : ℤ × ℤ) (a : A), stepShift b b' = some δ →
      G.Adj (ψ (b, a)) (ψ (b', a + ev X Y δ))) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧
      (p.length = 4 ∨ p.length = 8 ∨ p.length = 16 ∨ p.length = 32) := by
  by_cases h0 : ev X Y (0, 1) = 0
  · obtain ⟨v, p, hp, hl⟩ := leaf0 G ψ hψ X Y hadj h0
    exact ⟨v, p, hp, by rw [hl]; exact Or.inl rfl⟩
  · 
    by_cases h1 : ev X Y (1, -1) = 0
    · obtain ⟨v, p, hp, hl⟩ := leaf1 G ψ hψ X Y hadj h1
      exact ⟨v, p, hp, by rw [hl]; exact Or.inl rfl⟩
    · 
      by_cases h2 : ev X Y (1, 0) = 0
      · obtain ⟨v, p, hp, hl⟩ := leaf2 G ψ hψ X Y hadj h2
        exact ⟨v, p, hp, by rw [hl]; exact Or.inl rfl⟩
      · 
        by_cases h3 : ev X Y (2, -1) = 0
        · obtain ⟨v, p, hp, hl⟩ := leaf3 G ψ hψ X Y hadj h3 h2
          exact ⟨v, p, hp, by rw [hl]; exact Or.inr (Or.inl rfl)⟩
        · 
          by_cases h4 : ev X Y (2, -2) = 0
          · obtain ⟨v, p, hp, hl⟩ := leaf4 G ψ hψ X Y hadj h4 h1
            exact ⟨v, p, hp, by rw [hl]; exact Or.inr (Or.inl rfl)⟩
          · 
            by_cases h5 : ev X Y (1, 1) = 0
            · obtain ⟨v, p, hp, hl⟩ := leaf5 G ψ hψ X Y hadj h5 h2
              exact ⟨v, p, hp, by rw [hl]; exact Or.inr (Or.inl rfl)⟩
            · 
              by_cases h6 : ev X Y (2, 0) = 0
              · obtain ⟨v, p, hp, hl⟩ := leaf6 G ψ hψ X Y hadj h6 h2
                exact ⟨v, p, hp, by rw [hl]; exact Or.inr (Or.inl rfl)⟩
              · 
                by_cases h7 : ev X Y (1, -2) = 0
                · obtain ⟨v, p, hp, hl⟩ := leaf7 G ψ hψ X Y hadj h7 h0
                  exact ⟨v, p, hp, by rw [hl]; exact Or.inr (Or.inl rfl)⟩
                · 
                  by_cases h8 : ev X Y (0, 2) = 0
                  · obtain ⟨v, p, hp, hl⟩ := leaf8 G ψ hψ X Y hadj h8 h0
                    exact ⟨v, p, hp, by rw [hl]; exact Or.inr (Or.inl rfl)⟩
                  · 
                    by_cases h9 : ev X Y (1, 2) = 0
                    · obtain ⟨v, p, hp, hl⟩ := leaf9 G ψ hψ X Y hadj h9 h0 h8 h7 h1 h2
                      exact ⟨v, p, hp, by rw [hl]; exact Or.inr (Or.inr (Or.inl rfl))⟩
                    · 
                      by_cases h10 : ev X Y (3, -1) = 0
                      · obtain ⟨v, p, hp, hl⟩ := leaf10 G ψ hψ X Y hadj h10 h0 h1 h2 h4 h3
                        exact ⟨v, p, hp, by rw [hl]; exact Or.inr (Or.inr (Or.inl rfl))⟩
                      · 
                        by_cases h11 : ev X Y (2, 1) = 0
                        · obtain ⟨v, p, hp, hl⟩ := leaf11 G ψ hψ X Y hadj h11 h0 h8 h2 h5 h9
                          exact ⟨v, p, hp, by rw [hl]; exact Or.inr (Or.inr (Or.inl rfl))⟩
                        · 
                          by_cases h12 : ev X Y (3, 0) = 0
                          · obtain ⟨v, p, hp, hl⟩ := leaf12 G ψ hψ X Y hadj h12 h1 h2 h3 h6 h10
                            exact ⟨v, p, hp, by rw [hl]; exact Or.inr (Or.inr (Or.inl rfl))⟩
                          · 
                            obtain ⟨v, p, hp, hl⟩ := leaf13 G ψ hψ X Y hadj h0 h8 h7 h1 h2 h5 h9 h4 h3 h6 h11 h10 h12
                            exact ⟨v, p, hp, by rw [hl]; exact Or.inr (Or.inr (Or.inr rfl))⟩

end Generic

theorem gauge {A : Type*} [AddCommGroup A] (w : Fin 5 → Fin 5 → A) (hw : AntisymmetricVoltage w) :
    ∃ ψ : Fin 5 × A → Fin 5 × A, Function.Injective ψ ∧
      ∀ (b b' : Fin 5) (δ : ℤ × ℤ) (a : A), stepShift b b' = some δ →
        (cover w hw).Adj (ψ (b, a))
          (ψ (b', a + ev (w 1 2 - w 0 2 + w 0 4 + w 4 1) (w 1 3 - w 0 3 + w 0 4 + w 4 1) δ)) := by
  let g : Fin 5 → A := ![0, -(w 0 4 + w 4 1), -w 0 2, -w 0 3, -w 0 4]
  refine ⟨fun x => (x.1, x.2 - g x.1), ?_, ?_⟩
  · rintro ⟨b, a⟩ ⟨b', a'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [sub_left_inj] at h
    rw [h]
  · have h14 : w 1 4 = -w 4 1 := hw 4 1
    have h40 : w 4 0 = -w 0 4 := hw 0 4
    have h21 : w 2 1 = -w 1 2 := hw 1 2
    have h20 : w 2 0 = -w 0 2 := hw 0 2
    have h31 : w 3 1 = -w 1 3 := hw 1 3
    have h30 : w 3 0 = -w 0 3 := hw 0 3
    intro b b' δ a h
    refine ⟨?_, ?_⟩
    · show BaseAdjacent b b'
      unfold BaseAdjacent baseEdges
      fin_cases b <;> fin_cases b' <;> simp [stepShift] at h <;> decide
    · fin_cases b <;> fin_cases b' <;> simp [stepShift] at h <;> subst h <;>
        simp [ev, g, h14, h40, h21, h20, h31, h30] <;> abel

end P2M_82febcd2

open P2M_82febcd2 in
theorem solution (A : Type*) [AddCommGroup A] (w : Fin 5 → Fin 5 → A) (hw : AntisymmetricVoltage w) :
    ∃ x : Fin 5 × A, ∃ p : (cover w hw).Walk x x,
      p.IsCycle ∧ (p.length=4 ∨ p.length=8 ∨ p.length=16 ∨ p.length=32) := by
  obtain ⟨ψ, hψ, hadj⟩ := gauge w hw
  exact main_comb (cover w hw) ψ hψ _ _ hadj
