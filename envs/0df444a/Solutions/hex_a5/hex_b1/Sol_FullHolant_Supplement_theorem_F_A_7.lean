-- Prove2me | solution 1 for FullHolant.Supplement.theorem_F_A_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:50:01.127546+00:00
-- url     : https://prove2.me/submissions/41325063-9505-46c6-9a7e-8d340cb4ee9c

import Mathlib
import Definitions.hex_d3.hex_2f.Def_FullHolant_Supplement_MatchingFamily

set_option autoImplicit false

namespace FullHolantFA7

/-- Swap `a ↔ b` into a mate function. -/
def swapIn {α : Type} [DecidableEq α] (a b : α) (m : α → α) : α → α :=
  fun t => if t = a then b else if t = b then a else m t

/-- All fixed-point-free involutions supported on a list (fuel = number of pairs). -/
def involsF {α : Type} [DecidableEq α] : ℕ → List α → List (α → α)
  | _, [] => [fun t => t]
  | 0, _ :: _ => []
  | n + 1, a :: rest => rest.flatMap (fun b => (involsF n (rest.erase b)).map (swapIn a b))

/-- Backtracking search for a binary CSP. -/
def extend {α : Type} (ok : α → α → Bool) : List (List α) → List α → List (List α)
  | [], acc => [acc]
  | D :: Ds, acc => (D.filter (fun x => acc.all (ok x))).flatMap (fun x => extend ok Ds (x :: acc))

abbrev Pr := Fin 8 × Fin 8
abbrev Item := Pr × (Fin 8 → Fin 8)

def Wl (e : Pr) : List (Fin 8) := (List.finRange 8).filter (fun t => t != e.1 && t != e.2)

def inP (e : Pr) (t : Fin 8) : Bool := t == e.1 || t == e.2

def follow (m : Fin 8 → Fin 8) (r : Pr) (w : Fin 8) : Fin 8 :=
  if m w = r.1 then m r.2 else if m w = r.2 then m r.1 else m w

def disjP (e r : Pr) : Bool := e.1 != r.1 && e.1 != r.2 && e.2 != r.1 && e.2 != r.2

def w0 (e r : Pr) : Fin 8 := ((List.finRange 8).filter (fun t => !inP e t && !inP r t)).headD 0

def ok (x y : Item) : Bool :=
  if disjP x.1 y.1 then follow x.2 y.1 (w0 x.1 y.1) == follow y.2 x.1 (w0 x.1 y.1)
  else if x.1 == y.1 then true
  else (List.finRange 8).all (fun t => inP x.1 t || inP y.1 t || x.2 t != y.2 t)

def prs : List (Fin 8 × Fin 8) :=
  [(5, 6), (0, 7), (1, 4), (2, 6), (0, 5), (2, 3), (0, 1), (5, 7), (0, 4), (3, 4), (1, 7), (0, 2), (0, 6), (3, 7), (2, 4), (3, 5), (4, 6), (4, 7), (2, 7), (0, 3), (1, 5), (6, 7), (4, 5), (1, 2), (3, 6), (1, 6), (1, 3), (2, 5)]

def codeTable : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 7, 6, 5],
  [0, 1, 2, 3, 4, 6, 7, 5],
  [0, 1, 2, 4, 3, 7, 6, 5],
  [0, 1, 2, 4, 3, 6, 7, 5],
  [0, 1, 2, 4, 5, 7, 6, 3],
  [0, 1, 2, 4, 5, 6, 7, 3],
  [0, 1, 2, 3, 4, 7, 5, 6],
  [0, 1, 2, 3, 4, 5, 7, 6],
  [0, 1, 2, 4, 3, 7, 5, 6],
  [0, 1, 2, 4, 3, 5, 7, 6],
  [0, 1, 2, 4, 6, 7, 5, 3],
  [0, 1, 2, 4, 6, 5, 7, 3],
  [0, 1, 2, 3, 4, 6, 5, 7],
  [0, 1, 2, 3, 4, 5, 6, 7],
  [0, 1, 2, 4, 5, 7, 3, 6],
  [0, 1, 2, 4, 5, 3, 7, 6],
  [0, 1, 2, 4, 6, 7, 3, 5],
  [0, 1, 2, 4, 6, 3, 7, 5],
  [0, 1, 2, 4, 3, 6, 5, 7],
  [0, 1, 2, 4, 3, 5, 6, 7],
  [0, 1, 2, 4, 5, 6, 3, 7],
  [0, 1, 2, 4, 5, 3, 6, 7],
  [0, 1, 2, 4, 6, 5, 3, 7],
  [0, 1, 2, 4, 6, 3, 5, 7],
  [0, 1, 2, 4, 7, 6, 5, 3],
  [0, 1, 2, 4, 7, 5, 6, 3],
  [0, 1, 2, 4, 7, 6, 3, 5],
  [0, 1, 2, 4, 7, 3, 6, 5],
  [0, 1, 2, 4, 7, 5, 3, 6],
  [0, 1, 2, 4, 7, 3, 5, 6]]

def Ds : List (List Item) := prs.map (fun e => (involsF 3 (Wl e)).map (fun m => (e, m)))

def checkSol (s : List Item) : Bool :=
  codeTable.any (fun c => s.all (fun x => (List.finRange 8).all (fun t =>
    inP x.1 t || c.getD (x.2 t) 0 == (c.getD t 0 ^^^ c.getD x.1.1 0 ^^^ c.getD x.1.2 0))))

set_option maxRecDepth 100000 in
theorem search_ok : (extend ok Ds []).all checkSol = true := by decide +kernel

theorem mem_involsF {α : Type} [DecidableEq α] :
    ∀ (n : ℕ) (l : List α) (μ : α → α), l.Nodup → l.length ≤ 2 * n →
      (∀ t, t ∉ l → μ t = t) → (∀ t ∈ l, μ t ∈ l ∧ μ t ≠ t ∧ μ (μ t) = t) →
      μ ∈ involsF n l
  | n, [], μ, _, _, hout, _ => by
      have : μ = fun t => t := funext fun t => hout t (by simp)
      cases n <;> simp [involsF, this]
  | 0, a :: rest, μ, _, hlen, _, _ => by simp at hlen
  | n + 1, a :: rest, μ, hnd, hlen, hout, hin => by
      obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hnd
      obtain ⟨hb1, hb2, hb3⟩ := hin a (by simp)
      have hbr : μ a ∈ rest := by
        rcases List.mem_cons.mp hb1 with h | h
        · exact absurd h hb2
        · exact h
      have hab : a ≠ μ a := fun h => hb2 h.symm
      let μ' : α → α := fun t => if t = a ∨ t = μ a then t else μ t
      have key : ∀ t ∈ rest.erase (μ a), t ≠ a ∧ t ≠ μ a ∧ t ∈ rest := by
        intro t ht
        rw [hrest.mem_erase_iff] at ht
        exact ⟨fun h => ha (h ▸ ht.2), ht.1, ht.2⟩
      have hmem : μ' ∈ involsF n (rest.erase (μ a)) := by
        apply mem_involsF n (rest.erase (μ a)) μ' (hrest.erase _)
        · rw [List.length_erase_of_mem hbr]; simp at hlen; omega
        · intro t ht
          simp only [μ']
          by_cases h : t = a ∨ t = μ a
          · simp [h]
          · rw [if_neg h]
            rw [not_or] at h
            apply hout
            intro htl
            rcases List.mem_cons.mp htl with h' | h'
            · exact h.1 h'
            · exact ht ((hrest.mem_erase_iff).mpr ⟨h.2, h'⟩)
        · intro t ht
          obtain ⟨hta, htb, htr⟩ := key t ht
          have hnot : ¬ (t = a ∨ t = μ a) := by tauto
          obtain ⟨h1, h2, h3⟩ := hin t (List.mem_cons_of_mem _ htr)
          have hma : μ t ≠ a := by
            intro h
            apply htb
            rw [← h3, h]
          have hmb : μ t ≠ μ a := by
            intro h
            apply hta
            rw [← h3, h, hb3]
          have hnot2 : ¬ (μ t = a ∨ μ t = μ a) := by tauto
          have hmr : μ t ∈ rest := by
            rcases List.mem_cons.mp h1 with h | h
            · exact absurd h hma
            · exact h
          simp only [μ', if_neg hnot, if_neg hnot2]
          exact ⟨(hrest.mem_erase_iff).mpr ⟨hmb, hmr⟩, h2, h3⟩
      simp only [involsF, List.mem_flatMap, List.mem_map]
      refine ⟨μ a, hbr, μ', hmem, ?_⟩
      funext t
      simp only [swapIn, μ']
      by_cases h1 : t = a
      · subst h1; simp
      · by_cases h2 : t = μ a
        · subst h2; simp [h1, hb3]
        · simp [h1, h2]

theorem mem_extend {α : Type} (ok : α → α → Bool) :
    ∀ (Ds : List (List α)) (σ acc : List α), List.Forall₂ (fun x D => x ∈ D) σ Ds →
      (∀ x ∈ σ, ∀ y ∈ acc, ok x y = true) → σ.Pairwise (fun x y => ok y x = true) →
      σ.reverse ++ acc ∈ extend ok Ds acc
  | [], [], acc, _, _, _ => by simp [extend]
  | [], _ :: _, _, h, _, _ => by cases h
  | _ :: _, [], _, h, _, _ => by cases h
  | D :: Ds, x :: σ, acc, h, hacc, hpw => by
      obtain ⟨hx, hσ⟩ := List.forall₂_cons.mp h
      rw [List.pairwise_cons] at hpw
      simp only [extend, List.mem_flatMap, List.mem_filter, List.all_eq_true]
      refine ⟨x, ⟨hx, fun y hy => hacc x (by simp) y hy⟩, ?_⟩
      have := mem_extend ok Ds σ (x :: acc) hσ (by
        intro x' hx' y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hpw.1 x' hx'
        · exact hacc x' (by simp [hx']) y hy) hpw.2
      simpa using this

open FullHolant.Supplement

section Abstract

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def mateOf (M : Finset (Sym2 V)) (v : V) : V :=
  open Classical in if h : ∃ w, s(v, w) ∈ M then Classical.choose h else v

theorem L1 {M : Finset (Sym2 V)} {W : Set V} (hM : IsPerfectMatchingOn M W) (p q : V) :
    s(p, q) ∈ M ↔ p ∈ W ∧ mateOf M p = q := by
  constructor
  · intro h
    have hp : p ∈ W := (hM.1 _ h).2 p (Sym2.mem_mk_left _ _)
    refine ⟨hp, ?_⟩
    have hex : ∃ w, s(p, w) ∈ M := ⟨q, h⟩
    unfold mateOf; rw [dif_pos hex]
    have hc := Classical.choose_spec hex
    obtain ⟨z, _, huniq⟩ := hM.2 p hp
    have e1 := huniq _ ⟨h, Sym2.mem_mk_left _ _⟩
    have e2 := huniq _ ⟨hc, Sym2.mem_mk_left _ _⟩
    exact Sym2.congr_right.mp (e2.trans e1.symm)
  · rintro ⟨hp, rfl⟩
    obtain ⟨z, ⟨hz, hpz⟩, _⟩ := hM.2 p hp
    have hex : ∃ w, s(p, w) ∈ M := ⟨Sym2.Mem.other hpz, by rw [Sym2.other_spec hpz]; exact hz⟩
    unfold mateOf; rw [dif_pos hex]; exact Classical.choose_spec hex

theorem mate_out {M : Finset (Sym2 V)} {W : Set V} (hM : IsPerfectMatchingOn M W) (p : V)
    (hp : p ∉ W) : mateOf M p = p := by
  unfold mateOf; rw [dif_neg]; rintro ⟨w, hw⟩; exact hp ((hM.1 _ hw).2 p (Sym2.mem_mk_left _ _))

theorem mate_mem {M : Finset (Sym2 V)} {W : Set V} (hM : IsPerfectMatchingOn M W) {p : V}
    (hp : p ∈ W) : s(p, mateOf M p) ∈ M := (L1 hM p _).mpr ⟨hp, rfl⟩

theorem mate_in {M : Finset (Sym2 V)} {W : Set V} (hM : IsPerfectMatchingOn M W) {p : V}
    (hp : p ∈ W) : mateOf M p ∈ W := (hM.1 _ (mate_mem hM hp)).2 _ (Sym2.mem_mk_right _ _)

theorem mate_ne {M : Finset (Sym2 V)} {W : Set V} (hM : IsPerfectMatchingOn M W) {p : V}
    (hp : p ∈ W) : mateOf M p ≠ p := by
  intro h
  have := (hM.1 _ (mate_mem hM hp)).1
  rw [h] at this
  exact this (Sym2.mk_isDiag_iff.mpr rfl)

theorem mate_mate {M : Finset (Sym2 V)} {W : Set V} (hM : IsPerfectMatchingOn M W) {p : V}
    (hp : p ∈ W) : mateOf M (mateOf M p) = p := by
  have h := mate_mem hM hp
  rw [Sym2.eq_swap] at h
  exact ((L1 hM _ _).mp h).2

theorem mem_iff_mate {M : Finset (Sym2 V)} {W : Set V} (hM : IsPerfectMatchingOn M W) (z : Sym2 V) :
    z ∈ M ↔ ∃ v ∈ W, z = s(v, mateOf M v) := by
  constructor
  · intro hz
    induction z using Sym2.ind with
    | h p q =>
      obtain ⟨hp, hq⟩ := (L1 hM p q).mp hz
      exact ⟨p, hp, by rw [hq]⟩
  · rintro ⟨v, hv, rfl⟩
    exact mate_mem hM hv

noncomputable def followA (M : Finset (Sym2 V)) (u v w : V) : V :=
  if mateOf M w = u then mateOf M v else if mateOf M w = v then mateOf M u else mateOf M w

theorem K1 {M : Finset (Sym2 V)} {e : Sym2 V} (hM : IsPerfectMatchingOn M {x | x ∉ e})
    {u v w : V} (hu : u ∉ e) (hv : v ∉ e) (hw : w ∉ e) (hwu : w ≠ u) (hwv : w ≠ v) :
    s(w, followA M u v w) ∈ kappa M s(u, v) := by
  have hwW : w ∈ ({x | x ∉ e} : Set V) := hw
  have hmw := mate_mem hM hwW
  unfold kappa followA
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h1 : mateOf M w = u
  · rw [if_pos h1]
    right
    refine ⟨u, v, w, mateOf M v, rfl, rfl, ?_, mate_mem hM hv, hwv⟩
    rw [← h1, Sym2.eq_swap]; exact hmw
  · rw [if_neg h1]
    by_cases h2 : mateOf M w = v
    · rw [if_pos h2]
      right
      refine ⟨v, u, w, mateOf M u, Sym2.eq_swap, rfl, ?_, mate_mem hM hu, hwu⟩
      rw [← h2, Sym2.eq_swap]; exact hmw
    · rw [if_neg h2]
      left
      refine ⟨hmw, ?_⟩
      intro t ht
      rcases Sym2.mem_iff.mp ht with rfl | rfl
      · intro h; rcases Sym2.mem_iff.mp h with h | h
        · exact hwu h.symm
        · exact h1 h.symm
      · intro h; rcases Sym2.mem_iff.mp h with h | h
        · exact hwv h.symm
        · exact h2 h.symm

theorem K2 {M : Finset (Sym2 V)} {e : Sym2 V} (hM : IsPerfectMatchingOn M {x | x ∉ e})
    {u v w y : V} (huv : u ≠ v) (h : s(w, y) ∈ kappa M s(u, v)) :
    y = followA M u v w := by
  unfold kappa at h
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h
  unfold followA
  rcases h with ⟨hm, hav⟩ | ⟨u', v', a, b, hr, hz, hua, hvb, _⟩
  · have hy := ((L1 hM w y).mp hm).2
    have hyu : mateOf M w ≠ u := by
      rw [hy]; intro hh; exact hav u (Sym2.mem_mk_left _ _) (hh ▸ Sym2.mem_mk_right _ _)
    have hyv : mateOf M w ≠ v := by
      rw [hy]; intro hh; exact hav v (Sym2.mem_mk_right _ _) (hh ▸ Sym2.mem_mk_right _ _)
    rw [if_neg hyu, if_neg hyv, hy]
  · have ha : mateOf M a = u' := by
      rw [Sym2.eq_swap] at hua; exact ((L1 hM _ _).mp hua).2
    have hu' : mateOf M u' = a := ((L1 hM _ _).mp hua).2
    have hb : mateOf M b = v' := by
      rw [Sym2.eq_swap] at hvb; exact ((L1 hM _ _).mp hvb).2
    have hv' : mateOf M v' = b := ((L1 hM _ _).mp hvb).2
    rcases Sym2.eq_iff.mp hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.mp hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [if_pos ha, hv']
    · rw [hb, if_neg huv.symm, if_pos rfl, hu']
    · rw [ha, if_neg huv.symm, if_pos rfl, hv']
    · rw [if_pos hb, hu']

end Abstract

theorem prs_nodup : prs.Nodup := by decide +kernel
theorem prs_lt : ∀ e ∈ prs, e.1 < e.2 := by decide +kernel
theorem prs_all : ∀ i j : Fin 8, i < j → (i, j) ∈ prs := by decide +kernel
theorem Wl_len : ∀ e ∈ prs, (Wl e).length ≤ 2 * 3 := by decide +kernel
theorem w0_spec : ∀ e ∈ prs, ∀ r ∈ prs, disjP e r = true →
    inP e (w0 e r) = false ∧ inP r (w0 e r) = false := by decide +kernel

theorem mem_Wl (e : Pr) (t : Fin 8) : t ∈ Wl e ↔ t ≠ e.1 ∧ t ≠ e.2 := by
  simp [Wl]

theorem inP_false (e : Pr) (t : Fin 8) : inP e t = false ↔ t ≠ e.1 ∧ t ≠ e.2 := by
  simp [inP]

theorem disjP_iff (e r : Pr) : disjP e r = true ↔
    e.1 ≠ r.1 ∧ e.1 ≠ r.2 ∧ e.2 ≠ r.1 ∧ e.2 ≠ r.2 := by
  simp [disjP, and_assoc]

section Bridge

variable {V : Type*} [Fintype V] [DecidableEq V]

def EE (ι0 : V ≃ Fin 8) (e : Pr) : Sym2 V := s(ι0.symm e.1, ι0.symm e.2)

noncomputable def ce (ι0 : V ≃ Fin 8) (P : Sym2 V → Finset (Sym2 V)) (e : Pr) : Fin 8 → Fin 8 :=
  fun t => ι0 (mateOf (P (EE ι0 e)) (ι0.symm t))

theorem mem_EE (ι0 : V ≃ Fin 8) (e : Pr) (t : Fin 8) :
    ι0.symm t ∈ EE ι0 e ↔ t = e.1 ∨ t = e.2 := by
  simp [EE, Sym2.mem_iff, ι0.symm.injective.eq_iff]

theorem mem_EE' (ι0 : V ≃ Fin 8) (e : Pr) (v : V) :
    v ∈ EE ι0 e ↔ ι0 v = e.1 ∨ ι0 v = e.2 := by
  rw [← mem_EE ι0 e (ι0 v), Equiv.symm_apply_apply]

theorem EE_nondiag (ι0 : V ≃ Fin 8) (e : Pr) (he : e.1 < e.2) : ¬ (EE ι0 e).IsDiag := by
  simp only [EE, Sym2.mk_isDiag_iff, ι0.symm.injective.eq_iff]
  exact ne_of_lt he

theorem memW (ι0 : V ≃ Fin 8) (e : Pr) (t : Fin 8) :
    ι0.symm t ∈ ({x | x ∉ EE ι0 e} : Set V) ↔ t ≠ e.1 ∧ t ≠ e.2 := by
  change ι0.symm t ∉ EE ι0 e ↔ _
  rw [mem_EE]; tauto

theorem ce_valid (ι0 : V ≃ Fin 8) (P : Sym2 V → Finset (Sym2 V))
    (hP : ∀ e : Sym2 V, ¬ e.IsDiag → IsPerfectMatchingOn (P e) {v | v ∉ e})
    (e : Pr) (he : e ∈ prs) : ce ι0 P e ∈ involsF 3 (Wl e) := by
  have hM := hP _ (EE_nondiag ι0 e (prs_lt e he))
  apply mem_involsF
  · exact List.Nodup.filter _ (List.nodup_finRange 8)
  · exact Wl_len e he
  · intro t ht
    rw [mem_Wl] at ht
    have : ι0.symm t ∉ ({x | x ∉ EE ι0 e} : Set V) := by rw [memW]; exact ht
    simp only [ce, mate_out hM _ this, Equiv.apply_symm_apply]
  · intro t ht
    rw [mem_Wl] at ht
    have hin : ι0.symm t ∈ ({x | x ∉ EE ι0 e} : Set V) := by rw [memW]; exact ht
    have h1 := mate_in hM hin
    have h2 := mate_ne hM hin
    have h3 := mate_mate hM hin
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_Wl, ← memW ι0, ce, Equiv.symm_apply_apply]; exact h1
    · simp only [ce]; intro h; exact h2 ((ι0.eq_symm_apply).mpr h)
    · simp only [ce, Equiv.symm_apply_apply, h3, Equiv.apply_symm_apply]

theorem follow_eq (ι0 : V ≃ Fin 8) (P : Sym2 V → Finset (Sym2 V)) (e r : Pr) (w : Fin 8) :
    follow (ce ι0 P e) r w =
      ι0 (followA (P (EE ι0 e)) (ι0.symm r.1) (ι0.symm r.2) (ι0.symm w)) := by
  simp only [follow, ce, followA, ← Equiv.eq_symm_apply]
  split_ifs <;> rfl

theorem ok_pair (ι0 : V ≃ Fin 8) (P : Sym2 V → Finset (Sym2 V))
    (hP : ∀ e : Sym2 V, ¬ e.IsDiag → IsPerfectMatchingOn (P e) {v | v ∉ e})
    (hκ : ∀ e r : Sym2 V, ¬ e.IsDiag → ¬ r.IsDiag → (∀ v, v ∈ e → v ∉ r) →
      kappa (P e) r = kappa (P r) e)
    (hdisj : ∀ A B : Sym2 V, ¬ A.IsDiag → ¬ B.IsDiag → A ≠ B → (∃ v, v ∈ A ∧ v ∈ B) →
      Disjoint (P A) (P B))
    (e r : Pr) (he : e ∈ prs) (hr : r ∈ prs) (hne : e ≠ r) :
    ok (e, ce ι0 P e) (r, ce ι0 P r) = true := by
  have hlt_e := prs_lt e he
  have hlt_r := prs_lt r hr
  have hMe := hP _ (EE_nondiag ι0 e hlt_e)
  have hMr := hP _ (EE_nondiag ι0 r hlt_r)
  unfold ok
  by_cases hd : disjP e r = true
  · rw [if_pos hd]
    simp only [beq_iff_eq]
    obtain ⟨hwe, hwr⟩ := w0_spec e he r hr hd
    rw [inP_false] at hwe hwr
    rw [disjP_iff] at hd
    set w := w0 e r
    have hk := hκ (EE ι0 e) (EE ι0 r) (EE_nondiag ι0 e hlt_e) (EE_nondiag ι0 r hlt_r) (by
      intro v hv hv'
      rw [mem_EE'] at hv hv'
      rcases hv with h | h <;> rcases hv' with h' | h' <;> rw [h] at h' <;> tauto)
    have hrE : ∀ t, (t = r.1 ∨ t = r.2) → ι0.symm t ∉ EE ι0 e := by
      intro t ht; rw [mem_EE]; rcases ht with rfl | rfl <;> tauto
    have heE : ∀ t, (t = e.1 ∨ t = e.2) → ι0.symm t ∉ EE ι0 r := by
      intro t ht; rw [mem_EE]; rcases ht with rfl | rfl <;> tauto
    have hwE : ι0.symm w ∉ EE ι0 e := by rw [mem_EE]; tauto
    have k1 := K1 hMe (hrE r.1 (Or.inl rfl)) (hrE r.2 (Or.inr rfl)) hwE
      (by rw [Ne, ι0.symm.injective.eq_iff]; exact hwr.1)
      (by rw [Ne, ι0.symm.injective.eq_iff]; exact hwr.2)
    change _ ∈ kappa (P (EE ι0 e)) (EE ι0 r) at k1
    rw [hk] at k1
    have k2 := K2 hMr (by rw [Ne, ι0.symm.injective.eq_iff]; exact ne_of_lt hlt_e) k1
    rw [follow_eq, follow_eq]
    exact congrArg ι0 k2
  · rw [if_neg hd]
    have hne' : (e == r) = false := by simpa using hne
    rw [hne']
    simp only [Bool.false_eq_true, if_false, List.all_eq_true, List.mem_finRange, true_implies]
    intro t
    by_cases h1 : inP e t = true
    · simp [h1]
    by_cases h2 : inP r t = true
    · simp [h2]
    simp only [Bool.not_eq_true] at h1 h2
    simp only [h1, h2, Bool.false_or, bne_iff_ne, ne_eq]
    intro h3
    rw [inP_false] at h1 h2
    have hinE : ι0.symm t ∈ ({x | x ∉ EE ι0 e} : Set V) := by rw [memW]; exact h1
    have hinR : ι0.symm t ∈ ({x | x ∉ EE ι0 r} : Set V) := by rw [memW]; exact h2
    have m1 := mate_mem hMe hinE
    have m2 := mate_mem hMr hinR
    simp only [ce, ι0.injective.eq_iff] at h3
    rw [h3] at m1
    have hEr : EE ι0 e ≠ EE ι0 r := by
      intro h
      simp only [EE, Sym2.eq_iff, ι0.symm.injective.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (Prod.ext h1 h2)
      · rw [h1, h2] at hlt_e; exact absurd (lt_trans hlt_e hlt_r) (lt_irrefl _)
    have hcom : ∃ v, v ∈ EE ι0 e ∧ v ∈ EE ι0 r := by
      rw [disjP_iff] at hd
      simp only [mem_EE']
      by_contra hno
      push Not at hno
      apply hd
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hh
      · exact (hno (ι0.symm e.1) (Or.inl (by simp))).1 (by simp [hh])
      · exact (hno (ι0.symm e.1) (Or.inl (by simp))).2 (by simp [hh])
      · exact (hno (ι0.symm e.2) (Or.inr (by simp))).1 (by simp [hh])
      · exact (hno (ι0.symm e.2) (Or.inr (by simp))).2 (by simp [hh])
    exact Finset.disjoint_left.mp (hdisj _ _ (EE_nondiag ι0 e hlt_e) (EE_nondiag ι0 r hlt_r) hEr hcom)
      m1 m2

end Bridge

def βN (n : ℕ) : Fin 3 → ZMod 2 := fun k => (((n >>> k.val) % 2 : ℕ) : ZMod 2)

theorem βN_xor : ∀ a b d : Fin 8,
    βN (a.val ^^^ b.val ^^^ d.val) = βN a.val + (βN b.val + βN d.val) := by decide +kernel
theorem βN_inj : ∀ a b : Fin 8, βN a.val = βN b.val → a = b := by decide +kernel
theorem table_ok : ∀ c ∈ codeTable, (∀ i : Fin 8, c.getD i 0 < 8) ∧
    ∀ i j : Fin 8, c.getD i 0 = c.getD j 0 → i = j := by decide +kernel

end FullHolantFA7

open FullHolant.Supplement FullHolantFA7 in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (hV : Fintype.card V = 8)
    (P : Sym2 V → Finset (Sym2 V))
    (hP : ∀ e : Sym2 V, ¬ e.IsDiag → IsPerfectMatchingOn (P e) {v | v ∉ e})
    (hκ : ∀ e r : Sym2 V, ¬ e.IsDiag → ¬ r.IsDiag → (∀ v, v ∈ e → v ∉ r) →
      kappa (P e) r = kappa (P r) e)
    (hdisj : ∀ A B : Sym2 V, ¬ A.IsDiag → ¬ B.IsDiag → A ≠ B → (∃ v, v ∈ A ∧ v ∈ B) →
      Disjoint (P A) (P B)) :
    ∃ ι : V ≃ (Fin 3 → ZMod 2), ∀ p q : Fin 3 → ZMod 2, p ≠ q →
      P s(ι.symm p, ι.symm q) =
        ((Finset.univ.filter fun t => t ≠ p ∧ t ≠ q).image
          fun t => s(ι.symm t, ι.symm (t + (p + q)))) := by
  let ι0 : V ≃ Fin 8 := (Fintype.equivFin V).trans (finCongr hV)
  let σ : List Item := prs.map (fun e => (e, ce ι0 P e))
  have hmem : σ.reverse ++ [] ∈ extend ok Ds [] := by
    apply mem_extend
    · simp only [σ, Ds]
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      apply List.forall₂_same.mpr
      intro e he
      exact List.mem_map.mpr ⟨_, ce_valid ι0 P hP e he, rfl⟩
    · simp
    · simp only [σ]
      rw [List.pairwise_map]
      exact List.Pairwise.imp_of_mem (fun ha hb hab => ok_pair ι0 P hP hκ hdisj _ _ hb ha (Ne.symm hab))
        prs_nodup
  have hall := search_ok
  rw [List.all_eq_true] at hall
  have hc := hall _ (by simpa using hmem)
  unfold checkSol at hc
  rw [List.any_eq_true] at hc
  obtain ⟨c, hcT, hcs⟩ := hc
  obtain ⟨hlt, hinj⟩ := table_ok c hcT
  let φ : Fin 8 → (Fin 3 → ZMod 2) := fun t => βN (c.getD t 0)
  have hφ : Function.Injective φ := by
    intro t s h
    have := βN_inj ⟨_, hlt t⟩ ⟨_, hlt s⟩ h
    exact hinj t s (congrArg Fin.val this)
  let φe : Fin 8 ≃ (Fin 3 → ZMod 2) :=
    Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ, by simp⟩)
  let ι : V ≃ (Fin 3 → ZMod 2) := ι0.trans φe
  have hι : ∀ x, ι x = φ (ι0 x) := fun x => rfl
  have key : ∀ e ∈ prs, ∀ t : Fin 8, t ≠ e.1 → t ≠ e.2 →
      φ (ce ι0 P e t) = φ t + (φ e.1 + φ e.2) := by
    intro e he t h1 h2
    rw [List.all_eq_true] at hcs
    have hx := hcs (e, ce ι0 P e) (by simp only [σ, List.mem_reverse, List.mem_map]; exact ⟨e, he, rfl⟩)
    rw [List.all_eq_true] at hx
    have ht := hx t (List.mem_finRange t)
    have hp : inP e t = false := (inP_false e t).mpr ⟨h1, h2⟩
    simp only [hp, Bool.false_or, beq_iff_eq] at ht
    simp only [φ]
    rw [ht]
    exact βN_xor ⟨_, hlt t⟩ ⟨_, hlt e.1⟩ ⟨_, hlt e.2⟩
  have hmate : ∀ e ∈ prs, ∀ v, v ∉ EE ι0 e →
      ι (mateOf (P (EE ι0 e)) v) = ι v + (φ e.1 + φ e.2) := by
    intro e he v hv
    rw [mem_EE'] at hv
    push Not at hv
    have := key e he (ι0 v) hv.1 hv.2
    simp only [ce, Equiv.symm_apply_apply] at this
    rw [hι, hι, this]
  have hmain : ∀ e ∈ prs, P (EE ι0 e) = (Finset.univ.filter fun t => t ≠ φ e.1 ∧ t ≠ φ e.2).image
      (fun t => s(ι.symm t, ι.symm (t + (φ e.1 + φ e.2)))) := by
    intro e he
    have hM := hP _ (EE_nondiag ι0 e (prs_lt e he))
    ext z
    rw [mem_iff_mate hM]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨ι v, ⟨?_, ?_⟩, ?_⟩
      · rw [hι]; intro h; apply hv; rw [mem_EE']; exact Or.inl (hφ h)
      · rw [hι]; intro h; apply hv; rw [mem_EE']; exact Or.inr (hφ h)
      · rw [← hmate e he v hv, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
      have hv : ι.symm t ∉ EE ι0 e := by
        rw [mem_EE']
        rintro (h | h)
        · apply h1; rw [← Equiv.apply_symm_apply ι t, hι, h]
        · apply h2; rw [← Equiv.apply_symm_apply ι t, hι, h]
      refine ⟨ι.symm t, hv, ?_⟩
      have := hmate e he _ hv
      rw [Equiv.apply_symm_apply] at this
      rw [← this, Equiv.symm_apply_apply]
  refine ⟨ι, fun p q hpq => ?_⟩
  have hp : ι.symm p = ι0.symm (φe.symm p) := rfl
  have hq : ι.symm q = ι0.symm (φe.symm q) := rfl
  have hφp : φ (φe.symm p) = p := φe.apply_symm_apply p
  have hφq : φ (φe.symm q) = q := φe.apply_symm_apply q
  have hij : φe.symm p ≠ φe.symm q := fun h => hpq (φe.symm.injective h)
  rcases lt_or_gt_of_ne hij with h | h
  · have := hmain _ (prs_all _ _ h)
    simp only [EE, hφp, hφq] at this
    rw [hp, hq, this]
  · have := hmain _ (prs_all _ _ h)
    simp only [EE, hφp, hφq] at this
    rw [hp, hq, Sym2.eq_swap, this]
    rw [add_comm q p]
    congr 1
    exact Finset.filter_congr (fun t _ => and_comm)
