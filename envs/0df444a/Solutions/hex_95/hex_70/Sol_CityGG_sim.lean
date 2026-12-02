-- Prove2me | solution 1 for CityGG.sim
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-01T12:17:04.99564+00:00
-- url     : https://prove2.me/submissions/1e789ce9-56e9-421a-9dc1-d5bfaeaeaefc

import Definitions.hex_c5.hex_bc.Def_CityGG

-- ===== Sim =====


namespace CityGG

open Finset

namespace GAlg

variable {α : Type}

lemma read_map {R S : Type} [Sub R] [Inhabited R] [DecidableEq R] [Sub S] [Inhabited S]
    [DecidableEq S] (f : R → S) (l : List R) (hne : l ≠ []) (i : ℕ) :
    read (l.map f) i = f (read l i) := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [read, List.map_cons, List.headD_cons]
  simp only [List.getD_eq_getElem?_getD]
  rw [← List.map_cons, List.getElem?_map]
  rcases ((x :: xs)[i]?) with _ | y <;> rfl

lemma read_mem {R : Type} [Sub R] [Inhabited R] [DecidableEq R] (l : List R) (hne : l ≠ [])
    (i : ℕ) : read l i ∈ l := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [read, List.headD_cons]
  rw [List.getD_eq_getElem?_getD]
  rcases h : (x :: xs)[i]? with _ | y
  · simp
  · simp only [Option.getD_some]; exact List.mem_of_getElem? h

variable {R : Type} [Sub R] [Inhabited R] [DecidableEq R]

/-- Pairs of formally distinct registers compared on the formal path. -/
def badPairs : List R → GAlg α → Finset (Sym2 R)
  | _, out _ => ∅
  | regs, sub i j T => badPairs (regs ++ [read regs i - read regs j]) T
  | regs, eq i j k =>
      (if read regs i = read regs j then ∅ else {s(read regs i, read regs j)}) ∪
        badPairs regs (k (decide (read regs i = read regs j)))

lemma badPairs_card : ∀ (T : GAlg α) (regs : List R) (m e : ℕ), T.Bounded m e →
    (badPairs regs T).card ≤ e
  | out _, _, _, _, _ => by simp [badPairs]
  | sub i j T, regs, m, e, h => badPairs_card T _ (m - 1) e h.2
  | eq i j k, regs, m, e, h => by
    simp only [badPairs]
    refine (card_union_le _ _).trans ?_
    have := badPairs_card (k (decide (read regs i = read regs j))) regs m (e - 1) (h.2 _)
    have h1 : (if read regs i = read regs j then (∅ : Finset (Sym2 R))
        else {s(read regs i, read regs j)}).card ≤ 1 := by split_ifs <;> simp
    have := h.1
    omega

lemma badPairs_offdiag : ∀ (T : GAlg α) (regs : List R) (z : Sym2 R), z ∈ badPairs regs T →
    ∃ a b, a ≠ b ∧ z = s(a, b)
  | out _, _, z, hz => by simp [badPairs] at hz
  | sub i j T, regs, z, hz => badPairs_offdiag T _ z hz
  | eq i j k, regs, z, hz => by
    simp only [badPairs, mem_union] at hz
    rcases hz with hz | hz
    · split_ifs at hz with h
      · simp at hz
      · exact ⟨_, _, h, mem_singleton.mp hz⟩
    · exact badPairs_offdiag _ regs z hz

lemma run_prefix : ∀ (T : GAlg α) (regs : List R), regs <+: (T.run regs).2
  | out _, regs => List.prefix_refl _
  | sub i j T, regs => (List.prefix_append _ _).trans (run_prefix T _)
  | eq i j k, regs => run_prefix (k (decide (read regs i = read regs j))) regs

lemma run_length : ∀ (T : GAlg α) (regs : List R) (m e : ℕ), T.Bounded m e →
    (T.run regs).2.length ≤ regs.length + m
  | out _, regs, m, e, _ => by simp [run]
  | sub i j T, regs, m, e, h => by
    have := run_length T (regs ++ [read regs i - read regs j]) (m - 1) e h.2
    simp only [run, List.length_append, List.length_singleton] at this ⊢
    have := h.1
    omega
  | eq i j k, regs, m, e, h =>
    run_length (k (decide (read regs i = read regs j))) regs m (e - 1) (h.2 _)

lemma badPairs_sub : ∀ (T : GAlg α) (regs : List R), regs ≠ [] →
    badPairs regs T ⊆ ((T.run regs).2.toFinset).sym2
  | out _, regs, _ => by simp [badPairs]
  | sub i j T, regs, hne => badPairs_sub T _ (by simp)
  | eq i j k, regs, hne => by
    intro z hz
    simp only [badPairs, mem_union] at hz
    rcases hz with hz | hz
    · split_ifs at hz with h
      · simp at hz
      · rw [mem_singleton.mp hz, Finset.mk_mem_sym2_iff]
        have hp := run_prefix (k (decide (read regs i = read regs j))) regs
        constructor
        · exact List.mem_toFinset.mpr (hp.subset (read_mem regs hne i))
        · exact List.mem_toFinset.mpr (hp.subset (read_mem regs hne j))
    · exact badPairs_sub (k (decide (read regs i = read regs j))) regs hne hz

end GAlg

variable (p : ℕ) [Fact p.Prime]

open GAlg in
lemma run_agree {α Ω : Type} {k : ℕ} (ev : (Fin k → ZMod p) →+ (Ω → ZMod p)) (ω : Ω) :
    ∀ (T : GAlg α) (regs : List (Fin k → ZMod p)), regs ≠ [] →
      (∀ a b, s(a, b) ∈ badPairs regs T → ev a ω ≠ ev b ω) →
      T.run (regs.map fun c => ev c ω) = ((T.run regs).1, (T.run regs).2.map fun c => ev c ω)
  | .out _, regs, _, _ => rfl
  | .sub i j T, regs, hne, h => by
    simp only [run]
    rw [read_map _ _ hne, read_map _ _ hne]
    have : (regs.map fun c => ev c ω) ++ [ev (read regs i) ω - ev (read regs j) ω] =
        (regs ++ [read regs i - read regs j]).map fun c => ev c ω := by
      simp [map_sub]
    rw [this]
    exact run_agree ev ω T _ (by simp) h
  | .eq i j k, regs, hne, h => by
    simp only [run]
    rw [read_map _ _ hne, read_map _ _ hne]
    have hd : decide (ev (read regs i) ω = ev (read regs j) ω) =
        decide (read regs i = read regs j) := by
      by_cases hab : read regs i = read regs j
      · simp [hab]
      · have := h (read regs i) (read regs j) (by simp [badPairs, hab])
        simp [hab, this]
    rw [hd]
    exact run_agree ev ω (k (decide (read regs i = read regs j))) regs hne (fun a b hab => h a b (by
      simp only [badPairs, mem_union]; exact Or.inr hab))

open GAlg in
theorem sim' {α Ω : Type} [DecidableEq α] [Fintype Ω] {k : ℕ}
    (ev : (Fin k → ZMod p) →+ (Ω → ZMod p)) (init : List (Fin k → ZMod p)) (hinit : init ≠ [])
    (T : GAlg α) (m e : ℕ) (hT : T.Bounded m e) (β : ℕ)
    (hβ : ∀ c : Fin k → ZMod p, c ≠ 0 → (Finset.univ.filter fun ω => ev c ω = 0).card ≤ β) :
    (Finset.univ.filter fun ω =>
      T.run (init.map fun c => ev c ω) ≠
        ((T.run init).1, (T.run init).2.map fun c => ev c ω)).card ≤
      min e ((init.length + m + 1).choose 2) * β := by
  classical
  set B := badPairs init T
  let Zs : Sym2 (Fin k → ZMod p) → Finset Ω := fun z =>
    univ.filter fun ω => ∃ a b, z = s(a, b) ∧ ev a ω = ev b ω
  have hsub : (univ.filter fun ω =>
      T.run (init.map fun c => ev c ω) ≠
        ((T.run init).1, (T.run init).2.map fun c => ev c ω)) ⊆ B.biUnion Zs := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω
    by_contra hc
    apply hω
    apply run_agree p ev ω T init hinit
    intro a b hab heq
    apply hc
    simp only [mem_biUnion]
    exact ⟨_, hab, by simp only [Zs, mem_filter, mem_univ, true_and]; exact ⟨a, b, rfl, heq⟩⟩
  have hZ : ∀ z ∈ B, (Zs z).card ≤ β := by
    intro z hz
    obtain ⟨a, b, hab, rfl⟩ := badPairs_offdiag T init z hz
    refine le_trans (card_le_card ?_) (hβ (a - b) (sub_ne_zero.mpr hab))
    intro ω hω
    simp only [Zs, mem_filter, mem_univ, true_and, Sym2.eq_iff] at hω ⊢
    obtain ⟨a', b', h', he⟩ := hω
    rw [map_sub, Pi.sub_apply, sub_eq_zero]
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he
    · exact he.symm
  have hB : B.card ≤ min e ((init.length + m + 1).choose 2) := by
    refine le_min (badPairs_card T init m e hT) ?_
    calc B.card ≤ (((T.run init).2.toFinset).sym2).card := card_le_card (badPairs_sub T init hinit)
      _ = ((T.run init).2.toFinset.card + 1).choose 2 := card_sym2 _
      _ ≤ (init.length + m + 1).choose 2 := by
          apply Nat.choose_le_choose
          have := List.toFinset_card_le (T.run init).2
          have := run_length T init m e hT
          omega
  calc _ ≤ (B.biUnion Zs).card := card_le_card hsub
    _ ≤ ∑ z ∈ B, (Zs z).card := card_biUnion_le
    _ ≤ ∑ _z ∈ B, β := sum_le_sum hZ
    _ = B.card * β := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hB

end CityGG

open CityGG in
theorem solution (p : ℕ) [Fact p.Prime] {α Ω : Type} [DecidableEq α] [Fintype Ω] {k : ℕ}
    (ev : (Fin k → ZMod p) →+ (Ω → ZMod p)) (init : List (Fin k → ZMod p)) (hinit : init ≠ [])
    (T : GAlg α) (m e : ℕ) (hT : T.Bounded m e) (β : ℕ)
    (hβ : ∀ c : Fin k → ZMod p, c ≠ 0 → (Finset.univ.filter fun ω => ev c ω = 0).card ≤ β) :
    (Finset.univ.filter fun ω =>
      T.run (init.map fun c => ev c ω) ≠
        ((T.run init).1, (T.run init).2.map fun c => ev c ω)).card ≤
      min e ((init.length + m + 1).choose 2) * β := by
  exact CityGG.sim' p ev init hinit T m e hT β hβ

