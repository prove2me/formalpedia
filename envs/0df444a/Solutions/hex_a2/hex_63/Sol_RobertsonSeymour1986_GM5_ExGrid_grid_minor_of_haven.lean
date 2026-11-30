-- Prove2me | solution 1 for RobertsonSeymour1986.GM5.ExGrid.grid_minor_of_haven
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:28:27.484473+00:00
-- url     : https://prove2.me/submissions/e4bfe643-b14f-4c95-afc1-e203b7c8887f

import Mathlib
import Definitions.hex_54.hex_1c.Def_DvorakNorin2018_HavenCloudConfiguration
import Definitions.hex_75.hex_f5.Def_RobertsonSeymour1986_GM5_IsMinor
import Definitions.hex_54.hex_22.Def_RobertsonSeymour1986_GM5_grid
import Definitions.hex_da.hex_af.Def_RobertsonSeymour1986_GM5_ExGrid_Defs
import Theorems.hex_a8.hex_1e.Thm_RobertsonSeymour1986_GM5_ExGrid_mesh_of_haven
import Theorems.hex_32.hex_8f.Thm_RobertsonSeymour1986_GM5_ExGrid_demands

open RobertsonSeymour1986.GM5 RobertsonSeymour1986.GM5.ExGrid

namespace ExGrid_glue_aux

theorem prefix_walk {V : Type} (G : SimpleGraph V) (v : V) (l₂ : List V) :
    ∀ (l₁ : List V) (a : V) (l : List V), List.IsChain G.Adj (a :: l) → a :: l = l₁ ++ v :: l₂ →
      ∃ w : G.Walk a v, ∀ x ∈ w.support, x ∈ l₁ ++ [v] := by
  intro l₁
  induction l₁ with
  | nil =>
    intro a l _ h
    simp only [List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | cons b l₁ ih =>
    intro a l hc h
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, hl⟩ := h
    cases l with
    | nil => simp at hl
    | cons c l' =>
      have hac : G.Adj a c := (List.isChain_cons_cons.1 hc).1
      have hc' : List.IsChain G.Adj (c :: l') := (List.isChain_cons_cons.1 hc).2
      obtain ⟨w, hw⟩ := ih c l' hc' hl
      refine ⟨SimpleGraph.Walk.cons hac w, ?_⟩
      intro x hx
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp
      · have := hw x hx
        simp only [List.mem_append, List.mem_singleton] at this
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton]
        tauto

theorem inner_reach {V : Type} (G : SimpleGraph V) (p : List V) (hp : List.IsChain G.Adj p)
    (a : V) (ha : p.head? = some a) (v : V) (hv : v ∈ inner p) :
    ∃ w : G.Walk a v, ∀ x ∈ w.support, x = a ∨ x ∈ inner p := by
  cases p with
  | nil => simp at ha
  | cons a' rest =>
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    simp only [RobertsonSeymour1986.GM5.ExGrid.inner, List.tail_cons] at hv ⊢
    rcases List.eq_nil_or_concat rest with rfl | ⟨L, z, rfl⟩
    · simp at hv
    · rw [List.concat_eq_append, List.dropLast_concat] at hv ⊢
      obtain ⟨l₁, l₂, h12⟩ := List.append_of_mem hv
      have heq : a' :: (L ++ [z]) = (a' :: l₁) ++ v :: (l₂ ++ [z]) := by
        rw [h12]; simp
      obtain ⟨w, hw⟩ := prefix_walk G v (l₂ ++ [z]) (a' :: l₁) a' (L ++ [z])
        (by rw [← List.concat_eq_append]; exact hp) heq
      refine ⟨w, fun x hx => ?_⟩
      have := hw x hx
      rw [List.cons_append] at this
      rcases List.mem_cons.1 this with h | h
      · exact Or.inl h
      · right; rw [h12]
        rcases List.mem_append.1 h with h | h
        · exact List.mem_append_left _ h
        · rw [List.mem_singleton.1 h]; simp

theorem last_adj {V : Type} (G : SimpleGraph V) (C S T : Finset V) (p : List V)
    (hp : IsCPath G C S T p) (hST : Disjoint S T) :
    ∃ x y, (x ∈ S ∨ x ∈ inner p) ∧ y ∈ T ∧ G.Adj x y := by
  obtain ⟨⟨hne, -, hc⟩, ⟨a, ha, haS⟩, ⟨b, hb, hbT⟩, -⟩ := hp
  cases p with
  | nil => exact absurd rfl hne
  | cons a' rest =>
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    rcases List.eq_nil_or_concat rest with rfl | ⟨L, z, rfl⟩
    · simp at hb
      subst hb
      exact absurd haS (Finset.disjoint_right.1 hST hbT)
    · rw [List.concat_eq_append] at hb hc ⊢
      have hbz : b = z := by
        have : (a' :: (L ++ [z])).getLast? = some z := by
          rw [← List.cons_append, List.getLast?_append]; simp
        rw [this] at hb; exact (Option.some.inj hb).symm
      subst hbz
      rcases List.eq_nil_or_concat L with rfl | ⟨L', x, rfl⟩
      · have hadj : G.Adj a' b := by
          have hc' : List.IsChain G.Adj [a', b] := by simpa using hc
          exact (List.isChain_cons_cons.1 hc').1
        exact ⟨a', b, Or.inl haS, hbT, hadj⟩
      · rw [List.concat_eq_append] at hc ⊢
        have hpe : a' :: (L' ++ [x] ++ [b]) = (a' :: L') ++ x :: b :: [] := by simp
        have hadj := (List.isChain_iff_forall_rel_of_append_cons_cons.1 hc) hpe
        refine ⟨x, b, Or.inr ?_, hbT, hadj⟩
        simp [RobertsonSeymour1986.GM5.ExGrid.inner]

theorem linkage_mono {V : Type} (G : SimpleGraph V) (C S T S' T' : Finset V) (L : List (List V))
    (h : IsLinkage G C S T L) (hS : S ⊆ S') (hT : T ⊆ T') : IsLinkage G C S' T' L := by
  refine ⟨fun p hp => ?_, h.2⟩
  obtain ⟨h1, ⟨a, ha, haS⟩, ⟨b, hb, hbT⟩, h4⟩ := h.1 p hp
  exact ⟨h1, ⟨a, ha, hS haS⟩, ⟨b, hb, hT hbT⟩, h4⟩

theorem chain_conn {V : Type} [DecidableEq V] (G : SimpleGraph V) (t : ℕ) (M : Fin t → Finset V)
    (hconn : ∀ i, (G.induce (M i : Set V)).Connected)
    (hadj : ∀ i j : Fin t, i.val + 1 = j.val → ∃ x ∈ M i, ∃ y ∈ M j, G.Adj x y) (s : ℕ) :
    ∀ n (h : s + n < t), (G.induce (((Finset.univ.filter
      (fun i : Fin t => s ≤ i.val ∧ i.val ≤ s + n)).biUnion M : Finset V) : Set V)).Connected := by
  intro n
  induction n with
  | zero =>
    intro h
    have hset : (((Finset.univ.filter
        (fun i : Fin t => s ≤ i.val ∧ i.val ≤ s + 0)).biUnion M : Finset V) : Set V) =
        (M ⟨s, by omega⟩ : Set V) := by
      ext x
      simp only [Finset.coe_biUnion, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, exists_prop]
      constructor
      · rintro ⟨i, hi, hx⟩
        have : i = ⟨s, by omega⟩ := Fin.ext (by simp; omega)
        rwa [this] at hx
      · intro hx
        exact ⟨⟨s, by omega⟩, by first | omega | (simp only [Fin.val_mk]; omega) | simp, hx⟩
    rw [hset]; exact hconn _
  | succ n ih =>
    intro h
    have hset : (((Finset.univ.filter
        (fun i : Fin t => s ≤ i.val ∧ i.val ≤ s + (n + 1))).biUnion M : Finset V) : Set V) =
        (((Finset.univ.filter
        (fun i : Fin t => s ≤ i.val ∧ i.val ≤ s + n)).biUnion M : Finset V) : Set V) ∪
        (M ⟨s + n + 1, by omega⟩ : Set V) := by
      ext x
      simp only [Finset.coe_biUnion, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, exists_prop, Set.mem_union]
      constructor
      · rintro ⟨i, hi, hx⟩
        by_cases hin : i.val ≤ s + n
        · exact Or.inl ⟨i, ⟨hi.1, hin⟩, hx⟩
        · right
          have : i = ⟨s + n + 1, by omega⟩ := Fin.ext (by simp; omega)
          rwa [this] at hx
      · rintro (⟨i, hi, hx⟩ | hx)
        · exact ⟨i, ⟨hi.1, by omega⟩, hx⟩
        · exact ⟨⟨s + n + 1, by omega⟩, ⟨by first | omega | (simp only [Fin.val_mk]; omega) | simp, by first | omega | (simp only [Fin.val_mk]; omega) | simp⟩, hx⟩
    rw [hset]
    obtain ⟨x, hx, y, hy, hxy⟩ := hadj ⟨s + n, by omega⟩ ⟨s + n + 1, by omega⟩ rfl
    refine SimpleGraph.connected_induce_union (ih (by omega)).preconnected
      (hconn _).preconnected (v := x) (w := y) ?_ hy hxy
    simp only [Finset.coe_biUnion, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, exists_prop]
    exact ⟨⟨s + n, by omega⟩, ⟨by first | omega | (simp only [Fin.val_mk]; omega) | simp, by first | omega | (simp only [Fin.val_mk]; omega) | simp⟩, hx⟩

theorem grouping {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (C X : Finset V)
    (t : ℕ) (M : Fin t → Finset V) (hconn : ∀ i, (G.induce (M i : Set V)).Connected)
    (hdisj : ∀ i j, i ≠ j → Disjoint (M i) (M j)) (hC : ∀ i, Disjoint (M i) C)
    (hadj : ∀ i j : Fin t, i.val + 1 = j.val → ∃ x ∈ M i, ∃ y ∈ M j, G.Adj x y)
    (hone : ∀ i, (M i ∩ X).card ≤ 1) (hcov : X ⊆ Finset.univ.biUnion M)
    (m k : ℕ) (hk : 1 ≤ k) (hX : X.card = m * k) :
    ∃ A : Fin m → Finset V, (∀ a, (G.induce (A a : Set V)).Connected) ∧
      (∀ a b, a ≠ b → Disjoint (A a) (A b)) ∧ (∀ a, Disjoint (A a) C) ∧
      (∀ a, k ≤ (A a ∩ X).card) := by
  classical
  let pre : ℕ → Finset V := fun j => (Finset.univ.filter (fun i : Fin t => i.val < j)).biUnion M
  let c : ℕ → ℕ := fun j => (pre j ∩ X).card
  have hc0 : c 0 = 0 := by simp [c, pre]
  have hct : c t = X.card := by
    have : pre t ∩ X = X := by
      apply Finset.inter_eq_right.2
      intro x hx
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (hcov hx)
      exact Finset.mem_biUnion.2 ⟨i, by simp, hi⟩
    simp only [c, this]
  have hcs : ∀ j, c (j + 1) ≤ c j + 1 := by
    intro j
    let Y : Finset V := (Finset.univ.filter (fun i : Fin t => i.val = j)).biUnion M ∩ X
    have hY : Y.card ≤ 1 := by
      apply Finset.card_le_one.2
      intro x hx y hy
      simp only [Y, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx hy
      obtain ⟨⟨i, hij, hxi⟩, hxX⟩ := hx
      obtain ⟨⟨i', hij', hyi⟩, hyX⟩ := hy
      have : i = i' := Fin.ext (by omega)
      subst this
      exact Finset.card_le_one.1 (hone i) x (Finset.mem_inter.2 ⟨hxi, hxX⟩) y
        (Finset.mem_inter.2 ⟨hyi, hyX⟩)
    have hsub : pre (j + 1) ∩ X ⊆ (pre j ∩ X) ∪ Y := by
      intro x hx
      simp only [pre, Y, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
      obtain ⟨⟨i, hi, hxi⟩, hxX⟩ := hx
      by_cases h : i.val < j
      · exact Or.inl ⟨⟨i, h, hxi⟩, hxX⟩
      · exact Or.inr ⟨⟨i, by omega, hxi⟩, hxX⟩
    calc c (j + 1) ≤ ((pre j ∩ X) ∪ Y).card := Finset.card_le_card hsub
      _ ≤ (pre j ∩ X).card + Y.card := Finset.card_union_le _ _
      _ ≤ c j + 1 := by simp only [c]; omega
  have hmono : ∀ j j', j ≤ j' → c j ≤ c j' := by
    intro j j' h
    apply Finset.card_le_card
    intro x hx
    simp only [pre, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨⟨i, hi, hxi⟩, hxX⟩ := hx
    exact ⟨⟨i, by omega, hxi⟩, hxX⟩
  have hex : ∀ a, ∃ j, min a m * k ≤ c j := fun a =>
    ⟨t, by rw [hct, hX]; exact Nat.mul_le_mul_right _ (min_le_right _ _)⟩
  let lo : ℕ → ℕ := fun a => Nat.find (hex a)
  have L1 : ∀ a, lo a ≤ t := by
    intro a
    apply Nat.find_min' (hex a)
    rw [hct, hX]
    exact Nat.mul_le_mul_right _ (min_le_right _ _)
  have L2 : ∀ a, a ≤ m → a * k ≤ c (lo a) := by
    intro a ha
    have := Nat.find_spec (hex a)
    have e : min a m = a := min_eq_left ha
    calc a * k = min a m * k := by rw [e]
      _ ≤ _ := this
  have L3 : ∀ a, a ≤ m → c (lo a) ≤ a * k := by
    intro a ha
    by_cases h0 : lo a = 0
    · rw [h0, hc0]; exact Nat.zero_le _
    · have hmin := Nat.find_min (hex a) (show lo a - 1 < lo a by omega)
      have e : min a m = a := min_eq_left ha
      have hmin' : c (lo a - 1) < a * k := by
        calc c (lo a - 1) < min a m * k := Nat.lt_of_not_le hmin
          _ = a * k := by rw [e]
      have := hcs (lo a - 1)
      rw [show lo a - 1 + 1 = lo a by omega] at this
      omega
  have L4 : ∀ a a', a ≤ a' → lo a ≤ lo a' := by
    intro a a' h
    exact Nat.find_mono (fun n hn => le_trans (Nat.mul_le_mul_right _ (min_le_min_right _ h)) hn)
  have L5 : ∀ a, a + 1 ≤ m → lo a < lo (a + 1) := by
    intro a ha
    by_contra hcon
    push Not at hcon
    have h1 := hmono _ _ hcon
    have h2 := L3 a (by omega)
    have h3 := L2 (a + 1) ha
    have : (a + 1) * k = a * k + k := by ring
    omega
  let A : Fin m → Finset V := fun a =>
    (Finset.univ.filter (fun i : Fin t => lo a.val ≤ i.val ∧ i.val < lo (a.val + 1))).biUnion M
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro a
    have h5 := L5 a.val (by omega)
    have h1 := L1 (a.val + 1)
    have hA : A a = (Finset.univ.filter (fun i : Fin t => lo a.val ≤ i.val ∧
        i.val ≤ lo a.val + (lo (a.val + 1) - lo a.val - 1))).biUnion M := by
      simp only [A]
      congr 1
      apply Finset.filter_congr
      intro i _
      omega
    rw [hA]
    exact chain_conn G t M hconn hadj (lo a.val) _ (by omega)
  · intro a b hab
    have key : ∀ a b : Fin m, a.val < b.val → Disjoint (A a) (A b) := by
      intro a b hlt
      have hle := L4 (a.val + 1) b.val hlt
      rw [Finset.disjoint_left]
      intro x hxa hxb
      simp only [A, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hxa hxb
      obtain ⟨i, hi, hxi⟩ := hxa
      obtain ⟨j, hj, hxj⟩ := hxb
      have hij : i ≠ j := by intro h; subst h; omega
      exact Finset.disjoint_left.1 (hdisj i j hij) hxi hxj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
    · exact key a b h
    · exact (key b a h).symm
  · intro a
    simp only [A]
    rw [Finset.disjoint_biUnion_left]
    intro i _
    exact hC i
  · intro a
    have h5 := L5 a.val (by omega)
    have hsub : pre (lo (a.val + 1)) ∩ X ⊆ (pre (lo a.val) ∩ X) ∪ (A a ∩ X) := by
      intro x hx
      simp only [pre, A, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
      obtain ⟨⟨i, hi, hxi⟩, hxX⟩ := hx
      by_cases h : i.val < lo a.val
      · exact Or.inl ⟨⟨i, h, hxi⟩, hxX⟩
      · exact Or.inr ⟨⟨i, ⟨by omega, hi⟩, hxi⟩, hxX⟩
    have hc1 : c (lo (a.val + 1)) ≤ c (lo a.val) + (A a ∩ X).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h2 := L3 a.val (by omega)
    have h3 := L2 (a.val + 1) (by omega)
    have : (a.val + 1) * k = a.val * k + k := by ring
    omega

end ExGrid_glue_aux

open ExGrid_glue_aux in
theorem solution (r : ℕ) (hr : 2 ≤ r) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (K : ℕ) (β : Finset V → Finset V)
    (hβ : StableMSR.Recovery.Havens.Haven G K β) (hK : Kbig r ≤ K) : IsMinor (grid r) G := by
  classical
  by_contra hG
  have hKb : (r * r + 1) * Kdem r (r * r * (r * r)) ≤ K := hK
  have hk1 : 1 ≤ Kdem r (r * r * (r * r)) := by
    unfold Kdem; exact Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hm1 : 4 ≤ r * r := by nlinarith
  generalize hm : r * r = m at hKb hk1 hm1
  generalize hkk : Kdem r (m * m) = k at hKb hk1
  obtain ⟨C, t, Ms, hcard, hlink, hconn, hdisj, hCd, hadj, hone, hcov⟩ :=
    mesh_of_haven G K β hβ (m * k) k (by nlinarith) hk1 (by nlinarith)
  obtain ⟨A, hAconn, hAdisj, hAC, hAcnt⟩ :=
    grouping G C (nbhd G C) t Ms hconn hdisj hCd hadj hone hcov m k hk1 hcard
  have hfam : ∀ i j : Fin m, ∃ L : List (List V), IsLinkage G C (A i) (A j) L ∧ k ≤ L.length := by
    intro i j
    obtain ⟨Y, hY, hYc⟩ := Finset.exists_subset_card_eq (hAcnt i)
    obtain ⟨Z, hZ, hZc⟩ := Finset.exists_subset_card_eq (hAcnt j)
    obtain ⟨L, hL, hLl⟩ := hlink Y Z (hY.trans Finset.inter_subset_right)
      (hZ.trans Finset.inter_subset_right) (by rw [hYc, hZc]) (by rw [hYc])
    exact ⟨L, linkage_mono G C Y Z _ _ L hLl (hY.trans Finset.inter_subset_left)
      (hZ.trans Finset.inter_subset_left), by rw [hL, hYc]⟩
  choose F hF using hfam
  let e2 : Fin m × Fin m ≃ Fin (m * m) := finProdFinEquiv
  obtain ⟨p, hp, hpd⟩ := demands r hr G hG (m * m) C (fun l => A (e2.symm l).1)
    (fun l => A (e2.symm l).2) (fun l => F (e2.symm l).1 (e2.symm l).2)
    (fun l => (hF _ _).1) (fun l => by rw [hkk]; exact (hF _ _).2)
  let q : Fin m → Fin m → List V := fun i j => p (e2 (i, j))
  have hq : ∀ i j, IsCPath G C (A i) (A j) (q i j) := by
    intro i j
    have := hp (e2 (i, j))
    simpa only [Equiv.symm_apply_apply] using this
  have hqd : ∀ i j i' j', (i, j) ≠ (i', j') → ∀ v ∈ q i j, v ∉ q i' j' := by
    intro i j i' j' hne v hv
    exact hpd _ _ (fun h => hne (e2.injective h)) v hv
  have hinC : ∀ i j, ∀ v ∈ inner (q i j), v ∈ C := fun i j => (hq i j).2.2.2
  have hinq : ∀ i j, ∀ v ∈ inner (q i j), v ∈ q i j := fun i j v hv =>
    (List.tail_sublist _).subset ((List.dropLast_sublist _).subset hv)
  let B : Fin m → Set V := fun i => (A i : Set V) ∪ {v | ∃ j, i < j ∧ v ∈ inner (q i j)}
  have hBne : ∀ i, ∃ u, u ∈ A i := by
    intro i
    obtain ⟨⟨u, hu⟩⟩ := (hAconn i).nonempty
    exact ⟨u, hu⟩
  have hBconn : ∀ i, (G.induce (B i)).Connected := by
    intro i
    obtain ⟨u, hu⟩ := hBne i
    apply SimpleGraph.induce_connected_of_patches u (Or.inl hu)
    intro v hv
    rcases hv with hv | ⟨j, hij, hv⟩
    · refine ⟨A i, Set.subset_union_left, hu, hv, ?_⟩
      exact (hAconn i).preconnected _ _
    · obtain ⟨⟨-, -, hc⟩, ⟨a, ha, haS⟩, -, -⟩ := hq i j
      obtain ⟨w, hw⟩ := inner_reach G (q i j) hc a ha v hv
      refine ⟨(A i : Set V) ∪ {x | x ∈ w.support}, ?_, Or.inl hu,
        Or.inr (SimpleGraph.Walk.end_mem_support w), ?_⟩
      · rintro x (hx | hx)
        · exact Or.inl hx
        · rcases hw x hx with rfl | hx'
          · exact Or.inl haS
          · exact Or.inr ⟨j, hij, hx'⟩
      · exact (SimpleGraph.induce_union_connected (hAconn i).preconnected
          (SimpleGraph.Walk.connected_induce_support w).preconnected
          ⟨a, haS, SimpleGraph.Walk.start_mem_support w⟩).preconnected _ _
  have hBdisj : ∀ i i', i ≠ i' → Disjoint (B i) (B i') := by
    intro i i' hii
    rw [Set.disjoint_left]
    rintro x (hx | ⟨j, -, hx⟩) (hx' | ⟨j', -, hx'⟩)
    · exact Finset.disjoint_left.1 (hAdisj i i' hii) hx hx'
    · exact Finset.disjoint_left.1 (hAC i) hx (hinC _ _ x hx')
    · exact Finset.disjoint_left.1 (hAC i') hx' (hinC _ _ x hx)
    · exact hqd i j i' j' (fun h => hii (Prod.ext_iff.1 h).1) x (hinq _ _ x hx)
        (hinq _ _ x hx')
  have hBadj : ∀ i i', i < i' → ∃ x ∈ B i, ∃ y ∈ B i', G.Adj x y := by
    intro i i' hlt
    obtain ⟨x, y, hx, hy, hxy⟩ := last_adj G C (A i) (A i') (q i i') (hq i i')
      (hAdisj i i' (ne_of_lt hlt))
    refine ⟨x, ?_, y, Or.inl hy, hxy⟩
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr ⟨i', hlt, hx⟩
  apply hG
  let e : Fin r × Fin r ≃ Fin m := finProdFinEquiv.trans (finCongr hm)
  refine ⟨fun w => B (e w), fun w => ⟨?_, hBconn _⟩, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hBne (e w)
    exact ⟨u, Or.inl hu⟩
  · intro a b hab
    exact hBdisj _ _ (fun h => hab (e.injective h))
  · intro a b hadj'
    have hne : e a ≠ e b := fun h => (grid r).ne_of_adj hadj' (e.injective h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact hBadj _ _ h
    · obtain ⟨x, hx, y, hy, hxy⟩ := hBadj _ _ h
      exact ⟨y, hy, x, hx, hxy.symm⟩
