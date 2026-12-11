-- Prove2me | solution 1 for ArcFlowBPP.flow_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-10T23:19:42.618899+00:00
-- url     : https://prove2.me/submissions/96fa5edb-2725-4f9c-a154-b054bf55472a

import Mathlib
import Definitions.hex_9f.hex_53.Def_ArcFlowBPP_LabelledGraph
import Definitions.hex_ea.hex_c0.Def_ArcFlowBPP_IsWalk
import Definitions.hex_75.hex_56.Def_ArcFlowBPP_IsAcyclic
import Definitions.hex_ef.hex_14.Def_ArcFlowBPP_IsArcFlowGraph
import Definitions.hex_c4.hex_22.Def_ArcFlowBPP_FlowConservation

open ArcFlowBPP

theorem afd_walk_append {m : ℕ} {V A : Type*} (G : LabelledGraph m V A) (p q : List A) :
    ∀ x y : V, IsWalk G x (p ++ q) y ↔ ∃ k, IsWalk G x p k ∧ IsWalk G k q y := by
  induction p with
  | nil => intro x y; simp [IsWalk]
  | cons a p ih =>
    intro x y
    simp only [List.cons_append, IsWalk, ih]
    constructor
    · rintro ⟨h, k, h1, h2⟩
      exact ⟨k, ⟨h, h1⟩, h2⟩
    · rintro ⟨k, ⟨h, h1⟩, h2⟩
      exact ⟨h, k, h1, h2⟩

theorem afd_walk_first {m : ℕ} {V A : Type*} {G : LabelledGraph m V A} {c : A} {σ : List A}
    {u v : V} (h : IsWalk G u (c :: σ) v) : G.tail c = u :=
  (show G.tail c = u ∧ IsWalk G (G.head c) σ v from h).1

theorem afd_walk_last {m : ℕ} {V A : Type*} {G : LabelledGraph m V A} {b : A} {σ : List A}
    {u v : V} (h : IsWalk G u (σ ++ [b]) v) : G.head b = v := by
  obtain ⟨k, _, h2⟩ := (afd_walk_append G σ [b] u v).1 h
  exact (show G.tail b = k ∧ G.head b = v from h2).2

theorem afd_walk_snoc {m : ℕ} {V A : Type*} {G : LabelledGraph m V A} {b : A} {σ : List A}
    {u v : V} (h : IsWalk G u σ v) (hb : G.tail b = v) : IsWalk G u (σ ++ [b]) (G.head b) :=
  (afd_walk_append G σ [b] u _).2 ⟨v, h, show G.tail b = v ∧ G.head b = G.head b from ⟨hb, rfl⟩⟩

theorem afd_walk_cons {m : ℕ} {V A : Type*} {G : LabelledGraph m V A} {b : A} {σ : List A}
    {v : V} (h : IsWalk G (G.head b) σ v) : IsWalk G (G.tail b) (b :: σ) v :=
  show G.tail b = G.tail b ∧ IsWalk G (G.head b) σ v from ⟨rfl, h⟩

theorem afd_walk_nodup {m : ℕ} {V A : Type*} (G : LabelledGraph m V A) (hG : IsAcyclic G) :
    ∀ (π : List A) (x y : V), IsWalk G x π y → π.Nodup
  | [], _, _, _ => List.nodup_nil
  | a :: π, x, y, h => by
    have hw : G.tail a = x ∧ IsWalk G (G.head a) π y := h
    rw [List.nodup_cons]
    refine ⟨fun hm => ?_, afd_walk_nodup G hG π _ y hw.2⟩
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hm
    obtain ⟨k, h1, h2⟩ := (afd_walk_append G p (a :: q) (G.head a) y).1 hw.2
    have hk : G.tail a = k := (show G.tail a = k ∧ IsWalk G (G.head a) q y from h2).1
    rw [← hk] at h1
    exact hG (G.tail a) (a :: p) (List.cons_ne_nil _ _)
      (show G.tail a = G.tail a ∧ IsWalk G (G.head a) p (G.tail a) from ⟨rfl, h1⟩)

theorem afd_st_ne {m : ℕ} {V A : Type*} (G : LabelledGraph m V A) (hG : IsArcFlowGraph G) :
    G.s ≠ G.t :=
  fun h => And.right hG [] (show G.t = G.s from h.symm)

theorem afd_count_cons_sum {A : Type*} [Fintype A] [DecidableEq A] {R : Type*} [CommRing R]
    (a : A) (π : List A) (P : A → Prop) [DecidablePred P] :
    ∑ b ∈ Finset.univ.filter P, ((a :: π).count b : R) =
      ∑ b ∈ Finset.univ.filter P, (π.count b : R) + if P a then 1 else 0 := by
  have key : ∀ b, ((a :: π).count b : R) = (π.count b : R) + if b = a then 1 else 0 := by
    intro b
    by_cases hb : b = a
    · subst hb; simp [List.count_cons]
    · simp [hb, Ne.symm hb]
  simp only [key, Finset.sum_add_distrib]
  congr 1
  by_cases hP : P a
  · rw [if_pos hP, Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hP⟩) h
  · rw [if_neg hP]
    apply Finset.sum_eq_zero
    intro b hb
    have hbP := (Finset.mem_filter.1 hb).2
    have hne : b ≠ a := fun h => hP (h ▸ hbP)
    simp [hne]

theorem afd_walk_flow {m : ℕ} {V A : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]
    {R : Type*} [CommRing R] (G : LabelledGraph m V A) :
    ∀ (π : List A) (x y : V), IsWalk G x π y → ∀ k : V,
      (∑ a ∈ Finset.univ.filter (fun a => G.head a = k), (π.count a : R)) +
          (if k = x then 1 else 0) =
        (∑ a ∈ Finset.univ.filter (fun a => G.tail a = k), (π.count a : R)) +
          (if k = y then 1 else 0)
  | [], x, y, h, k => by
    have hxy : x = y := h
    subst hxy
    simp
  | a :: π, x, y, h, k => by
    have hw : G.tail a = x ∧ IsWalk G (G.head a) π y := h
    have ih := afd_walk_flow (R := R) G π (G.head a) y hw.2 k
    rw [afd_count_cons_sum (R := R) a π (fun b => G.head b = k),
      afd_count_cons_sum (R := R) a π (fun b => G.tail b = k)]
    rw [← hw.1]
    have e1 : (if G.head a = k then (1 : R) else 0) = if k = G.head a then 1 else 0 := by
      by_cases h' : G.head a = k
      · rw [if_pos h', if_pos h'.symm]
      · rw [if_neg h', if_neg (fun e => h' e.symm)]
    have e2 : (if G.tail a = k then (1 : R) else 0) = if k = G.tail a then 1 else 0 := by
      by_cases h' : G.tail a = k
      · rw [if_pos h', if_pos h'.symm]
      · rw [if_neg h', if_neg (fun e => h' e.symm)]
    rw [e1, e2]
    linear_combination ih

theorem afd_pos_out {m : ℕ} {V A : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (G : LabelledGraph m V A) (f : A → R) (z : R) (hnn : ∀ a, 0 ≤ f a)
    (hc : FlowConservation G f z) (v : V) (hvs : v ≠ G.s) (hvt : v ≠ G.t) (b : A)
    (hb : G.head b = v) (hpos : 0 < f b) : ∃ c, G.tail c = v ∧ 0 < f c := by
  have h := hc v
  rw [if_neg hvs, if_neg hvt, add_zero, add_zero] at h
  by_contra hcon
  push_neg at hcon
  have hout : ∑ c ∈ Finset.univ.filter (fun c => G.tail c = v), f c = 0 :=
    Finset.sum_eq_zero fun c hc' =>
      le_antisymm (hcon c (Finset.mem_filter.1 hc').2) (hnn c)
  have hin : f b ≤ ∑ c ∈ Finset.univ.filter (fun c => G.head c = v), f c :=
    Finset.single_le_sum (fun c _ => hnn c) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)
  linarith

theorem afd_pos_in {m : ℕ} {V A : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (G : LabelledGraph m V A) (f : A → R) (z : R) (hnn : ∀ a, 0 ≤ f a)
    (hc : FlowConservation G f z) (v : V) (hvs : v ≠ G.s) (hvt : v ≠ G.t) (c : A)
    (hc' : G.tail c = v) (hpos : 0 < f c) : ∃ b, G.head b = v ∧ 0 < f b := by
  have h := hc v
  rw [if_neg hvs, if_neg hvt, add_zero, add_zero] at h
  by_contra hcon
  push_neg at hcon
  have hin : ∑ b ∈ Finset.univ.filter (fun b => G.head b = v), f b = 0 :=
    Finset.sum_eq_zero fun b hb =>
      le_antisymm (hcon b (Finset.mem_filter.1 hb).2) (hnn b)
  have hout : f c ≤ ∑ b ∈ Finset.univ.filter (fun b => G.tail b = v), f b :=
    Finset.single_le_sum (fun b _ => hnn b) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc'⟩)
  linarith

theorem afd_pos_walk {m : ℕ} {V A : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (G : LabelledGraph m V A) (hG : IsArcFlowGraph G) (f : A → R) (z : R)
    (hnn : ∀ a, 0 ≤ f a) (hc : FlowConservation G f z) (a₀ : A) (ha₀ : 0 < f a₀) :
    ∃ σ : List A, IsWalk G G.s σ G.t ∧ ∀ a ∈ σ, 0 < f a := by
  classical
  have hA : IsAcyclic G := And.left hG
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Prop, ∀ L, P L ↔
      ∃ u v σ, IsWalk G u σ v ∧ (∀ a ∈ σ, 0 < f a) ∧ σ.length = L :=
    ⟨_, fun L => Iff.rfl⟩
  have hbound : ∀ L, P L → L ≤ Fintype.card A := by
    intro L hL
    obtain ⟨u, v, σ, hσ, _, rfl⟩ := (hP L).1 hL
    exact (afd_walk_nodup G hA σ u v hσ).length_le_card
  have hP1 : P 1 := (hP 1).2
    ⟨G.tail a₀, G.head a₀, [a₀], by simp [IsWalk], by simpa using ha₀, rfl⟩
  have hB : 1 ≤ Fintype.card A := Fintype.card_pos_iff.2 ⟨a₀⟩
  obtain ⟨M, hM⟩ : ∃ M, M = Nat.findGreatest P (Fintype.card A) := ⟨_, rfl⟩
  have hPM : P M := by rw [hM]; exact Nat.findGreatest_spec hB hP1
  have hmax : ∀ L, P L → L ≤ M := fun L hL => by
    rw [hM]; exact Nat.le_findGreatest (hbound L hL) hL
  obtain ⟨u, v, σ, hσ, hpos, hlen⟩ := (hP M).1 hPM
  have hne : σ ≠ [] := by
    rintro rfl
    have := hmax 1 hP1
    simp at hlen
    omega
  have hnoext : ∀ τ u' v', IsWalk G u' τ v' → (∀ a ∈ τ, 0 < f a) → τ.length ≤ M :=
    fun τ u' v' h hp => hmax _ ((hP _).2 ⟨u', v', τ, h, hp, rfl⟩)
  have hfirst : ∃ c, G.tail c = u ∧ 0 < f c := by
    obtain ⟨c, σ1, hcs⟩ := List.exists_cons_of_ne_nil hne
    have hσc : IsWalk G u (c :: σ1) v := by rw [← hcs]; exact hσ
    exact ⟨c, afd_walk_first hσc, hpos c (by simp [hcs])⟩
  have hlast : ∃ b, G.head b = v ∧ 0 < f b := by
    have hsplit : σ = σ.dropLast ++ [σ.getLast hne] :=
      (List.dropLast_append_getLast hne).symm
    have hσ' : IsWalk G u (σ.dropLast ++ [σ.getLast hne]) v := by
      rw [← hsplit]; exact hσ
    exact ⟨σ.getLast hne, afd_walk_last hσ', hpos _ (List.getLast_mem hne)⟩
  have hu : u = G.s ∨ u = G.t := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨c, hc1, hc2⟩ := hfirst
    obtain ⟨b, hb1, hb2⟩ := afd_pos_in G f z hnn hc u hcon.1 hcon.2 c hc1 hc2
    have hw : IsWalk G (G.tail b) (b :: σ) v := afd_walk_cons (by rw [hb1]; exact hσ)
    have hposb : ∀ a ∈ b :: σ, 0 < f a := by
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hb2
      · exact hpos a ha
    have := hnoext _ _ _ hw hposb
    rw [List.length_cons, hlen] at this
    omega
  have hv : v = G.t ∨ v = G.s := by
    by_cases hvt : v = G.t
    · exact Or.inl hvt
    by_cases hvs : v = G.s
    · exact Or.inr hvs
    exfalso
    obtain ⟨b, hb1, hb2⟩ := hlast
    obtain ⟨c, hc1, hc2⟩ := afd_pos_out G f z hnn hc v hvs hvt b hb1 hb2
    have hw := afd_walk_snoc hσ hc1
    have hposc : ∀ a ∈ σ ++ [c], 0 < f a := by
      intro a ha
      rcases List.mem_append.1 ha with h | h
      · exact hpos a h
      · rw [List.mem_singleton.1 h]; exact hc2
    have := hnoext _ _ _ hw hposc
    rw [List.length_append, hlen, List.length_singleton] at this
    omega
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact ⟨σ, hσ, hpos⟩
  · exact absurd hσ (hA G.s σ hne)
  · exact absurd hσ (hA G.t σ hne)
  · exact absurd hσ (And.right hG σ)

theorem afd_zero_flow {m : ℕ} {V A : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (G : LabelledGraph m V A) (hG : IsArcFlowGraph G) (f : A → R) (z : R)
    (hf : ∀ a, f a = 0) (hc : FlowConservation G f z) : z = 0 := by
  have h := hc G.s
  simpa [hf, afd_st_ne G hG] using h

theorem afd_zero_result {m : ℕ} {V A : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (G : LabelledGraph m V A) (hG : IsArcFlowGraph G) (f : A → R) (z : R)
    (hf : ∀ a, f a = 0) (hc : FlowConservation G f z) :
    ∃ (n : ℕ) (π : Fin n → List A) (w : Fin n → R),
      (∀ j, IsWalk G G.s (π j) G.t) ∧ (∀ j, 0 ≤ w j) ∧
      (∀ a, f a = ∑ j, w j * ((π j).count a : R)) ∧ ∑ j, w j = z :=
  ⟨0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    fun a => by simp [hf],
    by simp [afd_zero_flow G hG f z hf hc]⟩

theorem afd_core {m : ℕ} {V A : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (G : LabelledGraph m V A) (hG : IsArcFlowGraph G) (N : ℕ) :
    ∀ (f : A → R) (z : R), (Finset.univ.filter (fun a => f a ≠ 0)).card ≤ N →
      (∀ a, 0 ≤ f a) → FlowConservation G f z →
      ∃ (n : ℕ) (π : Fin n → List A) (w : Fin n → R),
        (∀ j, IsWalk G G.s (π j) G.t) ∧ (∀ j, 0 ≤ w j) ∧
        (∀ a, f a = ∑ j, w j * ((π j).count a : R)) ∧ ∑ j, w j = z := by
  induction N with
  | zero =>
    intro f z hcard _ hc
    apply afd_zero_result G hG f z _ hc
    intro a
    by_contra ha
    have hmem : a ∈ Finset.univ.filter (fun a => f a ≠ 0) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩
    have := Finset.card_pos.2 ⟨a, hmem⟩
    omega
  | succ N ih =>
    intro f z hcard hnn hc
    by_cases hall : ∀ a, f a = 0
    · exact afd_zero_result G hG f z hall hc
    push_neg at hall
    obtain ⟨a₁, ha₁⟩ := hall
    have hpos₁ : 0 < f a₁ := lt_of_le_of_ne (hnn a₁) (Ne.symm ha₁)
    obtain ⟨σ, hσ, hpos⟩ := afd_pos_walk G hG f z hnn hc a₁ hpos₁
    have hne : σ ≠ [] := by
      rintro rfl
      exact afd_st_ne G hG (show G.s = G.t from hσ)
    obtain ⟨c₀, rest, hcr⟩ := List.exists_cons_of_ne_nil hne
    have hne' : σ.toFinset.Nonempty := ⟨c₀, List.mem_toFinset.2 (by simp [hcr])⟩
    obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image σ.toFinset f hne'
    have ha₀σ : a₀ ∈ σ := List.mem_toFinset.1 ha₀
    obtain ⟨w, hw⟩ : ∃ w, w = f a₀ := ⟨_, rfl⟩
    have hw0 : 0 ≤ w := hw ▸ hnn a₀
    have hnd : σ.Nodup := afd_walk_nodup G (And.left hG) σ _ _ hσ
    have hcnt1 : ∀ a ∈ σ, (σ.count a : R) = 1 := fun a ha => by
      rw [List.count_eq_one_of_mem hnd ha]; simp
    have hcnt0 : ∀ a, a ∉ σ → (σ.count a : R) = 0 := fun a ha => by
      rw [List.count_eq_zero_of_not_mem ha]; simp
    obtain ⟨g, hg⟩ : ∃ g : A → R, ∀ a, g a = f a - w * (σ.count a : R) :=
      ⟨_, fun a => rfl⟩
    have hg_nn : ∀ a, 0 ≤ g a := by
      intro a
      rw [hg a]
      by_cases ha : a ∈ σ
      · rw [hcnt1 a ha, mul_one, hw]
        exact sub_nonneg.2 (hmin a (List.mem_toFinset.2 ha))
      · rw [hcnt0 a ha, mul_zero, sub_zero]
        exact hnn a
    have hg_cons : FlowConservation G g (z - w) := by
      unfold FlowConservation
      intro k
      have h1 := hc k
      have h2 := afd_walk_flow (R := R) G σ G.s G.t hσ k
      have e1 : ∑ a ∈ Finset.univ.filter (fun a => G.head a = k), g a =
          ∑ a ∈ Finset.univ.filter (fun a => G.head a = k), f a -
            w * ∑ a ∈ Finset.univ.filter (fun a => G.head a = k), (σ.count a : R) := by
        simp only [hg, Finset.sum_sub_distrib, Finset.mul_sum]
      have e2 : ∑ a ∈ Finset.univ.filter (fun a => G.tail a = k), g a =
          ∑ a ∈ Finset.univ.filter (fun a => G.tail a = k), f a -
            w * ∑ a ∈ Finset.univ.filter (fun a => G.tail a = k), (σ.count a : R) := by
        simp only [hg, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [e1, e2]
      split_ifs at h1 h2 ⊢ <;> linear_combination h1 - w * h2
    have hsub : Finset.univ.filter (fun a => g a ≠ 0) ⊆
        Finset.univ.filter (fun a => f a ≠ 0) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, fun hf0 => ha.2 ?_⟩
      have hprod := mul_nonneg hw0 (Nat.cast_nonneg (σ.count a) : (0 : R) ≤ (σ.count a : R))
      have hga := hg_nn a
      rw [hg a, hf0] at hga ⊢
      exact le_antisymm (by linarith) (by linarith)
    have ha₀f : a₀ ∈ Finset.univ.filter (fun a => f a ≠ 0) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (hpos a₀ ha₀σ).ne'⟩
    have ha₀g : a₀ ∉ Finset.univ.filter (fun a => g a ≠ 0) := by
      intro hmem
      apply (Finset.mem_filter.1 hmem).2
      rw [hg a₀, hcnt1 a₀ ha₀σ, mul_one, ← hw, sub_self]
    have hlt := Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset hsub).2 ⟨a₀, ha₀f, ha₀g⟩)
    have hcardg : (Finset.univ.filter (fun a => g a ≠ 0)).card ≤ N := by omega
    obtain ⟨n, π', w', hwalk, hw'nn, hsum, hz⟩ := ih g (z - w) hcardg hg_nn hg_cons
    refine ⟨n + 1, Fin.cons σ π', Fin.cons w w', ?_, ?_, ?_, ?_⟩
    · intro j
      induction j using Fin.cases with
      | zero => simpa using hσ
      | succ i => simpa using hwalk i
    · intro j
      induction j using Fin.cases with
      | zero => simpa using hw0
      | succ i => simpa using hw'nn i
    · intro a
      have h3 := hsum a
      rw [hg a] at h3
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      linarith
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hz]
      ring

theorem afd_cast_flow {m : ℕ} {V A : Type*} [Fintype A] [DecidableEq V]
    (G : LabelledGraph m V A) (f : A → ℕ) (z : ℕ) (hc : FlowConservation G f z) :
    FlowConservation G (fun a => (f a : ℤ)) (z : ℤ) := by
  unfold FlowConservation at *
  intro k
  have h := congrArg (Nat.cast : ℕ → ℤ) (hc k)
  push_cast at h
  exact h

theorem solution {m : ℕ} {V A : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]
    (G : LabelledGraph m V A) (hG : IsArcFlowGraph G) :
    (∀ (f : A → ℝ) (z : ℝ), (∀ a, 0 ≤ f a) → FlowConservation G f z →
      ∃ (n : ℕ) (π : Fin n → List A) (w : Fin n → ℝ),
        (∀ j, IsWalk G G.s (π j) G.t) ∧ (∀ j, 0 ≤ w j) ∧
        (∀ a, f a = ∑ j, w j * ((π j).count a : ℝ)) ∧ ∑ j, w j = z) ∧
    (∀ (f : A → ℕ) (z : ℕ), FlowConservation G f z →
      ∃ (n : ℕ) (π : Fin n → List A) (w : Fin n → ℕ),
        (∀ j, IsWalk G G.s (π j) G.t) ∧
        (∀ a, f a = ∑ j, w j * (π j).count a) ∧ ∑ j, w j = z) := by
  constructor
  · intro f z hnn hc
    exact afd_core G hG _ f z le_rfl hnn hc
  · intro f z hc
    obtain ⟨n, π, w, hπ, hw, hsum, hz⟩ :=
      afd_core G hG _ (fun a => (f a : ℤ)) (z : ℤ) le_rfl (fun a => by simp)
        (afd_cast_flow G f z hc)
    have hcast : ∀ j, ((w j).toNat : ℤ) = w j := fun j => Int.toNat_of_nonneg (hw j)
    refine ⟨n, π, fun j => (w j).toNat, hπ, fun a => ?_, ?_⟩
    · have h2 : ((∑ j, (w j).toNat * (π j).count a : ℕ) : ℤ) =
          ∑ j, w j * ((π j).count a : ℤ) := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_mul, hcast]
      apply Nat.cast_injective (R := ℤ)
      rw [h2]
      exact hsum a
    · apply Nat.cast_injective (R := ℤ)
      rw [Nat.cast_sum]
      simp only [hcast]
      exact hz
