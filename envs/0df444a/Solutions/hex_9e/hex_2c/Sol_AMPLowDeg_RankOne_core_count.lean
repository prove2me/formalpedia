-- Prove2me | solution 1 for AMPLowDeg.RankOne.core_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:45:36.344148+00:00
-- url     : https://prove2.me/submissions/b5e410a1-316c-4860-a3d3-fa8467128e6f

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLD_FK
open AMPLowDeg.RankOne

variable {n : ℕ}

lemma incid_mkEdge (x y i : Fin n) :
    incid (mkEdge x y) i = (if x = i then 1 else 0) + (if y = i then 1 else 0) := by
  unfold incid mkEdge
  split_ifs <;> simp_all

lemma deg_add (f g : Edge n → ℕ) (i : Fin n) : deg (f + g) i = deg f i + deg g i := by
  unfold deg; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun e _ => ?_
  simp [add_mul]

lemma deg_edgeIdx (x y i : Fin n) :
    deg (edgeIdx x y) i = (if x = i then 1 else 0) + (if y = i then 1 else 0) := by
  unfold deg edgeIdx
  rw [Finset.sum_eq_single (mkEdge x y)]
  · simp [incid_mkEdge]
  · intro b _ hb; simp [hb]
  · simp

lemma absIdx_add (f g : Edge n → ℕ) : absIdx (f + g) = absIdx f + absIdx g := by
  unfold absIdx; simp [Finset.sum_add_distrib]

lemma absIdx_edgeIdx (x y : Fin n) : absIdx (edgeIdx x y) = 1 := by
  unfold absIdx edgeIdx; simp

lemma le_absIdx (f : Edge n → ℕ) (e : Edge n) : f e ≤ absIdx f := by
  unfold absIdx; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)

lemma incid_pos_iff (e : Edge n) (i : Fin n) : 0 < incid e i ↔ (e.1.1 = i ∨ e.1.2 = i) := by
  unfold incid; split_ifs <;> simp_all

lemma mem_vertexSet_iff (f : Edge n → ℕ) (i : Fin n) : i ∈ vertexSet f ↔ 0 < deg f i := by
  unfold vertexSet deg
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, he, hi⟩
    exact lt_of_lt_of_le (Nat.mul_pos he ((incid_pos_iff e i).2 hi))
      (Finset.single_le_sum (f := fun e => f e * incid e i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e))
  · intro h
    obtain ⟨e, -, he⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => 0)
      (g := fun e => f e * incid e i) (by simpa using h)
    refine ⟨e, Nat.pos_of_mul_pos_right he, (incid_pos_iff e i).1 (Nat.pos_of_mul_pos_left he)⟩

lemma sum_incid (e : Edge n) : ∑ i, incid e i = 2 := by
  unfold incid; rw [Finset.sum_add_distrib]; simp

lemma sum_deg (f : Edge n → ℕ) : ∑ i, deg f i = 2 * absIdx f := by
  unfold deg absIdx
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.mul_sum, sum_incid]; ring

lemma sum_deg_vertexSet (f : Edge n → ℕ) : ∑ i ∈ vertexSet f, deg f i = 2 * absIdx f := by
  rw [← sum_deg]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  rw [mem_vertexSet_iff] at hi; omega


lemma mkEdge_self (e : Edge n) : mkEdge e.1.1 e.1.2 = e := by
  unfold mkEdge; rw [dif_pos e.2]

lemma mkEdge_comm (x y : Fin n) : mkEdge x y = mkEdge y x := by
  unfold mkEdge
  by_cases h1 : x ≤ y <;> by_cases h2 : y ≤ x
  · have := le_antisymm h1 h2; subst this; rfl
  · rw [dif_pos h1, dif_neg h2]
  · rw [dif_neg h1, dif_pos h2]
  · exact absurd (le_of_lt (lt_of_not_ge h1)) h2

lemma mkEdge_ends (x y : Fin n) :
    ((mkEdge x y).1.1 = x ∧ (mkEdge x y).1.2 = y) ∨ ((mkEdge x y).1.1 = y ∧ (mkEdge x y).1.2 = x) := by
  unfold mkEdge; split_ifs <;> simp

lemma eq_mkEdge_of (e : Edge n) (x y : Fin n)
    (h : (e.1.1 = x ∧ e.1.2 = y) ∨ (e.1.1 = y ∧ e.1.2 = x)) : e = mkEdge x y := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2, mkEdge_self]
  · rw [← h1, ← h2, mkEdge_comm, mkEdge_self]

lemma mkEdge_eq_imp {x y x' y' : Fin n} (h : mkEdge x y = mkEdge x' y') : x' = x ∨ x' = y := by
  have h1 := mkEdge_ends x y
  have h2 := mkEdge_ends x' y'
  rw [h] at h1
  rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exact Or.inl (b1.symm.trans a1)
  · exact Or.inr (b2.symm.trans a2)
  · exact Or.inr (b1.symm.trans a1)
  · exact Or.inl (b2.symm.trans a2)

lemma edgeIdx_apply (x y : Fin n) (e : Edge n) :
    edgeIdx x y e = if e = mkEdge x y then 1 else 0 := rfl

lemma edgeIdx_ends (a b : Fin n) :
    edgeIdx (mkEdge a b).1.1 (mkEdge a b).1.2 = edgeIdx a b := by
  unfold edgeIdx; rw [mkEdge_self]

lemma edgeIdx_comm (x y : Fin n) : edgeIdx x y = edgeIdx y x := by
  unfold edgeIdx; rw [mkEdge_comm]

lemma edgeIdx_pair (u a b : Fin n) :
    edgeIdx u (mkEdge a b).1.1 + edgeIdx u (mkEdge a b).1.2 = edgeIdx u a + edgeIdx u b := by
  rcases mkEdge_ends a b with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, add_comm]

lemma adj_iff (f : Edge n → ℕ) (x y : Fin n) : adj f x y ↔ 0 < f (mkEdge x y) := by
  constructor
  · rintro ⟨e, he, h⟩
    rwa [eq_mkEdge_of e x y h] at he
  · intro h; exact ⟨mkEdge x y, h, mkEdge_ends x y⟩

lemma adj_symm' (f : Edge n → ℕ) : Symmetric (adj f) := by
  intro x y h; rw [adj_iff] at h ⊢; rwa [mkEdge_comm]

lemma rtg_symm {f : Edge n → ℕ} {x y : Fin n} (h : Relation.ReflTransGen (adj f) x y) :
    Relation.ReflTransGen (adj f) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (adj_symm' f hbc) ih

lemma mem_vertexSet_of_adj (f : Edge n → ℕ) {x y : Fin n} (h : adj f x y) : x ∈ vertexSet f := by
  obtain ⟨e, he, h⟩ := h
  unfold vertexSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact ⟨e, he, Or.inl h1⟩
  · exact ⟨e, he, Or.inr h2⟩

lemma le_deg (f : Edge n → ℕ) (e : Edge n) (i : Fin n) : f e * incid e i ≤ deg f i := by
  unfold deg
  exact Finset.single_le_sum (f := fun e => f e * incid e i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)

lemma le_deg_mkEdge (f : Edge n → ℕ) (u y : Fin n) : f (mkEdge u y) ≤ deg f u := by
  have h := le_deg f (mkEdge u y) u
  rw [incid_mkEdge] at h
  simp only [if_true] at h
  split_ifs at h <;> nlinarith

lemma two_le_deg_of_loop (f : Edge n → ℕ) (u : Fin n) (h : 0 < f (mkEdge u u)) : 2 ≤ deg f u := by
  have h2 := le_deg f (mkEdge u u) u
  rw [incid_mkEdge] at h2
  simp only [if_true] at h2
  nlinarith

lemma exists_nbr (f : Edge n → ℕ) (u : Fin n) (h : 0 < deg f u) : ∃ b, 0 < f (mkEdge u b) := by
  rw [← mem_vertexSet_iff] at h
  unfold vertexSet at h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  obtain ⟨e, he, h | h⟩ := h
  · exact ⟨e.1.2, by rwa [← eq_mkEdge_of e u e.1.2 (Or.inl ⟨h, rfl⟩)]⟩
  · exact ⟨e.1.1, by rwa [← eq_mkEdge_of e u e.1.1 (Or.inr ⟨rfl, h⟩)]⟩

lemma decomp (f : Edge n → ℕ) (x y : Fin n) (h : 0 < f (mkEdge x y)) :
    f = (f - edgeIdx x y) + edgeIdx x y := by
  funext e
  simp only [Pi.add_apply, Pi.sub_apply, edgeIdx_apply]
  split_ifs with he
  · subst he; omega
  · omega

lemma exit_step {α : Type*} {R : α → α → Prop} {a b : α} (h : Relation.ReflTransGen R a b)
    (hab : a ≠ b) : ∃ c, c ≠ a ∧ R a c := by
  by_contra hc
  have hc' : ∀ c, R a c → c = a := fun c hr => by
    by_contra hne; exact hc ⟨c, hne, hr⟩
  have key : ∀ d, Relation.ReflTransGen R a d → d = a := by
    intro d hd
    induction hd with
    | refl => rfl
    | tail _ hbc ih => subst ih; exact hc' _ hbc
  exact hab (key b h).symm


lemma extract {r u : Fin n} {γ : Edge n → ℕ} (hc : IsRootedCore r γ) (hu : u ∈ vertexSet γ)
    (hur : u ≠ r) (hd : deg γ u = 2) :
    ∃ a b : Fin n, ∃ γ'' : Edge n → ℕ,
      a ≠ u ∧ b ≠ u ∧ γ = γ'' + edgeIdx u a + edgeIdx u b ∧ deg γ'' u = 0 := by
  obtain ⟨a, hau, hadj⟩ := exit_step (hc.1 u hu r hc.2.1) hur
  have h1 : 0 < γ (mkEdge u a) := (adj_iff _ _ _).1 hadj
  obtain ⟨γ1, hγ1⟩ : ∃ γ1, γ1 = γ - edgeIdx u a := ⟨_, rfl⟩
  have e1 : γ = γ1 + edgeIdx u a := by rw [hγ1]; exact decomp γ u a h1
  have hd1 : deg γ1 u = 1 := by
    have := hd; rw [e1, deg_add, deg_edgeIdx] at this
    simp only [if_true, if_neg hau] at this; omega
  obtain ⟨b, hb⟩ := exists_nbr γ1 u (by omega)
  have hbu : b ≠ u := by
    rintro rfl; have := two_le_deg_of_loop γ1 b hb; omega
  have e2 := decomp γ1 u b hb
  refine ⟨a, b, γ1 - edgeIdx u b, hau, hbu, ?_, ?_⟩
  · calc γ = γ1 + edgeIdx u a := e1
      _ = (γ1 - edgeIdx u b + edgeIdx u b) + edgeIdx u a := by rw [← e2]
      _ = _ := add_right_comm _ _ _
  · have := hd1; rw [e2, deg_add, deg_edgeIdx] at this
    simp only [if_true, if_neg hbu] at this; omega

lemma mkEdge_inj_right {u y a : Fin n} (h : mkEdge u y = mkEdge u a) (hau : a ≠ u) : y = a := by
  rw [mkEdge_comm u y, mkEdge_comm u a] at h
  rcases mkEdge_eq_imp h with h | h
  · exact h.symm
  · exact absurd h hau

noncomputable def d2 (r : Fin n) (γ : Edge n → ℕ) : Finset (Fin n) :=
  (vertexSet γ).filter (fun i => i ≠ r ∧ deg γ i = 2)

section contract
variable {r u a b : Fin n} {γ γ'' : Edge n → ℕ}

lemma c_deg (hγ : γ = γ'' + edgeIdx u a + edgeIdx u b) (i : Fin n) :
    deg γ i = deg (γ'' + edgeIdx a b) i + (if u = i then 2 else 0) := by
  rw [hγ, deg_add, deg_add, deg_add, deg_edgeIdx, deg_edgeIdx, deg_edgeIdx]
  split_ifs <;> omega

lemma c_deg_u (hau : a ≠ u) (hbu : b ≠ u) (h0 : deg γ'' u = 0) :
    deg (γ'' + edgeIdx a b) u = 0 := by
  rw [deg_add, deg_edgeIdx, h0, if_neg hau, if_neg hbu]

lemma c_absIdx (hγ : γ = γ'' + edgeIdx u a + edgeIdx u b) :
    absIdx γ = absIdx (γ'' + edgeIdx a b) + 1 := by
  rw [hγ, absIdx_add, absIdx_add, absIdx_add, absIdx_edgeIdx, absIdx_edgeIdx, absIdx_edgeIdx]

lemma c_deg_ne (hγ : γ = γ'' + edgeIdx u a + edgeIdx u b) {i : Fin n} (hi : i ≠ u) :
    deg (γ'' + edgeIdx a b) i = deg γ i := by
  rw [c_deg hγ i, if_neg (Ne.symm hi), add_zero]

lemma c_vertexSet (hγ : γ = γ'' + edgeIdx u a + edgeIdx u b)
    (hau : a ≠ u) (hbu : b ≠ u) (h0 : deg γ'' u = 0) :
    vertexSet (γ'' + edgeIdx a b) = (vertexSet γ).erase u := by
  ext i
  rw [Finset.mem_erase, mem_vertexSet_iff, mem_vertexSet_iff]
  by_cases hi : i = u
  · subst hi; rw [c_deg_u hau hbu h0]; simp
  · rw [c_deg_ne hγ hi]; simp [hi]

lemma c_adj_u (hγ : γ = γ'' + edgeIdx u a + edgeIdx u b)
    (hau : a ≠ u) (hbu : b ≠ u) (h0 : deg γ'' u = 0) {y : Fin n} (h : adj γ u y) :
    y = a ∨ y = b := by
  rw [adj_iff, hγ] at h
  have hz : γ'' (mkEdge u y) = 0 := by have := le_deg_mkEdge γ'' u y; omega
  simp only [Pi.add_apply, edgeIdx_apply, hz] at h
  by_cases h1 : mkEdge u y = mkEdge u a
  · exact Or.inl (mkEdge_inj_right h1 hau)
  · by_cases h2 : mkEdge u y = mkEdge u b
    · exact Or.inr (mkEdge_inj_right h2 hbu)
    · simp [h1, h2] at h

lemma c_adj_off (hγ : γ = γ'' + edgeIdx u a + edgeIdx u b) {x y : Fin n}
    (hx : x ≠ u) (hy : y ≠ u) (h : adj γ x y) : adj (γ'' + edgeIdx a b) x y := by
  rw [adj_iff] at h ⊢
  rw [hγ] at h
  have n1 : mkEdge x y ≠ mkEdge u a := fun h' => by
    rcases mkEdge_eq_imp h' with h' | h'
    · exact hx h'.symm
    · exact hy h'.symm
  have n2 : mkEdge x y ≠ mkEdge u b := fun h' => by
    rcases mkEdge_eq_imp h' with h' | h'
    · exact hx h'.symm
    · exact hy h'.symm
  simp only [Pi.add_apply, edgeIdx_apply, if_neg n1, if_neg n2] at h ⊢
  omega

lemma c_pos_ab : 0 < (γ'' + edgeIdx a b) (mkEdge a b) := by
  simp [edgeIdx_apply]

lemma c_core (hc : IsRootedCore r γ) (hur : u ≠ r) (hγ : γ = γ'' + edgeIdx u a + edgeIdx u b)
    (hau : a ≠ u) (hbu : b ≠ u) (h0 : deg γ'' u = 0) :
    IsRootedCore r (γ'' + edgeIdx a b) := by
  have hV := c_vertexSet hγ hau hbu h0
  have hadj_ua : adj γ u a := by
    rw [adj_iff, hγ]; simp [edgeIdx_apply]
  have ha : a ∈ vertexSet γ := mem_vertexSet_of_adj γ (adj_symm' γ hadj_ua)
  have key : ∀ j ∈ vertexSet γ, j ≠ u → Relation.ReflTransGen (adj (γ'' + edgeIdx a b)) a j := by
    intro j hj hju
    have hp := hc.1 a ha j hj
    have P : ∀ x, Relation.ReflTransGen (adj γ) a x →
        x = u ∨ Relation.ReflTransGen (adj (γ'' + edgeIdx a b)) a x := by
      intro x hx
      induction hx with
      | refl => exact Or.inr Relation.ReflTransGen.refl
      | @tail b' c _ hbc ih =>
        by_cases hcu : c = u
        · exact Or.inl hcu
        by_cases hbu' : b' = u
        · subst hbu'
          rcases c_adj_u hγ hau hbu h0 hbc with h | h
          · subst h; exact Or.inr Relation.ReflTransGen.refl
          · subst h
            exact Or.inr (Relation.ReflTransGen.single ((adj_iff _ _ _).2 c_pos_ab))
        · rcases ih with h | h
          · exact absurd h hbu'
          · exact Or.inr (h.tail (c_adj_off hγ hbu' hcu hbc))
    rcases P j hp with h | h
    · exact absurd h hju
    · exact h
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj
    rw [hV, Finset.mem_erase] at hi hj
    exact (rtg_symm (key i hi.2 hi.1)).trans (key j hj.2 hj.1)
  · rw [hV, Finset.mem_erase]; exact ⟨Ne.symm hur, hc.2.1⟩
  · intro i hi hir
    rw [hV, Finset.mem_erase] at hi
    rw [c_deg_ne hγ hi.1]; exact hc.2.2 i hi.2 hir

lemma c_d2 (hγ : γ = γ'' + edgeIdx u a + edgeIdx u b)
    (hau : a ≠ u) (hbu : b ≠ u) (h0 : deg γ'' u = 0) :
    d2 r (γ'' + edgeIdx a b) = (d2 r γ).erase u := by
  ext i
  unfold d2
  rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_filter, c_vertexSet hγ hau hbu h0,
    Finset.mem_erase]
  by_cases hi : i = u
  · simp [hi]
  · rw [c_deg_ne hγ hi]; simp [hi]

end contract

lemma mem_multiIdx' (D : ℕ) (γ : Edge n → ℕ) : γ ∈ multiIdx n D ↔ absIdx γ ≤ D := by
  unfold multiIdx
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨fun e => by have := le_absIdx γ e; omega, h⟩

noncomputable def SS (n D g : ℕ) (r : Fin n) (e t : ℕ) : Finset (Edge n → ℕ) :=
  ((multiIdx n D).filter (fun γ => IsRootedCore r γ ∧ excess γ = (g : ℤ))).filter
    (fun γ => absIdx γ = e ∧ (d2 r γ).card = t)

lemma mem_SS {D g : ℕ} {r : Fin n} {e t : ℕ} {γ : Edge n → ℕ} :
    γ ∈ SS n D g r e t ↔ absIdx γ ≤ D ∧ IsRootedCore r γ ∧ excess γ = (g : ℤ) ∧
      absIdx γ = e ∧ (d2 r γ).card = t := by
  unfold SS
  rw [Finset.mem_filter, Finset.mem_filter, mem_multiIdx']
  tauto

lemma core_degsum {r : Fin n} {γ : Edge n → ℕ} (hc : IsRootedCore r γ) :
    (d2 r γ).card + 1 ≤ (vertexSet γ).card ∧
    1 + 2 * (d2 r γ).card + 3 * ((vertexSet γ).card - 1 - (d2 r γ).card) ≤ 2 * absIdx γ := by
  have hr := hc.2.1
  have hsub : d2 r γ ⊆ (vertexSet γ).erase r := fun i hi => by
    unfold d2 at hi
    rw [Finset.mem_filter] at hi
    exact Finset.mem_erase.2 ⟨hi.2.1, hi.1⟩
  have hcardE : ((vertexSet γ).erase r).card = (vertexSet γ).card - 1 :=
    Finset.card_erase_of_mem hr
  have hle := Finset.card_le_card hsub
  have hVpos : 1 ≤ (vertexSet γ).card := Finset.card_pos.2 ⟨r, hr⟩
  have hsum := sum_deg_vertexSet γ
  rw [← Finset.add_sum_erase _ _ hr, ← Finset.sum_sdiff hsub] at hsum
  have h1 : ∑ i ∈ d2 r γ, deg γ i = (d2 r γ).card * 2 := by
    apply Finset.sum_const_nat
    intro i hi; unfold d2 at hi; rw [Finset.mem_filter] at hi; exact hi.2.2
  have h2 : (((vertexSet γ).erase r) \ d2 r γ).card • 3 ≤
      ∑ i ∈ ((vertexSet γ).erase r) \ d2 r γ, deg γ i := by
    apply Finset.card_nsmul_le_sum
    intro i hi
    rw [Finset.mem_sdiff, Finset.mem_erase] at hi
    have h2' := hc.2.2 i hi.1.2 hi.1.1
    have : deg γ i ≠ 2 := fun h => hi.2 (by unfold d2; rw [Finset.mem_filter]; exact ⟨hi.1.2, hi.1.1, h⟩)
    omega
  have h3 := Finset.card_sdiff_of_subset hsub
  have h4 : 1 ≤ deg γ r := (mem_vertexSet_iff γ r).1 hr
  rw [smul_eq_mul] at h2
  constructor <;> omega

lemma supp_card_le (f : Edge n → ℕ) :
    (Finset.univ.filter (fun e0 : Edge n => 0 < f e0)).card ≤ absIdx f := by
  rw [Finset.card_eq_sum_ones]
  calc ∑ _ ∈ Finset.univ.filter (fun e0 : Edge n => 0 < f e0), 1
      ≤ ∑ e0 ∈ Finset.univ.filter (fun e0 : Edge n => 0 < f e0), f e0 := by
        apply Finset.sum_le_sum; intro i hi; rw [Finset.mem_filter] at hi; exact hi.2
    _ ≤ ∑ e0, f e0 := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = absIdx f := rfl

lemma excess_contract {γ γ' : Edge n → ℕ} {u : Fin n} (hu : u ∈ vertexSet γ)
    (habs : absIdx γ = absIdx γ' + 1) (hV : vertexSet γ' = (vertexSet γ).erase u) :
    excess γ' = excess γ := by
  unfold excess
  rw [hV, Finset.card_erase_of_mem hu, habs]
  have hv : 1 ≤ (vertexSet γ).card := Finset.card_pos.2 ⟨u, hu⟩
  push_cast [Nat.cast_sub hv]
  ring

lemma step (D g : ℕ) (r : Fin n) (e t : ℕ) (ht : 1 ≤ t) :
    t * (SS n D g r e t).card ≤ (SS n D g r (e - 1) (t - 1)).card * (n * (e - 1)) := by
  let Dom := (SS n D g r e t).sigma (fun γ => d2 r γ)
  let Tgt := (SS n D g r (e - 1) (t - 1)).sigma (fun γ' =>
    (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ.filter (fun e0 : Edge n => 0 < γ' e0)))
  let Ψ : (Σ _ : Edge n → ℕ, Fin n × Edge n) → (Σ _ : Edge n → ℕ, Fin n) := fun p =>
    ⟨p.1 - edgeIdx p.2.2.1.1 p.2.2.1.2 + edgeIdx p.2.1 p.2.2.1.1 + edgeIdx p.2.1 p.2.2.1.2, p.2.1⟩
  have hDom : Dom.card = t * (SS n D g r e t).card := by
    simp only [Dom]
    rw [Finset.card_sigma, Finset.sum_const_nat (fun γ hγ => (mem_SS.1 hγ).2.2.2.2), mul_comm]
  have hTgt : Tgt.card ≤ (SS n D g r (e - 1) (t - 1)).card * (n * (e - 1)) := by
    simp only [Tgt]
    rw [Finset.card_sigma]
    calc ∑ γ' ∈ SS n D g r (e - 1) (t - 1),
          ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ.filter (fun e0 : Edge n => 0 < γ' e0))).card
        ≤ ∑ _γ' ∈ SS n D g r (e - 1) (t - 1), n * (e - 1) := by
          apply Finset.sum_le_sum
          intro γ' hγ'
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
          apply Nat.mul_le_mul_left
          have := supp_card_le γ'
          rw [(mem_SS.1 hγ').2.2.2.1] at this
          exact this
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have hsurj : Set.SurjOn Ψ Tgt Dom := by
    rintro ⟨γ, u⟩ hmem
    rw [Finset.mem_coe, Finset.mem_sigma] at hmem
    obtain ⟨hγS, hud⟩ := hmem
    dsimp only at hγS hud
    obtain ⟨hD, hc, hexc, habs, ht2⟩ := mem_SS.1 hγS
    have hud' := hud
    unfold d2 at hud'
    rw [Finset.mem_filter] at hud'
    obtain ⟨hu, hur, hd⟩ := hud'
    obtain ⟨a, b, γ'', hau, hbu, hγ, h0⟩ := extract hc hu hur hd
    have hA := c_absIdx hγ
    have hV := c_vertexSet hγ hau hbu h0
    refine ⟨⟨γ'' + edgeIdx a b, (u, mkEdge a b)⟩, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_sigma, mem_SS, Finset.mem_product, Finset.mem_filter]
      refine ⟨⟨by dsimp only; omega, c_core hc hur hγ hau hbu h0, ?_, by dsimp only; omega, ?_⟩,
        Finset.mem_univ _, Finset.mem_univ _, c_pos_ab⟩
      · rw [excess_contract hu hA hV, hexc]
      · rw [c_d2 hγ hau hbu h0, Finset.card_erase_of_mem hud, ht2]
    · simp only [Ψ]
      rw [edgeIdx_ends, add_tsub_cancel_right, add_assoc, edgeIdx_pair, ← add_assoc, ← hγ]
  have := Finset.card_le_card_of_surjOn Ψ hsurj
  rw [hDom] at this
  exact this.trans hTgt

lemma decompose {p : ℕ} (σ : Fin p → Fin n) : ∀ (e : ℕ) (γ : Edge n → ℕ), absIdx γ = e →
    (∀ i ∈ vertexSet γ, ∃ k, σ k = i) →
    ∃ w : Fin e → Fin p × Fin p, γ = ∑ k, edgeIdx (σ (w k).1) (σ (w k).2) := by
  intro e
  induction e with
  | zero =>
    intro γ h _
    refine ⟨fun k => k.elim0, ?_⟩
    funext e0
    have := le_absIdx γ e0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Pi.zero_apply]
    omega
  | succ e ih =>
    intro γ h hσ
    obtain ⟨e0, -, he0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := γ)
      (by unfold absIdx at h; omega)
    have hpos : 0 < γ (mkEdge e0.1.1 e0.1.2) := by rw [mkEdge_self]; omega
    obtain ⟨γ0, hγ0⟩ : ∃ γ0, γ0 = γ - edgeIdx e0.1.1 e0.1.2 := ⟨_, rfl⟩
    have hdec : γ = γ0 + edgeIdx e0.1.1 e0.1.2 := by rw [hγ0]; exact decomp _ _ _ hpos
    have hA : absIdx γ0 = e := by
      have := h; rw [hdec, absIdx_add, absIdx_edgeIdx] at this; omega
    have hsub : ∀ i ∈ vertexSet γ0, ∃ k, σ k = i := by
      intro i hi
      apply hσ
      rw [mem_vertexSet_iff] at hi ⊢
      rw [hdec, deg_add]; omega
    have hx : e0.1.1 ∈ vertexSet γ := by
      unfold vertexSet; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, e0, by omega, Or.inl rfl⟩
    have hy : e0.1.2 ∈ vertexSet γ := by
      unfold vertexSet; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, e0, by omega, Or.inr rfl⟩
    obtain ⟨w0, hw0⟩ := ih γ0 hA hsub
    obtain ⟨kx, hkx⟩ := hσ _ hx
    obtain ⟨ky, hky⟩ := hσ _ hy
    refine ⟨Fin.cons (kx, ky) w0, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hkx, hky, ← hw0, add_comm]
    exact hdec

lemma exists_enum {V : Finset (Fin n)} {r : Fin n} {m : ℕ} (hr : r ∈ V) (hc : V.card = m + 1) :
    ∃ σ' : Fin m → Fin n, ∀ i ∈ V, ∃ k, (Fin.cons r σ' : Fin (m + 1) → Fin n) k = i := by
  have hlen : (V.erase r).toList.length = m := by
    rw [Finset.length_toList, Finset.card_erase_of_mem hr, hc]; rfl
  refine ⟨fun k => (V.erase r).toList.get (Fin.cast hlen.symm k), ?_⟩
  intro i hi
  by_cases hir : i = r
  · exact ⟨0, by rw [Fin.cons_zero, hir]⟩
  · have hm : i ∈ (V.erase r).toList := Finset.mem_toList.2 (Finset.mem_erase.2 ⟨hir, hi⟩)
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 hm
    refine ⟨(Fin.cast hlen j).succ, ?_⟩
    rw [Fin.cons_succ]
    simpa using hj

noncomputable def Bc (g : ℕ) : ℕ := (2 * g * (2 * g)) ^ (3 * g - 1)

lemma base (D g : ℕ) (r : Fin n) (hg : 1 ≤ g) (e : ℕ) :
    (SS n D g r e 0).card * n ^ g ≤ Bc g * n ^ e := by
  rcases (SS n D g r e 0).eq_empty_or_nonempty with h | ⟨γ0, hγ0⟩
  · simp [h]
  obtain ⟨-, hc0, hexc0, habs0, ht0⟩ := mem_SS.1 hγ0
  have hds := core_degsum hc0
  rw [ht0] at hds
  have hv0 : (absIdx γ0 : ℤ) - (vertexSet γ0).card + 1 = g := hexc0
  have hge : g ≤ e := by omega
  set m := e - g with hm
  have hv0' : (vertexSet γ0).card = m + 1 := by omega
  have hm2 : m + 1 ≤ 2 * g := by omega
  have he3 : e ≤ 3 * g - 1 := by omega
  let F : (Fin m → Fin n) × (Fin e → Fin (m + 1) × Fin (m + 1)) → (Edge n → ℕ) := fun p =>
    ∑ k, edgeIdx ((Fin.cons r p.1 : Fin (m + 1) → Fin n) (p.2 k).1)
      ((Fin.cons r p.1 : Fin (m + 1) → Fin n) (p.2 k).2)
  have hsub : SS n D g r e 0 ⊆ Finset.univ.image F := by
    intro γ hγ
    obtain ⟨-, hc, hexc, habs, -⟩ := mem_SS.1 hγ
    have hv : (absIdx γ : ℤ) - (vertexSet γ).card + 1 = g := hexc
    have hvc : (vertexSet γ).card = m + 1 := by omega
    obtain ⟨σ', hσ'⟩ := exists_enum hc.2.1 hvc
    obtain ⟨w, hw⟩ := decompose _ e γ habs hσ'
    rw [Finset.mem_image]
    exact ⟨(σ', w), Finset.mem_univ _, hw.symm⟩
  have hcard : (SS n D g r e 0).card ≤ n ^ m * ((m + 1) * (m + 1)) ^ e := by
    calc (SS n D g r e 0).card ≤ (Finset.univ.image F).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset ((Fin m → Fin n) × (Fin e → Fin (m + 1) × Fin (m + 1)))).card :=
          Finset.card_image_le
      _ = n ^ m * ((m + 1) * (m + 1)) ^ e := by
          simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hB : ((m + 1) * (m + 1)) ^ e ≤ Bc g := by
    unfold Bc
    calc ((m + 1) * (m + 1)) ^ e ≤ (2 * g * (2 * g)) ^ e :=
          Nat.pow_le_pow_left (Nat.mul_le_mul hm2 hm2) _
      _ ≤ (2 * g * (2 * g)) ^ (3 * g - 1) :=
          Nat.pow_le_pow_right (by nlinarith) he3
  calc (SS n D g r e 0).card * n ^ g ≤ n ^ m * ((m + 1) * (m + 1)) ^ e * n ^ g :=
        Nat.mul_le_mul_right _ hcard
    _ = ((m + 1) * (m + 1)) ^ e * n ^ e := by
        rw [show e = m + g by omega, pow_add]; ring
    _ ≤ Bc g * n ^ e := Nat.mul_le_mul_right _ hB

lemma claim (D g : ℕ) (r : Fin n) (hg : 1 ≤ g) (t : ℕ) : ∀ e,
    (SS n D g r e t).card * n ^ g ≤ (e - 1).choose t * Bc g * n ^ e := by
  induction t with
  | zero => intro e; simpa using base D g r hg e
  | succ t ih =>
    intro e
    have hs := step D g r e (t + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hs
    rcases e with _ | _ | k
    · simp at hs; simp [hs]
    · simp at hs; simp [hs]
    · have hih := ih (k + 1)
      simp only [show k + 1 + 1 - 1 = k + 1 by omega, Nat.add_sub_cancel] at hs hih ⊢
      have hch := Nat.add_one_mul_choose_eq k t
      refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos t)
      calc (t + 1) * ((SS n D g r (k + 1 + 1) (t + 1)).card * n ^ g)
          = ((t + 1) * (SS n D g r (k + 1 + 1) (t + 1)).card) * n ^ g := by ring
        _ ≤ ((SS n D g r (k + 1) t).card * (n * (k + 1))) * n ^ g := Nat.mul_le_mul_right _ hs
        _ = ((SS n D g r (k + 1) t).card * n ^ g) * (n * (k + 1)) := by ring
        _ ≤ (k.choose t * Bc g * n ^ (k + 1)) * (n * (k + 1)) := Nat.mul_le_mul_right _ hih
        _ = ((k + 1) * k.choose t) * Bc g * n ^ (k + 1 + 1) := by ring
        _ = (t + 1) * ((k + 1).choose (t + 1) * Bc g * n ^ (k + 1 + 1)) := by rw [hch]; ring

lemma choose_bound {e t g D : ℕ} (h1 : e ≤ 3 * g - 1 + t) (h2 : t < e) (h3 : e ≤ D) :
    (e - 1).choose t ≤ (D + 1) ^ (3 * g - 2) := by
  have ht : t ≤ e - 1 := by omega
  rw [← Nat.choose_symm ht]
  calc (e - 1).choose (e - 1 - t) ≤ (e - 1) ^ (e - 1 - t) := Nat.choose_le_pow _ _
    _ ≤ (D + 1) ^ (e - 1 - t) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (D + 1) ^ (3 * g - 2) := Nat.pow_le_pow_right (by omega) (by omega)

lemma SS_facts {D g : ℕ} {r : Fin n} {e t : ℕ} {γ : Edge n → ℕ} (hγ : γ ∈ SS n D g r e t) :
    e ≤ 3 * g - 1 + t ∧ t < e ∧ e ≤ D := by
  obtain ⟨hD, hc, hexc, habs, ht⟩ := mem_SS.1 hγ
  have hds := core_degsum hc
  have hv : (absIdx γ : ℤ) - (vertexSet γ).card + 1 = g := hexc
  refine ⟨?_, ?_, ?_⟩ <;> omega

lemma final_nat (D g : ℕ) (hg : 1 ≤ g) (hgD : g ≤ D) :
    (D + 1) * (D + 1) * ((D + 1) ^ (3 * g - 2) * Bc g) ≤ (2 * (D + 1)) ^ (10 * g) := by
  unfold Bc
  have hK : 1 ≤ 2 * (D + 1) := by omega
  have e1 : (D + 1) * (D + 1) * (D + 1) ^ (3 * g - 2) = (D + 1) ^ (3 * g) := by
    obtain ⟨k, hk⟩ : ∃ k, 3 * g = k + 2 := ⟨3 * g - 2, by omega⟩
    rw [hk, Nat.add_sub_cancel, pow_add]; ring
  have e2 : (D + 1) ^ (3 * g) ≤ (2 * (D + 1)) ^ (3 * g) := Nat.pow_le_pow_left (by omega) _
  have e3 : (2 * g * (2 * g)) ^ (3 * g - 1) ≤ (2 * (D + 1) * (2 * (D + 1))) ^ (3 * g - 1) :=
    Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) (by omega)) _
  have e4 : (2 * (D + 1) * (2 * (D + 1))) ^ (3 * g - 1) = (2 * (D + 1)) ^ (2 * (3 * g - 1)) := by
    rw [← sq, ← pow_mul]
  calc (D + 1) * (D + 1) * ((D + 1) ^ (3 * g - 2) * (2 * g * (2 * g)) ^ (3 * g - 1))
      = ((D + 1) * (D + 1) * (D + 1) ^ (3 * g - 2)) * (2 * g * (2 * g)) ^ (3 * g - 1) := by ring
    _ = (D + 1) ^ (3 * g) * (2 * g * (2 * g)) ^ (3 * g - 1) := by rw [e1]
    _ ≤ (2 * (D + 1)) ^ (3 * g) * (2 * (D + 1)) ^ (2 * (3 * g - 1)) :=
        Nat.mul_le_mul e2 (e3.trans e4.le)
    _ = (2 * (D + 1)) ^ (3 * g + 2 * (3 * g - 1)) := by rw [pow_add]
    _ ≤ (2 * (D + 1)) ^ (10 * g) := Nat.pow_le_pow_right hK (by omega)

theorem core_count' (n D g : ℕ) (r : Fin n) (hg : 1 ≤ g) :
    ∑ γ ∈ (multiIdx n D).filter (fun γ => IsRootedCore r γ ∧ excess γ = g),
        (1 : ℝ) / (n : ℝ) ^ absIdx γ ≤
      (2 * ((D : ℝ) + 1)) ^ (10 * g) / (n : ℝ) ^ g := by
  have hn : 0 < n := r.pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hgD : g ≤ D
  swap
  · rw [Finset.sum_eq_zero]
    · positivity
    intro γ hγ
    exfalso
    rw [Finset.mem_filter, mem_multiIdx'] at hγ
    obtain ⟨hD, hc, hexc⟩ := hγ
    have hv : 1 ≤ (vertexSet γ).card := Finset.card_pos.2 ⟨r, hc.2.1⟩
    have : (absIdx γ : ℤ) - (vertexSet γ).card + 1 = g := hexc
    omega
  have hmaps : ∀ γ ∈ (multiIdx n D).filter (fun γ => IsRootedCore r γ ∧ excess γ = (g : ℤ)),
      (absIdx γ, (d2 r γ).card) ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1) := by
    intro γ hγ
    rw [Finset.mem_filter, mem_multiIdx'] at hγ
    have := core_degsum hγ.2.1
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    constructor <;> omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hterm : ∀ p ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1),
      ∑ γ ∈ (multiIdx n D).filter (fun γ => IsRootedCore r γ ∧ excess γ = (g : ℤ)) with
        (absIdx γ, (d2 r γ).card) = p, (1 : ℝ) / (n : ℝ) ^ absIdx γ ≤
        (((D + 1) ^ (3 * g - 2) * Bc g : ℕ) : ℝ) / (n : ℝ) ^ g := by
    rintro ⟨e, t⟩ _
    have hfil : ((multiIdx n D).filter (fun γ => IsRootedCore r γ ∧ excess γ = (g : ℤ))).filter
        (fun γ => (absIdx γ, (d2 r γ).card) = (e, t)) = SS n D g r e t := by
      ext γ
      rw [Finset.mem_filter, Finset.mem_filter, mem_multiIdx', mem_SS, Prod.mk.injEq]
      tauto
    rw [hfil, Finset.sum_congr rfl (g := fun _ => (1 : ℝ) / (n : ℝ) ^ e)
      (fun γ hγ => by rw [(mem_SS.1 hγ).2.2.2.1]), Finset.sum_const, nsmul_eq_mul]
    rcases (SS n D g r e t).eq_empty_or_nonempty with h | ⟨γ0, hγ0⟩
    · rw [h]; simp only [Finset.card_empty, Nat.cast_zero, zero_mul]; positivity
    obtain ⟨h1, h2, h3⟩ := SS_facts hγ0
    have hch := choose_bound h1 h2 h3
    have hcl' : ((SS n D g r e t).card : ℝ) * (n : ℝ) ^ g ≤
        (((D + 1) ^ (3 * g - 2) * Bc g : ℕ) : ℝ) * (n : ℝ) ^ e := by
      have : (SS n D g r e t).card * n ^ g ≤ (D + 1) ^ (3 * g - 2) * Bc g * n ^ e :=
        (claim D g r hg t e).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hch))
      exact_mod_cast this
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  calc _ ≤ ∑ _p ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1),
        (((D + 1) ^ (3 * g - 2) * Bc g : ℕ) : ℝ) / (n : ℝ) ^ g := Finset.sum_le_sum hterm
    _ = (((D + 1) * (D + 1) : ℕ) : ℝ) * ((((D + 1) ^ (3 * g - 2) * Bc g : ℕ) : ℝ) / (n : ℝ) ^ g) := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
    _ ≤ (((2 * (D + 1)) ^ (10 * g) : ℕ) : ℝ) / (n : ℝ) ^ g := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have := final_nat D g hg hgD
        exact_mod_cast this
    _ = _ := by push_cast; ring

end AMPLD_FK

open AMPLowDeg.RankOne AMPLD_FK

theorem solution (n D g : ℕ) (r : Fin n) (hg : 1 ≤ g) :
    ∑ γ ∈ (multiIdx n D).filter (fun γ => IsRootedCore r γ ∧ excess γ = g),
        (1 : ℝ) / (n : ℝ) ^ absIdx γ ≤
      (2 * ((D : ℝ) + 1)) ^ (10 * g) / (n : ℝ) ^ g :=
  core_count' n D g r hg
