-- Prove2me | solution 1 for CumulantFermion.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:39:59.668004+00:00
-- url     : https://prove2.me/submissions/aa9da221-f5a4-43ba-b47f-90ba359a96a3

import Mathlib
import Definitions.hex_41.hex_53.Def_CumulantFermion_Tree
import Theorems.hex_bf.hex_25.Thm_CumulantFermion_lemma_3_6
import Theorems.hex_4e.hex_03.Thm_CumulantFermion_lemma_4_10

set_option autoImplicit false

open CumulantFermion

namespace L37Aux

/-- Total accessor of a partial labelling. -/
def acc {ι : Type} {k : ℕ} (x₀ : ι) (q : Fin k → ι) (i : ℕ) : ι :=
  if h : i < k then q ⟨i, h⟩ else x₀

lemma acc_snoc {ι : Type} {k : ℕ} (x₀ : ι) (q : Fin k → ι) (x : ι) (i : ℕ) (hi : i < k) :
    acc x₀ (Fin.snoc (α := fun _ => ι) q x) i = acc x₀ q i := by
  unfold acc
  rw [dif_pos (by omega), dif_pos hi]
  have e : (⟨i, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨i, hi⟩ := rfl
  rw [e, Fin.snoc_castSucc]

/-- The iterated bound along an ordering with parents. -/
lemma iter_bound {ι : Type} [Fintype ι] [DecidableEq ι] (C : ℝ) (hC : 0 ≤ C) (s : ℕ) (par : ℕ → ℕ)
    (hpar : ∀ j, 1 ≤ j → j < s → par j < j) (G : ℕ → ι → ι → ℝ) (hG0 : ∀ j y x, 0 ≤ G j y x)
    (hGC : ∀ j y, 1 ≤ j → j < s → ∑ x, G j y x ≤ C) (x₀ : ι) :
    ∀ k, 1 ≤ k → k ≤ s →
      ∑ q : Fin k → ι, (if acc x₀ q 0 = x₀ then (1 : ℝ) else 0) *
        ∏ j : Fin k, (if j.val = 0 then 1 else G j.val (acc x₀ q (par j.val)) (q j)) ≤
        C ^ (k - 1) := by
  intro k hk1 hks
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.sub_self, pow_zero]
      have : ∀ q : Fin 1 → ι, (if acc x₀ q 0 = x₀ then (1 : ℝ) else 0) *
          ∏ j : Fin 1, (if j.val = 0 then 1 else G j.val (acc x₀ q (par j.val)) (q j)) =
          if q = fun _ => x₀ then 1 else 0 := by
        intro q
        have hp : ∏ j : Fin 1, (if j.val = 0 then (1 : ℝ) else
            G j.val (acc x₀ q (par j.val)) (q j)) = 1 := by
          rw [Fin.prod_univ_one]; simp
        rw [hp, mul_one]
        unfold acc
        simp only [dif_pos Nat.zero_lt_one]
        congr 1
        apply propext
        constructor
        · intro h; funext j; rw [Fin.fin_one_eq_zero j]; exact h
        · intro h; rw [h]
      simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true, le_refl]
    · have hk1' : 1 ≤ k := by omega
      have IH := ih hk1' (by omega)
      rw [← (Fin.snocEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
      have hterm : ∀ (x : ι) (q' : Fin k → ι),
          (if acc x₀ ((Fin.snocEquiv fun _ => ι) (x, q')) 0 = x₀ then (1 : ℝ) else 0) *
            ∏ j : Fin (k + 1), (if j.val = 0 then 1 else
              G j.val (acc x₀ ((Fin.snocEquiv fun _ => ι) (x, q')) (par j.val))
                ((Fin.snocEquiv fun _ => ι) (x, q') j)) =
          ((if acc x₀ q' 0 = x₀ then (1 : ℝ) else 0) *
            ∏ j : Fin k, (if j.val = 0 then 1 else G j.val (acc x₀ q' (par j.val)) (q' j))) *
            G k (acc x₀ q' (par k)) x := by
        intro x q'
        have hsn : (Fin.snocEquiv fun _ => ι) (x, q') = Fin.snoc (α := fun _ => ι) q' x := rfl
        rw [hsn, Fin.prod_univ_castSucc]
        rw [acc_snoc x₀ q' x 0 (by omega)]
        simp only [Fin.coe_castSucc, Fin.val_last, Fin.snoc_castSucc, Fin.snoc_last, if_neg hk0]
        have hj : ∀ j : Fin k, (if j.val = 0 then (1 : ℝ) else
            G j.val (acc x₀ (Fin.snoc (α := fun _ => ι) q' x) (par j.val)) (q' j)) =
            (if j.val = 0 then 1 else G j.val (acc x₀ q' (par j.val)) (q' j)) := by
          intro j
          split_ifs with hj0
          · rfl
          · rw [acc_snoc x₀ q' x _ (lt_of_lt_of_le (hpar j.val (by omega) (by omega)) (by omega))]
        simp only [hj]
        rw [acc_snoc x₀ q' x _ (hpar k hk1' (by omega))]
        ring
      simp only [hterm]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum]
      calc ∑ q' : Fin k → ι, ((if acc x₀ q' 0 = x₀ then (1 : ℝ) else 0) *
            ∏ j : Fin k, (if j.val = 0 then 1 else G j.val (acc x₀ q' (par j.val)) (q' j))) *
            ∑ x, G k (acc x₀ q' (par k)) x
          ≤ ∑ q' : Fin k → ι, ((if acc x₀ q' 0 = x₀ then (1 : ℝ) else 0) *
            ∏ j : Fin k, (if j.val = 0 then 1 else G j.val (acc x₀ q' (par j.val)) (q' j))) * C := by
            apply Finset.sum_le_sum
            intro q' _
            apply mul_le_mul_of_nonneg_left (hGC k _ hk1' (by omega))
            apply mul_nonneg (by split_ifs <;> norm_num)
            apply Finset.prod_nonneg
            intro j _
            split_ifs
            · norm_num
            · exact hG0 _ _ _
        _ = C * ∑ q' : Fin k → ι, ((if acc x₀ q' 0 = x₀ then (1 : ℝ) else 0) *
            ∏ j : Fin k, (if j.val = 0 then 1 else G j.val (acc x₀ q' (par j.val)) (q' j))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q' _ => ?_
            ring
        _ ≤ C * C ^ (k - 1) := mul_le_mul_of_nonneg_left IH hC
        _ = C ^ (k + 1 - 1) := by
            rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
            ring

end L37Aux

namespace P1Aux

variable {n : ℕ}

lemma growing_injective_mem {T : SimpleGraph (Fin n)} (ω : Equiv.Perm (Fin n)) (i : ℕ) (v : Fin n)
    (hv : v ∈ prefixSet ω i) : (ω.symm v).val < i := by
  unfold prefixSet at hv
  rw [Finset.mem_image] at hv
  obtain ⟨k, hk, rfl⟩ := hv
  rw [Finset.mem_filter] at hk
  simpa using hk.2

lemma mem_prefixSet (ω : Equiv.Perm (Fin n)) (i : ℕ) (k : Fin n) (hk : k.val < i) :
    ω k ∈ prefixSet ω i := by
  unfold prefixSet
  exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩

lemma not_mem_prefixSet (ω : Equiv.Perm (Fin n)) (i : ℕ) (k : Fin n) (hk : i ≤ k.val) :
    ω k ∉ prefixSet ω i := by
  intro h
  unfold prefixSet at h
  rw [Finset.mem_image] at h
  obtain ⟨k', hk', he⟩ := h
  rw [Finset.mem_filter] at hk'
  have := ω.injective he
  subst this
  omega

/-- An edge between two adjacent vertices. -/
def mkEdge (T : SimpleGraph (Fin n)) (a b : Fin n) (h : T.Adj a b) : TEdge T :=
  if hab : a < b then ⟨(a, b), hab, h⟩
  else ⟨(b, a), lt_of_le_of_ne (not_lt.mp hab) (T.ne_of_adj h).symm, h.symm⟩

lemma crosses_mkEdge (T : SimpleGraph (Fin n)) (X : Finset (Fin n)) (a b : Fin n) (h : T.Adj a b)
    (ha : a ∈ X) (hb : b ∉ X) : Crosses X (mkEdge T a b h).1.1 (mkEdge T a b h).1.2 := by
  unfold Crosses
  by_cases hab : a < b <;> simp [mkEdge, hab, ha, hb]

lemma bcount_pos (T : SimpleGraph (Fin n)) (ω : Equiv.Perm (Fin n)) (hω : IsGrowingPath T ω)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < n) : 1 ≤ bcount T ω i := by
  obtain ⟨k', hk', hadj⟩ := hω.2 ⟨i, hi2⟩ (by simp; omega)
  have hin : ω k' ∈ prefixSet ω i := mem_prefixSet ω i k' (by simpa [Fin.lt_def] using hk')
  have hout : ω ⟨i, hi2⟩ ∉ prefixSet ω i := not_mem_prefixSet ω i _ le_rfl
  unfold bcount
  apply Finset.card_pos.mpr
  exact ⟨mkEdge T _ _ hadj, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    crosses_mkEdge T _ _ _ hadj hin hout⟩⟩

end P1Aux

namespace P1Aux

variable {n : ℕ}

/-- A growing prefix of length `k`. -/
def IsGP (T : SimpleGraph (Fin n)) {k : ℕ} (p : Fin k → Fin n) : Prop :=
  Function.Injective p ∧ (∀ j : Fin k, j.val = 0 → (p j).val = 0) ∧
    ∀ j : Fin k, j.val ≠ 0 → ∃ j' : Fin k, j' < j ∧ T.Adj (p j') (p j)

lemma walk_in (T : SimpleGraph (Fin n)) {k : ℕ} (p : Fin k → Fin n) (hp : IsGP T p) (hk : 0 < k) :
    ∀ j : Fin k, ∃ w : T.Walk (p j) (p ⟨0, hk⟩), ∀ u ∈ w.support, u ∈ Finset.univ.image p := by
  intro j
  induction' h : j.val using Nat.strong_induction_on with m ih generalizing j
  by_cases hm : m = 0
  · have hj : j = ⟨0, hk⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
    subst hj
    refine ⟨SimpleGraph.Walk.nil, fun u hu => ?_⟩
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
    rw [hu]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · obtain ⟨j', hj', hadj⟩ := hp.2.2 j (by omega)
    obtain ⟨w', hw'⟩ := ih j'.val (by rw [← h]; exact hj') j' rfl
    refine ⟨SimpleGraph.Walk.cons hadj.symm w', fun u hu => ?_⟩
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · exact hw' u hu

lemma unique_nbr (T : SimpleGraph (Fin n)) (hT : T.IsTree) {k : ℕ} (p : Fin k → Fin n)
    (hp : IsGP T p) (hk : 0 < k) (v : Fin n) (hv : v ∉ Finset.univ.image p) (x1 x2 : Fin n)
    (h1 : x1 ∈ Finset.univ.image p) (h2 : x2 ∈ Finset.univ.image p)
    (a1 : T.Adj x1 v) (a2 : T.Adj x2 v) : x1 = x2 := by
  by_contra hne
  obtain ⟨j1, -, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨j2, -, rfl⟩ := Finset.mem_image.mp h2
  obtain ⟨w1, hw1⟩ := walk_in T p hp hk j1
  obtain ⟨w2, hw2⟩ := walk_in T p hp hk j2
  set W := w1.append w2.reverse with hW
  have hWs : ∀ u ∈ W.support, u ∈ Finset.univ.image p := by
    intro u hu
    rw [hW, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hu
    rcases hu with hu | hu
    · exact hw1 u hu
    · exact hw2 u hu
  have hvx2 : v ≠ p j2 := fun e => hv (e ▸ h2)
  have hvx1 : p j1 ≠ v := fun e => hv (e ▸ h1)
  have hP2 : (SimpleGraph.Walk.cons a1 (SimpleGraph.Walk.cons a2.symm SimpleGraph.Walk.nil)).IsPath := by
    apply SimpleGraph.Walk.IsPath.cons
    · apply SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
      simp [hvx2]
    · simp [hvx1, hne]
  have huniq := hT.IsAcyclic.path_unique W.toPath ⟨_, hP2⟩
  have hvmem : v ∈ (W.toPath : T.Path (p j1) (p j2)).1.support := by
    rw [huniq]
    simp
  exact hv (hWs v (SimpleGraph.Walk.support_toPath_subset_support W hvmem))

open Classical in
/-- Outside neighbours and crossing edges are equinumerous. -/
lemma card_nbr_eq (T : SimpleGraph (Fin n)) (hT : T.IsTree) {k : ℕ} (p : Fin k → Fin n)
    (hp : IsGP T p) (hk : 0 < k) :
    (Finset.univ.filter (fun e : TEdge T => Crosses (Finset.univ.image p) e.1.1 e.1.2)).card =
      (Finset.univ.filter (fun v : Fin n => v ∉ Finset.univ.image p ∧
        ∃ x ∈ Finset.univ.image p, T.Adj x v)).card := by
  classical
  set X := Finset.univ.image p with hX
  apply Finset.card_bij (fun (e : TEdge T) _ => if e.1.1 ∈ X then e.1.2 else e.1.1)
  · intro e he
    rw [Finset.mem_filter] at he ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases he.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [if_pos ha]; exact ⟨hb, e.1.1, ha, e.2.2⟩
    · rw [if_neg ha]; exact ⟨ha, e.1.2, hb, e.2.2.symm⟩
  · intro e he e' he' heq
    rw [Finset.mem_filter] at he he'
    obtain ⟨⟨a, b⟩, hab, hadj⟩ := e
    obtain ⟨⟨a', b'⟩, hab', hadj'⟩ := e'
    simp only at heq hab hab' hadj hadj' he he'
    rcases he.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases he'.2 with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · rw [if_pos ha, if_pos ha'] at heq
      subst heq
      have := unique_nbr T hT p hp hk b hb a a' ha ha' hadj hadj'
      subst this; rfl
    · rw [if_pos ha, if_neg ha'] at heq
      subst heq
      have := unique_nbr T hT p hp hk b hb a b' ha hb' hadj hadj'.symm
      subst this
      exact absurd (hab.trans hab') (lt_irrefl _)
    · rw [if_neg ha, if_pos ha'] at heq
      subst heq
      have := unique_nbr T hT p hp hk a ha b a' hb ha' hadj.symm hadj'
      subst this
      exact absurd (hab.trans hab') (lt_irrefl _)
    · rw [if_neg ha, if_neg ha'] at heq
      subst heq
      have := unique_nbr T hT p hp hk a ha b b' hb hb' hadj.symm hadj'.symm
      subst this; rfl
  · intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨-, hvX, x, hx, hadj⟩ := hv
    refine ⟨mkEdge T x v hadj, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      crosses_mkEdge T X x v hadj hx hvX⟩, ?_⟩
    by_cases hxv : x < v
    · simp [mkEdge, hxv, hx]
    · simp [mkEdge, hxv, hvX]

end P1Aux

namespace P1Aux

variable {n : ℕ}

/-- `ω` extends the prefix `p`. -/
def Ext {k : ℕ} (ω : Equiv.Perm (Fin n)) (p : Fin k → Fin n) : Prop :=
  ∀ (j : ℕ) (hj : j < k) (hjn : j < n), ω ⟨j, hjn⟩ = p ⟨j, hj⟩

lemma isGP_snoc (T : SimpleGraph (Fin n)) {k : ℕ} (p : Fin k → Fin n) (hp : IsGP T p) (hk : 0 < k)
    (v : Fin n) (hvX : v ∉ Finset.univ.image p) (hadj : ∃ x ∈ Finset.univ.image p, T.Adj x v) :
    IsGP T (Fin.snoc (α := fun _ => Fin n) p v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact absurd (hij ▸ Finset.mem_image_of_mem p (Finset.mem_univ j)) hvX
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact absurd (hij.symm ▸ Finset.mem_image_of_mem p (Finset.mem_univ i)) hvX
      | cast j =>
        simp only [Fin.snoc_castSucc] at hij
        rw [hp.1 hij]
  · intro j hj
    have hjk : j.val < k := by omega
    have : j = Fin.castSucc ⟨j.val, hjk⟩ := Fin.ext rfl
    rw [this, Fin.snoc_castSucc]
    exact hp.2.1 _ hj
  · intro j hj
    induction j using Fin.lastCases with
    | last =>
      obtain ⟨x, hx, hxv⟩ := hadj
      obtain ⟨j1, -, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨Fin.castSucc j1, Fin.castSucc_lt_last j1, ?_⟩
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact hxv
    | cast j =>
      obtain ⟨j', hj', hadj'⟩ := hp.2.2 j (by simpa using hj)
      refine ⟨Fin.castSucc j', Fin.castSucc_lt_castSucc_iff.mpr hj', ?_⟩
      simp only [Fin.snoc_castSucc]
      exact hadj'

lemma ext_snoc_iff {k : ℕ} (hkn : k < n) (ω : Equiv.Perm (Fin n)) (p : Fin k → Fin n) (v : Fin n) :
    Ext ω (Fin.snoc (α := fun _ => Fin n) p v) ↔ Ext ω p ∧ ω ⟨k, hkn⟩ = v := by
  constructor
  · intro h
    refine ⟨fun j hj hjn => ?_, ?_⟩
    · have := h j (by omega) hjn
      rw [this]
      have e : (⟨j, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨j, hj⟩ := rfl
      rw [e, Fin.snoc_castSucc]
    · have := h k (by omega) hkn
      rw [this]
      have e : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
      rw [e, Fin.snoc_last]
  · rintro ⟨h, hv⟩ j hj hjn
    by_cases hjk : j < k
    · rw [h j hjk hjn]
      have e : (⟨j, hj⟩ : Fin (k + 1)) = Fin.castSucc ⟨j, hjk⟩ := rfl
      rw [e, Fin.snoc_castSucc]
    · have hjk' : j = k := by omega
      subst hjk'
      rw [hv]
      have e : (⟨j, hj⟩ : Fin (j + 1)) = Fin.last j := rfl
      rw [e, Fin.snoc_last]

lemma prefixSet_ext {k : ℕ} (hkn : k ≤ n) (ω : Equiv.Perm (Fin n)) (p : Fin k → Fin n)
    (h : Ext ω p) : prefixSet ω k = Finset.univ.image p := by
  ext v
  unfold prefixSet
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j.val, hj⟩, (h j.val hj j.2).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨⟨j.val, by omega⟩, j.2, h j.val j.2 _⟩

end P1Aux

namespace P1Aux

variable {n : ℕ}

lemma exists_out_nbr (T : SimpleGraph (Fin n)) (hT : T.IsTree) {k : ℕ} (p : Fin k → Fin n)
    (hk : 0 < k) (hkn : k < n) (hinj : Function.Injective p) :
    ∃ v, v ∉ Finset.univ.image p ∧ ∃ x ∈ Finset.univ.image p, T.Adj x v := by
  classical
  have hcard : (Finset.univ.image p).card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨y, hy⟩ : ∃ y, y ∉ Finset.univ.image p := by
    by_contra hc
    push_neg at hc
    have : Finset.univ.image p = Finset.univ := Finset.eq_univ_of_forall hc
    rw [this, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨w⟩ := hT.isConnected.preconnected (p ⟨0, hk⟩) y
  obtain ⟨d, -, hd1, hd2⟩ := w.exists_boundary_dart (↑(Finset.univ.image p) : Set (Fin n))
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))) (by simpa using hy)
  exact ⟨d.snd, by simpa using hd2, d.fst, by simpa using hd1, d.adj⟩

end P1Aux

namespace L37Aux

open P1Aux

variable {s : ℕ}

lemma exists_growing (T : SimpleGraph (Fin s)) (hT : T.IsTree) (hs : 1 ≤ s) :
    ∃ ω : Equiv.Perm (Fin s), IsGrowingPath T ω := by
  classical
  have key : ∀ k, 1 ≤ k → k ≤ s → ∃ p : Fin k → Fin s, IsGP T p := by
    intro k hk1 hks
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨fun _ => ⟨0, hs⟩, fun a b _ => Fin.ext (by have := a.2; have := b.2; omega),
          fun j _ => rfl, fun j hj => ?_⟩
        exact absurd (by have := j.2; omega) hj
      · obtain ⟨p, hp⟩ := ih (by omega) (by omega)
        obtain ⟨v, hv1, hv2⟩ := exists_out_nbr T hT p (by omega) (by omega) hp.1
        exact ⟨_, isGP_snoc T p hp (by omega) v hv1 hv2⟩
  obtain ⟨p, hp⟩ := key s hs le_rfl
  have hbij : Function.Bijective p := Finite.injective_iff_bijective.mp hp.1
  refine ⟨Equiv.ofBijective p hbij, fun k hk => ?_, fun k hk => ?_⟩
  · simpa using hp.2.1 k hk
  · obtain ⟨j', hj', hadj⟩ := hp.2.2 k hk
    exact ⟨j', hj', by simpa using hadj⟩

lemma prefix_isGP (T : SimpleGraph (Fin s)) (ω : Equiv.Perm (Fin s)) (hω : IsGrowingPath T ω)
    (j : Fin s) : IsGP T (fun i : Fin j.val => ω ⟨i.val, by omega⟩) := by
  refine ⟨fun a b hab => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have := ω.injective hab
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · exact hω.1 _ hi
  · obtain ⟨k', hk', hadj⟩ := hω.2 ⟨i.val, by omega⟩ hi
    have hk'i : k'.val < i.val := by simpa [Fin.lt_def] using hk'
    refine ⟨⟨k'.val, by omega⟩, by simpa [Fin.lt_def] using hk'i, ?_⟩
    simpa using hadj

lemma earlier_nbr_unique (T : SimpleGraph (Fin s)) (hT : T.IsTree) (ω : Equiv.Perm (Fin s))
    (hω : IsGrowingPath T ω) (j : Fin s) (u u' : Fin s) (hu : ω.symm u < j) (hu' : ω.symm u' < j)
    (a : T.Adj u (ω j)) (a' : T.Adj u' (ω j)) : u = u' := by
  classical
  have hj0 : 0 < j.val := by
    have : (ω.symm u).val < j.val := hu
    omega
  have hmem : ∀ w : Fin s, ω.symm w < j →
      w ∈ Finset.univ.image (fun i : Fin j.val => ω ⟨i.val, by omega⟩) := by
    intro w hw
    refine Finset.mem_image.mpr ⟨⟨(ω.symm w).val, hw⟩, Finset.mem_univ _, ?_⟩
    simp
  have hv : ω j ∉ Finset.univ.image (fun i : Fin j.val => ω ⟨i.val, by omega⟩) := by
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    have := ω.injective hi
    have := congrArg Fin.val this
    simp at this
    omega
  exact unique_nbr T hT _ (prefix_isGP T ω hω j) hj0 (ω j) hv u u' (hmem u hu) (hmem u' hu') a a'

/-- The parent of a non-root position of a growing path. -/
noncomputable def parF (T : SimpleGraph (Fin s)) (ω : Equiv.Perm (Fin s)) (hω : IsGrowingPath T ω)
    (j : Fin s) : Fin s := by
  classical
  exact if h : j.val ≠ 0 then Classical.choose (hω.2 j h) else j

lemma parF_spec (T : SimpleGraph (Fin s)) (ω : Equiv.Perm (Fin s)) (hω : IsGrowingPath T ω)
    (j : Fin s) (hj : j.val ≠ 0) : parF T ω hω j < j ∧ T.Adj (ω (parF T ω hω j)) (ω j) := by
  unfold parF
  rw [dif_pos hj]
  exact Classical.choose_spec (hω.2 j hj)

lemma edge_parent (T : SimpleGraph (Fin s)) (hT : T.IsTree) (ω : Equiv.Perm (Fin s))
    (hω : IsGrowingPath T ω) (a b : Fin s) (hab : T.Adj a b) :
    (ω.symm a < ω.symm b ∧ (ω.symm b).val ≠ 0 ∧ a = ω (parF T ω hω (ω.symm b))) ∨
      (ω.symm b < ω.symm a ∧ (ω.symm a).val ≠ 0 ∧ b = ω (parF T ω hω (ω.symm a))) := by
  have hne : ω.symm a ≠ ω.symm b := fun h => T.ne_of_adj hab (ω.symm.injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · left
    have hb0 : (ω.symm b).val ≠ 0 := by
      have : (ω.symm a).val < (ω.symm b).val := h
      omega
    obtain ⟨h1, h2⟩ := parF_spec T ω hω (ω.symm b) hb0
    refine ⟨h, hb0, ?_⟩
    apply earlier_nbr_unique T hT ω hω (ω.symm b) a _ h (by simpa using h1)
    · simpa using hab
    · exact h2
  · right
    have ha0 : (ω.symm a).val ≠ 0 := by
      have : (ω.symm b).val < (ω.symm a).val := h
      omega
    obtain ⟨h1, h2⟩ := parF_spec T ω hω (ω.symm a) ha0
    refine ⟨h, ha0, ?_⟩
    apply earlier_nbr_unique T hT ω hω (ω.symm a) b _ h (by simpa using h1)
    · simpa using hab.symm
    · exact h2

/-- Reindexing a symmetric edge product by the non-root positions of a growing path. -/
lemma edge_prod (T : SimpleGraph (Fin s)) (hT : T.IsTree) (ω : Equiv.Perm (Fin s))
    (hω : IsGrowingPath T ω) (f : Fin s → Fin s → ℝ) (hf : ∀ a b, f a b = f b a) :
    ∏ e : TEdge T, f e.1.1 e.1.2 =
      ∏ j : Fin s, (if j.val = 0 then 1 else f (ω j) (ω (parF T ω hω j))) := by
  classical
  conv_rhs => rw [Finset.prod_ite]
  simp only [Finset.prod_const_one, one_mul]
  apply Finset.prod_bij (fun (e : TEdge T) _ =>
    if ω.symm e.1.1 < ω.symm e.1.2 then ω.symm e.1.2 else ω.symm e.1.1)
  · intro e _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases edge_parent T hT ω hω _ _ e.2.2 with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · rw [if_pos h1]; exact h2
    · rw [if_neg (not_lt.mpr h1.le)]; exact h2
  · intro e _ e' _ heq
    obtain ⟨⟨a, b⟩, hab, hadj⟩ := e
    obtain ⟨⟨a', b'⟩, hab', hadj'⟩ := e'
    simp only at heq hab hab' hadj hadj'
    rcases edge_parent T hT ω hω _ _ hadj with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      rcases edge_parent T hT ω hω _ _ hadj' with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
    · rw [if_pos h1, if_pos h1'] at heq
      have hb : b = b' := ω.symm.injective heq
      subst hb
      have : a = a' := h3.trans h3'.symm
      subst this
      rfl
    · rw [if_pos h1, if_neg (not_lt.mpr h1'.le)] at heq
      have hb : b = a' := ω.symm.injective heq
      subst hb
      have : a = b' := by rw [h3, h3']
      subst this
      exact absurd (hab.trans hab') (lt_irrefl _)
    · rw [if_neg (not_lt.mpr h1.le), if_pos h1'] at heq
      have ha : a = b' := ω.symm.injective heq
      subst ha
      have : b = a' := by rw [h3, h3']
      subst this
      exact absurd (hab.trans hab') (lt_irrefl _)
    · rw [if_neg (not_lt.mpr h1.le), if_neg (not_lt.mpr h1'.le)] at heq
      have ha : a = a' := ω.symm.injective heq
      subst ha
      have : b = b' := h3.trans h3'.symm
      subst this
      rfl
  · intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨h1, h2⟩ := parF_spec T ω hω j hj.2
    refine ⟨mkEdge T _ _ h2, Finset.mem_univ _, ?_⟩
    by_cases hlt : ω (parF T ω hω j) < ω j
    · simp [mkEdge, hlt, h1]
    · simp [mkEdge, hlt, not_lt.mpr h1.le]
  · intro e _
    rcases edge_parent T hT ω hω _ _ e.2.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [if_pos h1]
      simp only [Equiv.apply_symm_apply]
      rw [← h3, hf]
    · rw [if_neg (not_lt.mpr h1.le)]
      simp only [Equiv.apply_symm_apply]
      rw [← h3]

end L37Aux

open scoped ComplexOrder

namespace L37Aux

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

lemma Mamp_symm (β : ℝ) (h : Matrix Ω Ω ℂ) (τ τs : ℝ) (P Ps : Term Ω) :
    Mamp β h τ τs P Ps = Mamp β h τs τ Ps P := by
  unfold Mamp
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  ring

lemma Mamp_nonneg (β : ℝ) (h : Matrix Ω Ω ℂ) (τ τs : ℝ) (P Ps : Term Ω) :
    0 ≤ Mamp β h τ τs P Ps := by
  unfold Mamp
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

lemma one_add_exp_isUnit (h : Matrix Ω Ω ℂ) (hh : h.IsHermitian) (β : ℝ) :
    IsUnit (1 + NormedSpace.exp (-(β : ℂ) • h)).det := by
  set X : Matrix Ω Ω ℂ := (-(β : ℂ) / 2) • h with hX
  have hXh : X.IsHermitian := by
    rw [hX]
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, hh.eq]
    congr 1
    simp [Complex.conj_ofReal]
  have hsplit : NormedSpace.exp (-(β : ℂ) • h) = NormedSpace.exp X * NormedSpace.exp X := by
    rw [← Matrix.exp_add_of_commute X X (Commute.refl X)]
    congr 1
    rw [hX, ← add_smul]
    congr 1
    ring
  have hB : (NormedSpace.exp X).IsHermitian := hXh.exp
  have hpsd : (NormedSpace.exp X * NormedSpace.exp X).PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self (NormedSpace.exp X)
    rwa [hB.eq] at this
  have hpd : (1 + NormedSpace.exp (-(β : ℂ) • h)).PosDef := by
    rw [hsplit]
    exact Matrix.PosDef.one.add_posSemidef hpsd
  exact (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit

lemma Lg_half (h : Matrix Ω Ω ℂ) (hh : h.IsHermitian) (β : ℝ) (hβ : 0 ≤ β) (Lg : ℝ)
    (hg : IsLgSummable β h Lg) (a : Ω) : 1 / 2 ≤ Lg := by
  have h410 := (lemma_4_10 h hh β hβ).1
  set E := NormedSpace.exp (-(β : ℂ) • h) with hE
  have hU := one_add_exp_isUnit h hh β
  have hg0 : green β h 0 a a = ((1 + E)⁻¹) a a := by
    rw [h410]
    unfold greenMat
    rw [if_neg (lt_irrefl 0)]
    simp [hE]
  have hgβ : green β h β a a = (E * (1 + E)⁻¹) a a := by
    rw [h410]
    unfold greenMat
    rw [if_neg (not_lt.mpr hβ)]
  have hsum : green β h 0 a a + green β h β a a = 1 := by
    rw [hg0, hgβ, ← Matrix.add_apply,
      show (1 + E)⁻¹ + E * (1 + E)⁻¹ = (1 + E) * (1 + E)⁻¹ by rw [add_mul, one_mul],
      Matrix.mul_nonsing_inv _ hU, Matrix.one_apply_eq]
  have hb1 : ‖green β h 0 a a‖ ≤ Lg := by
    have := hg 0 ⟨by linarith, hβ⟩ a
    refine le_trans ?_ this
    exact Finset.single_le_sum (f := fun b => ‖green β h 0 a b‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ a)
  have hb2 : ‖green β h β a a‖ ≤ Lg := by
    have := hg β ⟨by linarith, le_rfl⟩ a
    refine le_trans ?_ this
    exact Finset.single_le_sum (f := fun b => ‖green β h β a b‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ a)
  have htri : (1 : ℝ) ≤ ‖green β h 0 a a‖ + ‖green β h β a a‖ := by
    have := norm_add_le (green β h 0 a a) (green β h β a a)
    rw [hsum, norm_one] at this
    exact this
  linarith

end L37Aux

namespace L37Aux

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

lemma sum_v_le {ι : Type} [Fintype ι] (P : ι → Term Ω) (v : ι → ℂ) (hm : ∀ p, 1 ≤ (P p).m)
    (LV : ℝ) (hV : IsLVSummable P v LV) :
    ∑ p, ‖v p‖ ≤ (Fintype.card Ω : ℝ) * (LV / 2) := by
  classical
  calc ∑ p, ‖v p‖ ≤ ∑ p, ‖v p‖ *
        ((Finset.univ.filter (fun x : Ω => ∃ k, (P p).minus k = x)).card : ℝ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have h1 : (1 : ℝ) ≤ ((Finset.univ.filter (fun x : Ω => ∃ k, (P p).minus k = x)).card : ℝ) := by
          have : 0 < (Finset.univ.filter (fun x : Ω => ∃ k, (P p).minus k = x)).card :=
            Finset.card_pos.mpr ⟨(P p).minus ⟨0, hm p⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ⟨0, hm p⟩, rfl⟩⟩
          exact_mod_cast this
        nlinarith [norm_nonneg (v p)]
    _ = ∑ x : Ω, ∑ p ∈ Finset.univ.filter (fun p => ∃ k, (P p).minus k = x), ‖v p‖ := by
        simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum,
          Finset.sum_filter, mul_one]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
    _ ≤ ∑ _x : Ω, LV / 2 := Finset.sum_le_sum fun x _ => hV.1 x
    _ = (Fintype.card Ω : ℝ) * (LV / 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end L37Aux

noncomputable section

open Matrix

open CumulantFermion
open Classical in
theorem solution {Ω : Type} [Fintype Ω] [DecidableEq Ω] (h : Matrix Ω Ω ℂ) (hh : h.IsHermitian)
    (β : ℝ) (hβ : 0 ≤ β) {ι : Type} [Fintype ι] (P : ι → Term Ω) (v : ι → ℂ) (M : ℕ)
    (hm : ∀ p, 1 ≤ (P p).m) (hM : ∀ p, (P p).m ≤ M) (hdist : ∀ p, (P p).DistinctIdx)
    (Lg LV : ℝ) (hg : IsLgSummable β h Lg) (hV : IsLVSummable P v LV) (s : ℕ) (hs : 1 ≤ s)
    (T : SimpleGraph (Fin s)) (hT : T.IsTree) (τ : Fin s → ℝ) (hτ : ∀ i, τ i ∈ Set.Icc 0 β) :
    (∀ p₁ : ι,
      ∑ p ∈ Finset.univ.filter (fun p : Fin s → ι => p ⟨0, hs⟩ = p₁),
          (∏ i ∈ Finset.univ.filter (fun i : Fin s => i.val ≠ 0), ‖v (p i)‖) *
            ∏ e : TEdge T, Mamp β h (τ e.1.1) (τ e.1.2) (P (p e.1.1)) (P (p e.1.2))
        ≤ ((M : ℝ) * LV * Lg) ^ (s - 1)) ∧
    ∑ p : Fin s → ι, (∏ i, ‖v (p i)‖) *
          ∏ e : TEdge T, Mamp β h (τ e.1.1) (τ e.1.2) (P (p e.1.1)) (P (p e.1.2))
      ≤ (Fintype.card Ω : ℝ) * ((M : ℝ) * LV * Lg) ^ s := by
  obtain ⟨ω, hω⟩ := L37Aux.exists_growing T hT hs
  set C : ℝ := (M : ℝ) * LV * Lg with hC
  have h36 : ∀ (ps : ι) (a b : ℝ), a ∈ Set.Icc 0 β → b ∈ Set.Icc 0 β →
      ∑ p, ‖v p‖ * Mamp β h a b (P p) (P ps) ≤ C :=
    fun ps a b ha hb => lemma_3_6 h hh β hβ P v M hm hM hdist Lg LV hg hV ps a b ha hb
  have hω0 : ω ⟨0, hs⟩ = ⟨0, hs⟩ := Fin.ext (hω.1 ⟨0, hs⟩ rfl)
  have hωs0 : ω.symm ⟨0, hs⟩ = ⟨0, hs⟩ := by
    rw [Equiv.symm_apply_eq]; exact hω0.symm
  have hωz : ∀ j : Fin s, (ω j).val = 0 ↔ j.val = 0 := by
    intro j
    constructor
    · intro h0
      have : ω j = ω ⟨0, hs⟩ := by rw [hω0]; exact Fin.ext h0
      exact congrArg Fin.val (ω.injective this)
    · intro h0
      have : j = ⟨0, hs⟩ := Fin.ext h0
      rw [this, hω0]
  have part25 : ∀ p₁ : ι,
      ∑ p ∈ Finset.univ.filter (fun p : Fin s → ι => p ⟨0, hs⟩ = p₁),
          (∏ i ∈ Finset.univ.filter (fun i : Fin s => i.val ≠ 0), ‖v (p i)‖) *
            ∏ e : TEdge T, Mamp β h (τ e.1.1) (τ e.1.2) (P (p e.1.1)) (P (p e.1.2))
        ≤ C ^ (s - 1) := by
    intro p₁
    have hC0 : 0 ≤ C := le_trans (Finset.sum_nonneg fun p _ =>
      mul_nonneg (norm_nonneg _) (L37Aux.Mamp_nonneg _ _ _ _ _ _))
      (h36 p₁ 0 0 ⟨le_rfl, hβ⟩ ⟨le_rfl, hβ⟩)
    set pf := L37Aux.parF T ω hω with hpf
    set par : ℕ → ℕ := fun j => if hj : j < s then (pf ⟨j, hj⟩).val else 0 with hpar_def
    set G : ℕ → ι → ι → ℝ := fun j y x => if hj : j < s then
      ‖v x‖ * Mamp β h (τ (ω ⟨j, hj⟩)) (τ (ω (pf ⟨j, hj⟩))) (P x) (P y) else 0 with hG_def
    have hpar : ∀ j, 1 ≤ j → j < s → par j < j := by
      intro j hj1 hjs
      simp only [hpar_def, dif_pos hjs]
      exact (L37Aux.parF_spec T ω hω ⟨j, hjs⟩ (by simp only; omega)).1
    have hG0 : ∀ j y x, 0 ≤ G j y x := by
      intro j y x
      simp only [hG_def]
      split_ifs
      · exact mul_nonneg (norm_nonneg _) (L37Aux.Mamp_nonneg _ _ _ _ _ _)
      · exact le_rfl
    have hGC : ∀ j y, 1 ≤ j → j < s → ∑ x, G j y x ≤ C := by
      intro j y hj1 hjs
      simp only [hG_def, dif_pos hjs]
      exact h36 y _ _ (hτ _) (hτ _)
    have hbound := L37Aux.iter_bound C hC0 s par hpar G hG0 hGC p₁ s hs le_rfl
    refine le_trans (le_of_eq ?_) hbound
    rw [Finset.sum_filter]
    let e : (Fin s → ι) ≃ (Fin s → ι) :=
      { toFun := fun q => q ∘ ω.symm
        invFun := fun p => p ∘ ω
        left_inv := fun q => by funext j; simp
        right_inv := fun p => by funext j; simp }
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hp0 : (e q) ⟨0, hs⟩ = L37Aux.acc p₁ q 0 := by
      simp only [e, Equiv.coe_fn_mk, Function.comp, hωs0, L37Aux.acc]
      rw [dif_pos (by omega)]
    rw [hp0]
    by_cases hq0 : L37Aux.acc p₁ q 0 = p₁
    · rw [if_pos hq0, if_pos hq0, one_mul]
      have hE := L37Aux.edge_prod T hT ω hω
        (fun a b => Mamp β h (τ a) (τ b) (P ((e q) a)) (P ((e q) b)))
        (fun a b => L37Aux.Mamp_symm _ _ _ _ _ _)
      rw [hE, Finset.prod_filter, ← Equiv.prod_comp ω, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hjz := hωz j
      by_cases hj0 : j.val = 0
      · simp [hj0, hjz.mpr hj0]
      · have hωj : (ω j).val ≠ 0 := fun hh0 => hj0 (hjz.mp hh0)
        rw [if_pos hωj, if_neg hj0, if_neg hj0]
        have hparj : par j.val = (pf j).val := by simp only [hpar_def, dif_pos j.2]
        have hacc : L37Aux.acc p₁ q (par j.val) = q (pf j) := by
          rw [hparj]
          simp only [L37Aux.acc, dif_pos (pf j).2]
        rw [hacc]
        simp only [hG_def, dif_pos j.2, Fin.eta, e, Equiv.coe_fn_mk, Function.comp,
          Equiv.symm_apply_apply]
        rfl
    · rw [if_neg hq0, if_neg hq0, zero_mul]
  refine ⟨part25, ?_⟩
  by_cases hι : IsEmpty ι
  · have hempty : IsEmpty (Fin s → ι) := by
      refine ⟨fun p => hι.false (p ⟨0, hs⟩)⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    by_cases hΩ : IsEmpty Ω
    · simp [Fintype.card_eq_zero]
    · rw [not_isEmpty_iff] at hΩ
      obtain ⟨a⟩ := hΩ
      have hLV : 0 ≤ LV := by
        have := hV.1 a
        have h0 : (0 : ℝ) ≤ ∑ p ∈ Finset.univ.filter (fun p => ∃ k, (P p).minus k = a), ‖v p‖ :=
          Finset.sum_nonneg fun _ _ => norm_nonneg _
        linarith
      have hLg := L37Aux.Lg_half h hh β hβ Lg hg a
      have : 0 ≤ C := by rw [hC]; apply mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hLV); linarith
      positivity
  · rw [not_isEmpty_iff] at hι
    obtain ⟨p0⟩ := hι
    have a : Ω := (P p0).plus ⟨0, hm p0⟩
    have hLV : 0 ≤ LV := by
      have := hV.1 a
      have h0 : (0 : ℝ) ≤ ∑ p ∈ Finset.univ.filter (fun p => ∃ k, (P p).minus k = a), ‖v p‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    have hLg := L37Aux.Lg_half h hh β hβ Lg hg a
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast le_trans (hm p0) (hM p0)
    have hCLV : LV / 2 ≤ C := by
      rw [hC]
      have : (1 : ℝ) / 2 ≤ M * Lg := by nlinarith
      nlinarith
    have hC0 : 0 ≤ C := by linarith
    -- decompose by the label of the root
    rw [← Finset.sum_fiberwise Finset.univ (fun p : Fin s → ι => p ⟨0, hs⟩)]
    have hfib : ∀ p₁ : ι, ∑ p ∈ Finset.univ.filter (fun p : Fin s → ι => p ⟨0, hs⟩ = p₁),
        (∏ i, ‖v (p i)‖) *
          ∏ e : TEdge T, Mamp β h (τ e.1.1) (τ e.1.2) (P (p e.1.1)) (P (p e.1.2)) =
        ‖v p₁‖ * ∑ p ∈ Finset.univ.filter (fun p : Fin s → ι => p ⟨0, hs⟩ = p₁),
          (∏ i ∈ Finset.univ.filter (fun i : Fin s => i.val ≠ 0), ‖v (p i)‖) *
            ∏ e : TEdge T, Mamp β h (τ e.1.1) (τ e.1.2) (P (p e.1.1)) (P (p e.1.2)) := by
      intro p₁
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_filter] at hp
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin s => i.val = 0)]
      have hsingle : Finset.univ.filter (fun i : Fin s => i.val = 0) = {⟨0, hs⟩} := by
        ext i
        simp [Fin.ext_iff]
      rw [hsingle, Finset.prod_singleton, hp.2]
      ring
    simp only [hfib]
    calc ∑ p₁ : ι, ‖v p₁‖ * ∑ p ∈ Finset.univ.filter (fun p : Fin s → ι => p ⟨0, hs⟩ = p₁),
          (∏ i ∈ Finset.univ.filter (fun i : Fin s => i.val ≠ 0), ‖v (p i)‖) *
            ∏ e : TEdge T, Mamp β h (τ e.1.1) (τ e.1.2) (P (p e.1.1)) (P (p e.1.2))
        ≤ ∑ p₁ : ι, ‖v p₁‖ * C ^ (s - 1) :=
          Finset.sum_le_sum fun p₁ _ => mul_le_mul_of_nonneg_left (part25 p₁) (norm_nonneg _)
      _ = (∑ p₁ : ι, ‖v p₁‖) * C ^ (s - 1) := by rw [Finset.sum_mul]
      _ ≤ ((Fintype.card Ω : ℝ) * (LV / 2)) * C ^ (s - 1) :=
          mul_le_mul_of_nonneg_right (L37Aux.sum_v_le P v hm LV hV) (by positivity)
      _ ≤ ((Fintype.card Ω : ℝ) * C) * C ^ (s - 1) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hCLV (Nat.cast_nonneg _)
      _ = (Fintype.card Ω : ℝ) * C ^ s := by
          rw [mul_assoc, ← pow_succ']
          congr 2
          omega
