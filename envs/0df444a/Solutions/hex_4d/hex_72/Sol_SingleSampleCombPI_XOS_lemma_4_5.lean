-- Prove2me | solution 1 for SingleSampleCombPI.XOS.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:03:40.188842+00:00
-- url     : https://prove2.me/submissions/b049ae99-7a30-4085-bbac-1f00f9890219

import Definitions.hex_e7.hex_fe.Def_SingleSampleCombPI_XOS_Algorithms

set_option autoImplicit false
set_option maxHeartbeats 800000


open SingleSampleCombPI.XOS

private theorem mz_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) : 0 ≤ maxOrZero s f := by
  classical
  unfold maxOrZero
  split
  · rename_i hs
    obtain ⟨a, ha⟩ := hs
    exact (hf a).trans (Finset.le_sup' f ha)
  · exact le_rfl

private theorem mz_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (z : ℝ)
    (hz : 0 ≤ z) (hf : ∀ a ∈ s, f a ≤ z) : maxOrZero s f ≤ z := by
  classical
  unfold maxOrZero
  split
  · rename_i hs
    exact Finset.sup'_le hs f hf
  · exact hz

private theorem le_mz {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (a : ι) (ha : a ∈ s) : f a ≤ maxOrZero s f := by
  classical
  have hs : s.Nonempty := ⟨a, ha⟩
  simpa only [maxOrZero, dif_pos hs] using Finset.le_sup' f ha

private theorem mz_mono {ι : Type*} (s t : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hst : s ⊆ t) : maxOrZero s f ≤ maxOrZero t f := by
  exact mz_le s f _ (mz_nonneg t f hf) (fun a ha => le_mz t f a (hst ha))

private theorem mz_insert {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (a : ι) :
    maxOrZero (insert a s) f = max (f a) (maxOrZero s f) := by
  apply le_antisymm
  · apply mz_le _ _ _ ((hf a).trans (le_max_left _ _))
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (le_mz s f x hx).trans (le_max_right _ _)
  · apply max_le
    · exact le_mz _ f a (Finset.mem_insert_self _ _)
    · exact mz_mono s (insert a s) f hf (Finset.subset_insert _ _)

private theorem price_nonneg {n m : ℕ} (b : Fin n → Buyer m)
    (hb : ∀ i, (b i).Valid .indivisible) (I : Finset (Config n m)) (j : Fin m) :
    0 ≤ priceOf b I j := by
  apply mz_nonneg
  intro e
  exact ((hb e.1).2 (ind e.2) (ind_inDom e.2)).1 j

private theorem price_mono {n m : ℕ} (b : Fin n → Buyer m)
    (hb : ∀ i, (b i).Valid .indivisible)
    (I J : Finset (Config n m)) (hIJ : I ⊆ J) (j : Fin m) :
    priceOf b I j ≤ priceOf b J j := by
  apply mz_mono
  · intro e
    exact ((hb e.1).2 (ind e.2) (ind_inDom e.2)).1 j
  · intro e he
    exact Finset.mem_filter.mpr ⟨hIJ (Finset.mem_filter.mp he).1,
      (Finset.mem_filter.mp he).2⟩

private theorem price_insert {n m : ℕ} (b : Fin n → Buyer m)
    (hb : ∀ i, (b i).Valid .indivisible) (I : Finset (Config n m))
    (e : Config n m) (j : Fin m) :
    priceOf b (insert e I) j =
      if j ∈ e.2 then max ((b e.1).q (ind e.2) j) (priceOf b I j)
      else priceOf b I j := by
  classical
  by_cases hj : j ∈ e.2
  · simp only [priceOf, Finset.filter_insert, hj, if_true]
    apply mz_insert
    intro x
    exact ((hb x.1).2 (ind x.2) (ind_inDom x.2)).1 j
  · simp only [priceOf, Finset.filter_insert, hj, if_false]

private theorem max_gain_antitone (q a b : ℝ) (hab : a ≤ b) :
    max q b - b ≤ max q a - a := by
  by_cases hqa : q ≤ a
  · rw [max_eq_right hqa, max_eq_right (hqa.trans hab)]
    simp
  · rw [max_eq_left (le_of_not_ge hqa)]
    by_cases hqb : q ≤ b
    · rw [max_eq_right hqb]
      linarith
    · rw [max_eq_left (le_of_not_ge hqb)]
      linarith


private theorem dot_ind {m : ℕ} (q : Vec m) (S : Finset (Fin m)) :
    dot q (ind S) = ∑ j ∈ S, q j := by
  classical
  simp [dot, ind, Finset.sum_ite]

private theorem marg_formula {n m : ℕ} (b : Fin n → Buyer m)
    (hb : ∀ i, (b i).Valid .indivisible) (I : Finset (Config n m))
    (i : Fin n) (S : Finset (Fin m)) :
    margΔ b I i S =
      ∑ j ∈ S, (max ((b i).q (ind S) j) (priceOf b I j) - priceOf b I j) := by
  classical
  unfold margΔ configObj
  rw [← Finset.sum_sub_distrib]
  calc
    ∑ j, (priceOf b (insert (i, S) I) j - priceOf b I j) =
        ∑ j, if j ∈ S then
          max ((b i).q (ind S) j) (priceOf b I j) - priceOf b I j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [price_insert b hb]
      by_cases hj : j ∈ S <;> simp [hj]
    _ = _ := by simp [Finset.sum_ite]

private theorem utility_le_marg {n m : ℕ} (b : Fin n → Buyer m)
    (hb : ∀ i, (b i).Valid .indivisible) (I : Finset (Config n m))
    (i : Fin n) (S : Finset (Fin m)) : utilU b I i S ≤ margΔ b I i S := by
  classical
  have hv := ((hb i).2 (ind S) (ind_inDom S)).2.1
  rw [dot_ind] at hv
  rw [utilU, ← hv, ← Finset.sum_sub_distrib, marg_formula b hb]
  apply Finset.sum_le_sum
  intro j _
  exact sub_le_sub_right (le_max_left _ _) _

private theorem marg_le_some_utility {n m : ℕ} (b : Fin n → Buyer m)
    (hb : ∀ i, (b i).Valid .indivisible) (I : Finset (Config n m))
    (i : Fin n) (S : Finset (Fin m)) :
    ∃ T : Finset (Fin m), margΔ b I i S ≤ utilU b I i T := by
  classical
  let T := S.filter (fun j => priceOf b I j ≤ (b i).q (ind S) j)
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have hind : ind T ≤ ind S := by
    intro j
    by_cases hj : j ∈ T
    · simp [ind, hj, hTS hj]
    · by_cases hjs : j ∈ S <;> simp [ind, hj, hjs]
  have hs := ((hb i).2 (ind S) (ind_inDom S)).2.2 (ind T) (ind_inDom T) hind
  rw [dot_ind] at hs
  have hval : margΔ b I i S = ∑ j ∈ T, ((b i).q (ind S) j - priceOf b I j) := by
    rw [marg_formula b hb]
    dsimp only [T]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : priceOf b I j ≤ (b i).q (ind S) j
    · simp only [hj, if_true, max_eq_left hj]
    · simp only [hj, if_false, max_eq_right (le_of_not_ge hj), sub_self]
  refine ⟨T, ?_⟩
  rw [hval, Finset.sum_sub_distrib, utilU]
  exact sub_le_sub_right hs _

theorem solution {n m : ℕ} (b : Fin n → Buyer m) (hb : ∀ i, (b i).Valid .indivisible)
    (I : Finset (Config n m)) (i : Fin n) :
    Finset.univ.sup' Finset.univ_nonempty (utilU b I i) =
        Finset.univ.sup' Finset.univ_nonempty (margΔ b I i) ∧
    ∀ S, (∀ T, utilU b I i T ≤ utilU b I i S) → ∀ T, margΔ b I i T ≤ margΔ b I i S := by
  classical
  constructor
  · apply le_antisymm
    · apply Finset.sup'_le
      intro S _
      exact (utility_le_marg b hb I i S).trans
        (Finset.le_sup' (margΔ b I i) (Finset.mem_univ S))
    · apply Finset.sup'_le
      intro S _
      obtain ⟨T, hT⟩ := marg_le_some_utility b hb I i S
      exact hT.trans (Finset.le_sup' (utilU b I i) (Finset.mem_univ T))
  · intro S hS T
    obtain ⟨U, hU⟩ := marg_le_some_utility b hb I i T
    exact hU.trans ((hS U).trans (utility_le_marg b hb I i S))

