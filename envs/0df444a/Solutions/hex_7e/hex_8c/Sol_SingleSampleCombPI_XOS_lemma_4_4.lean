-- Prove2me | solution 1 for SingleSampleCombPI.XOS.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:58:36.372584+00:00
-- url     : https://prove2.me/submissions/5e817a5d-0227-4be0-be74-60e952ec34ea

import Definitions.hex_e7.hex_fe.Def_SingleSampleCombPI_XOS_Algorithms
import Definitions.hex_a0.hex_62.Def_SubsamplingSM_Offline_IsSubmodular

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

theorem solution {n m : ℕ} (b : Fin n → Buyer m)
    (hb : ∀ i, (b i).Valid .indivisible) :
    configObj b ∅ = 0 ∧ (∀ I, 0 ≤ configObj b I) ∧
    (∀ I J : Finset (Config n m), I ⊆ J → configObj b I ≤ configObj b J) ∧
    SubsamplingSM.Offline.IsSubmodular (configObj b) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [configObj, priceOf, maxOrZero]
  · intro I
    exact Finset.sum_nonneg (fun j _ => price_nonneg b hb I j)
  · intro I J hIJ
    exact Finset.sum_le_sum (fun j _ => price_mono b hb I J hIJ j)
  · intro I J e hIJ _
    simp only [configObj, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [price_insert b hb J e j, price_insert b hb I e j]
    by_cases hj : j ∈ e.2
    · simp only [hj, if_true]
      exact max_gain_antitone _ _ _ (price_mono b hb I J hIJ j)
    · simp only [hj, if_false, sub_self, le_refl]

