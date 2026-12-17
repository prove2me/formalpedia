-- Prove2me | solution 1 for PrivPrivSPA.raise_bid_payoff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:09:41.254092+00:00
-- url     : https://prove2.me/submissions/fb4baf5d-f68f-4a60-96d2-b65c9021d2c3

import Theorems.hex_82.hex_11.Thm_PrivPrivSPA_min_pair_le_secmax
import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions
open PrivPrivSPA
variable {N : ℕ}
private lemma alloc_sum {N : ℕ} [Nonempty (Fin N)] (b : Fin N → ℝ) :
    ∑ i, alloc b i = 1 := by
  classical
  have ht : (Finset.univ.filter (fun i => b i = maxv b)).Nonempty := by
    obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := b)
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hn : numMax b ≠ 0 := ht.card_pos.ne'
  simp only [alloc, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (numMax b : ℝ) * _ = 1
  simp [hn]
private lemma alloc_bounds {N : ℕ} [Nonempty (Fin N)] (b : Fin N → ℝ) (i : Fin N) :
    0 ≤ alloc b i ∧ alloc b i ≤ 1 := by
  have h (j) : 0 ≤ alloc b j := by unfold alloc; split <;> positivity
  exact ⟨h i, (Finset.single_le_sum (f := fun j => alloc b j) (fun j _ => h j)
    (Finset.mem_univ i)).trans_eq (alloc_sum b)⟩
private lemma unique_eq {s : Fin N → ℝ} {k : Fin N} (hu : IsUniqueTop s k) :
    s k = maxv s ∧ ∀ i, s i = maxv s → i = k := by
  let : Nonempty (Fin N) := ⟨k⟩
  have hk : s k = maxv s := le_antisymm (le_ciSup (Finite.bddAbove_range s) k)
    (ciSup_le fun j => by
      by_cases h : j = k
      · simp [h]
      · exact (hu j h).le)
  refine ⟨hk, fun i hi => ?_⟩
  by_contra h
  exact (hu i h).ne (hi.trans hk.symm)

private lemma unique_alloc {s : Fin N → ℝ} {k : Fin N} (hu : IsUniqueTop s k) :
    alloc s k = 1 := by
  classical
  obtain ⟨hk,honly⟩ := unique_eq hu
  have h : Finset.univ.filter (fun i => s i = maxv s) = {k} := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨honly j,fun e => e ▸ hk⟩
  simp [alloc,hk,numMax,h]

private lemma price_member (hN : 2 ≤ N) (s : Fin N → ℝ) : ∃ j, s j = secmax s := by
  let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨i,hi⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin N => ⨆ j : {j : Fin N // j ≠ i}, s j)
  obtain ⟨k,hk⟩ := exists_ne i
  let : Nonempty {j : Fin N // j ≠ i} := ⟨⟨k,hk⟩⟩
  obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun j : {j : Fin N // j ≠ i} => s j)
  exact ⟨j,hj.trans hi⟩

theorem solution {N : ℕ} (hN : 2 ≤ N) (i : Fin N) (b : Fin N → ℝ) (v t : ℝ)
    (ht : 0 ≤ t) (hv : 0 ≤ v) (hb : ∀ j, 0 ≤ b j)
    (d : Fin N → ℝ) (hother : ∀ j ≠ i, d j = b j)
    (hraise : d i = b i ∨ d i = max t (b i)) (hcover : t ≤ v → d i = max t (b i)) :
    (if maxv b < t then (1-alloc b i)*v else 0) - t ≤
      alloc d i * (v-secmax d) - alloc b i * (v-secmax b) := by
  classical
  let : Nonempty (Fin N) := ⟨i⟩
  have heqd (h : d i = b i) : d=b := by ext j; by_cases h' : j=i <;> simp_all
  obtain ⟨j,hj⟩ := price_member hN b
  have hprice : 0 ≤ secmax b := hj ▸ hb j
  by_cases he : d i = b i
  · have hdEq := heqd he
    subst d
    simp only [sub_self]
    split
    · rename_i h
      have hvt : v < t := by
        by_contra! hle
        have H := hcover hle
        have H' := le_max_left t (b i)
        rw [← H] at H'
        exact (h.not_ge (H'.trans (le_ciSup (Finite.bddAbove_range b) i)))
      have hu := mul_le_of_le_one_left hv (show 1-alloc b i ≤ 1 by linarith [(alloc_bounds b i).1])
      linarith
    · linarith
  · have hd := hraise.resolve_left he
    have hi : b i < t := lt_of_not_ge (fun h => he (hd.trans (max_eq_right h)))
    have hdi : d i = t := hd.trans (max_eq_left hi.le)
    by_cases hbig : t < maxv b
    · obtain ⟨k,hk⟩ := exists_eq_ciSup_of_finite (f := b)
      have hki : k ≠ i := by rintro rfl; change t < ⨆ j, b j at hbig; linarith
      have hdbig : t < d k := by rw [hother _ hki,hk]; exact hbig
      have hdb : d i ≠ maxv d := fun hh => hdbig.not_ge ((le_ciSup (Finite.bddAbove_range d) k).trans_eq (hh.symm.trans hdi))
      have hbb : b i ≠ maxv b := (hi.trans hbig).ne
      simp [alloc,hdb,hbb,not_lt.mpr hbig.le,ht]
    · have hbt : maxv b ≤ t := le_of_not_gt hbig
      have hdp : secmax d ≤ t := by
        obtain ⟨j,hj⟩ := price_member hN d
        rw [← hj]
        by_cases h : j=i
        · rw [h,hdi]
        · exact (hother _ h).le.trans ((le_ciSup (Finite.bddAbove_range b) j).trans hbt)
      have hold : alloc b i*(v-secmax b) ≤ alloc b i*v := mul_le_mul_of_nonneg_left (sub_le_self _ hprice) (alloc_bounds b i).1
      by_cases hlt : maxv b < t
      · have huniq : IsUniqueTop d i := fun j hj => (hother _ hj).trans_lt (((le_ciSup (Finite.bddAbove_range b) j).trans_lt hlt).trans_eq hdi.symm)
        rw [if_pos hlt,unique_alloc huniq,one_mul]
        linarith
      · have hmax : maxv b = t := le_antisymm hbt (le_of_not_gt hlt)
        have hbi : b i ≠ maxv b := hmax ▸ hi.ne
        rw [if_neg hlt,show alloc b i = 0 by simp [alloc,hbi],zero_mul,sub_zero]
        have H := mul_le_mul_of_nonneg_left hdp (alloc_bounds d i).1
        have H' := mul_le_of_le_one_left ht (alloc_bounds d i).2
        nlinarith [mul_nonneg (alloc_bounds d i).1 hv]
