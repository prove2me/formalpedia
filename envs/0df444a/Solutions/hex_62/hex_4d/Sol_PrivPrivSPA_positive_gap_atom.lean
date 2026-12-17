-- Prove2me | solution 1 for PrivPrivSPA.positive_gap_atom
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:20:28.580691+00:00
-- url     : https://prove2.me/submissions/a9312dbc-877a-4e45-affd-9c21a2d975da

import Definitions.hex_33.hex_12.Def_PrivPrivSPA_Prior
open PrivPrivSPA MeasureTheory
open scoped ENNReal
theorem solution {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (h : ¬ P.CommonOrSinglePositive) :
    0 < P.vbar ∧ ∃ m L : ℝ, 0 < m ∧ 0 < L ∧ ∀ k : Fin N, ∃ w : Fin N → ℝ,
      P.law.real {w} = m ∧ (∑ i, w i)-maxv w = L ∧ w k < maxv w := by
  classical
  let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  unfold SymPrior.CommonOrSinglePositive at h
  push Not at h
  obtain ⟨v,hv,hnc,hn1⟩ := h
  have hn (j) := (P.V_subset (P.support_subset _ hv j)).1
  obtain ⟨k,hk⟩ := exists_eq_ciSup_of_finite (f := v)
  change v k = maxv v at hk
  have hpos : 0 < v k := by
    by_contra! hz
    obtain ⟨i,j,hne⟩ := hnc
    have H (i) : v i = 0 := le_antisymm ((le_ciSup (Finite.bddAbove_range v) i).trans (hk.ge.trans hz)) (hn i)
    exact hne ((H i).trans (H j).symm)
  obtain ⟨l,hl,hlv⟩ := hn1 k hpos
  have hL : 0 < (∑ i, v i)-maxv v := by
    rw [← hk,← Finset.add_sum_erase Finset.univ v (Finset.mem_univ k)]
    simp only [add_sub_cancel_left]
    exact lt_of_lt_of_le (lt_of_le_of_ne (hn l) (Ne.symm hlv)) (Finset.single_le_sum (f := v) (fun j _ => hn j)
      (Finset.mem_erase.mpr ⟨hl,Finset.mem_univ l⟩))
  obtain ⟨i,j,hij⟩ := hnc
  have hsub : ∃ n, v n < maxv v := by
    by_contra! hh
    have H (n) : v n = maxv v := le_antisymm (le_ciSup (Finite.bddAbove_range v) n) (hh n)
    exact hij ((H i).trans (H j).symm)
  obtain ⟨n,hnn⟩ := hsub
  have hm : 0 < (P.pmf v).toReal := ENNReal.toReal_pos hv (P.pmf.apply_ne_top v)
  refine ⟨hpos.trans_le (P.vbar_isGreatest.2 (P.support_subset _ hv k)),(P.pmf v).toReal,_,hm,hL,?_⟩
  intro j
  let e := Equiv.swap j n
  refine ⟨v ∘ e,?_,?_,?_⟩
  · rw [Measure.real,SymPrior.law,P.pmf.toMeasure_apply_singleton _ (measurableSet_singleton _),P.symm]
  · rw [show maxv (v ∘ e) = maxv v from e.iSup_comp]
    simp only [Function.comp_apply,Equiv.sum_comp]
  · simpa only [Function.comp_apply,show maxv (v ∘ e) = maxv v from e.iSup_comp,e,Equiv.swap_apply_left] using hnn
