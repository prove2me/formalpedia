-- Prove2me | solution 1 for SwitchbackFLD.two_price_cumulative_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:19:49.137631+00:00
-- url     : https://prove2.me/submissions/dceb9345-bce5-4b38-a446-3d239f9b26d0

import Definitions.hex_34.hex_96.Def_SwitchbackFLD_Estimators
open SwitchbackFLD MeasureTheory
namespace SwitchbackFLD.Accounting
private def arrivals (P : Population) (T : ℕ) (a : ℕ → Set P.Ω) : Set P.Ω :=
  ⋃ t ∈ Finset.Icc 1 T, {ω | P.arr ω = t} ∩ a t

private theorem arrival_mass (P : Population) {V : ℝ} (hP : IsModel V P) (T : ℕ) (a : ℕ → Set P.Ω)
    (ha : ∀ t, MeasurableSet (a t)) :
    P.μ.real (arrivals P T a) = ∑ t ∈ Finset.Icc 1 T, P.μ.real ({ω | P.arr ω = t} ∩ a t) := by
  apply measureReal_biUnion_finset
  · intro i hi j hj hij
    exact Set.disjoint_left.mpr fun ω h h' => hij (h.1.symm.trans h'.1)
  · exact fun i _ => (measurableSet_eq_fun hP.1 measurable_const).inter (ha i)
  · intro t ht
    apply measure_ne_top_of_subset Set.inter_subset_left
    rw [hP.2.2.2.2.2.1 _ (Finset.mem_Icc.mp ht).1]; exact ENNReal.one_ne_top

private theorem arrival_finite (P : Population) {V : ℝ} (hP : IsModel V P) (T : ℕ) (a : ℕ → Set P.Ω) :
    P.μ (arrivals P T a) ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (measure_biUnion_finset_le ..)
  apply ENNReal.sum_ne_top.mpr
  intro t ht
  apply measure_ne_top_of_subset Set.inter_subset_left
  rw [hP.2.2.2.2.2.1 _ (Finset.mem_Icc.mp ht).1]; exact ENNReal.one_ne_top

private theorem mem_arrivals (P : Population) (T : ℕ) (a : ℕ → Set P.Ω) (ω : P.Ω) :
    ω ∈ arrivals P T a ↔ P.arr ω ∈ Finset.Icc 1 T ∧ ω ∈ a (P.arr ω) := by
  simp [arrivals]

private theorem purchase_mass {K} (S q : Fin (K+1) → ℝ) (d V : ℝ) (P : Population)
    (hP : IsModel V P) (hm : SalesMeasurable S q d P) (ι : ℕ → Fin (K+1)) (T : ℕ) (s : Finset ℕ)
    (hs : s ⊆ Finset.Icc 1 T) :
    P.μ.real (⋃ t ∈ s, {ω | FirstBuyAt S q d P ι ω t}) = ∑ t ∈ s, totalSales S q d P ι t := by
  apply measureReal_biUnion_finset
  · intro i hi j hj hne
    apply Set.disjoint_left.mpr
    intro ω h h'
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact h'.2.2 _ h.1 hl h.2.1
    · exact h.2.2 _ h'.1 hl h'.2.1
  · exact fun i _ => (hm ι i).1
  · intro t ht
    apply measure_ne_top_of_subset _ (arrival_finite P hP T (fun _ => Set.univ))
    intro ω h
    exact (mem_arrivals ..).mpr ⟨Finset.mem_Icc.mpr ⟨hP.2.2.2.2.1 ω,h.1.trans (Finset.mem_Icc.mp (hs ht)).2⟩,Set.mem_univ _⟩

private theorem bought_by {K} (S q : Fin (K+1) → ℝ) (d : ℝ) (P : Population)
    (ι : ℕ → Fin (K+1)) (ω : P.Ω) {t} (harr : P.arr ω ≤ t) (hb : BuysAt S q d P ι ω t) :
    ∃ u ≤ t, FirstBuyAt S q d P ι ω u := by
  classical
  let pred := fun u => P.arr ω ≤ u ∧ BuysAt S q d P ι ω u
  have ex : ∃ u, pred u := ⟨t,harr,hb⟩
  exact ⟨Nat.find ex, Nat.find_min' ex ⟨harr,hb⟩, (Nat.find_spec ex).1, (Nat.find_spec ex).2,
    fun τ hτ ht hb => Nat.find_min ex ht ⟨hτ,hb⟩⟩

private theorem cohort_sum (P : Population) (V : ℝ) (hP : IsModel V P) (T : ℕ) (s : Finset ℕ)
    (hs : s ⊆ Finset.Icc 1 T) (z : ℝ) :
    P.μ.real (arrivals P T (fun t => if t ∈ s then {ω | z ≤ P.val ω} else ∅)) =
        ∑ t ∈ s, staticDemand P t z := by
  rw [arrival_mass P hP]
  · rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 T) (fun t => t ∈ s)]
    simp only [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hs]
    rw [Finset.sum_eq_zero (s := {t ∈ Finset.Icc 1 T | t ∉ s}) (fun t ht => by simp [(Finset.mem_filter.mp ht).2]), add_zero]
    exact Finset.sum_congr rfl (fun t ht => by simp only [if_pos ht]; rfl)
  · intro t; split_ifs
    · exact measurableSet_le measurable_const hP.2.1
    · exact MeasurableSet.empty

end SwitchbackFLD.Accounting
open SwitchbackFLD.Accounting

theorem solution (S q : Fin 2 → ℝ) (d V : ℝ) (P : Population)
    (hP : IsModel V P) (hm : SalesMeasurable S q d P) (T : ℕ) (ι : ℕ → Fin 2)
    (lo hi r : ℝ) (hr : 0 < r) (hgap : lo + r ≤ hi - r)
    (policy : ∀ t, 1 ≤ t → ∀ ω, let z := if ι (t-1) = 0 then hi else lo
      (z+r ≤ P.val ω → BuysAt S q d P ι ω t) ∧
      (BuysAt S q d P ι ω t → z-r ≤ P.val ω)) :
    let I := Finset.Icc 1 T
    let H := I.filter (fun t => ι (t-1) = 0)
    let L := I.filter (fun t => ∃ u ∈ Finset.Icc t T, ι (u-1) ≠ 0)
    (∑ t ∈ H, staticDemand P t (hi+r)) ≤ (∑ t ∈ H, totalSales S q d P ι t) ∧
    (∑ t ∈ H, totalSales S q d P ι t) ≤ (∑ t ∈ H, staticDemand P t (hi-r)) ∧
    (∑ t ∈ L, staticDemand P t (lo+r)) ≤ (∑ t ∈ I, totalSales S q d P ι t) ∧
    (∑ t ∈ I, totalSales S q d P ι t) ≤ (∑ t ∈ I, staticDemand P t (lo-r)) := by
  classical
  intro I H L
  let C (s : Finset ℕ) := ⋃ t ∈ s, {ω | FirstBuyAt S q d P ι ω t}
  let D (s : Finset ℕ) (z : ℝ) := arrivals P T (fun t => if t ∈ s then {ω | z ≤ P.val ω} else ∅)
  have dm (s : Finset ℕ) (hs : s ⊆ I) (z) (ω : P.Ω) : ω ∈ D s z ↔ P.arr ω ∈ s ∧ z ≤ P.val ω := by
    rw [show D s z = _ from rfl, mem_arrivals]
    by_cases h : P.arr ω ∈ s
    · have hh : P.arr ω ∈ Finset.Icc 1 T := hs h
      simp [h,hh, Finset.mem_Icc.mp hh]
    · simp [h]
  have cf (s : Finset ℕ) (hs : s ⊆ I) : P.μ (C s) ≠ ⊤ := by
    apply measure_ne_top_of_subset _ (arrival_finite P hP T (fun _ => Set.univ))
    intro ω h
    obtain ⟨t,ht,hb⟩ := Set.mem_iUnion₂.mp h
    exact (mem_arrivals ..).mpr ⟨Finset.mem_Icc.mpr ⟨hP.2.2.2.2.1 ω,hb.1.trans (Finset.mem_Icc.mp (hs ht)).2⟩,Set.mem_univ _⟩
  have hH : H ⊆ I := Finset.filter_subset ..
  have hL : L ⊆ I := Finset.filter_subset ..
  have hI : I ⊆ I := fun _ ht => ht
  rw [← cohort_sum P V hP T H hH, ← cohort_sum P V hP T H hH, ← cohort_sum P V hP T L hL, ← cohort_sum P V hP T I hI,
      ← purchase_mass S q d V P hP hm ι T H hH, ← purchase_mass S q d V P hP hm ι T I hI]
  refine ⟨measureReal_mono ?_ (cf H hH),measureReal_mono ?_ (arrival_finite P hP T _),measureReal_mono ?_ (cf I hI),measureReal_mono ?_ (arrival_finite P hP T _)⟩
  · intro ω h
    obtain ⟨hm,hv⟩ := (dm H hH _ _).mp h
    have ⟨hm',ih⟩ := Finset.mem_filter.mp hm
    have hb := (policy _ (Finset.mem_Icc.mp hm').1 ω).1
    exact Set.mem_iUnion₂.mpr ⟨P.arr ω,hm,le_rfl,hb (by simpa [ih] using hv),fun τ hτ ht => False.elim (by omega)⟩
  · intro ω h
    obtain ⟨t,ht,hb⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨ht',ii⟩ := Finset.mem_filter.mp ht
    have ha : P.arr ω ∈ I := Finset.mem_Icc.mpr ⟨hP.2.2.2.2.1 ω,hb.1.trans (Finset.mem_Icc.mp ht').2⟩
    have hv := (policy t (Finset.mem_Icc.mp ht').1 ω).2 hb.2.1
    rw [if_pos ii] at hv
    refine (dm H hH _ _).mpr ⟨Finset.mem_filter.mpr ⟨ha,?_⟩,hv⟩
    by_contra ih
    have ne : P.arr ω ≠ t := fun he => ih (he ▸ ii)
    have hba := (policy (P.arr ω) (hP.2.2.2.2.1 ω) ω).1
    exact hb.2.2 _ le_rfl (lt_of_le_of_ne hb.1 ne) (hba (by simpa [ih] using hgap.trans hv))
  · intro ω h
    obtain ⟨hm,hv⟩ := (dm L hL _ _).mp h
    obtain ⟨_,u,hu,iu⟩ := Finset.mem_filter.mp hm
    obtain ⟨ha,ht⟩ := Finset.mem_Icc.mp hu
    have hba := (policy u ((hP.2.2.2.2.1 ω).trans ha) ω).1
    obtain ⟨t,htu,hb⟩ := bought_by S q d P ι ω ha (hba (by simpa [iu] using hv))
    exact Set.mem_iUnion₂.mpr ⟨t,Finset.mem_Icc.mpr ⟨(hP.2.2.2.2.1 ω).trans hb.1,htu.trans ht⟩,hb⟩
  · intro ω h
    obtain ⟨t,ht,hb⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨ht1,ht2⟩ := Finset.mem_Icc.mp ht
    refine (dm I hI _ _).mpr ⟨Finset.mem_Icc.mpr ⟨hP.2.2.2.2.1 ω,hb.1.trans ht2⟩,?_⟩
    have hv := (policy t ht1 ω).2 hb.2.1
    split_ifs at hv <;> linarith
