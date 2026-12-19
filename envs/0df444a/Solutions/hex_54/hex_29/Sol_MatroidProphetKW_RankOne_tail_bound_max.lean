-- Prove2me | solution 1 for MatroidProphetKW.RankOne.tail_bound_max
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-18T18:23:44.725781+00:00
-- url     : https://prove2.me/submissions/0351955d-302e-4838-a3d2-84b44c204525

import Definitions.hex_c6.hex_21.Def_MatroidProphetKW_RankOne_Setting

open MeasureTheory ProbabilityTheory Set
open MatroidProphetKW.RankOne
open scoped BigOperators

theorem checked_tail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} [NeZero n] (X : Fin n → Ω → ℝ)
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (x : ℝ) (hx : thr P X < x) :
    (1 - stopProb P X) * ∑ i, P.real {ω | x < X i ω} ≤ P.real {ω | x < reward P X ω} := by
  classical
  let T := thr P X
  let L (i : Fin n) := (Finset.univ : Finset (Fin n)).filter fun j => j < i
  let R (i : Fin n) : Set Ω := ⋂ j ∈ L i, X j ⁻¹' Iio T
  let H (i : Fin n) : Set Ω := X i ⁻¹' Ioi x
  let E (i : Fin n) := H i ∩ R i
  have hR (i : Fin n) (ω : Ω) : ω ∈ R i ↔ ∀ j : Fin n, j < i → X j ω < T := by
    simp [R,L]
  have hE (i : Fin n) (ω : Ω) : ω ∈ E i ↔ x < X i ω ∧ ∀ j : Fin n, j < i → X j ω < T := by
    simp [E,H,hR]
  have hNo : {ω | T ≤ maxX X ω}ᶜ = ⋂ j : Fin n, X j ⁻¹' Iio T := by
    ext ω
    simp [maxX,Finset.sup'_lt_iff,not_le]
  have hmeNo : MeasurableSet ({ω | T ≤ maxX X ω}ᶜ : Set Ω) := by
    rw [hNo]
    exact MeasurableSet.iInter fun j => (hmeas j) measurableSet_Iio
  have hlow (i : Fin n) : 1 - stopProb P X ≤ P.real (R i) := by
    have hsub : {ω | T ≤ maxX X ω}ᶜ ⊆ R i := by
      rw [hNo]
      intro ω hw
      exact (hR i ω).2 fun j hj => mem_iInter.mp hw j
    have hr := measureReal_mono (μ:=P) hsub
    have hmeBase : MeasurableSet {ω | T ≤ maxX X ω} := by simpa using hmeNo.compl
    rw [measureReal_compl hmeBase] at hr
    simpa [stopProb,T] using hr
  have him (i : Fin n) : i ∉ L i := by simp [L]
  have hmul (i : Fin n) : P.real (E i) = P.real (H i) * P.real (R i) := by
    let A : Fin n → Set ℝ := fun j => if j=i then Ioi x else Iio T
    have hA (j : Fin n) : MeasurableSet (A j) := by
      by_cases hj : j=i <;> simp [A,hj,measurableSet_Ioi,measurableSet_Iio]
    have hEq : (⋂ j ∈ insert i (L i), X j ⁻¹' A j) = E i := by
      ext ω
      rw [hE i ω]
      constructor
      · intro hw
        have hh := mem_iInter.mp hw i
        have hxi := mem_iInter.mp hh (Finset.mem_insert_self i _)
        refine ⟨by simpa [A] using hxi,?_⟩
        intro j hj
        have hjL : j ∈ L i := by simp [L,hj]
        have h := mem_iInter.mp (mem_iInter.mp hw j) (Finset.mem_insert_of_mem hjL)
        simpa [A,ne_of_lt hj] using h
      · rintro ⟨hi,hh⟩
        refine mem_iInter.mpr fun j => mem_iInter.mpr fun hj => ?_
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa [A] using hi
        · have hji : j < i := by simpa [L] using hj
          simpa [A,ne_of_lt hji] using hh j hji
    have e₁ := hindep.measure_inter_preimage_eq_mul (insert i (L i))
      (sets:=A) (fun j _ => hA j)
    have e₂ := hindep.measure_inter_preimage_eq_mul (L i)
      (sets:=fun _ => Iio T) (fun j _ => measurableSet_Iio)
    rw [hEq,Finset.prod_insert (him i)] at e₁
    simp only [A,if_pos rfl] at e₁
    have heq : (∏ j ∈ L i, P (X j ⁻¹' A j)) = ∏ j ∈ L i, P (X j ⁻¹' Iio T) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j < i := by simpa [L] using hj
      simp [A,ne_of_lt hji]
    rw [heq,← e₂] at e₁
    simpa [measureReal_def,H,R,ENNReal.toReal_mul] using congrArg ENNReal.toReal e₁
  have hPair : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    obtain ⟨hi₁,hi₂⟩ := (hE i ω).1 hi
    obtain ⟨hj₁,hj₂⟩ := (hE j ω).1 hj
    rcases lt_or_gt_of_ne hij with hh | hh
    · exact (not_lt_of_ge ((show T < x from hx).le.trans hi₁.le)) (hj₂ i hh)
    · exact (not_lt_of_ge ((show T < x from hx).le.trans hj₁.le)) (hi₂ j hh)
  have hmE (i : Fin n) : MeasurableSet (E i) :=
    ((hmeas i) measurableSet_Ioi).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => (hmeas j) measurableSet_Iio)
  have hsubset : (⋃ i, E i) ⊆ {ω | x < reward P X ω} := by
    intro ω hw
    obtain ⟨i,hi⟩ := mem_iUnion.mp hw
    obtain ⟨hix,hip⟩ := (hE i ω).1 hi
    let F := (Finset.univ : Finset (Fin n)).filter fun j => T ≤ X j ω
    have hiF : i ∈ F := by simp [F,(show T < x from hx).le.trans hix.le]
    have hF : F.Nonempty := ⟨i,hiF⟩
    have hie : F.min' hF = i := by
      apply le_antisymm (Finset.min'_le F i hiF)
      by_contra! hn
      have hm := Finset.min'_mem F hF
      have hval : T ≤ X (F.min' hF) ω := (Finset.mem_filter.mp hm).2
      exact (not_lt_of_ge hval) (hip _ hn)
    change x < reward P X ω
    unfold reward thresholdReward
    change x < if h : F.Nonempty then X (F.min' h) ω else 0
    rw [dif_pos hF,hie]
    exact hix
  calc
    (1 - stopProb P X) * ∑ i, P.real {ω | x < X i ω} =
        ∑ i, (1 - stopProb P X) * P.real (H i) := by rw [Finset.mul_sum]; rfl
    _ ≤ ∑ i, P.real (E i) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [hmul,mul_comm (P.real (H i))]
      exact mul_le_mul_of_nonneg_right (hlow i) measureReal_nonneg
    _ = P.real (⋃ i, E i) := (measureReal_iUnion_fintype hPair hmE).symm
    _ ≤ P.real {ω | x < reward P X ω} := measureReal_mono hsubset

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} [NeZero n] (X : Fin n → Ω → ℝ)
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hnonneg : ∀ i ω, 0 ≤ X i ω) (hint : Integrable (maxX X) P)
    (x : ℝ) (hx : thr P X < x) :
    (1 - stopProb P X) * P.real {ω | x < maxX X ω} ≤ P.real {ω | x < reward P X ω} := by
  have hs : {ω | x < maxX X ω} ⊆ ⋃ i, {ω | x < X i ω} := by
    intro ω hw
    by_contra hn
    have hh (i : Fin n) : X i ω ≤ x := by
      by_contra! h
      exact hn (mem_iUnion.mpr ⟨i,h⟩)
    have hle : maxX X ω ≤ x := by
      exact (Finset.sup'_le_iff _ _).2 (fun i hi => hh i)
    exact (not_lt_of_ge hle) hw
  have hp : 0 ≤ 1 - stopProb P X := sub_nonneg.mpr measureReal_le_one
  have hu := (measureReal_mono (μ:=P) hs).trans (measureReal_iUnion_fintype_le (μ:=P)
    (fun i : Fin n => {ω | x < X i ω}))
  exact (mul_le_mul_of_nonneg_left hu hp).trans (checked_tail P X hmeas hindep x hx)
