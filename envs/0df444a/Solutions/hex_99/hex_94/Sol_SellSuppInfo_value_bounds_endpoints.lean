-- Prove2me | solution 1 for SellSuppInfo.value_bounds_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:06:33.162896+00:00
-- url     : https://prove2.me/submissions/96e93d33-514a-42ba-ab52-babcd14c376b

import Definitions.hex_38.hex_55.Def_SellSuppInfo_TwoType
open SellSuppInfo MeasureTheory
open scoped BigOperators
variable {Ω A : Type*} [Fintype Ω] [Fintype A]
private theorem sum_inter (π : Signal Ω) (s : Set (Ω × unitInterval))
    (hs : SectionsMeasurable s) (ω : Ω) :
    ∑ p ∈ π.msgs, condProb (s ∩ p) ω = condProb s ω := by
  let f := fun p : Set (Ω × unitInterval) => sec (s ∩ p) ω
  have dis : (π.msgs : Set _).PairwiseDisjoint f := by
    intro p hp q hq hn
    exact Set.disjoint_left.mpr fun x hx hy =>
      Set.disjoint_left.mp (π.isPartition.2.1 hp hq hn) hx.2 hy.2
  have eqn : ⋃ p ∈ π.msgs, f p = sec s ω := by
    ext x
    have hall := Set.eq_univ_iff_forall.mp π.isPartition.2.2 (ω,x)
    simp only [Set.mem_iUnion,exists_prop] at hall ⊢
    obtain ⟨p,hp,hx⟩ := hall
    exact ⟨fun ⟨_,_,h⟩ => h.1,fun h => ⟨p,hp,h,hx⟩⟩
  change (∑ p ∈ π.msgs, volume.real (f p)) = volume.real (sec s ω)
  rw [← eqn,measureReal_biUnion_finset dis (fun p hp => (hs ω).inter ((π.isPartition.1 p hp).2 ω))]

private theorem total (π : Signal Ω) (ω : Ω) : ∑ p ∈ π.msgs, condProb p ω = 1 := by
  have h := sum_inter π Set.univ (fun _ => MeasurableSet.univ) ω
  simpa [condProb,sec] using h

private theorem best_le (D : DecisionProblem Ω A) (ω : Ω) (b : A) :
    D.u b ω ≤ D.u (D.aStar ω) ω := by
  by_cases h : b = D.aStar ω
  · rw [h]
  · exact (D.aStar_unique _ _ h).le

private theorem cell_value (D : DecisionProblem Ω A) (s : Set (Ω × unitInterval))
    (b : A) (h : ∀ x ∈ s, D.aStar x.1 = b) :
    msgValue D s = ∑ ω, D.μ0 ω * condProb s ω * D.u (D.aStar ω) ω := by
  haveI : Nonempty A := ⟨b⟩
  apply le_antisymm
  · apply ciSup_le
    intro c
    exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (best_le D _ _)
      (mul_nonneg (D.μ0_pos _).le ENNReal.toReal_nonneg)
  · apply le_trans _ (le_ciSup (Set.finite_range (payoffAt D s)).bddAbove b)
    apply Finset.sum_le_sum
    intro ω _
    by_cases he : (sec s ω).Nonempty
    · obtain ⟨x,hx⟩ := he
      rw [h (ω,x) hx]
    · rw [condProb,Set.not_nonempty_iff_eq_empty.mp he]
      simp

private theorem lower (D : DecisionProblem Ω A) [Nonempty A] (σ π : Signal Ω) :
    U D π ≤ Ujoin D σ π := by
  unfold U Ujoin
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro s hs
  apply ciSup_le
  intro b
  calc
    payoffAt D s b = ∑ p ∈ σ.msgs, payoffAt D (p ∩ s) b := by
      unfold payoffAt
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ω _
      rw [← Finset.sum_mul,← Finset.mul_sum]
      simp_rw [Set.inter_comm _ s,sum_inter σ s (π.isPartition.1 s hs).2]
    _ ≤ _ := Finset.sum_le_sum fun p _ => le_ciSup (Set.finite_range (payoffAt D (p ∩ s))).bddAbove b

private theorem top_sum (D : DecisionProblem Ω A) (σ π : Signal Ω) :
    (∑ p ∈ σ.msgs, ∑ s ∈ π.msgs, ∑ ω, D.μ0 ω * condProb (p ∩ s) ω * D.u (D.aStar ω) ω) = Ubar D := by
  calc
    _ = ∑ p ∈ σ.msgs, ∑ ω, D.μ0 ω * condProb p ω * D.u (D.aStar ω) ω := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ω _
      rw [← Finset.sum_mul,← Finset.mul_sum,sum_inter π p (σ.isPartition.1 p hp).2]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ω _
      rw [← Finset.sum_mul,← Finset.mul_sum,total,mul_one]

theorem solution (D : DecisionProblem Ω A) (πL πH : Signal Ω) :
    (∀ σ π : Signal Ω, V D σ π ∈ Set.Icc 0 (Vbar D π)) ∧
    (0,0) ∈ valueSet D πL πH ∧ (Vbar D πL,Vbar D πH) ∈ valueSet D πL πH := by
  classical
  haveI : Nonempty Ω := by
    by_contra! he
    have h := D.μ0_sum
    simp at h
  haveI : Nonempty A := Nonempty.map D.aStar inferInstance
  constructor
  · intro σ π
    have hupper : Ujoin D σ π ≤ Ubar D := by
      rw [← top_sum D σ π]
      apply Finset.sum_le_sum
      intro p _
      apply Finset.sum_le_sum
      intro s _
      apply ciSup_le
      intro b
      exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (best_le D _ _)
        (mul_nonneg (D.μ0_pos _).le ENNReal.toReal_nonneg)
    exact ⟨sub_nonneg.mpr (lower D σ π),sub_le_sub_right hupper _⟩
  constructor
  · let σ : Signal Ω := ⟨{Set.univ}, by
      refine ⟨?_,?_,?_⟩
      · simp only [Finset.mem_singleton, forall_eq]
        exact ⟨Set.univ_nonempty,fun ω => MeasurableSet.univ⟩
      · simp
      · simp⟩
    exact ⟨σ,by simp [σ,V,Ujoin,U]⟩
  · let c := fun ω : Ω => {p : Ω × unitInterval | p.1 = ω}
    let P := Finset.univ.image c
    have cells {p} (hp : p ∈ P) : ∃ ω, p = c ω := by
      obtain ⟨ω,_,rfl⟩ := Finset.mem_image.mp hp
      exact ⟨ω,rfl⟩
    let σ : Signal Ω := ⟨P,by
      refine ⟨?_,?_,?_⟩
      · intro p hp
        obtain ⟨ω,rfl⟩ := cells hp
        exact ⟨⟨(ω,0),rfl⟩,fun w => by by_cases h : w = ω <;> simp [sec,c,h]⟩
      · intro p hp q hq hn
        obtain ⟨w,rfl⟩ := cells hp
        obtain ⟨v,rfl⟩ := cells hq
        exact Set.disjoint_left.mpr fun x hx hy => hn (congrArg c (hx.symm.trans hy))
      · apply Set.eq_univ_of_forall
        intro x
        exact Set.mem_iUnion₂.mpr ⟨c x.1,Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,rfl⟩⟩
    have full (π : Signal Ω) : V D σ π = Vbar D π := by
      unfold V Vbar
      rw [← top_sum D σ π]
      congr 1
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨w,rfl⟩ := cells hp
      apply Finset.sum_congr rfl
      intro s _
      exact cell_value D _ (D.aStar w) fun x hx => congrArg D.aStar hx.1
    exact ⟨σ,by rw [full,full]⟩
