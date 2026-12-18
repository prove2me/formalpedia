-- Prove2me | solution 1 for SellSuppInfo.confirm_or_correct_value_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:00:17.248589+00:00
-- url     : https://prove2.me/submissions/50b9024e-0663-4ff5-97ca-b353cad20c4c

import Definitions.hex_a4.hex_dc.Def_SellSuppInfo_ConfirmOrCorrect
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

private theorem same_msg (π : Signal Ω) {p q : Set (Ω × unitInterval)}
    (hp : p ∈ π.msgs) (hq : q ∈ π.msgs) {x} (hx : x ∈ p) (hy : x ∈ q) : p = q := by
  by_contra hn
  exact Set.disjoint_left.mp (π.isPartition.2.1 hp hq hn) hx hy

private noncomputable def mass (D : DecisionProblem Ω A) (s : Set (Ω × unitInterval)) (u : Ω → ℝ) :=
  ∑ ω, D.μ0 ω * condProb s ω * u ω

private theorem split_mass (D : DecisionProblem Ω A) (s : Set (Ω × unitInterval))
    (hs : SectionsMeasurable s) (π : Signal Ω) (u : Ω → ℝ) :
    ∑ t ∈ π.msgs, mass D (s ∩ t) u = mass D s u := by
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [← Finset.sum_mul,← Finset.mul_sum,sum_inter π s hs]

private theorem split_full (D : DecisionProblem Ω A) (π : Signal Ω) :
    ∑ s ∈ π.msgs, mass D s (fun ω => D.u (D.aStar ω) ω) = Ubar D := by
  unfold mass Ubar
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [← Finset.sum_mul,← Finset.mul_sum,total,mul_one]

private theorem selected (D : DecisionProblem Ω A) (a : Set (Ω × unitInterval) → A)
    (ha : IsInterimSelection D a) (s) : msgValue D s = payoffAt D s (a s) := by
  haveI : Nonempty A := ⟨a s⟩
  exact le_antisymm (ciSup_le (ha s)) (le_ciSup (Set.finite_range _).bddAbove _)

theorem solution (D : DecisionProblem Ω A) (hmatch : MatchingUtility D)
    (a : Set (Ω × unitInterval) → A) (ha : IsInterimSelection D a)
    (π σ τ : Signal Ω) (hc : IsConfirmOrCorrect D a π σ) :
    V D σ τ ≤ Ubar D - U D π := by
  classical
  haveI : Nonempty A := ⟨a Set.univ⟩
  obtain ⟨P,hP,_,hm⟩ := hc
  let R := Revent D a π
  let bot := fun ω => ⨅ b : A, D.u b ω
  let g := fun (p : Set (Ω × unitInterval)) ω =>
    if p = R then 0 else D.u (D.aStar ω) ω - bot ω
  have bound (p s) (b : A) (h : p = R → b = a (p ∩ s)) :
      msgValue D (p ∩ s) - payoffAt D (p ∩ s) b ≤ mass D (p ∩ s) (g p) := by
    rw [selected D a ha]
    unfold payoffAt mass
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro ω _
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (D.μ0_pos _).le ENNReal.toReal_nonneg)
    by_cases hp : p = R
    · simp [g,hp,h hp]
    · simp only [g,if_neg hp]
      exact sub_le_sub (best_le D _ _) (ciInf_le (Set.finite_range _).bddBelow b)
  have other (s) (hs : s ∈ τ.msgs) :
      (∑ p ∈ σ.msgs, msgValue D (p ∩ s)) - msgValue D s ≤
      ∑ p ∈ σ.msgs, mass D (p ∩ s) (g p) := by
    let b := a (R ∩ s)
    have hbase : ∑ p ∈ σ.msgs, payoffAt D (p ∩ s) b ≤ msgValue D s := by
      calc
        _ = mass D s (D.u b) := by
          simpa only [Set.inter_comm, mass,payoffAt] using split_mass D s (τ.isPartition.1 s hs).2 σ (D.u b)
        _ ≤ _ := le_ciSup (Set.finite_range (payoffAt D s)).bddAbove b
    exact (sub_le_sub_left hbase _).trans (by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun p _ => bound p s b (fun e => by rw [e]))
  have cross : V D σ τ ≤ ∑ p ∈ σ.msgs, mass D p (g p) := by
    unfold V Ujoin U
    rw [Finset.sum_comm,← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ s ∈ τ.msgs, ∑ p ∈ σ.msgs, mass D (p ∩ s) (g p) := Finset.sum_le_sum other
      _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p hp => split_mass D p (σ.isPartition.1 p hp).2 τ (g p)
  apply cross.trans_eq
  have loss (p) (hp : p ∈ σ.msgs) (s) (hs : s ∈ π.msgs) :
      mass D (p ∩ s) (g p) =
      mass D (p ∩ s) (fun ω => D.u (D.aStar ω) ω) - payoffAt D (p ∩ s) (a s) := by
    unfold mass payoffAt
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    rw [← mul_sub]
    by_cases he : (sec (p ∩ s) ω).Nonempty
    · obtain ⟨x,hx⟩ := he
      change (ω,x) ∈ p ∩ s at hx
      congr 1
      by_cases h : p = R
      · obtain ⟨t,ht,hxt,ha'⟩ := (show (ω,x) ∈ R from h ▸ hx.1)
        rw [same_msg π ht hs hxt hx.2] at ha'
        simp [g,h,ha']
      · have hmem : p ∈ (σ.msgs : Set _) := hp
        rw [hm] at hmem
        have hpart := hmem.1.resolve_left h
        have hw : (ω,x) ∈ Wevent D a π := hP.2.2 ▸ Set.mem_iUnion₂.mpr ⟨p,hpart,hx.1⟩
        have hne : a s ≠ D.aStar ω := fun e => hw ⟨s,hs,hx.2,e⟩
        have heq : bot ω = D.u (a s) ω := by
          apply le_antisymm (ciInf_le (Set.finite_range _).bddBelow _)
          apply le_ciInf
          intro c
          by_cases hc : c = D.aStar ω
          · rw [hc]; exact best_le D _ _
          · exact (hmatch ω _ _ hne hc).le
        simp [g,h,heq]
    · simp [condProb,Set.not_nonempty_iff_eq_empty.mp he]
  calc
    _ = ∑ p ∈ σ.msgs, ∑ s ∈ π.msgs, mass D (p ∩ s) (g p) :=
      Finset.sum_congr rfl fun p hp => (split_mass D p (σ.isPartition.1 p hp).2 π _).symm
    _ = ∑ s ∈ π.msgs, (mass D s (fun ω => D.u (D.aStar ω) ω) - msgValue D s) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s hs
      simp_rw [Finset.sum_congr rfl (fun p hp => loss p hp s hs),Finset.sum_sub_distrib]
      rw [selected D a ha]
      change _ - (∑ p ∈ σ.msgs, mass D (p ∩ s) (D.u (a s))) = _ - mass D s (D.u (a s))
      simp_rw [Set.inter_comm _ s,split_mass D s (π.isPartition.1 s hs).2]
    _ = Ubar D - U D π := by rw [Finset.sum_sub_distrib,split_full]; rfl
