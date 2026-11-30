-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.compoundPoissonDriverHasSourceRepresentation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:39:45.932994+00:00
-- url     : https://prove2.me/submissions/1447061c-0b53-4ba2-a931-d143d4e38fe5

import Theorems.hex_70.hex_d3.Thm_Kyprianou_Ch06_WorkerA_driverCountIncrementsIndependent
import Theorems.hex_5d.hex_29.Thm_levy_foundations_compoundPoissonJumpCountLaw
import Theorems.hex_19.hex_96.Thm_Kyprianou_Ch01_riskSurplus_increment_stationary
import Theorems.hex_46.hex_c7.Thm_AvramDividend_Classical_avram_a06_compound_jumpCount_measurable_public
import Theorems.hex_54.hex_be.Thm_levy_foundations_compoundDriverArrivalStrictMono
import Theorems.hex_9a.hex_47.Thm_levy_foundations_compoundDriverArrivalDiverges
import Theorems.hex_64.hex_a7.Thm_levy_foundations_jumpCountLtIff
import Theorems.hex_66.hex_6d.Thm_levy_foundations_iIndepFun_setRestrict_pairwiseDisjoint
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The count vector is independent of the entire mark sequence. -/
theorem cp_count_mark_indep {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (r : NNReal) (F : Measure Real) (tau Y : Nat → Omega → Real)
    (hd : LevyFoundations.IsCompoundPoissonDriver tau Y r F P)
    (n : Nat) (t : Fin n → NNReal) :
    IndepFun (fun w i => LevyFoundations.jumpCount
      (fun j => LevyFoundations.arrival tau j w) (t i : Real))
      (fun w j => Y j w) P := by
  let blk : Bool → Set (Nat ⊕ Nat) := fun b =>
    if b then Set.range Sum.inl else Set.range Sum.inr
  have hall : ∀ i : Nat ⊕ Nat, Measurable (Sum.elim tau Y i) := by
    rintro (i|i)
    · exact hd.measurable_interarrival i
    · exact hd.measurable_mark i
  have hS : Pairwise (Function.onFun Disjoint blk) := by
    intro i j hij
    cases i <;> cases j
    · exact absurd rfl hij
    · refine Set.disjoint_left.2 ?_
      rintro x ⟨a,rfl⟩ ⟨c,hc⟩
      cases hc
    · refine Set.disjoint_left.2 ?_
      rintro x ⟨a,rfl⟩ ⟨c,hc⟩
      cases hc
    · exact absurd rfl hij
  have hgroup := levy_foundations_iIndepFun_setRestrict_pairwiseDisjoint hall hd.indep hS
  have hTT := hgroup.indepFun (by decide : true ≠ false)
  have hGτm : Measurable (fun (x : ↥(blk true) → Real) (i : Nat) =>
      x ⟨Sum.inl i, (show Sum.inl i ∈ blk true from ⟨i,rfl⟩)⟩) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hGYm : Measurable (fun (x : ↥(blk false) → Real) (i : Nat) =>
      x ⟨Sum.inr i, (show Sum.inr i ∈ blk false from ⟨i,rfl⟩)⟩) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hTY : IndepFun (fun w i => tau i w) (fun w i => Y i w) P :=
    hTT.comp hGτm hGYm
  have hj : Measurable (fun x : Nat → Real => fun i : Fin n =>
      LevyFoundations.jumpCount (fun j => LevyFoundations.arrival (fun k y => y k) j x)
        (t i : Real)) := by
    refine measurable_pi_iff.2 ?_
    intro i
    exact AvramDividend.Classical.avram_a06_compound_jumpCount_measurable_public
      (fun j (x : Nat → Real) => x j) (fun j => measurable_pi_apply j) (t i : Real)
  exact hTY.comp hj measurable_id

/-- Counts have stationary increments by using the same driver with unit marks. -/
theorem cp_count_stationary {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (r : NNReal) (F : Measure Real) [IsProbabilityMeasure F]
    (tau Y : Nat → Omega → Real)
    (hr : 0 < r) (hd : LevyFoundations.IsCompoundPoissonDriver tau Y r F P)
    (s t : NNReal) (k : Nat) :
    P {w | LevyFoundations.jumpCount (fun j => LevyFoundations.arrival tau j w) (s+t : Real) -
      LevyFoundations.jumpCount (fun j => LevyFoundations.arrival tau j w) (s : Real) = k} =
        poissonMeasure (r*t) {k} := by
  let N (u : NNReal) (w : Omega) :=
    LevyFoundations.jumpCount (fun j => LevyFoundations.arrival tau j w) (u : Real)
  have hN (u : NNReal) : Measurable (N u) :=
    AvramDividend.Classical.avram_a06_compound_jumpCount_measurable_public
      tau hd.measurable_interarrival (u : Real)
  let C : Nat → Omega → Real := fun _ _ => 1
  have hdC : ProbabilityTheory.IsCompoundPoissonDriver tau C r (Measure.dirac 1) P := by
    refine ⟨hd.measurable_interarrival, fun _ => measurable_const,?_,hd.law_interarrival,?_⟩
    · have h := hd.indep.comp (fun i (x : Real) => Sum.elim (fun _ => x) (fun _ => 1) i)
        (fun i => by cases i <;> simp <;> fun_prop)
      convert h using 1
      funext i w
      cases i <;> rfl
    · intro j
      exact ⟨measurable_const.aemeasurable, by simp [C,Measure.map_const]⟩
  have hcount (u : NNReal) (w : Omega) :
      Kyprianou.Ch01.riskSurplus tau C 0 0 u w = -(N u w : Real) := by
    simp [Kyprianou.Ch01.riskSurplus,Kyprianou.Ch01.aggregateClaims,
      ProbabilityTheory.compoundPoisson,ProbabilityTheory.piecewisePath,N,C]
    rfl
  have hstat := Kyprianou.Ch01.riskSurplus_increment_stationary P tau C r hr
    (Measure.dirac 1) hdC 0 s (s+t) (le_add_of_nonneg_right bot_le)
  rw [show s+t-s=t by simp] at hstat
  have hmono : ∀ᵐ w ∂P, Monotone (fun u : NNReal => N u w) := by
    filter_upwards [levy_foundations_compoundDriverArrivalStrictMono hd hr,
      levy_foundations_compoundDriverArrivalDiverges hd hr] with w hw htop
    intro a b hab
    by_contra! h
    have h1 := (levy_foundations_jumpCountLtIff _ hw htop (N b w) (a : Real)).mp h
    exact lt_irrefl _ ((levy_foundations_jumpCountLtIff _ hw htop (N b w) (b : Real)).mpr
      (h1.trans (by exact_mod_cast hab)))
  have hleft : (fun w => Kyprianou.Ch01.riskSurplus tau C 0 0 (s+t) w -
      Kyprianou.Ch01.riskSurplus tau C 0 0 s w) =ᵐ[P]
        (fun w => -((N (s+t) w - N s w : Nat) : Real)) := by
    filter_upwards [hmono] with w hw
    rw [hcount,hcount,Nat.cast_sub (hw (le_add_of_nonneg_right bot_le))]
    ring
  rw [Measure.map_congr hleft,
    show Kyprianou.Ch01.riskSurplus tau C 0 0 t =
        (fun w => -(N t w : Real)) from funext (hcount t)] at hstat
  have hm₁ : Measurable (fun w => -((N (s+t) w - N s w : Nat) : Real)) := by fun_prop
  have hm₂ : Measurable (fun w => -(N t w : Real)) := by fun_prop
  have h := congrArg (fun m : Measure Real => m {-(k : Real)}) hstat
  rw [Measure.map_apply hm₁ (measurableSet_singleton _),
    Measure.map_apply hm₂ (measurableSet_singleton _)] at h
  have h1 : (fun w => -((N (s+t) w - N s w : Nat) : Real)) ⁻¹' {-(k : Real)} =
      {w | N (s+t) w - N s w = k} := by ext w; simp
  have h2 : (fun w => -(N t w : Real)) ⁻¹' {-(k : Real)} =
      {w | N t w = k} := by ext w; simp
  rw [h1,h2] at h
  change P {w | N (s+t) w - N s w = k} = _
  rw [h]
  have hl := levy_foundations_compoundPoissonJumpCountLaw hd hr t
  have hl' := congrArg (fun m : Measure Nat => m {k}) hl
  rw [Measure.map_apply (hN t) (measurableSet_singleton k)] at hl'
  exact hl'

/-- Every genuine positive-rate driver satisfies the complete source compound Poisson predicate. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (r : NNReal) (F : Measure Real) [IsProbabilityMeasure F]
    (tau Y : Nat → Omega → Real)
    (hr : 0 < r) (hd : LevyFoundations.IsCompoundPoissonDriver tau Y r F P) :
    IsCompoundPoissonProcess P (fun t w => LevyFoundations.compoundPoisson 0 tau Y (t : Real) w) := by
  let N (t : NNReal) (w : Omega) :=
    LevyFoundations.jumpCount (fun j => LevyFoundations.arrival tau j w) (t : Real)
  have hN (t : NNReal) : Measurable (N t) :=
    AvramDividend.Classical.avram_a06_compound_jumpCount_measurable_public
      tau hd.measurable_interarrival (t : Real)
  right
  refine ⟨r,N,Y,hr,hN,hd.measurable_mark,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t k
    have h := congrArg (fun m : Measure Nat => m {k})
      (levy_foundations_compoundPoissonJumpCountLaw hd hr t)
    rw [Measure.map_apply (hN t) (measurableSet_singleton k)] at h
    exact h
  · exact Eventually.of_forall (fun w t => by simp [LevyFoundations.compoundPoisson,
      LevyFoundations.piecewisePath,N])
  · intro i j
    rw [(hd.law_mark i).map_eq,(hd.law_mark j).map_eq]
  · intro n A hA
    have hI : iIndepFun Y P := hd.indep.precomp (g := Sum.inr) Sum.inr_injective
    have hf : iIndepFun (fun i : Fin n => Y i.val) P := hI.precomp Fin.val_injective
    have hh := hf.measure_inter_preimage_eq_mul Finset.univ (sets := A) (fun i _ => hA i)
    have he : (⋂ i ∈ (Finset.univ : Finset (Fin n)), Y i.val ⁻¹' A i) =
        {w | ∀ i : Fin n, Y i.val w ∈ A i} := by
      ext w
      simp only [mem_iInter,Finset.mem_univ,true_implies,mem_preimage,mem_ofPred_eq]
    rw [he] at hh
    exact hh
  · exact cp_count_stationary P r F tau Y hr hd
  · intro n times ht A hA
    have hi := WorkerA.driverCountIncrementsIndependent P tau Y r hr F hd n times ht.monotone
    have hh := hi.measure_inter_preimage_eq_mul Finset.univ (sets := A) (fun i _ => hA i)
    have he : (⋂ i ∈ (Finset.univ : Finset (Fin n)),
        (fun w => N (times i.succ) w - N (times i.castSucc) w) ⁻¹' A i) =
        {w | ∀ i : Fin n, N (times i.succ) w - N (times i.castSucc) w ∈ A i} := by
      ext w
      simp only [mem_iInter,Finset.mem_univ,true_implies,mem_preimage,mem_ofPred_eq]
    rw [he] at hh
    exact hh
  · intro k m times counts A hA
    let U : Set (Fin k → Nat) := {x | ∀ i, x i = counts i}
    let V : Set (Nat → Real) := {y | ∀ i : Fin m, y i.val ∈ A i}
    have hU : MeasurableSet U := by
      change MeasurableSet {x : Fin k → Nat | ∀ i, x i = counts i}
      rw [show {x : Fin k → Nat | ∀ i, x i = counts i} =
        ⋂ i : Fin k, (fun x => x i) ⁻¹' {counts i} by ext x; simp]
      exact MeasurableSet.iInter fun i => measurable_pi_apply i (measurableSet_singleton _)
    have hV : MeasurableSet V := by
      change MeasurableSet {y : Nat → Real | ∀ i : Fin m, y i.val ∈ A i}
      rw [show {y : Nat → Real | ∀ i : Fin m, y i.val ∈ A i} =
        ⋂ i : Fin m, (fun y => y i.val) ⁻¹' A i by ext y; simp]
      exact MeasurableSet.iInter fun i => measurable_pi_apply i.val (hA i)
    have hi := cp_count_mark_indep P r F tau Y hd k times
    exact hi.measure_inter_preimage_eq_mul U V hU hV
