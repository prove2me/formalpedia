-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.renewalCountUniversalLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:36:34.249044+00:00
-- url     : https://prove2.me/submissions/df57b734-af6d-4039-9558-5a97aeefcc6b

import Theorems.hex_86.hex_8a.Thm_AvramDividend_Classical_avram_a06_uniform_driver_on_real_sequence_product
import Theorems.hex_d8.hex_71.Thm_AvramDividend_Classical_avram_a06_original_cp_count_stationary_increment_law
import Theorems.hex_72.hex_1f.Thm_AvramDividend_Classical_avram_a06_original_cp_disjoint_count_increments_independent
import Mathlib.Probability.Independence.InfinitePi
open MeasureTheory Measure ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The unit exponential renewal count laws transfer from a canonical
compound Poisson driver to any iid sequence via its full product law. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (W : Nat → Omega → Real) (hW : ∀ n, Measurable (W n))
    (hI : iIndepFun W P) (hLaw : ∀ n, HasLaw (W n) (expMeasure 1) P) :
    let N (t : NNReal) (w : Omega) :=
      LevyFoundations.jumpCount (fun n => LevyFoundations.arrival W n w) (t : Real)
    (∀ t, Measurable (N t)) ∧
    (∀ s t, IdentDistrib (fun w => N (s+t) w - N s w)
      (fun w => N t w - N 0 w) P P) ∧
    ∀ (k : Nat) (times : Fin (k+1) → NNReal), Monotone times →
      iIndepFun (fun (i : Fin k) w => N (times i.succ) w - N (times i.castSucc) w) P := by
  classical
  dsimp only
  obtain ⟨Q,U,V,hQ,hDriver⟩ :=
    AvramDividend.Classical.avram_a06_uniform_driver_on_real_sequence_product
  letI := hQ
  let g (t : NNReal) (z : Nat → Real) :=
    LevyFoundations.jumpCount (fun n => ∑ j ∈ Finset.range (n+1), z j) (t : Real)
  have hg (t : NNReal) : Measurable (g t) := by
    unfold g LevyFoundations.jumpCount
    -- The least index satisfying a measurable predicate is measurable,
    -- including the default value zero for an empty index set.
    have hset (n : Nat) : MeasurableSet
        {z : Nat → Real | (t : Real) < ∑ j ∈ Finset.range (n+1), z j} :=
      measurableSet_lt measurable_const (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
    apply measurable_to_countable'
    intro n
    change MeasurableSet {z : Nat → Real | sInf {j : Nat | (t : Real) < ∑ i ∈ Finset.range (j+1), z i} = n}
    by_cases hn : n = 0
    · subst n
      have he : {z : Nat → Real | sInf {j : Nat | (t : Real) < ∑ i ∈ Finset.range (j+1), z i} = 0} =
          {z | (t : Real) < ∑ i ∈ Finset.range 1, z i} ∪
          (⋂ j : Nat, {z | ¬ (t : Real) < ∑ i ∈ Finset.range (j+1), z i}) := by
        ext z
        by_cases h : {j : Nat | (t : Real) < ∑ i ∈ Finset.range (j+1), z i}.Nonempty
        · have ha := Nat.sInf_mem h
          constructor
          · intro hz
            left
            change sInf {j : Nat | (t : Real) < ∑ i ∈ Finset.range (j+1), z i} = 0 at hz
            rw [hz] at ha
            exact ha
          · intro hz
            rcases hz with hz | hz
            · exact Nat.sInf_eq_zero.mpr (Or.inl hz)
            · obtain ⟨j,hj⟩ := h
              exact False.elim ((Set.mem_iInter.mp hz j) hj)
        · have he : {j : Nat | (t : Real) < ∑ i ∈ Finset.range (j+1), z i} = ∅ :=
            Set.not_nonempty_iff_eq_empty.mp h
          constructor
          · intro _
            right
            apply Set.mem_iInter.mpr
            intro j hj
            exact h ⟨j,hj⟩
          · intro _
            change sInf {j : Nat | (t : Real) < ∑ i ∈ Finset.range (j+1), z i} = 0
            rw [he,Nat.sInf_empty]
      rw [he]
      exact (hset 0).union (MeasurableSet.iInter fun j => (hset j).compl)
    · have he : {z : Nat → Real | sInf {j : Nat | (t : Real) < ∑ i ∈ Finset.range (j+1), z i} = n} =
          {z | (t : Real) < ∑ i ∈ Finset.range (n+1), z i} ∩
          (⋂ j : Fin n, {z | ¬ (t : Real) < ∑ i ∈ Finset.range (j.val+1), z i}) := by
        ext z
        constructor
        · intro hz
          have hh : {j : Nat | (t : Real) < ∑ i ∈ Finset.range (j+1), z i}.Nonempty := by
            by_contra h
            have he := Set.not_nonempty_iff_eq_empty.mp h
            exact hn (by simpa [he] using hz.symm)
          have ha := Nat.sInf_mem hh
          change sInf {j : Nat | (t : Real) < ∑ i ∈ Finset.range (j+1), z i} = n at hz
          rw [hz] at ha
          refine ⟨ha,?_⟩
          apply Set.mem_iInter.mpr
          intro j hj
          have hl := Nat.sInf_le (show j.val ∈ {j : Nat | (t : Real) < ∑ i ∈ Finset.range (j+1), z i} from hj)
          rw [hz] at hl
          exact (not_le_of_gt j.isLt) hl
        · rintro ⟨hz,hall⟩
          change sInf {j : Nat | (t : Real) < ∑ i ∈ Finset.range (j+1), z i} = n
          apply le_antisymm (Nat.sInf_le hz)
          by_contra! h
          have hm := Nat.sInf_mem (show {j : Nat | (t : Real) < ∑ i ∈ Finset.range (j+1), z i}.Nonempty from ⟨n,hz⟩)
          exact (Set.mem_iInter.mp hall ⟨_,h⟩) hm
      rw [he]
      exact (hset n).inter (MeasurableSet.iInter fun j => (hset j.val).compl)
  let a : Omega → Nat → Real := fun w j => W j w
  let b : ((Nat → Real) × (Nat → Real)) → Nat → Real := fun w j => U j w
  have ha : Measurable a := measurable_pi_lambda _ hW
  have hb : Measurable b := measurable_pi_lambda _ hDriver.measurable_interarrival
  have hUI : iIndepFun U Q := by
    change iIndepFun (fun j : Nat => Sum.elim U V (Sum.inl j)) Q
    have hi : iIndepFun (fun j : Nat ⊕ Nat => Sum.elim U V j) Q := hDriver.indep
    exact iIndepFun.precomp (g := fun j : Nat => (Sum.inl j : Nat ⊕ Nat)) Sum.inl_injective hi
  have he : P.map a = Q.map b := by
    rw [hI.map_fun_eq_infinitePi_map hW,hUI.map_fun_eq_infinitePi_map hDriver.measurable_interarrival]
    congr 1
    funext j
    exact (hLaw j).map_eq.trans (hDriver.law_interarrival j).map_eq.symm
  have hA (t : NNReal) : (fun w => LevyFoundations.jumpCount
      (fun n => LevyFoundations.arrival W n w) (t : Real)) = g t ∘ a := by
    rfl
  have hB (t : NNReal) : (fun w => LevyFoundations.jumpCount
      (fun n => LevyFoundations.arrival U n w) (t : Real)) = g t ∘ b := by
    rfl
  refine ⟨fun t => hA t ▸ (hg t).comp ha,?_,?_⟩
  · intro s t
    have hm (r u : NNReal) : Measurable (fun z => g r z-g u z) := (hg r).sub (hg u)
    have hEq (r u : NNReal) :
        P.map (fun w => g r (a w)-g u (a w)) =
        Q.map (fun w => g r (b w)-g u (b w)) := by
      change P.map ((fun z => g r z-g u z) ∘ a) = Q.map ((fun z => g r z-g u z) ∘ b)
      rw [← Measure.map_map (hm r u) ha,← Measure.map_map (hm r u) hb,he]
    have hs := AvramDividend.Classical.avram_a06_original_cp_count_stationary_increment_law
      Q U V hDriver s t
    refine ⟨((hm (s+t) s).comp ha).aemeasurable,((hm t 0).comp ha).aemeasurable,?_⟩
    exact (hEq (s+t) s).trans (hs.map_eq.trans (hEq t 0).symm)
  · intro k times ht
    let f (i : Fin k) (z : Nat → Real) := g (times i.succ) z - g (times i.castSucc) z
    have hf (i : Fin k) : Measurable (f i) := (hg _).sub (hg _)
    have hEq : P.map (fun w i => f i (a w)) = Q.map (fun w i => f i (b w)) := by
      have hm : Measurable (fun z i => f i z) := measurable_pi_lambda _ hf
      change P.map ((fun z i => f i z) ∘ a) = Q.map ((fun z i => f i z) ∘ b)
      rw [← Measure.map_map hm ha,← Measure.map_map hm hb,he]
    have hMarg (i : Fin k) : P.map (fun w => f i (a w)) = Q.map (fun w => f i (b w)) := by
      change P.map (f i ∘ a) = Q.map (f i ∘ b)
      rw [← Measure.map_map (hf i) ha,← Measure.map_map (hf i) hb,he]
    have h := AvramDividend.Classical.avram_a06_original_cp_disjoint_count_increments_independent
      Q U V hDriver k times ht
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => (hf i).comp ha)).2
    change P.map (fun w i => f i (a w)) = infinitePi (fun i => P.map (fun w => f i (a w)))
    rw [hEq]
    have hQeq : Q.map (fun w i => f i (b w)) =
        infinitePi (fun i => Q.map (fun w => f i (b w))) :=
      (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => (hf i).comp hb)).1 h
    rw [hQeq]
    congr 1
    funext i
    exact (hMarg i).symm
