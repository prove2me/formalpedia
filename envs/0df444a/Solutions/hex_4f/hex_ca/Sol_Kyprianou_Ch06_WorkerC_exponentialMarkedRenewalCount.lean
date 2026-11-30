-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.exponentialMarkedRenewalCount
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:45:21.120628+00:00
-- url     : https://prove2.me/submissions/0bc5000b-1eaa-4077-983b-0d214c09f23d

import Theorems.hex_2d.hex_69.Thm_Kyprianou_Ch06_WorkerC_exponentialMarksUnitScaling
import Theorems.hex_6c.hex_0d.Thm_Kyprianou_Ch06_WorkerC_renewalCountUniversalLaw
import Theorems.hex_79.hex_f4.Thm_Kyprianou_Ch06_WorkerC_renewalCountUniversalThreshold
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- A rate-scaled renewal count has exact thresholds, stationary independent
increments and is a measurable functional of the whole mark sequence. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (M : Nat → Omega → NNReal) (hM : ∀ i, Measurable (M i))
    (hI : iIndepFun M P) (a : NNReal) (ha : 0 < a)
    (hExp : ∀ (i : Nat) (t : NNReal), P {w | t < M i w} =
      ENNReal.ofReal (Real.exp (-(a : Real) * (t : Real)))) :
    ∃ G : (Nat → NNReal) → NNReal → Nat,
      Measurable G ∧
      (∀ᵐ w ∂P, (G (fun i => M i w) 0 = 0) ∧
        Monotone (G (fun i => M i w)) ∧
        (∀ t : NNReal, ∀ n : Nat, n < G (fun i => M i w) t ↔
          (∑ i ∈ Finset.range (n+1), M i w) ≤ t) ∧
        (∀ t : NNReal, (∑ i ∈ Finset.range (G (fun i => M i w) t), M i w) ≤ t ∧
          t < ∑ i ∈ Finset.range (G (fun i => M i w) t+1), M i w)) ∧
      (∀ s t : NNReal, IdentDistrib
        (fun w => G (fun i => M i w) (s+t)-G (fun i => M i w) s)
        (fun w => G (fun i => M i w) t-G (fun i => M i w) 0) P P) ∧
      (∀ (k : Nat) (times : Fin (k+1) → NNReal), Monotone times →
        iIndepFun (fun (i : Fin k) w =>
          G (fun j => M j w) (times i.succ)-G (fun j => M j w) (times i.castSucc)) P) := by
  classical
  let W : Nat → Omega → Real := fun i w => ((a * M i w : NNReal) : Real)
  obtain ⟨hW,hWI,hWL⟩ := Kyprianou.Ch06.WorkerC.exponentialMarksUnitScaling P M hM hI a ha hExp
  change (∀ i, Measurable (W i)) at hW
  change iIndepFun W P at hWI
  change ∀ i, HasLaw (W i) (expMeasure 1) P at hWL
  have hpos : ∀ᵐ w ∂P, ∀ i, 0 < M i w := by
    apply ae_all_iff.mpr
    intro i
    apply (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const (hM i))).2
    simpa using hExp i 0
  have hwpos : ∀ᵐ w ∂P, ∀ i, 0 < W i w := by
    filter_upwards [hpos] with w hw
    intro i
    exact_mod_cast mul_pos ha (hw i)
  have hTh := Kyprianou.Ch06.WorkerC.renewalCountUniversalThreshold P W hW hWI hWL hwpos
  obtain ⟨hN,hStat,hInd⟩ := Kyprianou.Ch06.WorkerC.renewalCountUniversalLaw P W hW hWI hWL
  let G (z : Nat → NNReal) (t : NNReal) :=
    LevyFoundations.jumpCount (fun n => ∑ i ∈ Finset.range (n+1), ((a*z i : NNReal) : Real))
      ((a*t : NNReal) : Real)
  have hG (t : NNReal) : Measurable (fun z => G z t) := by
    -- Measurability of the least-index functional, also on exceptional paths.
    unfold G LevyFoundations.jumpCount
    apply measurable_to_countable'
    intro n
    let B (j : Nat) : Set (Nat → NNReal) := {z |
      ((a*t : NNReal) : Real) < ∑ i ∈ Finset.range (j+1), ((a*z i : NNReal) : Real)}
    have hB (j : Nat) : MeasurableSet (B j) :=
      measurableSet_lt measurable_const (Finset.measurable_sum _ fun i _ =>
        (show Measurable (fun x : NNReal => (x : Real)) from by fun_prop).comp (measurable_const.mul (measurable_pi_apply i)))
    change MeasurableSet {z | sInf {j : Nat | z ∈ B j} = n}
    by_cases hn : n = 0
    · subst n
      rw [show {z | sInf {j : Nat | z ∈ B j} = 0} = B 0 ∪ ⋂ j, (B j)ᶜ from by
        ext z
        change sInf {j : Nat | z ∈ B j} = 0 ↔ z ∈ B 0 ∪ ⋂ j, (B j)ᶜ
        rw [Nat.sInf_eq_zero]
        simp [Set.eq_empty_iff_forall_notMem]]
      exact (hB 0).union (MeasurableSet.iInter fun j => (hB j).compl)
    · rw [show {z | sInf {j : Nat | z ∈ B j} = n} = B n ∩ ⋂ j : Fin n, (B j.val)ᶜ from by
        ext z
        change sInf {j : Nat | z ∈ B j} = n ↔ z ∈ B n ∩ ⋂ j : Fin n, (B j.val)ᶜ
        constructor
        · intro hz
          have he : {j : Nat | z ∈ B j}.Nonempty := by
            by_contra h
            exact hn (by simpa [Set.not_nonempty_iff_eq_empty.mp h] using hz.symm)
          have hm := Nat.sInf_mem he
          rw [hz] at hm
          refine ⟨hm,Set.mem_iInter.mpr ?_⟩
          intro j hj
          have hl := Nat.sInf_le (show j.val ∈ {j : Nat | z ∈ B j} from hj)
          rw [hz] at hl
          exact (not_le_of_gt j.isLt) hl
        · rintro ⟨hn',hall⟩
          apply le_antisymm (Nat.sInf_le hn')
          by_contra! h
          have hm := Nat.sInf_mem (show {j : Nat | z ∈ B j}.Nonempty from ⟨n,hn'⟩)
          exact (Set.mem_iInter.mp hall ⟨_,h⟩) hm]
      exact (hB n).inter (MeasurableSet.iInter fun j => (hB j.val).compl)
  have hG' : Measurable G := measurable_pi_lambda _ hG
  refine ⟨G,hG',?_,?_,?_⟩
  · filter_upwards [hpos,hTh] with w hp ht
    have hthreshold (t : NNReal) (n : Nat) :
        n < G (fun i => M i w) t ↔ (∑ i ∈ Finset.range (n+1), M i w) ≤ t := by
      have hh := ht ((a*t : NNReal) : Real) n
      change n < G (fun i => M i w) t ↔ _ at ⊢
      change n < G (fun i => M i w) t ↔
        (∑ i ∈ Finset.range (n+1), ((a*M i w : NNReal) : Real)) ≤ ((a*t : NNReal) : Real) at hh
      rw [hh,← NNReal.coe_sum,← Finset.mul_sum,NNReal.coe_le_coe,
        mul_le_mul_iff_right₀ ha]
    have h0 : G (fun i => M i w) 0 = 0 := by
      by_contra hn
      have hh := (hthreshold 0 0).1 (Nat.pos_of_ne_zero hn)
      have he : M 0 w ≤ 0 := by simpa using hh
      exact (not_le_of_gt (hp 0)) he
    have hmono : Monotone (G (fun i => M i w)) := by
      intro s t hst
      by_contra! hn
      exact (Nat.lt_irrefl _) ((hthreshold t _).2 (((hthreshold s _).1 hn).trans hst))
    refine ⟨h0,hmono,hthreshold,?_⟩
    intro t
    let n := G (fun i => M i w) t
    have hhi : t < ∑ i ∈ Finset.range (n+1), M i w := by
      apply lt_of_not_ge
      intro h
      exact (Nat.lt_irrefl _) ((hthreshold t n).2 h)
    have hlo : (∑ i ∈ Finset.range n, M i w) ≤ t := by
      cases hn : n with
      | zero => simp
      | succ k =>
        have hk : k < G (fun i => M i w) t := by change k < n; omega
        simpa [hn] using (hthreshold t k).1 hk
    exact ⟨hlo,hhi⟩
  · intro s t
    simpa [G,LevyFoundations.arrival,W,mul_add] using hStat (a*s) (a*t)
  · intro k times ht
    exact hInd k (fun i => a*times i) (fun i j hij => by
      change a*times i ≤ a*times j
      exact (mul_le_mul_iff_right₀ ha).2 (ht hij))
