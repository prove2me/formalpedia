-- Prove2me | solution 1 for LeviBalancing.TripleBalancing.Supplement.minimizing_target_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:23:42.666649+00:00
-- url     : https://prove2.me/submissions/a3987ecd-bf5b-41c9-86b5-db7b4bdf50ae

import Mathlib
import Definitions.hex_b2.hex_c7.Def_LeviBalancing_TripleBalancing_Supplement_Targets

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open LeviBalancing
open LeviBalancing.TripleBalancing
open LeviBalancing.TripleBalancing.Supplement

open LeviBalancing.DualBalancing

/-- Theorem 5.1, p. 298 (PDF 15), at any specified conditional information state. Named
source targets are witnessed by their actual minimization and optimal-continuation
properties. No target is assigned a default when its defining minimum has no least element.
The full period range is retained; after the last actionable date the surrogate is constant
and has no smallest real minimizer, so the source's named R^M is undefined there. -/
theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (I : Instance) (s : ℤ)
    (hs : 1 ≤ s) (hsT : s ≤ (I.T : ℤ)) (M : ConditionalProblem Ω I s)
    (RM ROPT : ℝ) (hRM : IsSmallestMinimizingTarget M RM)
    (hROPT : IsOptimalBaseStockTarget M ROPT) : RM ≤ ROPT := by
      haveI := M.probability
      by_contra hlt
      push_neg at hlt
      -- the horizon condition
      have hcond : s + (I.L : ℤ) ≤ (I.T : ℤ) := by
        by_contra hc
        have h0 : ∀ y, minimizingObjective M y = 0 := by
          intro y
          simp [minimizingObjective, hc, Finset.Icc_eq_empty_of_lt (lt_of_not_ge hc)]
        have := hRM.2 (RM - 1) (by rw [h0, h0])
        linarith
      obtain ⟨c, hc⟩ : ∃ c : Ω → ℤ → ℝ, ∀ ω j, c ω j = cumDemand (fun t => M.process.D t ω) s j :=
        ⟨_, fun _ _ => rfl⟩
      obtain ⟨S, hS⟩ : ∃ S : (ℤ → Ω → ℝ) → ℤ → Ω → ℝ, ∀ A t ω,
          S A t ω = ∑ j ∈ Finset.Icc (1 - (I.L : ℤ)) t, (if j ≤ 0 then (0:ℝ) else A j ω) :=
        ⟨_, fun _ _ _ => rfl⟩
      have hsplit : ∀ ω j, s ≤ j → cumDemand (fun t => M.process.D t ω) 1 j =
          cumDemand (fun t => M.process.D t ω) 1 (s - 1) + c ω j := by
        intro ω j hj
        rw [hc]
        unfold cumDemand
        rw [max_eq_left le_rfl, max_eq_left hs, ← Finset.sum_union]
        · congr 1
          ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        · rw [Finset.disjoint_left]; intro i; simp only [Finset.mem_Icc]; omega
      have hNI : ∀ (y : ℝ) (A : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω), s ≤ t + I.L →
          localPeriodCost M y A t ω = I.h (t + I.L) * max (y + S A t ω - c ω (t + I.L)) 0 +
            I.p (t + I.L) * max (-(y + S A t ω - c ω (t + I.L))) 0 := by
        intro y A t ω ht
        simp only [localPeriodCost, periodCost, netInventory, order, decisionInstance,
          add_sub_cancel_right]
        rw [hsplit ω _ ht, hS]
        ring_nf

      have hcm : ∀ j, j ≤ (I.T:ℤ) → Measurable (fun ω => c ω j) := by
        intro j hj
        simp only [hc, cumDemand]
        refine Finset.measurable_sum _ (fun i hi => ?_)
        simp only [Finset.mem_Icc] at hi
        exact (M.process.measurable i (by omega) (by omega)).mono (M.information.le _) le_rfl
      have hci : ∀ j, j ≤ (I.T:ℤ) → Integrable (fun ω => c ω j) M.ν := by
        intro j hj
        simp only [hc, cumDemand]
        refine integrable_finsetSum _ (fun i hi => ?_)
        simp only [Finset.mem_Icc] at hi
        exact M.conditional_mean i (by omega) (by omega)
      have hS0 : ∀ t ω, S (fun _ _ => 0) t ω = 0 := by intro t ω; rw [hS]; simp
      have hAnn : ∀ A, IsFuturePlan M A → ∀ j ω, 0 ≤ A j ω := by
        intro A hA j ω
        by_cases h1 : j ≤ s
        · rw [hA.2.1 j ω h1]
        by_cases h2 : (I.T:ℤ) - I.L < j
        · rw [hA.2.2 j ω h2]
        exact hA.1.nonneg j (by omega) (by omega) ω
      have hSnn : ∀ A, IsFuturePlan M A → ∀ t ω, 0 ≤ S A t ω := by
        intro A hA t ω; rw [hS]; apply Finset.sum_nonneg; intro j _
        split_ifs
        · exact le_rfl
        · exact hAnn A hA j ω
      have hSzero : ∀ A, IsFuturePlan M A → ∀ t ω, t ≤ s → S A t ω = 0 := by
        intro A hA t ω ht; rw [hS]; apply Finset.sum_eq_zero; intro j hj
        simp only [Finset.mem_Icc] at hj
        split_ifs
        · rfl
        · exact hA.2.1 j ω (by omega)
      have hIcc : ∀ (a b : ℤ) (f : ℤ → ℝ), a ≤ b →
          ∑ j ∈ Finset.Icc a b, f j = ∑ j ∈ Finset.Icc a (b-1), f j + f b := by
        intro a b f hab
        have : Finset.Icc a b = insert b (Finset.Icc a (b-1)) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [this, Finset.sum_insert (by simp), add_comm]
      have hSstep : ∀ A t ω, 1 - (I.L:ℤ) ≤ t →
          S A t ω = S A (t-1) ω + (if t ≤ 0 then 0 else A t ω) := by
        intro A t ω ht; rw [hS, hS, hIcc _ _ _ ht]
      have htel : ∀ (F : ℤ → ℝ) (a b : ℤ), a - 1 ≤ b →
          ∑ j ∈ Finset.Icc a b, (F j - F (j-1)) = F b - F (a-1) := by
        intro F a b hab
        induction b, hab using Int.le_induction with
        | base => simp
        | succ n hn ih =>
          rw [hIcc _ _ _ (by omega), add_sub_cancel_right, ih]; ring
      obtain ⟨A', hA'⟩ : ∃ A' : (ℤ → Ω → ℝ) → ℤ → Ω → ℝ, ∀ A t ω,
          A' A t ω = max (ROPT + S A t ω) RM - max (ROPT + S A (t-1) ω) RM :=
        ⟨_, fun _ _ _ => rfl⟩
      have hSmeas : ∀ A, IsFuturePlan M A → ∀ u t, u ≤ t → t ≤ (I.T:ℤ) →
          Measurable[M.information t] (S A u) := by
        intro A hA u t hut htT
        have : S A u = fun ω => ∑ j ∈ Finset.Icc (1 - (I.L : ℤ)) u, (if j ≤ 0 then (0:ℝ) else A j ω) := by
          funext ω; rw [hS]
        rw [this]
        refine Finset.measurable_sum _ (fun j hj => ?_)
        simp only [Finset.mem_Icc] at hj
        by_cases hj0 : j ≤ 0
        · simp only [hj0, if_true]; exact measurable_const
        · simp only [hj0, if_false]
          exact (hA.1.adapted j (by omega) (by omega)).mono (M.information.mono (by omega)) le_rfl
      have hA'plan : ∀ A, IsFuturePlan M A → IsFuturePlan M (A' A) := by
        intro A hA
        refine ⟨⟨fun t ht1 htT ω => ?_, fun t ht1 htT => ?_⟩, fun t ω ht => ?_, fun t ω ht => ?_⟩
        · rw [hA']
          have := hSstep A t ω (by omega)
          have h0 : (if t ≤ 0 then (0:ℝ) else A t ω) = A t ω := by simp; omega
          rw [h0] at this
          have := hAnn A hA t ω
          have : max (ROPT + S A (t-1) ω) RM ≤ max (ROPT + S A t ω) RM := max_le_max (by linarith) le_rfl
          linarith
        · have : A' A t = fun ω => max (ROPT + S A t ω) RM - max (ROPT + S A (t-1) ω) RM := by
            funext ω; rw [hA']
          rw [this]
          exact (((hSmeas A hA t t le_rfl htT).const_add ROPT).max measurable_const).sub
            (((hSmeas A hA (t-1) t (by omega) htT).const_add ROPT).max measurable_const)
        · rw [hA', hSzero A hA t ω ht, hSzero A hA (t-1) ω (by omega)]; ring
        · rw [hA', hSstep A t ω (by omega)]
          have : (if t ≤ 0 then (0:ℝ) else A t ω) = 0 := by
            split_ifs
            · rfl
            · exact hA.2.2 t ω ht
          rw [this, add_zero]; ring
      have hSA' : ∀ A, IsFuturePlan M A → ∀ t ω, s ≤ t →
          S (A' A) t ω = max (ROPT + S A t ω) RM - RM := by
        intro A hA t ω ht
        rw [hS]
        rw [Finset.sum_congr rfl (g := fun j => max (ROPT + S A j ω) RM - max (ROPT + S A (j-1) ω) RM)]
        · rw [htel (fun j => max (ROPT + S A j ω) RM) _ _ (by omega)]
          rw [hSzero A hA (1 - (I.L:ℤ) - 1) ω (by omega), add_zero, max_eq_right hlt.le]
        · intro j hj
          split_ifs with hj0
          · rw [hSzero A hA j ω (by omega), hSzero A hA (j-1) ω (by omega)]; ring
          · rw [hA']

      have hopt : bellmanAction M ROPT ≤ bellmanAction M RM := by
        have h := (hROPT ROPT).1
        rw [max_self] at h
        rw [h, remainingValue]
        exact iInf₂_le RM hlt.le
      have hmlt : minimizingObjective M RM < minimizingObjective M ROPT := by
        refine lt_of_le_of_ne (hRM.1 ROPT) (fun heq => ?_)
        have := hRM.2 ROPT heq.symm
        linarith
      have hloc_nn : ∀ y A t ω, s ≤ t → t ≤ (I.T:ℤ) - I.L → 0 ≤ localPeriodCost M y A t ω := by
        intro y A t ω h1 h2
        rw [hNI _ _ _ _ (by omega)]
        have := I.h_nonneg (t + I.L) (by omega) (by omega)
        have := I.p_nonneg (t + I.L) (by omega) (by omega)
        positivity
      have hterm : ∀ (h p P y y' c : ℝ), 0 ≤ h → 0 ≤ p → y ≤ P → y ≤ y' →
          h * max (max P y' - c) 0 + p * max (-(max P y' - c)) 0 + h * max (y - c) 0 ≤
            h * max (P - c) 0 + p * max (-(P - c)) 0 + h * max (y' - c) 0 := by
        intro h p P y y' c hh hp hyP hyy
        have h1 : max (max P y' - c) 0 + max (y - c) 0 ≤ max (P - c) 0 + max (y' - c) 0 := by
          rcases le_total P y' with hPy | hPy
          · rw [max_eq_right hPy]
            have := max_le_max (show y - c ≤ P - c by linarith) (le_refl (0:ℝ))
            linarith
          · rw [max_eq_left hPy]
            have := max_le_max (show y - c ≤ y' - c by linarith) (le_refl (0:ℝ))
            linarith
        have h2 : max (-(max P y' - c)) 0 ≤ max (-(P - c)) 0 :=
          max_le_max (by linarith [le_max_left P y']) le_rfl
        have e1 := mul_le_mul_of_nonneg_left h1 hh
        have e2 := mul_le_mul_of_nonneg_left h2 hp
        rw [mul_add, mul_add] at e1
        linarith
      have hshift : ∀ g : ℤ → ℝ, ∑ j ∈ Finset.Icc (s + I.L) (I.T:ℤ), g j =
          g (s + I.L) + ∑ t ∈ Finset.Icc (s + 1) ((I.T:ℤ) - I.L), g (t + I.L) := by
        intro g
        have e : Finset.Icc (s + (I.L:ℤ)) (I.T:ℤ) =
            (Finset.Icc s ((I.T:ℤ) - I.L)).map (addRightEmbedding (I.L:ℤ)) := by
          rw [Finset.map_add_right_Icc, sub_add_cancel]
        rw [e, Finset.sum_map]
        have e2 : Finset.Icc s ((I.T:ℤ) - I.L) = insert s (Finset.Icc (s + 1) ((I.T:ℤ) - I.L)) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [e2, Finset.sum_insert (by simp)]
        simp only [addRightEmbedding_apply]
      have hreal : ∀ A, IsFuturePlan M A → ∀ ω,
          localPeriodCost M RM (fun _ _ => 0) s ω +
            ∑ t ∈ Finset.Icc (s + 1) ((I.T:ℤ) - I.L), localPeriodCost M RM (A' A) t ω +
            (∑ j ∈ Finset.Icc (s + I.L) (I.T:ℤ), I.h j * max (ROPT - c ω j) 0 +
              I.p (s + I.L) * max (c ω (s + I.L) - ROPT) 0) ≤
          ∑ t ∈ Finset.Icc (s + 1) ((I.T:ℤ) - I.L), localPeriodCost M ROPT A t ω +
            (localPeriodCost M ROPT (fun _ _ => 0) s ω +
              (∑ j ∈ Finset.Icc (s + I.L) (I.T:ℤ), I.h j * max (RM - c ω j) 0 +
                I.p (s + I.L) * max (c ω (s + I.L) - RM) 0)) := by
        intro A hA ω
        rw [hshift, hshift]
        have hsum : ∑ t ∈ Finset.Icc (s + 1) ((I.T:ℤ) - I.L), localPeriodCost M RM (A' A) t ω +
            ∑ t ∈ Finset.Icc (s + 1) ((I.T:ℤ) - I.L), I.h (t + I.L) * max (ROPT - c ω (t + I.L)) 0 ≤
            ∑ t ∈ Finset.Icc (s + 1) ((I.T:ℤ) - I.L), localPeriodCost M ROPT A t ω +
            ∑ t ∈ Finset.Icc (s + 1) ((I.T:ℤ) - I.L), I.h (t + I.L) * max (RM - c ω (t + I.L)) 0 := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum (fun t ht => ?_)
          simp only [Finset.mem_Icc] at ht
          rw [hNI _ _ _ _ (by omega), hNI _ _ _ _ (by omega)]
          have e : RM + S (A' A) t ω = max (ROPT + S A t ω) RM := by
            rw [hSA' A hA t ω (by omega)]; ring
          rw [e]
          exact hterm _ _ _ _ _ _ (I.h_nonneg (t + I.L) (by omega) (by omega))
            (I.p_nonneg (t + I.L) (by omega) (by omega))
            (by linarith [hSnn A hA t ω]) hlt.le
        rw [hNI _ _ _ _ (by omega), hNI _ _ _ _ (by omega), hS0]
        simp only [add_zero, neg_sub]
        linarith

      have int3 : ∀ (f1 f2 f3 g1 g2 g3 : Ω → ℝ≥0∞), Measurable g1 → Measurable g3 →
          (∀ ω, f1 ω + f2 ω + f3 ω ≤ g2 ω + (g1 ω + g3 ω)) →
          ∫⁻ ω, f1 ω ∂M.ν + ∫⁻ ω, f2 ω ∂M.ν + ∫⁻ ω, f3 ω ∂M.ν ≤
            ∫⁻ ω, g2 ω ∂M.ν + (∫⁻ ω, g1 ω ∂M.ν + ∫⁻ ω, g3 ω ∂M.ν) := by
        intro f1 f2 f3 g1 g2 g3 hg1 hg3 hle
        calc _ ≤ ∫⁻ ω, (f1 ω + f2 ω + f3 ω) ∂M.ν :=
              (add_le_add (le_lintegral_add _ _) le_rfl).trans (le_lintegral_add _ _)
          _ ≤ ∫⁻ ω, (g2 ω + (g1 ω + g3 ω)) ∂M.ν := lintegral_mono hle
          _ = _ := by
              have hg13 : Measurable (fun ω => g1 ω + g3 ω) := hg1.add hg3
              rw [lintegral_add_right _ hg13, lintegral_add_right _ hg3]
      have hmeas_loc : ∀ y, Measurable (fun ω => ENNReal.ofReal (localPeriodCost M y (fun _ _ => 0) s ω)) := by
        intro y
        have : (fun ω => ENNReal.ofReal (localPeriodCost M y (fun _ _ => 0) s ω)) =
            fun ω => ENNReal.ofReal (I.h (s + I.L) * max (y + 0 - c ω (s + I.L)) 0 +
              I.p (s + I.L) * max (-(y + 0 - c ω (s + I.L))) 0) := by
          funext ω; rw [hNI _ _ _ _ (by omega), hS0]
        rw [this]
        have hm := hcm (s + I.L) hcond
        apply ENNReal.measurable_ofReal.comp
        fun_prop
      have hmeas_m : ∀ y, Measurable (fun ω => ENNReal.ofReal
          (∑ j ∈ Finset.Icc (s + I.L) (I.T:ℤ), I.h j * max (y - c ω j) 0 +
              I.p (s + I.L) * max (c ω (s + I.L) - y) 0)) := by
        intro y
        apply ENNReal.measurable_ofReal.comp
        refine Measurable.add (Finset.measurable_sum _ (fun j hj => ?_)) ?_
        · simp only [Finset.mem_Icc] at hj
          have hm := hcm j hj.2
          fun_prop
        · have hm := hcm (s + I.L) hcond
          fun_prop
      have hm_nn : ∀ y ω, 0 ≤ ∑ j ∈ Finset.Icc (s + I.L) (I.T:ℤ), I.h j * max (y - c ω j) 0 +
              I.p (s + I.L) * max (c ω (s + I.L) - y) 0 := by
        intro y ω
        have := I.p_nonneg (s + I.L) (by omega) hcond
        refine add_nonneg (Finset.sum_nonneg (fun j hj => ?_)) (by positivity)
        simp only [Finset.mem_Icc] at hj
        have := I.h_nonneg j (by omega) hj.2
        positivity
      have hcs_nn : ∀ y A ω, 0 ≤ ∑ t ∈ Finset.Icc (s + 1) ((I.T:ℤ) - I.L), localPeriodCost M y A t ω := by
        intro y A ω
        refine Finset.sum_nonneg (fun t ht => ?_)
        simp only [Finset.mem_Icc] at ht
        exact hloc_nn _ _ _ _ (by omega) ht.2
      have key : ∀ A, IsFuturePlan M A →
          bellmanAction M RM + minimizingObjective M ROPT ≤
            continuationCost M ROPT A + (immediateValue M ROPT + minimizingObjective M RM) := by
        intro A hA
        have hb : bellmanAction M RM ≤ immediateValue M RM + continuationCost M RM (A' A) :=
          add_le_add_right (iInf₂_le (A' A) (hA'plan A hA)) _
        refine (add_le_add_left hb _).trans ?_
        simp only [immediateValue, if_pos hcond, continuationCost, minimizingObjective, ← hc]
        refine int3 _ _ _ _ _ _ (hmeas_loc ROPT) (hmeas_m RM) (fun ω => ?_)
        have h1 := hloc_nn RM (fun _ _ => 0) s ω le_rfl (by omega)
        have h2 := hloc_nn ROPT (fun _ _ => 0) s ω le_rfl (by omega)
        rw [← ENNReal.ofReal_add h1 (hcs_nn _ _ ω), ← ENNReal.ofReal_add (by linarith [hcs_nn RM (A' A) ω]) (hm_nn _ ω),
          ← ENNReal.ofReal_add h2 (hm_nn _ ω), ← ENNReal.ofReal_add (hcs_nn _ _ ω) (by linarith [hm_nn RM ω])]
        exact ENNReal.ofReal_le_ofReal (hreal A hA ω)
      have hzero : IsFuturePlan M (fun _ _ => 0) :=
        ⟨⟨fun _ _ _ _ => le_rfl, fun _ _ _ => measurable_const⟩, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
      have hloc_int : ∀ t, s ≤ t → t ≤ (I.T:ℤ) - I.L →
          Integrable (fun ω => localPeriodCost M ROPT (fun _ _ => 0) t ω) M.ν := by
        intro t h1 h2
        have : (fun ω => localPeriodCost M ROPT (fun _ _ => 0) t ω) = fun ω =>
            I.h (t + I.L) * max (ROPT - c ω (t + I.L)) 0 + I.p (t + I.L) * max (c ω (t + I.L) - ROPT) 0 := by
          funext ω; rw [hNI _ _ _ _ (by omega), hS0]; simp only [add_zero, neg_sub]
        rw [this]
        have hi := hci (t + I.L) (by omega)
        exact (((integrable_const ROPT).sub hi).pos_part.const_mul _).add
          ((hi.sub (integrable_const ROPT)).pos_part.const_mul _)
      have hfin : bellmanAction M ROPT < ⊤ := by
        have hb : bellmanAction M ROPT ≤ immediateValue M ROPT + continuationCost M ROPT (fun _ _ => 0) :=
          add_le_add_right (iInf₂_le _ hzero) _
        refine lt_of_le_of_lt hb (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
        · rw [immediateValue, if_pos hcond]; exact (hloc_int s le_rfl (by omega)).lintegral_lt_top
        · exact (integrable_finsetSum _ (fun t ht => hloc_int t (by simp only [Finset.mem_Icc] at ht; omega)
            (by simp only [Finset.mem_Icc] at ht; omega))).lintegral_lt_top
      have hineq : bellmanAction M RM + minimizingObjective M ROPT ≤
          bellmanAction M ROPT + minimizingObjective M RM := by
        calc _ ≤ ⨅ A, ⨅ (_ : IsFuturePlan M A),
              (continuationCost M ROPT A + (immediateValue M ROPT + minimizingObjective M RM)) :=
              le_iInf fun A => le_iInf fun hA => key A hA
          _ = (⨅ A, ⨅ (_ : IsFuturePlan M A), continuationCost M ROPT A) +
                (immediateValue M ROPT + minimizingObjective M RM) := by
              rw [ENNReal.iInf_add]; congr 1; funext A; rw [ENNReal.iInf_add]
          _ = _ := by rw [bellmanAction, continuationValue]; ring
      have hmRMfin : minimizingObjective M RM < ⊤ := lt_of_lt_of_le hmlt le_top
      have hbRMfin : bellmanAction M RM ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.add_lt_top.2 ⟨hfin, hmRMfin⟩).ne (le_self_add.trans hineq)
      have hfinal : bellmanAction M RM + minimizingObjective M ROPT ≤
          bellmanAction M RM + minimizingObjective M RM := hineq.trans (add_le_add_left hopt _)
      rw [ENNReal.add_le_add_iff_left hbRMfin] at hfinal
      exact absurd hmlt (not_lt.2 hfinal)
