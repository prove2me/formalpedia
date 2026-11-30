-- Prove2me | solution 1 for OverflowBinPacking.IID.Supplement.theorem_1_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:54:36.32921+00:00
-- url     : https://prove2.me/submissions/dfcc52cd-e695-4b29-898a-3fae480c27f5

import Mathlib
import Definitions.hex_2a.hex_e7.Def_OverflowBinPacking_IID_Supplement_Capacity
import Definitions.hex_6a.hex_8d.Def_OverflowBinPacking_IID_BudgetedGreedy

open OverflowBinPacking
open OverflowBinPacking.IID
open OverflowBinPacking.IID.Supplement

open MeasureTheory
set_option maxHeartbeats 0

theorem solution :
    ∃ K₁ K₂ C₀ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ 1 < C₀ ∧
      ∀ (C : ℝ), C₀ ≤ C → ∀ (n : ℕ) (μ : Fin n → Measure ℝ)
        (rates : Fin n → ℝ), (∀ i, ExponentialLaw (μ i) (rates i)) →
          (∀ a : Rule n, IsPolicy a →
            cost μ C (bgRule μ C 2) ≤ K₁ * Real.log C * cost μ C a) ∧
          ((∀ i, 2 * Real.log C ≤ rates i) →
            ∀ a : Rule n, IsPolicy a →
              cost μ C (bgRule μ C 1) ≤ K₂ * cost μ C a) := by
                refine ⟨1000, 1000, Real.exp 2, by norm_num, by norm_num, ?_, ?_⟩
                · have := Real.add_one_lt_exp (show (2:ℝ) ≠ 0 by norm_num); linarith
                intro C hC n μ rates hexp
                have hC1 : 1 ≤ C := by
                  have := Real.add_one_lt_exp (show (2:ℝ) ≠ 0 by norm_num); linarith
                -- (V) overflow probability of an exponential law
                have hovf : ∀ k s, s ≤ 1 → overflowProb (μ k) s = Real.exp (-rates k * (1 - s)) := by
                  intro k s hs
                  unfold overflowProb
                  exact (hexp k).2.2.2 (1 - s) (by linarith)
                have hovf01 : ∀ k s, 0 ≤ overflowProb (μ k) s ∧ overflowProb (μ k) s ≤ 1 := by
                  intro k s
                  haveI := (hexp k).2.1
                  exact ⟨measureReal_nonneg, measureReal_le_one⟩
                -- (M) Budgeted Greedy is a measurable rule
                have hbgmeas : ∀ γ : ℝ, MeasurableRule (bgRule μ C γ) := by
                  intro γ
                  classical
                  have hchoice : ∀ (p : List (Fin n)) (i : Fin n) (x y : Fin n → ℝ),
                      (∀ j, (prefixUsage x p j ≤ 1 ∧ prefixRisk μ x p j + overflowProb (μ i) (prefixUsage x p j) ≤ γ / C) ↔
                            (prefixUsage y p j ≤ 1 ∧ prefixRisk μ y p j + overflowProb (μ i) (prefixUsage y p j) ≤ γ / C)) →
                      bgChoice μ C γ x p i = bgChoice μ C γ y p i := by
                    intro p i x y h
                    have hf : ((prefixOpened p).filter fun j => prefixUsage x p j ≤ 1 ∧ prefixRisk μ x p j + overflowProb (μ i) (prefixUsage x p j) ≤ γ / C)
                        = ((prefixOpened p).filter fun j => prefixUsage y p j ≤ 1 ∧ prefixRisk μ y p j + overflowProb (μ i) (prefixUsage y p j) ≤ γ / C) := by
                      ext j; simp only [Finset.mem_filter]; rw [h j]
                    unfold bgChoice
                    simp only [hf]
                  have hU : ∀ (p : List (Fin n)) (j : Fin n), Measurable (fun x : Fin n → ℝ => prefixUsage x p j) := by
                    intro p j
                    unfold prefixUsage
                    exact Finset.measurable_sum _ (fun k _ => measurable_pi_apply k)
                  have hO : ∀ k : Fin n, Measurable (fun s : ℝ => overflowProb (μ k) s) := by
                    intro k
                    haveI := (hexp k).2.1
                    apply Monotone.measurable
                    intro s t hst
                    unfold overflowProb
                    exact measureReal_mono (Set.Ioi_subset_Ioi (by linarith))
                  have hR : ∀ (p : List (Fin n)) (j : Fin n), Measurable (fun x : Fin n → ℝ => prefixRisk μ x p j) := by
                    intro p j
                    unfold prefixRisk
                    exact Finset.measurable_sum _ (fun k _ => (hO k).comp (hU _ j))
                  have hcond : ∀ (p : List (Fin n)) (i j : Fin n), MeasurableSet {x : Fin n → ℝ |
                      prefixUsage x p j ≤ 1 ∧ prefixRisk μ x p j + overflowProb (μ i) (prefixUsage x p j) ≤ γ / C} := by
                    intro p i j
                    exact (measurableSet_le (hU p j) measurable_const).inter
                      (measurableSet_le ((hR p j).add ((hO i).comp (hU p j))) measurable_const)
                  have hch : ∀ (p : List (Fin n)) (i c : Fin n), MeasurableSet {x | bgChoice μ C γ x p i = c} := by
                    intro p i c
                    let A : Finset (Fin n) → Set (Fin n → ℝ) := fun S => {x | ∀ j, ((prefixUsage x p j ≤ 1 ∧ prefixRisk μ x p j + overflowProb (μ i) (prefixUsage x p j) ≤ γ / C) ↔ j ∈ S)}
                    have hA : ∀ S, MeasurableSet (A S) := by
                      intro S
                      have : A S = ⋂ j, {x | ((prefixUsage x p j ≤ 1 ∧ prefixRisk μ x p j + overflowProb (μ i) (prefixUsage x p j) ≤ γ / C) ↔ j ∈ S)} := by
                        ext x; simp [A]
                      rw [this]
                      refine MeasurableSet.iInter (fun j => ?_)
                      by_cases hj : j ∈ S
                      · simp only [hj, iff_true]; exact hcond p i j
                      · simp only [hj, iff_false]; exact (hcond p i j).compl
                    have : {x | bgChoice μ C γ x p i = c} = ⋃ S : Finset (Fin n), (A S ∩ {x | bgChoice μ C γ x p i = c}) := by
                      ext x
                      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
                      constructor
                      · intro h
                        refine ⟨Finset.univ.filter (fun j => prefixUsage x p j ≤ 1 ∧ prefixRisk μ x p j + overflowProb (μ i) (prefixUsage x p j) ≤ γ / C), ?_, h⟩
                        intro j; simp
                      · rintro ⟨_, _, h⟩; exact h
                    rw [this]
                    refine MeasurableSet.iUnion (fun S => ?_)
                    by_cases hS : ∃ x0 ∈ A S, bgChoice μ C γ x0 p i = c
                    · obtain ⟨x0, hx0, hc⟩ := hS
                      have : A S ∩ {x | bgChoice μ C γ x p i = c} = A S := by
                        ext x
                        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, and_iff_left_iff_imp]
                        intro hx
                        rw [← hc]
                        apply hchoice
                        intro j
                        exact (hx j).trans (hx0 j).symm
                      rw [this]; exact hA S
                    · have : A S ∩ {x | bgChoice μ C γ x p i = c} = ∅ := by
                        ext x
                        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
                        intro hx hc
                        exact hS ⟨x, hx, hc⟩
                      rw [this]; exact MeasurableSet.empty
                  have hpre : ∀ (t : ℕ) (L : List (Fin n)), MeasurableSet {x | bgPrefix μ C γ x t = L} := by
                    intro t
                    induction t with
                    | zero =>
                      intro L
                      by_cases hL : ([] : List (Fin n)) = L
                      · simp [bgPrefix, hL]
                      · simp [bgPrefix, hL]
                    | succ t ih =>
                      intro L
                      by_cases ht : t < n
                      · have : {x | bgPrefix μ C γ x (t+1) = L} = ⋃ (p : List (Fin n)) (c : Fin n),
                            ({x | bgPrefix μ C γ x t = p} ∩ {x | bgChoice μ C γ x p ⟨t, ht⟩ = c} ∩ {_x | p ++ [c] = L}) := by
                          ext x
                          simp only [bgPrefix, ht, dif_pos, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
                          constructor
                          · intro h; exact ⟨_, _, ⟨rfl, rfl⟩, h⟩
                          · rintro ⟨p, c, ⟨hp, hc⟩, h⟩; subst hp; subst hc; exact h
                        rw [this]
                        refine MeasurableSet.iUnion (fun p => MeasurableSet.iUnion (fun c => ?_))
                        exact ((ih p).inter (hch p _ c)).inter (MeasurableSet.const _)
                      · have : {x | bgPrefix μ C γ x (t+1) = L} = {x | bgPrefix μ C γ x t = L} := by
                          ext x; simp [bgPrefix, ht]
                        rw [this]; exact ih L
                  intro i j
                  have : {x | bgRule μ C γ i x = j} = ⋃ (L : List (Fin n)), ({x | bgPrefix μ C γ x (i.val+1) = L} ∩ {_x | (L[i.val]?).getD i = j}) := by
                    ext x
                    simp only [bgRule, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
                    constructor
                    · intro h; exact ⟨_, rfl, h⟩
                    · rintro ⟨L, hL, h⟩; rw [hL]; exact h
                  rw [this]
                  exact MeasurableSet.iUnion (fun L => (hpre _ L).inter (MeasurableSet.const _))
                -- (A) integrability for measurable rules, a.e. nonnegativity, marginals
                have hnn : ∀ᵐ x ∂(Measure.pi μ), ∀ k, 0 ≤ x k := by
                  haveI : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hexp i).2.1
                  rw [ae_all_iff]
                  intro k
                  rw [ae_iff]
                  have hset : {x : Fin n → ℝ | ¬ 0 ≤ x k} = Function.eval k ⁻¹' Set.Iio 0 := by
                    ext x; simp
                  rw [hset, (measurePreserving_eval μ k).measure_preimage measurableSet_Iio.nullMeasurableSet]
                  exact (hexp k).2.2.1
                have hintO : ∀ a : Rule n, MeasurableRule a →
                    Integrable (fun x => (numOpened a x : ℝ)) (Measure.pi μ) := by
                  intro a ha
                  haveI : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hexp i).2.1
                  have hm : Measurable (fun x : Fin n → ℝ => fun i => a i x) := by
                    refine measurable_pi_lambda _ (fun i => ?_)
                    exact measurable_to_countable' (fun j => ha i j)
                  have hF : Measurable (fun g : Fin n → Fin n => ((Finset.univ.image g).card : ℝ)) :=
                    measurable_of_countable _
                  refine Integrable.of_bound (hF.comp hm).aestronglyMeasurable (n : ℝ) (Filter.Eventually.of_forall ?_)
                  intro x
                  simp only [Real.norm_eq_abs, Function.comp]
                  rw [abs_of_nonneg (by positivity)]
                  have : (Finset.univ.image (fun i => a i x)).card ≤ n := by
                    calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
                      _ = n := by simp
                  exact_mod_cast this
                have hintB : ∀ a : Rule n, MeasurableRule a →
                    Integrable (fun x => (numBroken a x : ℝ)) (Measure.pi μ) := by
                  intro a ha
                  haveI : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hexp i).2.1
                  have hu : ∀ j, Measurable (fun x : Fin n → ℝ => usage a x j n) := by
                    intro j
                    have : (fun x : Fin n → ℝ => usage a x j n) =
                        fun x => ∑ k : Fin n, if a k x = j then x k else 0 := by
                      funext x
                      unfold usage
                      rw [Finset.sum_filter]
                      refine Finset.sum_congr rfl (fun k _ => ?_)
                      simp [k.isLt]
                    rw [this]
                    refine Finset.measurable_sum _ (fun k _ => ?_)
                    exact Measurable.ite (ha k j) (measurable_pi_apply k) measurable_const
                  have heq : (fun x => (numBroken a x : ℝ)) =
                      fun x => ∑ j : Fin n, if 1 < usage a x j n then (1:ℝ) else 0 := by
                    funext x
                    unfold numBroken
                    rw [Finset.card_filter]
                    push_cast
                    rfl
                  have hmeas : Measurable (fun x => (numBroken a x : ℝ)) := by
                    rw [heq]
                    refine Finset.measurable_sum _ (fun j _ => ?_)
                    exact Measurable.ite (measurableSet_lt measurable_const (hu j)) measurable_const measurable_const
                  refine Integrable.of_bound hmeas.aestronglyMeasurable (n : ℝ) (Filter.Eventually.of_forall ?_)
                  intro x
                  simp only [Real.norm_eq_abs]
                  rw [abs_of_nonneg (by positivity)]
                  have : numBroken a x ≤ n := by
                    unfold numBroken
                    calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
                      _ = n := by simp
                  exact_mod_cast this
                have hintmin : ∀ k, Integrable (fun x : Fin n → ℝ => min (x k) 1) (Measure.pi μ) := by
                  intro k
                  haveI : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hexp i).2.1
                  refine Integrable.of_bound (((measurable_pi_apply k).min measurable_const).aestronglyMeasurable) 1 ?_
                  filter_upwards [hnn] with x hx
                  have h0 := hx k
                  rw [Real.norm_eq_abs, abs_of_nonneg (le_min h0 zero_le_one)]
                  exact min_le_right _ _
                have hcost : ∀ a : Rule n, MeasurableRule a →
                    cost μ C a = (∫ x, (numOpened a x : ℝ) ∂(Measure.pi μ)) +
                      C * ∫ x, (numBroken a x : ℝ) ∂(Measure.pi μ) := by
                  intro a ha
                  unfold cost
                  rw [integral_add (hintO a ha) ((hintB a ha).const_mul C), integral_const_mul]
                -- (L) lower bounds on any policy
                have hL1 : ∀ a : Rule n, IsPolicy a →
                    ∑ k, ∫ x, min (x k) 1 ∂(Measure.pi μ) ≤ 2 * cost μ C a := by
                  intro a ha
                  have hmeas := ha.2.1
                  have hpt : ∀ x : Fin n → ℝ, (∀ k, 0 ≤ x k) →
                      ∑ k, min (x k) 1 ≤ 2 * (numOpened a x : ℝ) := by
                    intro x hx
                    classical
                    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n)))
                      (t := Finset.univ.image (fun i => a i x)) (g := fun i => a i x)
                      (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i)) (fun k => min (x k) 1)]
                    have hb : ∀ j ∈ Finset.univ.image (fun i => a i x),
                        ∑ i ∈ Finset.univ.filter (fun i => a i x = j), min (x i) 1 ≤ 2 := by
                      intro j hj
                      have hne : (Finset.univ.filter (fun i => a i x = j)).Nonempty := by
                        obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hj
                        exact ⟨i, by simp [hi]⟩
                      set F := Finset.univ.filter (fun i => a i x = j) with hF
                      have hm := F.max'_mem hne
                      set m := F.max' hne
                      have hmj : a m x = j := by simpa [hF] using hm
                      rw [← Finset.add_sum_erase F _ hm]
                      have h1 : min (x m) 1 ≤ 1 := min_le_right _ _
                      have h2 : ∑ i ∈ F.erase m, min (x i) 1 ≤ usage a x (a m x) m := by
                        unfold usage
                        calc ∑ i ∈ F.erase m, min (x i) 1 ≤ ∑ i ∈ F.erase m, x i :=
                              Finset.sum_le_sum (fun i _ => min_le_left _ _)
                          _ ≤ _ := by
                            apply Finset.sum_le_sum_of_subset_of_nonneg
                            · intro i hi
                              have hi1 := Finset.mem_erase.mp hi
                              have hiF : a i x = j := by simpa [hF] using hi1.2
                              have hle : i ≤ m := F.le_max' i hi1.2
                              have hlt : i < m := lt_of_le_of_ne hle hi1.1
                              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                              exact ⟨hlt, by rw [hiF, hmj]⟩
                            · intro i _ _; exact hx i
                      have h3 := ha.2.2 x m
                      linarith
                    calc ∑ j ∈ Finset.univ.image (fun i => a i x),
                          ∑ i ∈ Finset.univ.filter (fun i => a i x = j), min (x i) 1
                        ≤ ∑ j ∈ Finset.univ.image (fun i => a i x), (2:ℝ) := Finset.sum_le_sum hb
                      _ = 2 * (numOpened a x : ℝ) := by
                        rw [Finset.sum_const, nsmul_eq_mul, numOpened]; ring
                  rw [← integral_finsetSum _ (fun k _ => hintmin k)]
                  have h1 : ∫ x, ∑ k, min (x k) 1 ∂(Measure.pi μ) ≤
                      ∫ x, 2 * (numOpened a x : ℝ) ∂(Measure.pi μ) := by
                    apply integral_mono_ae (integrable_finsetSum _ (fun k _ => hintmin k))
                      ((hintO a hmeas).const_mul 2)
                    filter_upwards [hnn] with x hx using hpt x hx
                  rw [integral_const_mul] at h1
                  have h2 : 0 ≤ ∫ x, (numBroken a x : ℝ) ∂(Measure.pi μ) :=
                    integral_nonneg (fun x => by positivity)
                  have h3 := mul_nonneg (by linarith : (0:ℝ) ≤ C) h2
                  rw [hcost a hmeas]
                  linarith
                have hL2 : ∀ a : Rule n, IsPolicy a →
                    C * ∑ k, Real.exp (-rates k) ≤ cost μ C a := by
                  intro a ha
                  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hexp i).2.1
                  have hmeas := ha.2.1
                  have hpt : ∀ x : Fin n → ℝ, (∀ k, 0 ≤ x k) →
                      ((Finset.univ.filter (fun k : Fin n => 1 < x k)).card : ℝ) ≤ (numBroken a x : ℝ) := by
                    intro x hx
                    classical
                    have hus : ∀ j (t : ℕ) (k : Fin n), (k:ℕ) < t → a k x = j → x k ≤ usage a x j t := by
                      intro j t k hk hkj
                      unfold usage
                      apply Finset.single_le_sum (f := fun i => x i) (fun i _ => hx i)
                      simp [hk, hkj]
                    exact_mod_cast Finset.card_le_card_of_injOn (fun k => a k x)
                      (by
                        intro k hk
                        have hk1 : 1 < x k := by simpa using hk
                        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
                        exact lt_of_lt_of_le hk1 (hus _ n k k.isLt rfl))
                      (by
                        intro k hk k' hk' heq
                        have hk1 : 1 < x k := by simpa using hk
                        have hk1' : 1 < x k' := by simpa using hk'
                        simp only at heq
                        by_contra hne
                        rcases lt_or_gt_of_ne hne with h | h
                        · have := hus (a k' x) k' k h heq
                          have := ha.2.2 x k'
                          linarith
                        · have := hus (a k x) k k' h heq.symm
                          have := ha.2.2 x k
                          linarith)
                  have hms : ∀ k : Fin n, MeasurableSet {y : Fin n → ℝ | 1 < y k} := fun k =>
                    measurableSet_lt measurable_const (measurable_pi_apply k)
                  have hk : ∀ k : Fin n, ∫ x, Set.indicator {y : Fin n → ℝ | 1 < y k} (1 : (Fin n → ℝ) → ℝ) x
                      ∂(Measure.pi μ) = Real.exp (-rates k) := by
                    intro k
                    rw [integral_indicator_one (hms k)]
                    have he : {y : Fin n → ℝ | 1 < y k} = Function.eval k ⁻¹' Set.Ioi 1 := rfl
                    rw [he, measureReal_def, (measurePreserving_eval μ k).measure_preimage
                      measurableSet_Ioi.nullMeasurableSet]
                    have := (hexp k).2.2.2 1 zero_le_one
                    rw [measureReal_def] at this
                    simpa using this
                  have hsum : ∀ x : Fin n → ℝ, ((Finset.univ.filter (fun k : Fin n => 1 < x k)).card : ℝ) =
                      ∑ k, Set.indicator {y : Fin n → ℝ | 1 < y k} (1 : (Fin n → ℝ) → ℝ) x := by
                    intro x
                    rw [Finset.card_filter]
                    push_cast
                    apply Finset.sum_congr rfl
                    intro k _
                    by_cases h : 1 < x k <;> simp [Set.indicator, h]
                  have hint : ∀ k : Fin n, Integrable ({y : Fin n → ℝ | 1 < y k}.indicator
                      (1 : (Fin n → ℝ) → ℝ)) (Measure.pi μ) := fun k =>
                    (integrable_const (1:ℝ)).indicator (hms k)
                  have h1 : ∑ k, Real.exp (-rates k) ≤ ∫ x, (numBroken a x : ℝ) ∂(Measure.pi μ) := by
                    rw [← Finset.sum_congr rfl (fun k _ => hk k), ← integral_finsetSum _
                      (fun k _ => hint k)]
                    apply integral_mono_ae (integrable_finsetSum _
                      (fun k _ => hint k)) (hintB a hmeas)
                    filter_upwards [hnn] with x hx
                    rw [← hsum x]
                    exact hpt x hx
                  have h2 : 0 ≤ ∫ x, (numOpened a x : ℝ) ∂(Measure.pi μ) :=
                    integral_nonneg (fun x => by positivity)
                  have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ C)
                  rw [hcost a hmeas]
                  linarith
                have hL3 : ∀ a : Rule n, IsPolicy a → 0 < n → 1 ≤ cost μ C a := by
                  intro a ha hn
                  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hexp i).2.1
                  have hmeas := ha.2.1
                  have hpt : ∀ x, (1:ℝ) ≤ numOpened a x := by
                    intro x
                    have : 0 < numOpened a x := by
                      unfold numOpened
                      apply Finset.card_pos.mpr
                      exact ⟨a ⟨0, hn⟩ x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
                    exact_mod_cast this
                  have h1 : ∫ x, (1:ℝ) ∂(Measure.pi μ) ≤ ∫ x, (numOpened a x : ℝ) ∂(Measure.pi μ) :=
                    integral_mono (integrable_const 1) (hintO a hmeas) hpt
                  have h0 : ∫ x, (1:ℝ) ∂(Measure.pi μ) = 1 := by simp
                  have h2 : 0 ≤ ∫ x, (numBroken a x : ℝ) ∂(Measure.pi μ) :=
                    integral_nonneg (fun x => by positivity)
                  have h3 := mul_nonneg (by linarith : (0:ℝ) ≤ C) h2
                  rw [hcost a hmeas]
                  linarith
                have hq : ∀ k, 1 ≤ rates k →
                    Real.exp (-1) / rates k ≤ ∫ x, min (x k) 1 ∂(Measure.pi μ) := by
                  intro k hk
                  haveI : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hexp i).2.1
                  have hr : 0 < rates k := by linarith
                  set s : Set (Fin n → ℝ) := Function.eval k ⁻¹' Set.Ioi (1 / rates k) with hs
                  have hsm : MeasurableSet s := measurableSet_Ioi.preimage (measurable_pi_apply k)
                  have hval : ∫ x, s.indicator (fun _ => (1 / rates k)) x ∂(Measure.pi μ) =
                      Real.exp (-1) / rates k := by
                    rw [integral_indicator_const _ hsm, hs,
                      (measurePreserving_eval μ k).measureReal_preimage measurableSet_Ioi.nullMeasurableSet,
                      (hexp k).2.2.2 (1 / rates k) (by positivity)]
                    have : -rates k * (1 / rates k) = -1 := by field_simp
                    rw [this, smul_eq_mul]; ring
                  rw [← hval]
                  refine integral_mono_ae ((integrable_const _).indicator hsm) (hintmin k) ?_
                  filter_upwards [hnn] with x hx
                  by_cases hxs : x ∈ s
                  · rw [Set.indicator_of_mem hxs]
                    have : 1 / rates k < x k := hxs
                    have h1 : 1 / rates k ≤ 1 := by rw [div_le_one hr]; exact hk
                    exact le_min this.le h1
                  · rw [Set.indicator_of_notMem hxs]
                    exact le_min (hx k) zero_le_one
                -- (O) pointwise bound on bins opened by Budgeted Greedy
                have hO : ∀ γ δ : ℝ, 0 < γ → 0 < δ → δ ≤ 1 / 2 → ∀ x : Fin n → ℝ, (∀ k, 0 ≤ x k) →
                    (numOpened (bgRule μ C γ) x : ℝ) ≤
                      1 + (∑ k, min (x k) 1) / δ + (4 * C / γ) * ∑ k, Real.exp (-rates k * (1 - δ)) := by
                  intro γ δ hγ hδ hδ2 x hx
                  classical
                  set g : Fin n → ℝ := fun k => Real.exp (-rates k * (1 - δ)) with hg
                  have hrpos : ∀ k, 0 < rates k := fun k => (hexp k).1
                  have hgnn : ∀ k, 0 ≤ g k := fun k => (Real.exp_pos _).le
                  have hCpos : 0 < C := by linarith
                  have hstep : ∀ t (h : t < n), bgPrefix μ C γ x (t+1) =
                      bgPrefix μ C γ x t ++ [bgChoice μ C γ x (bgPrefix μ C γ x t) ⟨t, h⟩] := by
                    intro t h; simp [bgPrefix, h]
                  have hstop : ∀ t, n ≤ t → bgPrefix μ C γ x (t+1) = bgPrefix μ C γ x t := by
                    intro t h; simp [bgPrefix, show ¬ t < n by omega]
                  have hlen : ∀ t, t ≤ n → (bgPrefix μ C γ x t).length = t := by
                    intro t; induction t with
                    | zero => intro _; simp [bgPrefix]
                    | succ t ih => intro h; rw [hstep t (by omega)]; simp [ih (by omega)]
                  have hmono : ∀ t s, t ≤ s → ∀ b, b ∈ bgPrefix μ C γ x t → b ∈ bgPrefix μ C γ x s := by
                    intro t s hts
                    induction s, hts using Nat.le_induction with
                    | base => intro b hb; exact hb
                    | succ s hts ih =>
                      intro b hb
                      by_cases h : s < n
                      · rw [hstep s h]; exact List.mem_append_left _ (ih b hb)
                      · rw [hstop s (by omega)]; exact ih b hb
                  have hopen_le : numOpened (bgRule μ C γ) x ≤ (bgPrefix μ C γ x n).toFinset.card := by
                    unfold numOpened
                    apply Finset.card_le_card
                    intro b hb
                    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hb
                    obtain ⟨i, rfl⟩ := hb
                    simp only [List.mem_toFinset]
                    apply hmono (i.val+1) n (by omega)
                    unfold bgRule
                    rw [hstep i.val i.isLt]
                    have := hlen i.val (by omega)
                    simp [this]
                  have helig : ∀ (p : List (Fin n)) (i : Fin n), bgChoice μ C γ x p i ∉ prefixOpened p →
                      ∀ b ∈ prefixOpened p, ¬ (prefixUsage x p b ≤ 1 ∧
                        prefixRisk μ x p b + overflowProb (μ i) (prefixUsage x p b) ≤ γ / C) := by
                    intro p i hc b hb hel
                    apply hc
                    unfold bgChoice
                    simp only
                    split_ifs with he hu
                    · exact (Finset.mem_filter.1 (Finset.min'_mem _ he)).1
                    · exact absurd ⟨b, Finset.mem_filter.2 ⟨hb, hel⟩⟩ he
                    · exact absurd ⟨b, Finset.mem_filter.2 ⟨hb, hel⟩⟩ he
                  have hpart : ∀ (p : List (Fin n)) (f : Fin n → ℝ), (∀ k, 0 ≤ f k) →
                      ∑ b, ∑ k ∈ Finset.univ.filter (fun k : Fin n => p[k.val]? = some b), f k ≤ ∑ k, f k := by
                    intro p f hf
                    simp_rw [Finset.sum_filter]
                    rw [Finset.sum_comm]
                    apply Finset.sum_le_sum
                    intro k _
                    cases hpk : p[k.val]? with
                    | none => simp [hf k]
                    | some j => simp
                  have htake : ∀ (p : List (Fin n)) (m : ℕ) (b : Fin n),
                      prefixUsage x (p.take m) b ≤ prefixUsage x p b := by
                    intro p m b
                    unfold prefixUsage
                    apply Finset.sum_le_sum_of_subset_of_nonneg
                    · intro k
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem?_take]
                      split_ifs <;> simp_all
                    · intro k _ _; exact hx k
                  have hminsum : ∀ s : Finset (Fin n), min (∑ k ∈ s, x k) 1 ≤ ∑ k ∈ s, min (x k) 1 := by
                    intro s
                    by_cases hs : ∃ k ∈ s, 1 ≤ x k
                    · obtain ⟨k, hk, hk1⟩ := hs
                      have := Finset.single_le_sum (f := fun k => min (x k) 1)
                        (fun j _ => le_min (hx j) zero_le_one) hk
                      rw [min_eq_right hk1] at this
                      exact (min_le_right _ _).trans this
                    · push Not at hs
                      calc min (∑ k ∈ s, x k) 1 ≤ ∑ k ∈ s, x k := min_le_left _ _
                        _ = ∑ k ∈ s, min (x k) 1 :=
                          Finset.sum_congr rfl (fun k hk => (min_eq_left (hs k hk).le).symm)
                  have hK : ∀ t (h : t < n),
                      bgChoice μ C γ x (bgPrefix μ C γ x t) ⟨t, h⟩ ∉ prefixOpened (bgPrefix μ C γ x t) →
                      g ⟨t, h⟩ ≤ γ / (2 * C) →
                      ((bgPrefix μ C γ x t).toFinset.card : ℝ) ≤
                        (∑ k, min (x k) 1) / δ + (2 * C / γ) * ∑ k, g k := by
                    intro t h hc hlight
                    set p := bgPrefix μ C γ x t
                    have hin := helig p ⟨t, h⟩ hc
                    have hb1 : ∀ b ∈ p.toFinset, (1:ℝ) ≤ min (prefixUsage x p b) 1 / δ +
                        (2 * C / γ) * ∑ k ∈ Finset.univ.filter (fun k : Fin n => p[k.val]? = some b), g k := by
                      intro b hb
                      have hnb := hin b hb
                      have hu0 : 0 ≤ prefixUsage x p b := Finset.sum_nonneg (fun k _ => hx k)
                      have hS0 : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n => p[k.val]? = some b), g k :=
                        Finset.sum_nonneg (fun k _ => hgnn k)
                      have hmd : 0 ≤ min (prefixUsage x p b) 1 / δ := div_nonneg (le_min hu0 zero_le_one) hδ.le
                      by_cases hu : δ < prefixUsage x p b
                      · have h1 : 1 ≤ min (prefixUsage x p b) 1 / δ := by
                          rw [le_div_iff₀ hδ, one_mul]; exact le_min hu.le (by linarith)
                        have : 0 ≤ (2*C/γ) * ∑ k ∈ Finset.univ.filter (fun k : Fin n => p[k.val]? = some b), g k :=
                          mul_nonneg (by positivity) hS0
                        linarith
                      · push Not at hu
                        have hu1 : prefixUsage x p b ≤ 1 := by linarith
                        have hrisk : γ / C < prefixRisk μ x p b + overflowProb (μ ⟨t,h⟩) (prefixUsage x p b) := by
                          by_contra hcon; push Not at hcon; exact hnb ⟨hu1, hcon⟩
                        have hov : overflowProb (μ ⟨t,h⟩) (prefixUsage x p b) ≤ g ⟨t,h⟩ := by
                          rw [hovf _ _ hu1]; apply Real.exp_le_exp.2; have := hrpos ⟨t,h⟩; nlinarith
                        have hR : prefixRisk μ x p b ≤
                            ∑ k ∈ Finset.univ.filter (fun k : Fin n => p[k.val]? = some b), g k := by
                          unfold prefixRisk; apply Finset.sum_le_sum; intro k _
                          have hle : prefixUsage x (p.take k.val) b ≤ prefixUsage x p b := htake p k.val b
                          have hle1 : prefixUsage x (p.take k.val) b ≤ 1 := by linarith
                          rw [hovf _ _ hle1]; apply Real.exp_le_exp.2; have := hrpos k; nlinarith
                        have hsplit : γ / C = γ / (2*C) + γ / (2*C) := by field_simp; ring
                        have hlt : γ / (2*C) < ∑ k ∈ Finset.univ.filter (fun k : Fin n => p[k.val]? = some b), g k := by
                          linarith
                        have key : (2*C/γ) * (γ/(2*C)) = 1 := by field_simp
                        have := mul_lt_mul_of_pos_left hlt (by positivity : (0:ℝ) < 2*C/γ)
                        linarith
                    have h1 : ∑ b, min (prefixUsage x p b) 1 ≤ ∑ k, min (x k) 1 :=
                      (Finset.sum_le_sum (fun b _ => hminsum _)).trans
                        (hpart p _ (fun k => le_min (hx k) zero_le_one))
                    have h2 := hpart p g hgnn
                    calc ((p.toFinset.card : ℕ) : ℝ) = ∑ b ∈ p.toFinset, (1:ℝ) := by simp
                      _ ≤ ∑ b ∈ p.toFinset, (min (prefixUsage x p b) 1 / δ + (2*C/γ) *
                            ∑ k ∈ Finset.univ.filter (fun k : Fin n => p[k.val]? = some b), g k) :=
                          Finset.sum_le_sum hb1
                      _ ≤ ∑ b, (min (prefixUsage x p b) 1 / δ + (2*C/γ) *
                            ∑ k ∈ Finset.univ.filter (fun k : Fin n => p[k.val]? = some b), g k) :=
                          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ =>
                            add_nonneg (div_nonneg (le_min (Finset.sum_nonneg (fun k _ => hx k)) zero_le_one) hδ.le)
                              (mul_nonneg (by positivity) (Finset.sum_nonneg (fun k _ => hgnn k))))
                      _ = (∑ b, min (prefixUsage x p b) 1) / δ + (2*C/γ) *
                            ∑ b, ∑ k ∈ Finset.univ.filter (fun k : Fin n => p[k.val]? = some b), g k := by
                          rw [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
                      _ ≤ (∑ k, min (x k) 1) / δ + (2 * C / γ) * ∑ k, g k := by
                          have := div_le_div_of_nonneg_right h1 hδ.le
                          have := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 2*C/γ)
                          linarith
                  set A : ℝ := (∑ k, min (x k) 1) / δ + (2 * C / γ) * ∑ k, g k with hA
                  have hA0 : 0 ≤ A := add_nonneg
                    (div_nonneg (Finset.sum_nonneg (fun k _ => le_min (hx k) zero_le_one)) hδ.le)
                    (mul_nonneg (by positivity) (Finset.sum_nonneg (fun k _ => hgnn k)))
                  have hind : ∀ t, ((bgPrefix μ C γ x t).toFinset.card : ℝ) ≤ A + 1 +
                      ((Finset.univ.filter (fun k : Fin n => (k:ℕ) < t ∧ γ / (2*C) < g k)).card : ℝ) := by
                    intro t
                    induction t with
                    | zero => simp [bgPrefix]; positivity
                    | succ t ih =>
                      have hcnt : (Finset.univ.filter (fun k : Fin n => (k:ℕ) < t ∧ γ / (2*C) < g k)).card ≤
                          (Finset.univ.filter (fun k : Fin n => (k:ℕ) < t+1 ∧ γ / (2*C) < g k)).card := by
                        apply Finset.card_le_card
                        intro k
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                        rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
                      have hcntR := (Nat.cast_le (α := ℝ)).2 hcnt
                      by_cases h : t < n
                      · rw [hstep t h]
                        set c := bgChoice μ C γ x (bgPrefix μ C γ x t) ⟨t, h⟩ with hcdef
                        have hins : (bgPrefix μ C γ x t ++ [c]).toFinset = insert c (bgPrefix μ C γ x t).toFinset := by
                          ext b; simp [or_comm]
                        rw [hins]
                        by_cases hc : c ∈ (bgPrefix μ C γ x t).toFinset
                        · rw [Finset.insert_eq_of_mem hc]; linarith
                        · rw [Finset.card_insert_of_notMem hc]
                          push_cast
                          by_cases hH : γ / (2*C) < g ⟨t,h⟩
                          · have hcnt2 : (Finset.univ.filter (fun k : Fin n => (k:ℕ) < t ∧ γ / (2*C) < g k)).card + 1 ≤
                                (Finset.univ.filter (fun k : Fin n => (k:ℕ) < t+1 ∧ γ / (2*C) < g k)).card := by
                              rw [← Finset.card_insert_of_notMem (s := Finset.univ.filter
                                (fun k : Fin n => (k:ℕ) < t ∧ γ / (2*C) < g k)) (a := ⟨t,h⟩) (by simp)]
                              apply Finset.card_le_card
                              intro k
                              simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
                              rintro (rfl | ⟨h1, h2⟩)
                              · exact ⟨by simp, hH⟩
                              · exact ⟨by omega, h2⟩
                            have := (Nat.cast_le (α := ℝ)).2 hcnt2
                            push_cast at this
                            linarith
                          · push Not at hH
                            have := hK t h (by simpa [prefixOpened] using hc) hH
                            have : (0:ℝ) ≤ ((Finset.univ.filter (fun k : Fin n => (k:ℕ) < t+1 ∧ γ / (2*C) < g k)).card : ℝ) :=
                              Nat.cast_nonneg _
                            linarith
                      · rw [hstop t (by omega)]; linarith
                  have hH : ((Finset.univ.filter (fun k : Fin n => (k:ℕ) < n ∧ γ / (2*C) < g k)).card : ℝ) ≤
                      (2*C/γ) * ∑ k, g k := by
                    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
                    calc ∑ k ∈ Finset.univ.filter (fun k : Fin n => (k:ℕ) < n ∧ γ / (2*C) < g k), ((1:ℕ):ℝ)
                        ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n => (k:ℕ) < n ∧ γ / (2*C) < g k), (2*C/γ) * g k := by
                          apply Finset.sum_le_sum
                          intro k hk
                          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                          have key : (2*C/γ) * (γ/(2*C)) = 1 := by field_simp
                          have := mul_lt_mul_of_pos_left hk.2 (by positivity : (0:ℝ) < 2*C/γ)
                          push_cast; linarith
                      _ ≤ ∑ k, (2*C/γ) * g k :=
                          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                            (fun k _ _ => mul_nonneg (by positivity) (hgnn k))
                  have hfin := hind n
                  have hop := (Nat.cast_le (α := ℝ)).2 hopen_le
                  have h4 : 4 * C / γ * ∑ k, g k = 2*C/γ * ∑ k, g k + 2*C/γ * ∑ k, g k := by ring
                  show (numOpened (bgRule μ C γ) x : ℝ) ≤ 1 + (∑ k, min (x k) 1) / δ + 4 * C / γ * ∑ k, g k
                  linarith
                -- (B1) broken bins are charged to breaking items (any rule)
                have hB1 : ∀ (a : Rule n) (x : Fin n → ℝ), (∀ k, 0 ≤ x k) →
                    (numBroken a x : ℝ) ≤
                      ∑ k, Set.indicator {y : Fin n → ℝ | 1 - usage a y (a k y) k < y k} (fun _ => (1:ℝ)) x := by
                  intro a x _hx
                  classical
                  have hstep : ∀ (j : Fin n) (t : ℕ) (ht : t < n), usage a x j (t+1) =
                      usage a x j t + (if a ⟨t, ht⟩ x = j then x ⟨t, ht⟩ else 0) := by
                    intro j t ht
                    simp only [usage, Finset.sum_filter]
                    rw [show (if a ⟨t, ht⟩ x = j then x ⟨t, ht⟩ else 0) = ∑ k : Fin n,
                        (if k = ⟨t, ht⟩ then (if a k x = j then x k else 0) else 0) by
                          rw [Finset.sum_ite_eq']; simp]
                    rw [← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun k _ => ?_
                    by_cases h1 : (k:ℕ) < t
                    · have h3 : k ≠ ⟨t, ht⟩ := by intro h; subst h; simp at h1
                      have h4 : (k:ℕ) < t + 1 := by omega
                      simp [h1, h3, h4]
                    · by_cases h2 : (k:ℕ) = t
                      · have h3 : k = ⟨t, ht⟩ := Fin.ext h2
                        subst h3; simp
                      · have h4 : ¬ (k:ℕ) < t + 1 := by omega
                        have h3 : k ≠ ⟨t, ht⟩ := fun h => h2 (by rw [h])
                        simp [h1, h4, h3]
                  have h0 : ∀ j : Fin n, usage a x j 0 = 0 := by
                    intro j; simp [usage]
                  have hex : ∀ j ∈ Finset.univ.filter (fun j : Fin n => 1 < usage a x j n),
                      ∃ k ∈ Finset.univ.filter (fun k : Fin n => 1 - usage a x (a k x) k < x k), a k x = j := by
                    intro j hj
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                    have hP : ∃ t, 1 < usage a x j t := ⟨n, hj⟩
                    have hmin := Nat.find_min' hP hj
                    have hspec := Nat.find_spec hP
                    have hne : Nat.find hP ≠ 0 := by
                      intro h; rw [h, h0] at hspec; linarith
                    obtain ⟨s, hs⟩ : ∃ s, Nat.find hP = s + 1 := ⟨Nat.find hP - 1, by omega⟩
                    have hsn : s < n := by omega
                    have hns : ¬ 1 < usage a x j s := Nat.find_min hP (by omega)
                    rw [hs, hstep j s hsn] at hspec
                    by_cases ha : a ⟨s, hsn⟩ x = j
                    · refine ⟨⟨s, hsn⟩, ?_, ha⟩
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ha]
                      rw [if_pos ha] at hspec
                      show 1 - usage a x j s < x ⟨s, hsn⟩
                      linarith
                    · rw [if_neg ha] at hspec; exact absurd (by linarith) hns
                  have hsub : Finset.univ.filter (fun j : Fin n => 1 < usage a x j n) ⊆
                      (Finset.univ.filter (fun k : Fin n => 1 - usage a x (a k x) k < x k)).image
                        (fun k => a k x) := by
                    intro j hj
                    obtain ⟨k, hk, hkj⟩ := hex j hj
                    exact Finset.mem_image.mpr ⟨k, hk, hkj⟩
                  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
                  have hsum : ∑ k, Set.indicator {y : Fin n → ℝ | 1 - usage a y (a k y) k < y k}
                      (fun _ => (1:ℝ)) x =
                      ((Finset.univ.filter (fun k : Fin n => 1 - usage a x (a k x) k < x k)).card : ℝ) := by
                    simp [Set.indicator_apply, Finset.sum_boole]
                  rw [hsum]
                  unfold numBroken
                  exact_mod_cast hcard
                -- (B2) independence: the breaking probability is the conditional overflow probability
                have hB2 : ∀ (a : Rule n), MeasurableRule a → Nonanticipative a → ∀ k : Fin n,
                    ∫ x, Set.indicator {y : Fin n → ℝ | 1 - usage a y (a k y) k < y k} (fun _ => (1:ℝ)) x
                        ∂(Measure.pi μ) =
                      ∫ x, overflowProb (μ k) (usage a x (a k x) k) ∂(Measure.pi μ) := by
                  intro a ha hna k
                  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hexp i).2.1
                  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := k.pos; omega⟩
                  set U : (Fin (m+1) → ℝ) → ℝ := fun x => usage a x (a k x) k with hUdef
                  have hUeq : ∀ x x' : Fin (m+1) → ℝ, (∀ j : Fin (m+1), j < k → x j = x' j) → U x = U x' := by
                    intro x x' hxx
                    have hak : a k x = a k x' := hna k x x' hxx
                    simp only [hUdef, usage, hak]
                    apply Finset.sum_congr
                    · ext j
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                      constructor
                      · rintro ⟨h1, h2⟩
                        refine ⟨h1, ?_⟩
                        rw [← h2]; symm
                        exact hna j x x' (fun i hi => hxx i (lt_trans hi h1))
                      · rintro ⟨h1, h2⟩
                        refine ⟨h1, ?_⟩
                        rw [← h2]
                        exact hna j x x' (fun i hi => hxx i (lt_trans hi h1))
                    · intro j hj
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                      exact hxx j hj.1
                  have hUm : Measurable U := by
                    have hform : U = fun x => ∑ j : Fin (m+1),
                        (if a k x = j then (∑ i : Fin (m+1), (if (i:ℕ) < (k:ℕ) then (if a i x = j then x i else 0) else 0)) else 0) := by
                      funext x
                      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, hUdef, usage, Finset.sum_filter]
                      apply Finset.sum_congr rfl
                      intro i _
                      split_ifs <;> simp_all
                    rw [hform]
                    refine Finset.measurable_sum _ (fun j _ => ?_)
                    refine Measurable.ite (ha k j) (Finset.measurable_sum _ (fun i _ => ?_)) measurable_const
                    by_cases hik : (i:ℕ) < (k:ℕ)
                    · simp only [hik, if_true]
                      exact Measurable.ite (ha i j) (measurable_pi_apply i) measurable_const
                    · simp only [hik, if_false]; exact measurable_const
                  have hovfm : Measurable (fun s : ℝ => overflowProb (μ k) s) := by
                    apply Monotone.measurable
                    intro s s' hss
                    unfold overflowProb
                    exact measureReal_mono (Set.Ioi_subset_Ioi (by linarith))
                  set ν : Measure (Fin m → ℝ) := Measure.pi fun j => μ (k.succAbove j) with hν
                  have hmp := (measurePreserving_piFinSuccAbove μ k).symm
                  have hsymm : ∀ t (y : Fin m → ℝ), (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) k).symm (t, y)
                      = Fin.insertNth k t y := fun t y => rfl
                  have hins : ∀ t (y : Fin m → ℝ), U (Fin.insertNth k t y) = U (Fin.insertNth k 0 y) := by
                    intro t y
                    apply hUeq
                    intro j hj
                    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt hj)
                    simp [Fin.insertNth_apply_succAbove]
                  have hSm : MeasurableSet {y : Fin (m+1) → ℝ | 1 - U y < y k} :=
                    measurableSet_lt (measurable_const.sub hUm) (measurable_pi_apply k)
                  rw [← hmp.integral_comp' (fun x => Set.indicator {y : Fin (m+1) → ℝ | 1 - U y < y k}
                      (fun _ => (1:ℝ)) x)]
                  rw [← hmp.integral_comp' (fun x => overflowProb (μ k) (U x))]
                  rw [integral_prod_symm, integral_prod_symm]
                  · apply integral_congr_ae
                    filter_upwards with y
                    simp only [hsymm, hins]
                    rw [integral_const]
                    have : (fun t => Set.indicator {y : Fin (m+1) → ℝ | 1 - U y < y k} (fun _ => (1:ℝ))
                        (Fin.insertNth k t y)) = Set.indicator (Set.Ioi (1 - U (Fin.insertNth k 0 y)))
                        (fun _ => (1:ℝ)) := by
                      funext t
                      simp only [Set.indicator, Set.mem_ofPred_eq, hins, Fin.insertNth_apply_same, Set.mem_Ioi]
                    rw [this, integral_indicator_const _ measurableSet_Ioi]
                    simp [overflowProb]
                  · apply Integrable.of_bound (C := 1)
                    · exact ((hovfm.comp hUm).comp (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) k).symm.measurable).aestronglyMeasurable
                    · filter_upwards with z
                      rw [Real.norm_eq_abs, abs_le]
                      unfold overflowProb
                      constructor
                      · exact le_trans (by norm_num) measureReal_nonneg
                      · exact measureReal_le_one
                  · apply Integrable.of_bound (C := 1)
                    · exact (((measurable_const.indicator hSm)).comp (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) k).symm.measurable).aestronglyMeasurable
                    · filter_upwards with z
                      simp only [Set.indicator]
                      split_ifs <;> simp
                -- (B3) Budgeted Greedy's risk is budgeted per bin
                have hB3 : ∀ γ : ℝ, 0 < γ → ∀ x : Fin n → ℝ, (∀ k, 0 ≤ x k) →
                    ∑ k, overflowProb (μ k) (usage (bgRule μ C γ) x (bgRule μ C γ k x) k) ≤
                      (γ / C) * (numOpened (bgRule μ C γ) x : ℝ) + ∑ k, overflowProb (μ k) 0 := by
                  intro γ hγ x _
                  classical
                  have hγC : 0 ≤ γ / C := div_nonneg hγ.le (by linarith)
                  have hovfnn : ∀ (k : Fin n) s, 0 ≤ overflowProb (μ k) s := fun k s => measureReal_nonneg
                  have hstep : ∀ t (h : t < n), bgPrefix μ C γ x (t+1) =
                      bgPrefix μ C γ x t ++ [bgChoice μ C γ x (bgPrefix μ C γ x t) ⟨t, h⟩] := by
                    intro t h; simp [bgPrefix, h]
                  have hstop : ∀ t, ¬ t < n → bgPrefix μ C γ x (t+1) = bgPrefix μ C γ x t := by
                    intro t h; simp [bgPrefix, h]
                  have hlen : ∀ t, (bgPrefix μ C γ x t).length = min t n := by
                    intro t
                    induction t with
                    | zero => simp [bgPrefix]
                    | succ t ih =>
                      by_cases h : t < n
                      · rw [hstep t h]; simp [ih]; omega
                      · rw [hstop t h, ih]; omega
                  have hpre : ∀ t s, t ≤ s → bgPrefix μ C γ x t <+: bgPrefix μ C γ x s := by
                    intro t s hts
                    induction s, hts using Nat.le_induction with
                    | base => exact List.prefix_refl _
                    | succ s _ ih =>
                      refine ih.trans ?_
                      by_cases h : s < n
                      · rw [hstep s h]; exact List.prefix_append _ _
                      · rw [hstop s h]
                  have hrule : ∀ k : Fin n, (bgPrefix μ C γ x n)[k.val]? = some (bgRule μ C γ k x) := by
                    intro k
                    have h1 : (bgPrefix μ C γ x (k.val+1))[k.val]? = (bgPrefix μ C γ x n)[k.val]? := by
                      obtain ⟨u, hu⟩ := hpre (k.val+1) n k.isLt
                      rw [← hu, List.getElem?_append_left (by rw [hlen]; omega)]
                    have h2 : k.val < (bgPrefix μ C γ x n).length := by rw [hlen]; omega
                    unfold bgRule
                    rw [h1, List.getElem?_eq_getElem h2]
                    rfl
                  -- bins not in a prefix carry no load/risk
                  have hnot : ∀ (p : List (Fin n)) (b : Fin n), b ∉ p.toFinset →
                      prefixRisk μ x p b = 0 ∧ prefixUsage x p b = 0 := by
                    intro p b hb
                    have hf : ∀ k : Fin n, ¬ p[k.val]? = some b := by
                      intro k hk; exact hb (List.mem_toFinset.2 (List.mem_of_getElem? hk))
                    constructor
                    · unfold prefixRisk; exact Finset.sum_eq_zero (fun k hk => absurd (Finset.mem_filter.1 hk).2 (hf k))
                    · unfold prefixUsage; exact Finset.sum_eq_zero (fun k hk => absurd (Finset.mem_filter.1 hk).2 (hf k))
                  -- choice dichotomy
                  have hchoice : ∀ (p : List (Fin n)) (i : Fin n), p.length < n →
                      (prefixRisk μ x p (bgChoice μ C γ x p i) +
                          overflowProb (μ i) (prefixUsage x p (bgChoice μ C γ x p i)) ≤ γ / C) ∨
                        bgChoice μ C γ x p i ∉ p.toFinset := by
                    intro p i hp
                    unfold bgChoice
                    dsimp only
                    split_ifs with he hu
                    · left
                      have := Finset.min'_mem _ he
                      rw [Finset.mem_filter] at this
                      exact this.2.2
                    · right
                      have := Finset.min'_mem _ hu
                      rw [Finset.mem_filter] at this
                      exact this.2
                    · exfalso
                      have hall : (Finset.univ : Finset (Fin n)) ⊆ p.toFinset := by
                        intro j _
                        by_contra hj
                        exact hu ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
                      have := Finset.card_le_card hall
                      have := List.toFinset_card_le p
                      simp at *
                      omega
                  -- generic append splitting
                  have hsplit : ∀ (p : List (Fin n)) (c b : Fin n) (h : p.length < n) (g : Fin n → ℝ),
                      ∑ k : Fin n, (if (p ++ [c])[k.val]? = some b then g k else 0) =
                        ∑ k : Fin n, (if p[k.val]? = some b then g k else 0) +
                          (if c = b then g ⟨p.length, h⟩ else 0) := by
                    intro p c b h g
                    have : (if c = b then g ⟨p.length, h⟩ else 0) =
                        ∑ k : Fin n, if k = ⟨p.length, h⟩ then (if c = b then g k else 0) else 0 := by
                      rw [Finset.sum_ite_eq']; simp
                    rw [this, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl (fun k _ => ?_)
                    rcases lt_trichotomy k.val p.length with hk | hk | hk
                    · have hne : k ≠ ⟨p.length, h⟩ := fun e => by rw [e] at hk; simp at hk
                      rw [List.getElem?_append_left hk]; simp [hne]
                    · have he : k = ⟨p.length, h⟩ := Fin.ext hk
                      rw [List.getElem?_append_right (le_of_eq hk.symm), List.getElem?_eq_none (le_of_eq hk.symm)]
                      subst he; simp
                    · have hne : k ≠ ⟨p.length, h⟩ := fun e => by rw [e] at hk; simp at hk
                      rw [List.getElem?_append_right hk.le, List.getElem?_eq_none hk.le]
                      have : [c][k.val - p.length]? = none := List.getElem?_eq_none (by simp; omega)
                      rw [this]; simp [hne]
                  let A : List (Fin n) → Fin n → ℝ := fun p b =>
                    ∑ k : Fin n, if p[k.val]? = some b then overflowProb (μ k) 0 else 0
                  have hAnn : ∀ p b, 0 ≤ A p b := fun p b =>
                    Finset.sum_nonneg (fun k _ => by split_ifs <;> simp [hovfnn])
                  have hriskapp : ∀ (p : List (Fin n)) (c b : Fin n) (h : p.length < n),
                      prefixRisk μ x (p ++ [c]) b = prefixRisk μ x p b +
                        (if c = b then overflowProb (μ ⟨p.length, h⟩) (prefixUsage x p b) else 0) := by
                    intro p c b h
                    unfold prefixRisk
                    rw [Finset.sum_filter, Finset.sum_filter]
                    have : ∑ k : Fin n, (if (p ++ [c])[k.val]? = some b then
                          overflowProb (μ k) (prefixUsage x ((p ++ [c]).take k.val) b) else 0) =
                        ∑ k : Fin n, (if (p ++ [c])[k.val]? = some b then
                          overflowProb (μ k) (prefixUsage x (p.take k.val) b) else 0) := by
                      refine Finset.sum_congr rfl (fun k _ => ?_)
                      split_ifs with hk
                      · have : k.val < (p ++ [c]).length := by
                          by_contra hc; rw [List.getElem?_eq_none (by omega)] at hk; simp at hk
                        simp at this
                        rw [List.take_append_of_le_length (by omega)]
                      · rfl
                    rw [this, hsplit p c b h]
                    simp
                  have hAapp : ∀ (p : List (Fin n)) (c b : Fin n) (h : p.length < n),
                      A (p ++ [c]) b = A p b + (if c = b then overflowProb (μ ⟨p.length, h⟩) 0 else 0) := by
                    intro p c b h
                    exact hsplit p c b h _
                  -- invariant
                  have hinv : ∀ t b, prefixRisk μ x (bgPrefix μ C γ x t) b ≤ γ / C + A (bgPrefix μ C γ x t) b := by
                    intro t
                    induction t with
                    | zero =>
                      intro b
                      show prefixRisk μ x [] b ≤ γ / C + A [] b
                      rw [(hnot [] b (by simp)).1]
                      linarith [hAnn [] b]
                    | succ t ih =>
                      intro b
                      by_cases h : t < n
                      · rw [hstep t h]
                        have hl : (bgPrefix μ C γ x t).length < n := by rw [hlen]; omega
                        have hlt : (bgPrefix μ C γ x t).length = t := by rw [hlen]; omega
                        rw [hriskapp _ _ b hl, hAapp _ _ b hl]
                        by_cases hcb : bgChoice μ C γ x (bgPrefix μ C γ x t) ⟨t, h⟩ = b
                        · rw [if_pos hcb, if_pos hcb]
                          have hfin : (⟨(bgPrefix μ C γ x t).length, hl⟩ : Fin n) = ⟨t, h⟩ := Fin.ext hlt
                          rw [hfin]
                          rcases hchoice (bgPrefix μ C γ x t) ⟨t, h⟩ hl with hc | hc
                          · rw [hcb] at hc
                            linarith [hAnn (bgPrefix μ C γ x t) b, hovfnn ⟨t, h⟩ 0]
                          · rw [hcb] at hc
                            obtain ⟨h1, h2⟩ := hnot _ _ hc
                            rw [h1, h2]
                            linarith [hAnn (bgPrefix μ C γ x t) b]
                        · rw [if_neg hcb, if_neg hcb]
                          simpa using ih b
                      · rw [hstop t h]; exact ih b
                  have hu : ∀ (k j : Fin n), usage (bgRule μ C γ) x j k =
                      prefixUsage x ((bgPrefix μ C γ x n).take k.val) j := by
                    intro k j
                    unfold usage prefixUsage
                    refine Finset.sum_congr (Finset.filter_congr ?_) (fun _ _ => rfl)
                    intro m _
                    rw [List.getElem?_take]
                    by_cases hm : m.val < k.val
                    · rw [if_pos hm, hrule m]; simp [hm]
                    · rw [if_neg hm]; simp [hm]
                  have hLHS : ∑ k, overflowProb (μ k) (usage (bgRule μ C γ) x (bgRule μ C γ k x) k) =
                      ∑ b, prefixRisk μ x (bgPrefix μ C γ x n) b := by
                    simp only [prefixRisk, Finset.sum_filter]
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl (fun k _ => ?_)
                    simp only [hrule k, Option.some.injEq]
                    rw [Finset.sum_ite_eq]
                    simp [hu]
                  have hsub : ∑ b, prefixRisk μ x (bgPrefix μ C γ x n) b =
                      ∑ b ∈ (bgPrefix μ C γ x n).toFinset, prefixRisk μ x (bgPrefix μ C γ x n) b := by
                    symm
                    refine Finset.sum_subset (Finset.subset_univ _) (fun b _ hb => (hnot _ b hb).1)
                  have hcard : numOpened (bgRule μ C γ) x = (bgPrefix μ C γ x n).toFinset.card := by
                    unfold numOpened
                    congr 1
                    ext b
                    simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset]
                    constructor
                    · rintro ⟨i, rfl⟩; exact List.mem_of_getElem? (hrule i)
                    · intro hb
                      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hb
                      have hil : i < n := by
                        have := (List.getElem?_eq_some_iff.1 hi).1
                        rw [hlen] at this; omega
                      refine ⟨⟨i, hil⟩, ?_⟩
                      have := hrule ⟨i, hil⟩
                      simp only at this
                      rw [hi] at this
                      exact (Option.some.inj this).symm
                  have hAsum : ∑ b, A (bgPrefix μ C γ x n) b = ∑ k, overflowProb (μ k) 0 := by
                    simp only [A]
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl (fun k _ => ?_)
                    simp only [hrule k, Option.some.injEq]
                    rw [Finset.sum_ite_eq]
                    simp
                  rw [hLHS, hsub, hcard]
                  calc ∑ b ∈ (bgPrefix μ C γ x n).toFinset, prefixRisk μ x (bgPrefix μ C γ x n) b
                      ≤ ∑ b ∈ (bgPrefix μ C γ x n).toFinset, (γ / C + A (bgPrefix μ C γ x n) b) :=
                        Finset.sum_le_sum (fun b _ => hinv n b)
                    _ = γ / C * ((bgPrefix μ C γ x n).toFinset.card : ℝ) +
                          ∑ b ∈ (bgPrefix μ C γ x n).toFinset, A (bgPrefix μ C γ x n) b := by
                        rw [Finset.sum_add_distrib]; simp [mul_comm]
                    _ ≤ γ / C * ((bgPrefix μ C γ x n).toFinset.card : ℝ) + ∑ b, A (bgPrefix μ C γ x n) b := by
                        exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                          (fun b _ _ => hAnn _ b)) _
                    _ = _ := by rw [hAsum]
                have hbgna : ∀ γ : ℝ, Nonanticipative (bgRule μ C γ) := by
                  intro γ
                  classical
                  have hchoice : ∀ (p : List (Fin n)) (i : Fin n) (x y : Fin n → ℝ),
                      (∀ j, (prefixUsage x p j ≤ 1 ∧ prefixRisk μ x p j + overflowProb (μ i) (prefixUsage x p j) ≤ γ / C) ↔
                            (prefixUsage y p j ≤ 1 ∧ prefixRisk μ y p j + overflowProb (μ i) (prefixUsage y p j) ≤ γ / C)) →
                      bgChoice μ C γ x p i = bgChoice μ C γ y p i := by
                    intro p i x y h
                    have hf : ((prefixOpened p).filter fun j => prefixUsage x p j ≤ 1 ∧ prefixRisk μ x p j + overflowProb (μ i) (prefixUsage x p j) ≤ γ / C)
                        = ((prefixOpened p).filter fun j => prefixUsage y p j ≤ 1 ∧ prefixRisk μ y p j + overflowProb (μ i) (prefixUsage y p j) ≤ γ / C) := by
                      ext j; simp only [Finset.mem_filter]; rw [h j]
                    unfold bgChoice
                    simp only [hf]
                  have hUeq : ∀ (p : List (Fin n)) (j : Fin n) (x y : Fin n → ℝ),
                      (∀ k : Fin n, (k : ℕ) < p.length → x k = y k) → prefixUsage x p j = prefixUsage y p j := by
                    intro p j x y h
                    unfold prefixUsage
                    refine Finset.sum_congr rfl (fun k hk => ?_)
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hk
                    exact h k hlt
                  have hReq : ∀ (p : List (Fin n)) (j : Fin n) (x y : Fin n → ℝ),
                      (∀ k : Fin n, (k : ℕ) < p.length → x k = y k) → prefixRisk μ x p j = prefixRisk μ y p j := by
                    intro p j x y h
                    unfold prefixRisk
                    refine Finset.sum_congr rfl (fun k _ => ?_)
                    rw [hUeq (p.take k) j x y (fun m hm => h m (by
                      simp only [List.length_take] at hm; omega))]
                  have hlen : ∀ (x : Fin n → ℝ) (t : ℕ), (bgPrefix μ C γ x t).length ≤ t := by
                    intro x t
                    induction t with
                    | zero => simp [bgPrefix]
                    | succ t ih =>
                      by_cases ht : t < n
                      · simp [bgPrefix, ht]; omega
                      · simp [bgPrefix, ht]; omega
                  have hpre : ∀ (x y : Fin n → ℝ) (t : ℕ), (∀ k : Fin n, (k : ℕ) < t → x k = y k) →
                      bgPrefix μ C γ x (t+1) = bgPrefix μ C γ y (t+1) := by
                    intro x y t
                    induction t with
                    | zero =>
                      intro h
                      by_cases h0 : 0 < n
                      · simp only [bgPrefix, h0, dif_pos]
                        congr 2
                        all_goals (apply hchoice; intro j; rw [hUeq [] j x y (fun k hk => by simp at hk), hReq [] j x y (fun k hk => by simp at hk)])
                      · simp [bgPrefix, h0]
                    | succ t ih =>
                      intro h
                      have ih' := ih (fun k hk => h k (by omega))
                      by_cases ht : t + 1 < n
                      · have e1 : bgPrefix μ C γ x (t + 1 + 1) = bgPrefix μ C γ x (t+1) ++
                            [bgChoice μ C γ x (bgPrefix μ C γ x (t+1)) ⟨t+1, ht⟩] := by
                          rw [bgPrefix]; simp [ht]
                        have e2 : bgPrefix μ C γ y (t + 1 + 1) = bgPrefix μ C γ y (t+1) ++
                            [bgChoice μ C γ y (bgPrefix μ C γ y (t+1)) ⟨t+1, ht⟩] := by
                          rw [bgPrefix]; simp [ht]
                        rw [e1, e2, ← ih']
                        congr 2
                        apply hchoice
                        have hl := hlen x (t+1)
                        have hxy : ∀ k : Fin n, (k : ℕ) < (bgPrefix μ C γ x (t+1)).length → x k = y k :=
                          fun k hk => h k (by omega)
                        intro j
                        rw [hUeq _ j x y hxy, hReq _ j x y hxy]
                      · have e1 : bgPrefix μ C γ x (t + 1 + 1) = bgPrefix μ C γ x (t+1) := by
                          rw [bgPrefix]; simp [ht]
                        have e2 : bgPrefix μ C γ y (t + 1 + 1) = bgPrefix μ C γ y (t+1) := by
                          rw [bgPrefix]; simp [ht]
                        rw [e1, e2, ih']
                  intro i x y h
                  unfold bgRule
                  rw [hpre x y i.val (fun k hk => h k (Fin.lt_def.mpr hk))]
                -- assembly
                have : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hexp i).2.1
                have hrpos : ∀ k, 0 < rates k := fun k => (hexp k).1
                have hovfmeas : ∀ k, Measurable (overflowProb (μ k)) := by
                  intro k
                  apply Monotone.measurable
                  intro s t hst
                  unfold overflowProb
                  apply measureReal_mono _ (measure_ne_top _ _)
                  intro y hy
                  simp only [Set.mem_Ioi] at hy ⊢
                  linarith
                have hUmeas : ∀ a : Rule n, MeasurableRule a → ∀ k : Fin n,
                    Measurable (fun x => usage a x (a k x) k) := by
                  intro a ha k
                  have hfib : ∀ m j, Measurable (fun x : Fin n → ℝ => if a m x = j then (1:ℝ) else 0) := by
                    intro m j
                    exact Measurable.ite (ha m j) measurable_const measurable_const
                  have hrw : (fun x => usage a x (a k x) k) = fun x => ∑ j : Fin n,
                      (if a k x = j then (1:ℝ) else 0) *
                        ∑ m : Fin n, (if (m : ℕ) < k then (1:ℝ) else 0) * ((if a m x = j then (1:ℝ) else 0) * x m) := by
                    funext x
                    rw [Finset.sum_eq_single (a k x)]
                    · simp only [if_true, one_mul, usage]
                      rw [Finset.sum_filter]
                      apply Finset.sum_congr rfl
                      intro m _
                      by_cases h1 : (m : ℕ) < k <;> by_cases h2 : a m x = a k x <;> simp [h1, h2]
                    · intro j _ hj
                      rw [if_neg (Ne.symm hj)]; ring
                    · intro h; exact absurd (Finset.mem_univ _) h
                  rw [hrw]
                  refine Finset.measurable_sum _ (fun j _ => (hfib k j).mul ?_)
                  refine Finset.measurable_sum _ (fun m _ => measurable_const.mul ((hfib m j).mul (measurable_pi_apply m)))
                have hqnn : ∀ k, 0 ≤ ∫ x, min (x k) 1 ∂(Measure.pi μ) := by
                  intro k
                  apply integral_nonneg_of_ae
                  filter_upwards [hnn] with x hx
                  exact le_min (hx k) zero_le_one
                have hG : ∀ γ δ : ℝ, 0 < γ → 0 < δ → δ ≤ 1 / 2 →
                    cost μ C (bgRule μ C γ) ≤ (1 + γ) * (1 + (∑ k, ∫ x, min (x k) 1 ∂(Measure.pi μ)) / δ +
                      (4 * C / γ) * ∑ k, Real.exp (-rates k * (1 - δ))) + C * ∑ k, Real.exp (-rates k) := by
                  intro γ δ hγ hδ hδ2
                  have hbm := hbgmeas γ
                  have hEN : ∫ x, (numOpened (bgRule μ C γ) x : ℝ) ∂(Measure.pi μ) ≤
                      1 + (∑ k, ∫ x, min (x k) 1 ∂(Measure.pi μ)) / δ +
                        (4 * C / γ) * ∑ k, Real.exp (-rates k * (1 - δ)) := by
                    have hint2 : Integrable (fun x : Fin n → ℝ => 1 + (∑ k, min (x k) 1) / δ +
                        (4 * C / γ) * ∑ k, Real.exp (-rates k * (1 - δ))) (Measure.pi μ) :=
                      ((integrable_const _).add ((integrable_finset_sum _ (fun k _ => hintmin k)).div_const _)).add
                        (integrable_const _)
                    calc ∫ x, (numOpened (bgRule μ C γ) x : ℝ) ∂(Measure.pi μ)
                        ≤ ∫ x, (1 + (∑ k, min (x k) 1) / δ +
                            (4 * C / γ) * ∑ k, Real.exp (-rates k * (1 - δ))) ∂(Measure.pi μ) := by
                          apply integral_mono_ae (hintO _ hbm) hint2
                          filter_upwards [hnn] with x hx
                          exact hO γ δ hγ hδ hδ2 x hx
                      _ = _ := by
                          have i1 : Integrable (fun x : Fin n → ℝ => (∑ k, min (x k) 1) / δ) (Measure.pi μ) :=
                            (integrable_finset_sum _ (fun k _ => hintmin k)).div_const _
                          have i2 : Integrable (fun x : Fin n → ℝ => 1 + (∑ k, min (x k) 1) / δ) (Measure.pi μ) :=
                            (integrable_const _).add i1
                          rw [integral_add i2 (integrable_const _), integral_add (integrable_const _) i1,
                            integral_div, integral_finset_sum _ (fun k _ => hintmin k)]
                          simp
                  have hindint : ∀ k : Fin n, Integrable (Set.indicator {y : Fin n → ℝ |
                      1 - usage (bgRule μ C γ) y (bgRule μ C γ k y) k < y k} (fun _ => (1:ℝ))) (Measure.pi μ) := by
                    intro k
                    exact (integrable_const (1:ℝ)).indicator
                      (measurableSet_lt (measurable_const.sub (hUmeas _ hbm k)) (measurable_pi_apply k))
                  have hovfint : ∀ k : Fin n, Integrable (fun x => overflowProb (μ k)
                      (usage (bgRule μ C γ) x (bgRule μ C γ k x) k)) (Measure.pi μ) := by
                    intro k
                    refine Integrable.of_bound (C := 1)
                      ((hovfmeas k).comp (hUmeas _ hbm k)).aestronglyMeasurable ?_
                    filter_upwards with x
                    rw [Real.norm_eq_abs, abs_of_nonneg (hovf01 k _).1]
                    exact (hovf01 k _).2
                  have hEB : ∫ x, (numBroken (bgRule μ C γ) x : ℝ) ∂(Measure.pi μ) ≤
                      (γ / C) * ∫ x, (numOpened (bgRule μ C γ) x : ℝ) ∂(Measure.pi μ) +
                        ∑ k, Real.exp (-rates k) := by
                    calc ∫ x, (numBroken (bgRule μ C γ) x : ℝ) ∂(Measure.pi μ)
                        ≤ ∫ x, ∑ k, Set.indicator {y : Fin n → ℝ |
                            1 - usage (bgRule μ C γ) y (bgRule μ C γ k y) k < y k} (fun _ => (1:ℝ)) x
                            ∂(Measure.pi μ) := by
                          apply integral_mono_ae (hintB _ hbm) (integrable_finset_sum _ (fun k _ => hindint k))
                          filter_upwards [hnn] with x hx
                          exact hB1 _ x hx
                      _ = ∑ k, ∫ x, overflowProb (μ k)
                            (usage (bgRule μ C γ) x (bgRule μ C γ k x) k) ∂(Measure.pi μ) := by
                          rw [integral_finset_sum _ (fun k _ => hindint k)]
                          exact Finset.sum_congr rfl (fun k _ => hB2 _ hbm (hbgna γ) k)
                      _ = ∫ x, ∑ k, overflowProb (μ k)
                            (usage (bgRule μ C γ) x (bgRule μ C γ k x) k) ∂(Measure.pi μ) :=
                          (integral_finset_sum _ (fun k _ => hovfint k)).symm
                      _ ≤ ∫ x, ((γ / C) * (numOpened (bgRule μ C γ) x : ℝ) + ∑ k, overflowProb (μ k) 0)
                            ∂(Measure.pi μ) := by
                          apply integral_mono_ae (integrable_finset_sum _ (fun k _ => hovfint k))
                            (((hintO _ hbm).const_mul _).add (integrable_const _))
                          filter_upwards [hnn] with x hx
                          exact hB3 γ hγ x hx
                      _ = _ := by
                          rw [integral_add ((hintO _ hbm).const_mul _) (integrable_const _), integral_const_mul]
                          simp only [integral_const, probReal_univ, one_smul]
                          congr 1
                          refine Finset.sum_congr rfl (fun k _ => ?_)
                          rw [hovf k 0 zero_le_one]; ring_nf
                  have hCpos : 0 < C := by linarith
                  rw [hcost _ hbm]
                  have h1 : C * ((γ / C) * ∫ x, (numOpened (bgRule μ C γ) x : ℝ) ∂(Measure.pi μ)) =
                      γ * ∫ x, (numOpened (bgRule μ C γ) x : ℝ) ∂(Measure.pi μ) := by
                    field_simp
                  nlinarith [mul_le_mul_of_nonneg_left hEB hCpos.le]
                -- per-item bounds
                have hLC : 2 ≤ Real.log C := by
                  rw [Real.le_log_iff_exp_le (by linarith)]; exact hC
                have hA : ∀ k δ, rates k * δ ≤ 4 →
                    Real.exp (-rates k * (1 - δ)) ≤ Real.exp 4 * Real.exp (-rates k) := by
                  intro k δ h
                  rw [← Real.exp_add]
                  apply Real.exp_le_exp.mpr
                  nlinarith
                have hB : ∀ k δ, 1 ≤ rates k → Real.log C + rates k / 4 ≤ rates k * (1 - δ) →
                    C * Real.exp (-rates k * (1 - δ)) ≤ 12 * ∫ x, min (x k) 1 ∂(Measure.pi μ) := by
                  intro k δ hr1 hcond
                  have hq' := hq k hr1
                  have hrp := hrpos k
                  have e1 : C * Real.exp (-rates k * (1 - δ)) ≤ Real.exp (-(rates k / 4)) := by
                    have : C = Real.exp (Real.log C) := (Real.exp_log (by linarith)).symm
                    rw [this, ← Real.exp_add]
                    apply Real.exp_le_exp.mpr
                    nlinarith
                  have e2 : Real.exp (-(rates k / 4)) ≤ 4 / rates k := by
                    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hrp]
                    have := Real.add_one_le_exp (rates k / 4)
                    nlinarith
                  have e3 : 4 / rates k ≤ 12 * (Real.exp (-1) / rates k) := by
                    rw [mul_div_assoc', div_le_div_iff_of_pos_right hrp]
                    have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
                    have : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
                    nlinarith [Real.exp_pos (-1)]
                  nlinarith
                have hpolicy_nn : ∀ a : Rule n, IsPolicy a → 0 ≤ cost μ C a := by
                  intro a ha
                  have := hL2 a ha
                  have : 0 ≤ C * ∑ k, Real.exp (-rates k) :=
                    mul_nonneg (by linarith) (Finset.sum_nonneg (fun k _ => (Real.exp_pos _).le))
                  linarith
                have hn0 : ∀ γ : ℝ, n = 0 → cost μ C (bgRule μ C γ) = 0 := by
                  intro γ hn
                  subst hn
                  rw [hcost _ (hbgmeas γ)]
                  simp [numOpened, numBroken]
                constructor
                · intro a ha
                  rcases Nat.eq_zero_or_pos n with hn | hn
                  · rw [hn0 2 hn]
                    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (hpolicy_nn a ha)
                  set L := Real.log C with hLdef
                  have hδ : (0:ℝ) < 1 / L := by positivity
                  have hδ2 : 1 / L ≤ 1 / 2 := by
                    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
                  have hg := hG 2 (1 / L) (by norm_num) hδ hδ2
                  have hper : ∀ k, C * Real.exp (-rates k * (1 - 1 / L)) ≤
                      Real.exp 4 * (C * Real.exp (-rates k)) + 12 * ∫ x, min (x k) 1 ∂(Measure.pi μ) := by
                    intro k
                    by_cases hk : rates k * (1 / L) ≤ 4
                    · have := hA k (1 / L) hk
                      have := hqnn k
                      nlinarith
                    · push_neg at hk
                      have hr : 4 * L < rates k := by
                        rw [mul_one_div, lt_div_iff₀ (by linarith)] at hk; linarith
                      have hrL : rates k / L ≤ rates k / 2 := by
                        apply div_le_div_of_nonneg_left (hrpos k).le (by norm_num) hLC
                      have := hB k (1 / L) (by linarith) (by
                        rw [mul_sub, mul_one, mul_one_div]; linarith)
                      have := mul_pos (Real.exp_pos 4) (mul_pos (show (0:ℝ) < C by linarith) (Real.exp_pos (-rates k)))
                      linarith
                  have hsum : C * ∑ k, Real.exp (-rates k * (1 - 1 / L)) ≤
                      Real.exp 4 * (C * ∑ k, Real.exp (-rates k)) + 12 * ∑ k, ∫ x, min (x k) 1 ∂(Measure.pi μ) := by
                    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                    exact Finset.sum_le_sum (fun k _ => by rw [← mul_assoc, mul_comm (Real.exp 4) C, mul_assoc]; linarith [hper k, show Real.exp 4 * (C * Real.exp (-rates k)) = C * (Real.exp 4 * Real.exp (-rates k)) by ring])
                  have h1 := hL1 a ha
                  have h2 := hL2 a ha
                  have h3 := hL3 a ha hn
                  have he4 : Real.exp 4 ≤ 55 := by
                    have := Real.exp_one_lt_d9
                    have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
                    rw [this]
                    have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
                    have : Real.exp 1 ≤ 2.7182818286 := by linarith
                    calc Real.exp 1 ^ 4 ≤ 2.7182818286 ^ 4 := by gcongr
                      _ ≤ 55 := by norm_num
                  set Q := ∑ k, ∫ x, min (x k) 1 ∂(Measure.pi μ)
                  set E := ∑ k, Real.exp (-rates k)
                  set Gs := ∑ k, Real.exp (-rates k * (1 - 1 / L))
                  set O := cost μ C a
                  have hd : Q / (1 / L) = L * Q := by field_simp
                  rw [hd] at hg
                  have hCG : 4 * C / 2 * Gs = 2 * (C * Gs) := by ring
                  rw [hCG] at hg
                  have hCE : 0 ≤ C * E := mul_nonneg (by linarith) (Finset.sum_nonneg (fun k _ => (Real.exp_pos _).le))
                  have hQ0 : 0 ≤ Q := Finset.sum_nonneg (fun k _ => hqnn k)
                  have hO0 : 0 ≤ O := by linarith
                  nlinarith [mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ L by linarith),
                    mul_le_mul_of_nonneg_right he4 hCE, mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ L by linarith),
                    mul_le_mul_of_nonneg_right hLC hO0]
                · intro hrates a ha
                  rcases Nat.eq_zero_or_pos n with hn | hn
                  · rw [hn0 1 hn]
                    exact mul_nonneg (by norm_num) (hpolicy_nn a ha)
                  have hg := hG 1 (1 / 4) (by norm_num) (by norm_num) (by norm_num)
                  have hper : ∀ k, C * Real.exp (-rates k * (1 - 1 / 4)) ≤
                      12 * ∫ x, min (x k) 1 ∂(Measure.pi μ) := by
                    intro k
                    have := hrates k
                    exact hB k (1 / 4) (by linarith) (by linarith)
                  have hsum : C * ∑ k, Real.exp (-rates k * (1 - 1 / 4)) ≤
                      12 * ∑ k, ∫ x, min (x k) 1 ∂(Measure.pi μ) := by
                    rw [Finset.mul_sum, Finset.mul_sum]
                    exact Finset.sum_le_sum (fun k _ => hper k)
                  have h1 := hL1 a ha
                  have h2 := hL2 a ha
                  have h3 := hL3 a ha hn
                  set Q := ∑ k, ∫ x, min (x k) 1 ∂(Measure.pi μ)
                  set E := ∑ k, Real.exp (-rates k)
                  set Gs := ∑ k, Real.exp (-rates k * (1 - 1 / 4))
                  have hd : Q / (1 / 4) = 4 * Q := by field_simp
                  rw [hd] at hg
                  have hCG : 4 * C / 1 * Gs = 4 * (C * Gs) := by ring
                  rw [hCG] at hg
                  nlinarith
