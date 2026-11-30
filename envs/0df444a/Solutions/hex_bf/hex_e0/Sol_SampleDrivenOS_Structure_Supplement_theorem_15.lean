-- Prove2me | solution 1 for SampleDrivenOS.Structure.Supplement.theorem_15
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:54:21.722452+00:00
-- url     : https://prove2.me/submissions/44cfcd6e-577d-447a-8cb0-e990d806c69d

import Definitions.hex_48.hex_d2.Def_SampleDrivenOS_Structure_Supplement_Parallel

open SampleDrivenOS
open SampleDrivenOS.Structure
open SampleDrivenOS.Structure.Supplement
set_option maxHeartbeats 0

theorem solution (N : ℕ) (I : Finset (Fin N) → Prop)
    (hI : SubsamplingSM.Offline.IsIndepSystem I)
    (p : ℝ) (hp : 0 ≤ p ∧ p < 1) (γ : ℝ) (L : PartitionLaw N)
    (hL : HasSamplePartition I γ L) (t : ℕ → ℝ) (ht : IsOptimalThresholds p t) :
    (∀ c : UnitPartition N, 0 < L.mass c → ∀ w : Fin N → ℝ, ∀ u : Fin N → ℝ,
      I (parallelOutput p t c w u)) ∧
    (∀ w : Fin N → ℝ, (∀ a, 0 ≤ w a) →
      SampleDrivenOS.Limit.sdclpValue p * γ * sampledOpt I (1 - p) w ≤ parallelMean p t L w) ∧
    ParallelCompetitive I p t L (SampleDrivenOS.Limit.sdclpValue p * γ) := by
      set_option maxHeartbeats 4000000 in
        first
        | classical
          have h1 : ∀ c : UnitPartition N, 0 < L.mass c → ∀ w : Fin N → ℝ, ∀ u : Fin N → ℝ,
              I (parallelOutput p t c w u) := by
            intro c hc w u
            apply hL.1 c hc
            intro l
            by_cases hl : l = 0
            · subst hl
              simp only [if_true]
              rw [Nat.le_zero, Finset.card_eq_zero]
              apply Finset.eq_empty_of_forall_notMem
              intro a ha
              simp only [Finset.mem_filter] at ha
              have h2 := ha.2
              have h1 := ha.1
              simp only [parallelOutput, Finset.mem_filter, Finset.mem_univ, true_and] at h1
              exact h1.1 h2
            · simp only [hl, if_false]
              rw [Finset.card_le_one]
              intro a ha b hb
              simp only [Finset.mem_filter] at ha hb
              have hab : c a = c b := ha.2.trans hb.2.symm
              have ha1 := ha.1
              have hb1 := hb.1
              simp only [parallelOutput, Finset.mem_filter, Finset.mem_univ, true_and] at ha1 hb1
              have e1 := ha1.2
              have e2 := hb1.2
              rw [hab] at e1
              rw [e1] at e2
              exact Option.some_injective _ e2
          have hZeroFeasible : SampleDrivenOS.Limit.IsSDFeasible p (fun _ _ => 0) 0 := by
            refine ⟨?_, le_refl _, zero_le_one, ?_⟩
            · refine ⟨fun _ _ _ _ => le_refl _, fun _ _ => MeasureTheory.integrableOn_zero, ?_⟩
              intro τ _ ℓ _
              simp [SampleDrivenOS.Structure.cumMass]
            · intro k _
              simp [SampleDrivenOS.Structure.Fk]
          have hValueBdd : BddAbove {α : ℝ | ∃ q : ℝ → ℕ → ℝ,
              SampleDrivenOS.Limit.IsSDFeasible p q α} := by
            refine ⟨1, ?_⟩
            rintro α ⟨q, hq⟩
            exact hq.2.2.1
          have hα : 0 ≤ SampleDrivenOS.Limit.sdclpValue p :=
            le_csSup hValueBdd ⟨fun _ _ => 0, hZeroFeasible⟩
          have hα1 : SampleDrivenOS.Limit.sdclpValue p ≤ 1 := by
            unfold SampleDrivenOS.Limit.sdclpValue
            apply csSup_le (show {α : ℝ | ∃ q : ℝ → ℕ → ℝ,
              SampleDrivenOS.Limit.IsSDFeasible p q α}.Nonempty from
                ⟨0, fun _ _ => 0, hZeroFeasible⟩)
            rintro α ⟨q, hq⟩
            exact hq.2.2.1
          have hSampleNonneg (J : Finset (Fin N) → Prop) (w : Fin N → ℝ)
              (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) : 0 ≤ sampledOpt J q w := by
            apply Finset.sum_nonneg
            intro S _
            apply mul_nonneg
            · exact mul_nonneg (pow_nonneg hq.1 _)
                (pow_nonneg (sub_nonneg.mpr hq.2) _)
            · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
          have hParallelNonneg (w : Fin N → ℝ) (hw : ∀ a, 0 ≤ w a) :
              0 ≤ parallelMean p t L w := by
            apply Finset.sum_nonneg
            intro c _
            apply mul_nonneg (L.nonneg c)
            exact MeasureTheory.integral_nonneg (fun u => Finset.sum_nonneg (fun a _ => hw a))
          by_cases hγ : γ ≤ 0
          · have hBound : ∀ w : Fin N → ℝ, (∀ a, 0 ≤ w a) →
                SampleDrivenOS.Limit.sdclpValue p * γ * sampledOpt I (1 - p) w ≤
                  parallelMean p t L w := by
              intro w hw
              exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hα hγ)
                (hSampleNonneg I w (1 - p) ⟨by linarith [hp.2], by linarith [hp.1]⟩)).trans
                  (hParallelNonneg w hw)
            exact ⟨h1, hBound, hBound⟩
          · have hγpos : 0 < γ := lt_of_not_ge hγ
            have hQNonneg (s : ℕ → ℝ) (hs : IsThresholds p s) (τ : ℝ)
                (hτ : p ≤ τ) (l : ℕ) : 0 ≤ SampleDrivenOS.Limit.thresholdQ s τ l := by
              unfold SampleDrivenOS.Limit.thresholdQ
              split_ifs
              · apply div_nonneg
                · apply Finset.prod_nonneg
                  intro i _
                  exact hp.1.trans (hs.2.2 i).1
                · exact pow_nonneg (hp.1.trans hτ) _
              all_goals exact le_rfl
            have hFkNonneg (s : ℕ → ℝ) (hs : IsThresholds p s) (k : ℕ) :
                0 ≤ SampleDrivenOS.Structure.Fk p (SampleDrivenOS.Limit.thresholdQ s) k := by
              apply Finset.sum_nonneg
              intro l _
              apply intervalIntegral.integral_nonneg hp.2.le
              intro τ hτ
              apply mul_nonneg (hQNonneg s hs τ hτ.1 l)
              apply Finset.sum_nonneg
              intro j _
              exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
                (pow_nonneg (sub_nonneg.mpr hτ.2) _)) (pow_nonneg (hp.1.trans hτ.1) _)
            have hObjectiveNonneg (s : ℕ → ℝ) (hs : IsThresholds p s) :
                0 ≤ thresholdObjective p s := by
              apply Real.sInf_nonneg
              rintro r ⟨k, hk, rfl⟩
              exact div_nonneg (hFkNonneg s hs k)
                (sub_nonneg.mpr (pow_le_one₀ hp.1 hp.2.le))
            have hUniformProbability : MeasureTheory.IsProbabilityMeasure
                (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := by
              constructor
              simp
            have hProjection (m : ℕ) (e : Fin m → Fin N) (he : Function.Injective e) :
                MeasureTheory.MeasurePreserving (fun u : Fin N → ℝ => fun i => u (e i))
                  (arrivalLaw N) (arrivalLaw m) := by
              have hIndep : ProbabilityTheory.iIndepFun (fun a : Fin N =>
                  fun u : Fin N → ℝ => u a) (arrivalLaw N) :=
                ProbabilityTheory.iIndepFun_pi (fun _ => aemeasurable_id)
              have hSub := ProbabilityTheory.iIndepFun.precomp he hIndep
              refine ⟨measurable_pi_lambda _ (fun i => measurable_pi_apply (e i)), ?_⟩
              rw [hSub.map_fun_eq_pi_map (fun i => (measurable_pi_apply (e i)).aemeasurable)]
              unfold arrivalLaw
              congr 1
              funext i
              exact (MeasureTheory.measurePreserving_eval
                (fun _ : Fin N => MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) (e i)).map_eq
            have hIntegralProjection (m : ℕ) (e : Fin m → Fin N) (he : Function.Injective e)
                (f : (Fin m → ℝ) → ℝ) (hf : Measurable f) :
                (∫ u, f (fun i => u (e i)) ∂arrivalLaw N) = ∫ v, f v ∂arrivalLaw m := by
              have hmp := hProjection m e he
              have hmap := MeasureTheory.integral_map (μ := arrivalLaw N)
                hmp.measurable.aemeasurable hf.aestronglyMeasurable
              rw [hmp.map_eq] at hmap
              exact hmap.symm
            have hClocksInjective : ∀ᵐ u : Fin N → ℝ ∂arrivalLaw N, Function.Injective u := by
              let μ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
              have hdiag : ∀ᵐ z : ℝ × ℝ ∂μ.prod μ, z.1 ≠ z.2 := by
                apply (MeasureTheory.Measure.ae_prod_iff_ae_ae
                  ((measurableSet_eq_fun measurable_fst measurable_snd).compl)).mpr
                apply Filter.Eventually.of_forall
                intro x
                exact (MeasureTheory.Measure.ae_ne μ x).mono (fun _ h => Ne.symm h)
              have htwo : ∀ᵐ v : Fin 2 → ℝ ∂arrivalLaw 2, v 0 ≠ v 1 := by
                have hmp := MeasureTheory.measurePreserving_piFinTwo (fun _ : Fin 2 => μ)
                have h := MeasureTheory.ae_of_ae_map hmp.measurable.aemeasurable
                  (show ∀ᵐ z : ℝ × ℝ ∂(arrivalLaw 2).map
                    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)), z.1 ≠ z.2 from
                      by
                        change ∀ᵐ z : ℝ × ℝ ∂(MeasureTheory.Measure.pi (fun _ : Fin 2 => μ)).map
                          (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)), z.1 ≠ z.2
                        rw [hmp.map_eq]
                        exact hdiag)
                simpa only [MeasurableEquiv.piFinTwo_apply] using h
              have hpair (a b : Fin N) (hab : a ≠ b) :
                  ∀ᵐ u : Fin N → ℝ ∂arrivalLaw N, u a ≠ u b := by
                let e : Fin 2 → Fin N := ![a, b]
                have he : Function.Injective e := by
                  intro i j hij
                  fin_cases i <;> fin_cases j <;> simp_all [e]
                have hmp := hProjection 2 e he
                have h := MeasureTheory.ae_of_ae_map hmp.measurable.aemeasurable
                  (show ∀ᵐ v : Fin 2 → ℝ ∂(arrivalLaw N).map (fun u i => u (e i)),
                    v 0 ≠ v 1 from by rw [hmp.map_eq]; exact htwo)
                simpa [e] using h
              have hAll : ∀ᵐ u : Fin N → ℝ ∂arrivalLaw N,
                  ∀ a b : Fin N, a ≠ b → u a ≠ u b := by
                apply MeasureTheory.ae_all_iff.mpr
                intro a
                apply MeasureTheory.ae_all_iff.mpr
                intro b
                by_cases hab : a = b
                · exact Filter.Eventually.of_forall (fun _ h => False.elim (h hab))
                · exact (hpair a b hab).mono (fun _ h _ => h)
              filter_upwards [hAll] with u hu
              intro a b hab
              by_contra hne
              exact hu a b hne hab
            have hRankMeas (c : UnitPartition N) (w : Fin N → ℝ) (a : Fin N) :
                Measurable (fun u : Fin N → ℝ => partRank c w u a) := by
              have hf : Measurable (fun u : Fin N → ℝ =>
                  Finset.univ.filter (fun b : Fin N => c b = c a ∧ Better w b a ∧ u b ≤ u a)) := by
                apply measurable_finset_iff.mpr
                intro b
                apply measurableSet_setOfPred.mp
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases hb : c b = c a ∧ Better w b a
                · simpa only [and_assoc, hb.1, hb.2, true_and] using
                    measurableSet_le (measurable_pi_apply b) (measurable_pi_apply a)
                · simp only [← and_assoc, hb, false_and, Set.ofPred_false, MeasurableSet.empty]
              exact (measurable_of_countable (fun s : Finset (Fin N) => 1 + s.card)).comp hf
            have hOutputMeas (c : UnitPartition N) (w : Fin N → ℝ) :
                Measurable (fun u : Fin N → ℝ => parallelOutput p t c w u) := by
              have hc (a : Fin N) : MeasurableSet
                  {u : Fin N → ℝ | p ≤ u a ∧ t (partRank c w u a) ≤ u a} := by
                exact (measurableSet_le measurable_const (measurable_pi_apply a)).inter
                  (measurableSet_le ((measurable_of_countable t).comp (hRankMeas c w a))
                    (measurable_pi_apply a))
              have hf (a : Fin N) : Measurable (fun u : Fin N → ℝ =>
                  (Finset.univ.filter (fun b : Fin N => c b = c a ∧ p ≤ u b ∧
                    t (partRank c w u b) ≤ u b)).filter
                    (fun b => ∀ d ∈ Finset.univ.filter
                      (fun d : Fin N => c d = c a ∧ p ≤ u d ∧ t (partRank c w u d) ≤ u d),
                      u b ≤ u d)) := by
                apply measurable_finset_iff.mpr
                intro b
                apply measurableSet_setOfPred.mp
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                apply MeasurableSet.inter
                · exact MeasurableSet.inter (MeasurableSet.const _) (hc b)
                · apply measurableSet_setOfPred.mpr
                  apply Measurable.forall
                  intro d
                  apply measurableSet_setOfPred.mp
                  apply MeasurableSet.imp
                  · exact MeasurableSet.inter (MeasurableSet.const _) (hc d)
                  · exact measurableSet_le (measurable_pi_apply b) (measurable_pi_apply d)
              apply measurable_finset_iff.mpr
              intro a
              apply measurableSet_setOfPred.mp
              simp only [parallelOutput, Finset.mem_filter, Finset.mem_univ, true_and]
              apply MeasurableSet.inter (MeasurableSet.const _)
              exact Set.Countable.measurableSet (Set.to_countable
                {B : Finset (Fin N) | (if h : B.Nonempty then some (B.min' h) else none) = some a})
                  |>.preimage (hf a)
            have hRewardIntegrable (c : UnitPartition N) (w : Fin N → ℝ) :
                MeasureTheory.Integrable (fun u => setWeight w (parallelOutput p t c w u))
                  (arrivalLaw N) := by
              haveI : MeasureTheory.IsFiniteMeasure (arrivalLaw N) := by
                unfold arrivalLaw
                infer_instance
              apply MeasureTheory.Integrable.of_bound
                (((measurable_of_countable (setWeight w)).comp (hOutputMeas c w)).aestronglyMeasurable)
                (∑ a : Fin N, |w a|)
              apply Filter.Eventually.of_forall
              intro u
              calc
                ‖setWeight w (parallelOutput p t c w u)‖ ≤
                    ∑ a ∈ parallelOutput p t c w u, |w a| := by
                  exact norm_sum_le _ _
                _ ≤ ∑ a : Fin N, |w a| :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    (fun _ _ _ => abs_nonneg _)
            have hClockRankMeas (M : ℕ) (a : Fin M) :
                Measurable (fun u : Fin M → ℝ => clockRank u a) := by
              have hf : Measurable (fun u : Fin M → ℝ =>
                  Finset.univ.filter (fun b : Fin M => b < a ∧ u b ≤ u a)) := by
                apply measurable_finset_iff.mpr
                intro b
                apply measurableSet_setOfPred.mp
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact (MeasurableSet.const _).inter
                  (measurableSet_le (measurable_pi_apply b) (measurable_pi_apply a))
              exact (measurable_of_countable (fun B : Finset (Fin M) => 1 + B.card)).comp hf
            have hClockOfflineMeas (M : ℕ) (v : Fin M → ℝ) : Measurable (clockOffline p v) := by
              have hSet : Measurable (fun u : Fin M → ℝ =>
                  Finset.univ.filter (fun a => p ≤ u a)) := by
                apply measurable_finset_iff.mpr
                intro a
                apply measurableSet_setOfPred.mp
                simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
                  measurableSet_le measurable_const (measurable_pi_apply a)
              exact (measurable_of_countable (fun S : Finset (Fin M) =>
                (insert 0 (S.image v)).max' (by simp))).comp hSet
            have hFirstRewardMeas (M : ℕ) (v : Fin M → ℝ)
                (A : (Fin M → ℝ) → Finset (Fin M)) (hA : Measurable A) :
                Measurable (fun u => (firstItem (A u) u).elim 0 v) := by
              have hmem (a : Fin M) : MeasurableSet {u : Fin M → ℝ | a ∈ A u} :=
                measurableSet_setOfPred.mpr ((measurable_finset_iff.mp hA) a)
              have hB : Measurable (fun u : Fin M → ℝ =>
                  (A u).filter (fun a => ∀ b ∈ A u, u a ≤ u b)) := by
                apply measurable_finset_iff.mpr
                intro a
                apply measurableSet_setOfPred.mp
                simp only [Finset.mem_filter]
                apply (hmem a).inter
                apply measurableSet_setOfPred.mpr
                apply Measurable.forall
                intro b
                exact measurableSet_setOfPred.mp ((hmem b).imp
                  (measurableSet_le (measurable_pi_apply a) (measurable_pi_apply b)))
              exact (measurable_of_countable (fun B : Finset (Fin M) =>
                (if h : B.Nonempty then some (B.min' h) else none).elim 0 v)).comp hB
            have hThresholdRewardMeas (M : ℕ) (v : Fin M → ℝ) :
                Measurable (fun u => (thresholdChoice M p t u).elim 0 v) := by
              apply hFirstRewardMeas M v
              apply measurable_finset_iff.mpr
              intro a
              apply measurableSet_setOfPred.mp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact (measurableSet_le measurable_const (measurable_pi_apply a)).inter
                (measurableSet_le ((measurable_of_countable t).comp (hClockRankMeas M a))
                  (measurable_pi_apply a))
            have hFirstMem (M : ℕ) (A : Finset (Fin M)) (u : Fin M → ℝ) (a : Fin M)
                (h : firstItem A u = some a) : a ∈ A := by
              unfold firstItem at h
              dsimp only at h
              split_ifs at h with hB
              · have he := Option.some.inj h
                rw [← he]
                exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).1
            have hFirstUnique (M : ℕ) (A : Finset (Fin M)) (u : Fin M → ℝ)
                (hu : Function.Injective u) (a : Fin M) :
                firstItem A u = some a ↔ a ∈ A ∧ ∀ b ∈ A, u a ≤ u b := by
              let B := A.filter (fun a => ∀ b ∈ A, u a ≤ u b)
              change (if h : B.Nonempty then some (B.min' h) else none) = some a ↔ _
              by_cases hB : B.Nonempty
              · rw [dif_pos hB, Option.some.injEq]
                constructor
                · intro he
                  have hm := Finset.min'_mem B hB
                  rw [he] at hm
                  exact Finset.mem_filter.mp hm
                · intro ha
                  have hm := Finset.mem_filter.mp (Finset.min'_mem B hB)
                  apply hu
                  exact le_antisymm (hm.2 a ha.1) (ha.2 _ hm.1)
              · rw [dif_neg hB]
                constructor
                · intro h; contradiction
                · intro ha
                  exact (hB ⟨a, Finset.mem_filter.mpr ha⟩).elim
            have hFirstMap (M : ℕ) (A : Finset (Fin M)) (e : Fin M → Fin N)
                (he : Function.Injective e) (u : Fin N → ℝ) (hu : Function.Injective u) :
                firstItem (A.image e) u = (firstItem A (fun i => u (e i))).map e := by
              have hv : Function.Injective (fun i => u (e i)) := hu.comp he
              cases hs : firstItem A (fun i => u (e i)) with
              | some i =>
                simp only [Option.map_some]
                apply (hFirstUnique N _ u hu (e i)).mpr
                have hi := (hFirstUnique M A (fun i => u (e i)) hv i).mp hs
                refine ⟨Finset.mem_image.mpr ⟨i, hi.1, rfl⟩, ?_⟩
                intro a ha
                obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
                exact hi.2 j hj
              | none =>
                simp only [Option.map_none]
                cases htarg : firstItem (A.image e) u with
                | none => rfl
                | some a =>
                  exfalso
                  have ha := (hFirstUnique N (A.image e) u hu a).mp htarg
                  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha.1
                  have hisome : firstItem A (fun i => u (e i)) = some i :=
                    (hFirstUnique M A (fun i => u (e i)) hv i).mpr
                      ⟨hi, fun j hj => ha.2 (e j) (Finset.mem_image.mpr ⟨j, hj, rfl⟩)⟩
                  rw [hs] at hisome
                  contradiction
            have hPartOutput (c : UnitPartition N) (w : Fin N → ℝ)
                (l : Fin (N + 1)) (hl : l ≠ 0) (u : Fin N → ℝ) :
                (parallelOutput p t c w u).filter (fun a => c a = l) =
                  (firstItem (Finset.univ.filter (fun a => c a = l ∧ p ≤ u a ∧
                    t (partRank c w u a) ≤ u a)) u).toFinset := by
              ext a
              simp only [Finset.mem_filter, Option.mem_toFinset, Option.mem_def]
              constructor
              · rintro ⟨ha, hca⟩
                simp only [parallelOutput, Finset.mem_filter, Finset.mem_univ, true_and] at ha
                simpa only [hca] using ha.2
              · intro ha
                have hca : c a = l := (Finset.mem_filter.mp (hFirstMem N _ u a ha)).2.1
                refine ⟨?_, hca⟩
                simp only [parallelOutput, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨by simpa only [hca] using hl, ?_⟩
                simpa only [hca] using ha
            have hPartReward (c : UnitPartition N) (w : Fin N → ℝ)
                (l : Fin (N + 1)) (hl : l ≠ 0) (u : Fin N → ℝ) :
                setWeight w ((parallelOutput p t c w u).filter (fun a => c a = l)) =
                  (firstItem (Finset.univ.filter (fun a => c a = l ∧ p ≤ u a ∧
                    t (partRank c w u a) ≤ u a)) u).elim 0 w := by
              rw [hPartOutput c w l hl u]
              cases firstItem (Finset.univ.filter (fun a => c a = l ∧ p ≤ u a ∧
                t (partRank c w u a) ≤ u a)) u <;> simp [setWeight]
            let onlineSet (u : Fin N → ℝ) : Finset (Fin N) :=
              Finset.univ.filter (fun a => p ≤ u a)
            have hOnlineAverage (f : Finset (Fin N) → ℝ) :
                (∫ u, f (onlineSet u) ∂arrivalLaw N) =
                  ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
                    (1 - p) ^ S.card * p ^ (N - S.card) * f S := by
              let K (S : Finset (Fin N)) (a : Fin N) (x : ℝ) : ℝ :=
                if a ∈ S then (if p ≤ x then 1 else 0) else (if x < p then 1 else 0)
              have hKmeas (S : Finset (Fin N)) (a : Fin N) : Measurable (K S a) := by
                by_cases ha : a ∈ S
                · simpa [K, ha] using
                    (measurable_const.ite (measurableSet_le measurable_const measurable_id)
                      measurable_const : Measurable (fun x : ℝ => if p ≤ x then (1 : ℝ) else 0))
                · simpa [K, ha] using
                    (measurable_const.ite (measurableSet_lt measurable_id measurable_const)
                      measurable_const : Measurable (fun x : ℝ => if x < p then (1 : ℝ) else 0))
              have hKprod (S : Finset (Fin N)) (u : Fin N → ℝ) :
                  (∏ a : Fin N, K S a (u a)) = if S = onlineSet u then 1 else 0 := by
                split_ifs with hS
                · subst S
                  apply Finset.prod_eq_one
                  intro a _
                  by_cases ha : p ≤ u a
                  · simp [K, onlineSet, ha]
                  · simp [K, onlineSet, ha, lt_of_not_ge ha]
                · obtain ⟨a, ha⟩ : ∃ a : Fin N, ¬(a ∈ S ↔ a ∈ onlineSet u) := by
                    by_contra h
                    apply hS
                    apply Finset.ext
                    intro a
                    exact not_not.mp (not_exists.mp h a)
                  apply Finset.prod_eq_zero (Finset.mem_univ a)
                  by_cases haS : a ∈ S
                  · have hnot : ¬p ≤ u a := by
                      intro hau
                      apply ha
                      simp only [onlineSet, Finset.mem_filter, Finset.mem_univ, true_and]
                      exact ⟨fun _ => hau, fun _ => haS⟩
                    simp [K, haS, hnot]
                  · have hyes : p ≤ u a := by
                      by_contra hau
                      apply ha
                      simp only [onlineSet, Finset.mem_filter, Finset.mem_univ, true_and]
                      exact ⟨fun h => False.elim (haS h), fun h => False.elim (hau h)⟩
                    simp [K, haS, not_lt.mpr hyes]
              have hKint (S : Finset (Fin N)) (a : Fin N) :
                  (∫ x, K S a x ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) =
                    if a ∈ S then 1 - p else p := by
                by_cases ha : a ∈ S
                · rw [if_pos ha]
                  have he : K S a = (Set.Ici p).indicator (fun _ : ℝ => (1 : ℝ)) := by
                    funext x
                    simp [K, ha, Set.indicator_apply]
                  rw [he, MeasureTheory.integral_indicator measurableSet_Ici,
                    MeasureTheory.setIntegral_const]
                  have hset : Set.Ici p ∩ Set.Icc (0 : ℝ) 1 = Set.Icc p 1 := by
                    ext x
                    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
                    constructor
                    · rintro ⟨hpx, h0x, hx1⟩; exact ⟨hpx, hx1⟩
                    · rintro ⟨hpx, hx1⟩; exact ⟨hpx, hp.1.trans hpx, hx1⟩
                  simp only [MeasureTheory.measureReal_def, MeasureTheory.Measure.restrict_apply measurableSet_Ici,
                    hset, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [hp.2] : 0 ≤ 1 - p),
                    smul_eq_mul, mul_one]
                · rw [if_neg ha]
                  have he : K S a = (Set.Iio p).indicator (fun _ : ℝ => (1 : ℝ)) := by
                    funext x
                    simp [K, ha, Set.indicator_apply]
                  rw [he, MeasureTheory.integral_indicator measurableSet_Iio,
                    MeasureTheory.setIntegral_const]
                  have hset : Set.Iio p ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 p := by
                    ext x
                    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
                    constructor
                    · rintro ⟨hxp, h0x, hx1⟩; exact ⟨h0x, hxp⟩
                    · rintro ⟨h0x, hxp⟩; exact ⟨hxp, h0x, hxp.le.trans hp.2.le⟩
                  simp only [MeasureTheory.measureReal_def, MeasureTheory.Measure.restrict_apply measurableSet_Iio,
                    hset, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hp.1,
                    smul_eq_mul, mul_one]
              have : MeasureTheory.IsFiniteMeasure (arrivalLaw N) := by
                unfold arrivalLaw
                infer_instance
              have hInt (S : Finset (Fin N)) : MeasureTheory.Integrable
                  (fun u : Fin N → ℝ => (∏ a : Fin N, K S a (u a)) * f S) (arrivalLaw N) := by
                apply MeasureTheory.Integrable.of_bound
                  ((Finset.measurable_prod Finset.univ (fun a _ =>
                    (hKmeas S a).comp (measurable_pi_apply a))).mul measurable_const).aestronglyMeasurable
                  |f S|
                apply Filter.Eventually.of_forall
                intro u
                change ‖(∏ a : Fin N, K S a (u a)) * f S‖ ≤ |f S|
                rw [hKprod]
                split_ifs <;> simp
              have hExpand (u : Fin N → ℝ) : f (onlineSet u) =
                  ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
                    (∏ a : Fin N, K S a (u a)) * f S := by
                simp_rw [hKprod]
                simp only [ite_mul, one_mul, zero_mul]
                rw [Finset.sum_ite_eq']
                simp only [Finset.mem_powerset, Finset.subset_univ, if_true]
              simp_rw [hExpand]
              rw [MeasureTheory.integral_finsetSum _ (fun S _ => hInt S)]
              apply Finset.sum_congr rfl
              intro S hS
              rw [MeasureTheory.integral_mul_const]
              change (∫ u : Fin N → ℝ, ∏ a : Fin N, K S a (u a)
                ∂MeasureTheory.Measure.pi (fun _ => MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) *
                  f S = _
              rw [MeasureTheory.integral_fintype_prod_eq_prod]
              simp_rw [hKint]
              rw [Finset.prod_ite]
              simp only [Finset.prod_const]
              have hfilter : Finset.univ.filter (fun a : Fin N => a ∈ S) = S := by ext; simp
              have hfilter' : Finset.univ.filter (fun a : Fin N => a ∉ S) = Finset.univ \ S := by ext; simp
              rw [hfilter, hfilter', Finset.card_sdiff_of_subset (Finset.subset_univ _)]
              simp only [Finset.card_univ, Fintype.card_fin]
            let partMax (c : UnitPartition N) (w : Fin N → ℝ)
                (S : Finset (Fin N)) (l : Fin (N + 1)) : ℝ :=
              if l = 0 then 0 else
                (insert 0 (((S.filter (fun a => c a = l)).image w))).max' (by simp)
            have hPartMaxNonneg (c : UnitPartition N) (w : Fin N → ℝ)
                (S : Finset (Fin N)) (l : Fin (N + 1)) : 0 ≤ partMax c w S l := by
              dsimp [partMax]
              split_ifs
              · exact le_rfl
              · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
            have hPartMaxMem (c : UnitPartition N) (w : Fin N → ℝ)
                (S : Finset (Fin N)) (a : Fin N) (ha : a ∈ S) (hca : c a ≠ 0) :
                w a ≤ partMax c w S (c a) := by
              dsimp [partMax]
              rw [if_neg hca]
              have hmem : w a ∈ insert (0 : ℝ) ((S.filter (fun b => c b = c a)).image w) :=
                Finset.mem_insert_of_mem (Finset.mem_image.mpr
                  ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩, rfl⟩)
              exact Finset.le_max' _ _ hmem
            have hPartitionIff (c : UnitPartition N) (X : Finset (Fin N)) :
                PartitionIndependent c X ↔ ∀ l : Fin (N + 1),
                  (X.filter (fun a => c a = l)).card ≤ if l = 0 then 0 else 1 := by
              unfold PartitionIndependent SeqPostedPricing.PartitionSPM.partitionFeasible
              constructor
              all_goals
                intro h l
                convert h l using 1 <;> congr 1 <;> ext a <;> simp
            have hOfflineUpper (c : UnitPartition N) (w : Fin N → ℝ) (S : Finset (Fin N)) :
                offlineSet (PartitionIndependent c) w S ≤ ∑ l, partMax c w S l := by
              apply Finset.max'_le
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz
              · exact Finset.sum_nonneg (fun l _ => hPartMaxNonneg c w S l)
              rcases Finset.mem_image.mp hz with ⟨X, hX, rfl⟩
              obtain ⟨hXS, hXI⟩ := Finset.mem_filter.mp hX
              have hXS : X ⊆ S := Finset.mem_powerset.mp hXS
              have hXI := (hPartitionIff c X).mp hXI
              change (∑ a ∈ X, w a) ≤ _
              rw [← Finset.sum_fiberwise X c w]
              apply Finset.sum_le_sum
              intro l _
              have hcard := hXI l
              by_cases hl : l = 0
              · subst l
                have hEmpty : X.filter (fun a => c a = 0) = ∅ := by
                  apply Finset.card_eq_zero.mp
                  exact Nat.eq_zero_of_le_zero (by simpa using hcard)
                rw [hEmpty, Finset.sum_empty]
                simp [partMax]
              · rw [if_neg hl] at hcard
                by_cases he : (X.filter (fun a => c a = l)).Nonempty
                · obtain ⟨a, ha⟩ := he
                  have hEq : X.filter (fun a => c a = l) = {a} := by
                    ext b
                    constructor
                    · intro hb
                      have hab := Finset.card_le_one.mp hcard b hb a ha
                      simpa only [Finset.mem_singleton] using hab
                    · intro hb
                      rw [Finset.mem_singleton] at hb
                      simpa only [hb] using ha
                  rw [hEq, Finset.sum_singleton]
                  obtain ⟨haX, hca⟩ := Finset.mem_filter.mp ha
                  simpa only [hca] using
                    hPartMaxMem c w S a (hXS haX) (by simpa only [hca] using hl)
                · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
                  exact hPartMaxNonneg c w S l
            have hOfflineDecomp (c : UnitPartition N) (w : Fin N → ℝ)
                (S : Finset (Fin N)) (hw : ∀ a, 0 ≤ w a) :
                offlineSet (PartitionIndependent c) w S = ∑ l, partMax c w S l := by
              apply le_antisymm (hOfflineUpper c w S)
              have hOneMax (l : Fin (N + 1)) : ∃ X : Finset (Fin N),
                  (∀ a ∈ X, a ∈ S ∧ c a = l ∧ l ≠ 0) ∧ X.card ≤ 1 ∧
                    setWeight w X = partMax c w S l := by
                by_cases hl : l = 0
                · refine ⟨∅, by simp, by simp, ?_⟩
                  simp [setWeight, partMax, hl]
                by_cases hA : (S.filter (fun a => c a = l)).Nonempty
                · obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image _ w hA
                  refine ⟨{a}, ?_, by simp, ?_⟩
                  · intro b hb
                    rw [Finset.mem_singleton] at hb
                    subst b
                    exact ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2, hl⟩
                  · simp only [setWeight, Finset.sum_singleton]
                    apply le_antisymm
                    · simpa only [(Finset.mem_filter.mp ha).2] using
                        hPartMaxMem c w S a (Finset.mem_filter.mp ha).1
                          (by simpa only [(Finset.mem_filter.mp ha).2] using hl)
                    · dsimp [partMax]
                      rw [if_neg hl]
                      apply Finset.max'_le
                      intro z hz
                      rcases Finset.mem_insert.mp hz with rfl | hz
                      · exact hw a
                      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
                        exact hamax b hb
                · refine ⟨∅, by simp, by simp, ?_⟩
                  have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hA
                  simp [setWeight, partMax, hl, hEmpty]
              choose X hXmem hXcard hXweight using hOneMax
              let Y := Finset.univ.biUnion X
              have hYS : Y ⊆ S := by
                intro a ha
                obtain ⟨l, _, hal⟩ := Finset.mem_biUnion.mp ha
                exact (hXmem l a hal).1
              have hYPI : PartitionIndependent c Y := by
                apply (hPartitionIff c Y).mpr
                intro l
                by_cases hl : l = 0
                · have he : Y.filter (fun a => c a = l) = ∅ := by
                    apply Finset.eq_empty_of_forall_notMem
                    intro a ha
                    obtain ⟨haY, hca⟩ := Finset.mem_filter.mp ha
                    obtain ⟨r, _, har⟩ := Finset.mem_biUnion.mp haY
                    obtain ⟨_, hcr, hr⟩ := hXmem r a har
                    exact hr (by simpa only [hl] using hcr.symm.trans hca)
                  rw [he]
                  simp [hl]
                · simp only [hl, if_false]
                  have hSub : Y.filter (fun a => c a = l) ⊆ X l := by
                    intro a ha
                    obtain ⟨haY, hca⟩ := Finset.mem_filter.mp ha
                    obtain ⟨r, _, har⟩ := Finset.mem_biUnion.mp haY
                    have hrl : r = l := (hXmem r a har).2.1.symm.trans hca
                    simpa only [hrl] using har
                  simpa only using (Finset.card_le_card hSub).trans (hXcard l)
              have hYweight : setWeight w Y = ∑ l, partMax c w S l := by
                change (∑ a ∈ Finset.univ.biUnion X, w a) = _
                rw [Finset.sum_biUnion]
                · exact Finset.sum_congr rfl (fun l _ => hXweight l)
                · intro l _ r _ hlr
                  apply Finset.disjoint_left.mpr
                  intro a hal har
                  exact hlr ((hXmem l a hal).2.1.symm.trans (hXmem r a har).2.1)
              rw [← hYweight]
              have hmem : setWeight w Y ∈ insert (0 : ℝ)
                  ((S.powerset.filter (PartitionIndependent c)).image (setWeight w)) :=
                Finset.mem_insert_of_mem (Finset.mem_image.mpr
                  ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hYS, hYPI⟩, rfl⟩)
              exact Finset.le_max' _ _ hmem
            have hSampleDecomp (c : UnitPartition N) (w : Fin N → ℝ)
                (hw : ∀ a, 0 ≤ w a) (q : ℝ) :
                sampledOpt (PartitionIndependent c) q w =
                  ∑ l, ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
                    q ^ S.card * (1 - q) ^ (N - S.card) * partMax c w S l := by
              unfold sampledOpt
              simp_rw [hOfflineDecomp c w _ hw, Finset.mul_sum]
              exact Finset.sum_comm
            have hPartRewardIntegrable (c : UnitPartition N) (w : Fin N → ℝ)
                (l : Fin (N + 1)) : MeasureTheory.Integrable
                (fun u => setWeight w ((parallelOutput p t c w u).filter (fun a => c a = l)))
                (arrivalLaw N) := by
              have : MeasureTheory.IsFiniteMeasure (arrivalLaw N) := by
                unfold arrivalLaw
                infer_instance
              apply MeasureTheory.Integrable.of_bound
                (((measurable_of_countable (fun X : Finset (Fin N) =>
                  setWeight w (X.filter (fun a => c a = l)))).comp
                    (hOutputMeas c w)).aestronglyMeasurable) (∑ a : Fin N, |w a|)
              apply Filter.Eventually.of_forall
              intro u
              calc
                ‖setWeight w ((parallelOutput p t c w u).filter (fun a => c a = l))‖ ≤
                    ∑ a ∈ (parallelOutput p t c w u).filter (fun a => c a = l), |w a| :=
                  norm_sum_le _ _
                _ ≤ ∑ a : Fin N, |w a| :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    (fun _ _ _ => abs_nonneg _)
            have hRewardDecomp (c : UnitPartition N) (w : Fin N → ℝ) :
                (∫ u, setWeight w (parallelOutput p t c w u) ∂arrivalLaw N) =
                  ∑ l : Fin (N + 1), ∫ u,
                    setWeight w ((parallelOutput p t c w u).filter (fun a => c a = l))
                      ∂arrivalLaw N := by
              rw [← MeasureTheory.integral_finsetSum _
                (fun l _ => hPartRewardIntegrable c w l)]
              apply MeasureTheory.integral_congr_ae
              apply Filter.Eventually.of_forall
              intro u
              exact (Finset.sum_fiberwise (parallelOutput p t c w u) c w).symm
            have hEnumerate (c : UnitPartition N) (w : Fin N → ℝ) (l : Fin (N + 1)) :
                ∃ m : ℕ, ∃ e : Fin m → Fin N, Function.Injective e ∧
                  (∀ a, c a = l ↔ ∃ i, e i = a) ∧ Antitone (fun i => w (e i)) ∧
                    ∀ i j, Better w (e i) (e j) ↔ i < j := by
              let A := {z : ℝ ×ₗ Fin N // (ofLex z).1 = -w (ofLex z).2 ∧ c (ofLex z).2 = l}
              let key : A → Fin N := fun a => (ofLex a.val).2
              have hkeyinj : Function.Injective key := by
                intro a b hab
                apply Subtype.ext
                have hpair : ofLex a.val = ofLex b.val := by
                  apply Prod.ext
                  · rw [a.property.1, b.property.1]
                    exact congrArg (fun x => -w x) hab
                  · exact hab
                exact congrArg toLex hpair
              have : Finite A := Finite.of_injective key hkeyinj
              letI : Fintype A := Fintype.ofFinite A
              let m := Fintype.card A
              let e : Fin m ≃o A := Fintype.orderIsoFinOfCardEq A rfl
              refine ⟨m, fun i => key (e i), ?_, ?_, ?_, ?_⟩
              · exact hkeyinj.comp e.injective
              · intro a
                constructor
                · intro ha
                  let z : A := ⟨toLex (-w a, a), rfl, ha⟩
                  obtain ⟨i, hi⟩ := e.surjective z
                  exact ⟨i, congrArg key hi⟩
                · rintro ⟨i, rfl⟩
                  exact (e i).property.2
              · intro i j hij
                have hlex : (e i).val ≤ (e j).val := e.monotone hij
                have hneg := Prod.Lex.monotone_fst _ _ hlex
                rw [(e i).property.1, (e j).property.1] at hneg
                exact neg_le_neg_iff.mp hneg
              · intro i j
                calc
                  Better w (key (e i)) (key (e j)) ↔ e i < e j := by
                    change Better w (key (e i)) (key (e j)) ↔ (e i).val < (e j).val
                    rw [Prod.Lex.lt_iff]
                    simp only [(e i).property.1, (e j).property.1, neg_lt_neg_iff, neg_inj, key, Better]
                  _ ↔ i < j := e.lt_iff_lt
            have hRankReindex (c : UnitPartition N) (w : Fin N → ℝ) (l : Fin (N + 1))
                (m : ℕ) (e : Fin m → Fin N) (he : Function.Injective e)
                (hRange : ∀ a, c a = l ↔ ∃ i, e i = a)
                (hBetter : ∀ i j, Better w (e i) (e j) ↔ i < j)
                (u : Fin N → ℝ) (i : Fin m) :
                partRank c w u (e i) = clockRank (fun j => u (e j)) i := by
              have hpart (j : Fin m) : c (e j) = l := (hRange _).mpr ⟨j, rfl⟩
              unfold partRank clockRank
              congr 1
              symm
              apply Finset.card_bij (fun j _ => e j)
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                exact ⟨(hpart j).trans (hpart i).symm, (hBetter j i).mpr hj.1, hj.2⟩
              · intro j _ k _ hjk
                exact he hjk
              · intro a ha
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
                obtain ⟨j, rfl⟩ := (hRange a).mp (ha.1.trans (hpart i))
                refine ⟨j, ?_, rfl⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨(hBetter j i).mp ha.2.1, ha.2.2⟩
            have hCandidateReindex (c : UnitPartition N) (w : Fin N → ℝ) (l : Fin (N + 1))
                (m : ℕ) (e : Fin m → Fin N) (he : Function.Injective e)
                (hRange : ∀ a, c a = l ↔ ∃ i, e i = a)
                (hBetter : ∀ i j, Better w (e i) (e j) ↔ i < j)
                (u : Fin N → ℝ) :
                (Finset.univ.filter (fun i : Fin m => p ≤ u (e i) ∧
                  t (clockRank (fun j => u (e j)) i) ≤ u (e i))).image e =
                    Finset.univ.filter (fun a : Fin N => c a = l ∧ p ≤ u a ∧
                      t (partRank c w u a) ≤ u a) := by
              ext a
              constructor
              · intro ha
                obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                exact ⟨(hRange _).mpr ⟨i, rfl⟩, hi.1,
                  by simpa only [hRankReindex c w l m e he hRange hBetter u i] using hi.2⟩
              · intro ha
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
                obtain ⟨i, rfl⟩ := (hRange a).mp ha.1
                refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨ha.2.1,
                  by simpa only [hRankReindex c w l m e he hRange hBetter u i] using ha.2.2⟩
            have hOfflineReindex (c : UnitPartition N) (w : Fin N → ℝ) (l : Fin (N + 1))
                (hl : l ≠ 0) (m : ℕ) (e : Fin m → Fin N)
                (hRange : ∀ a, c a = l ↔ ∃ i, e i = a) (u : Fin N → ℝ) :
                partMax c w (onlineSet u) l =
                  clockOffline p (fun i => w (e i)) (fun i => u (e i)) := by
              have hImage : ((onlineSet u).filter (fun a => c a = l)).image w =
                  (Finset.univ.filter (fun i : Fin m => p ≤ u (e i))).image (fun i => w (e i)) := by
                ext z
                constructor
                · intro hz
                  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
                  obtain ⟨ha, hca⟩ := Finset.mem_filter.mp ha
                  obtain ⟨i, rfl⟩ := (hRange a).mp hca
                  refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
                  simpa only [onlineSet, Finset.mem_filter, Finset.mem_univ, true_and] using ha
                · intro hz
                  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
                  refine Finset.mem_image.mpr ⟨e i, ?_, rfl⟩
                  refine Finset.mem_filter.mpr ⟨?_, (hRange _).mpr ⟨i, rfl⟩⟩
                  simpa only [onlineSet, Finset.mem_filter, Finset.mem_univ, true_and] using hi
              dsimp only [partMax]
              rw [if_neg hl, hImage]
              rfl
            have hRewardReindex (c : UnitPartition N) (w : Fin N → ℝ) (l : Fin (N + 1))
                (m : ℕ) (e : Fin m → Fin N) (he : Function.Injective e)
                (hRange : ∀ a, c a = l ↔ ∃ i, e i = a)
                (hBetter : ∀ i j, Better w (e i) (e j) ↔ i < j)
                (u : Fin N → ℝ) (hu : Function.Injective u) :
                (firstItem (Finset.univ.filter (fun a =>
                  c a = l ∧ p ≤ u a ∧ t (partRank c w u a) ≤ u a)) u).elim 0 w =
                    (thresholdChoice m p t (fun i => u (e i))).elim 0 (fun i => w (e i)) := by
              rw [← hCandidateReindex c w l m e he hRange hBetter u,
                hFirstMap m _ e he u hu]
              unfold thresholdChoice
              cases firstItem (Finset.univ.filter (fun i : Fin m => p ≤ u (e i) ∧
                t (clockRank (fun j => u (e j)) i) ≤ u (e i))) (fun i => u (e i)) <;> rfl
            have hQMeas (l : ℕ) : Measurable (fun τ => SampleDrivenOS.Limit.thresholdQ t τ l) := by
              let P (i : ℕ) (τ : ℝ) : Prop :=
                (t i ≤ τ ∧ τ < t (i + 1)) ∨ (i = 0 ∧ ¬∃ k : ℕ, t k ≤ τ ∧ τ < t (k + 1))
              have hHex : MeasurableSet {τ : ℝ | ∃ k : ℕ, t k ≤ τ ∧ τ < t (k + 1)} := by
                apply measurableSet_setOfPred.mpr
                apply Measurable.exists
                intro i
                exact measurableSet_setOfPred.mp
                  ((measurableSet_le measurable_const measurable_id).inter
                    (measurableSet_lt measurable_id measurable_const))
              have hP (i : ℕ) : MeasurableSet {τ : ℝ | P i τ} :=
                ((measurableSet_le measurable_const measurable_id).inter
                  (measurableSet_lt measurable_id measurable_const)).union
                    ((MeasurableSet.const _).inter hHex.compl)
              have hAll (τ : ℝ) : ∃ i, P i τ := by
                by_cases h : ∃ i : ℕ, t i ≤ τ ∧ τ < t (i + 1)
                · obtain ⟨i, hi⟩ := h
                  exact ⟨i, Or.inl hi⟩
                · exact ⟨0, Or.inr ⟨rfl, h⟩⟩
              let f (i : ℕ) (τ : ℝ) : ℝ :=
                if l ≤ i then SampleDrivenOS.Structure.thresholdProd t i / τ ^ (i + 1) else 0
              have hF : Measurable (fun τ => f (Nat.find (hAll τ)) τ) := by
                apply Measurable.find
                · intro i
                  by_cases hi : l ≤ i
                  · simp only [f, if_pos hi]
                    fun_prop
                  · simpa only [f, if_neg hi] using (measurable_const : Measurable (fun _ : ℝ => (0 : ℝ)))
                · exact hP
              have hEq : (fun τ => SampleDrivenOS.Limit.thresholdQ t τ l) =
                  (fun τ => if ∃ i : ℕ, t i ≤ τ ∧ τ < t (i + 1) then f (Nat.find (hAll τ)) τ else 0) := by
                funext τ
                unfold SampleDrivenOS.Limit.thresholdQ
                by_cases h : ∃ i : ℕ, t i ≤ τ ∧ τ < t (i + 1)
                · rw [dif_pos h, if_pos h]
                  have hfind : Nat.find (hAll τ) = Nat.find h := by
                    apply Nat.find_congr'
                    intro i
                    simp only [P, h, not_true_eq_false, and_false, or_false]
                  rw [hfind]
                · rw [dif_neg h, if_neg h]
              rw [hEq]
              exact hF.ite hHex measurable_const
            open MeasureTheory in
              have hProbabilityReal (M j : ℕ) : selectionProbability M p t j =
                  ∫ u, (if ∃ a : Fin M, a.val + 1 = j ∧ thresholdChoice M p t u = some a
                    then (1 : ℝ) else 0) ∂arrivalLaw M := by
                have hF : Measurable (fun u : Fin M → ℝ =>
                    if ∃ a : Fin M, a.val + 1 = j ∧ thresholdChoice M p t u = some a
                      then (1 : ℝ) else 0) := by
                  have heq : (fun u : Fin M → ℝ =>
                      if ∃ a : Fin M, a.val + 1 = j ∧ thresholdChoice M p t u = some a
                        then (1 : ℝ) else 0) =
                      (fun u => (thresholdChoice M p t u).elim 0 (fun a => if a.val + 1 = j then 1 else 0)) := by
                    funext u
                    cases h : thresholdChoice M p t u <;> simp [h]
                  rw [heq]
                  exact hThresholdRewardMeas M _
                have hE : MeasurableSet {u : Fin M → ℝ | ∃ a : Fin M,
                    a.val + 1 = j ∧ thresholdChoice M p t u = some a} := by
                  convert (measurableSet_eq_fun hF (measurable_const (a := (1 : ℝ)))) using 1
                  ext u
                  by_cases h : ∃ a : Fin M, a.val + 1 = j ∧ thresholdChoice M p t u = some a <;> simp [h]
                unfold selectionProbability
                have hh := integral_toReal (μ := arrivalLaw M)
                  (Measurable.ite hE measurable_const measurable_const).aemeasurable
                  (Filter.Eventually.of_forall fun u => (by split <;> simp :
                    (if ∃ a : Fin M, a.val + 1 = j ∧ thresholdChoice M p t u = some a
                      then (1 : ENNReal) else 0) < ⊤))
                rw [← hh]
                apply integral_congr_ae
                exact Filter.Eventually.of_forall fun u => by
                  change (if ∃ a : Fin M, a.val + 1 = j ∧ thresholdChoice M p t u = some a
                    then (1 : ENNReal) else 0).toReal =
                      (if ∃ a : Fin M, a.val + 1 = j ∧ thresholdChoice M p t u = some a
                        then (1 : ℝ) else 0)
                  by_cases h : ∃ a : Fin M, a.val + 1 = j ∧ thresholdChoice M p t u = some a
                  · simp only [h, if_true, ENNReal.toReal_one]
                  · simp only [h, if_false, ENNReal.toReal_zero]
            open MeasureTheory in
              have hSelectionWeightSum (M : ℕ) (v : Fin M → ℝ) :
                  thresholdReward M p t v = ∑ a : Fin M, selectionProbability M p t (a.val + 1) * v a := by
                let F (a : Fin M) (u : Fin M → ℝ) : ℝ :=
                  if thresholdChoice M p t u = some a then 1 else 0
                have hFmeas (a : Fin M) : Measurable (F a) := by
                  have heq : F a = fun u => (thresholdChoice M p t u).elim 0 (fun b => if b = a then 1 else 0) := by
                    funext u
                    cases h : thresholdChoice M p t u <;> simp [F, h]
                  rw [heq]
                  exact hThresholdRewardMeas M _
                have hFint (a : Fin M) : Integrable (fun u => F a u * v a) (arrivalLaw M) := by
                  have : IsFiniteMeasure (arrivalLaw M) := by unfold arrivalLaw; infer_instance
                  apply Integrable.of_bound ((hFmeas a).mul measurable_const).aestronglyMeasurable |v a|
                  apply Filter.Eventually.of_forall
                  intro u
                  change ‖F a u * v a‖ ≤ |v a|
                  dsimp only [F]
                  split <;> simp
                have hPoint (u : Fin M → ℝ) : (thresholdChoice M p t u).elim 0 v =
                    ∑ a : Fin M, F a u * v a := by
                  cases h : thresholdChoice M p t u <;> simp [F, h]
                unfold thresholdReward
                simp_rw [hPoint]
                rw [integral_finsetSum _ (fun a _ => hFint a)]
                apply Finset.sum_congr rfl
                intro a _
                rw [integral_mul_const, hProbabilityReal]
                congr 1
                apply integral_congr_ae
                exact Filter.Eventually.of_forall fun u => by
                  have he : (∃ b : Fin M, b.val + 1 = a.val + 1 ∧ thresholdChoice M p t u = some b) ↔
                      thresholdChoice M p t u = some a := by
                    constructor
                    · rintro ⟨b, hb, hc⟩
                      have hba : b = a := Fin.ext (by omega)
                      simpa only [hba] using hc
                    · intro h; exact ⟨a, rfl, h⟩
                  simp only [F, he]
            open MeasureTheory Filter in
              open scoped Topology in
                set_option maxHeartbeats 4000000 in
                  set_option maxRecDepth 4000 in
                    set_option backward.isDefEq.respectTransparency false in
                      have hRankLimit (hth : IsThresholds p t) (j : ℕ) (hj : 1 ≤ j) :
                          (∀ i : ℕ, 1 ≤ i → IntervalIntegrable (rankLimitIntegrand t j i)
                            volume (t i) (t (i + 1))) ∧
                          Summable (fun i : ℕ => rankLimitTerm t j (i + 1)) ∧
                          Tendsto (fun N : ℕ => selectionProbability (N + 1) p t j) atTop
                            (𝓝 (∑' i : ℕ, rankLimitTerm t j (i + 1))) ∧
                          (∀ M : ℕ, j ≤ M → (∑' i : ℕ, rankLimitTerm t j (i + 1)) ≤
                            selectionProbability M p t j) ∧
                          (∑' i : ℕ, rankLimitTerm t j (i + 1)) =
                            ∫ τ in p..1, ∑ l ∈ Finset.Icc 1 j,
                              SampleDrivenOS.Limit.thresholdQ t τ l *
                                ((j - 1).choose (l - 1) : ℝ) * (1 - τ) ^ (j - l) * τ ^ l := by
                        have ht : IsThresholds p t := hth
                        clear * - p hp t ht j hj
                        set_option maxHeartbeats 3000000 in
                          set_option maxRecDepth 2000 in
                            set_option backward.isDefEq.respectTransparency false in
                              classical
                              have htmon : Monotone t := ht.2.1
                              have ht0 : ∀ i, 0 ≤ t i := fun i => hp.1.trans (ht.2.2 i).1
                              have ht1 : ∀ i, t i ≤ 1 := fun i => (ht.2.2 i).2
                              have hprod0 (i : ℕ) (hi : 1 ≤ i) (hz : t 1 = 0) :
                                  thresholdProd t i = 0 := by
                                apply Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_refl 1, hi⟩)
                                exact hz
                              have hint (i : ℕ) (hi : 1 ≤ i) :
                                  IntervalIntegrable (rankLimitIntegrand t j i) volume (t i) (t (i + 1)) := by
                                by_cases hz : t 1 = 0
                                · have heq : rankLimitIntegrand t j i = fun _ => 0 := by
                                    funext x
                                    simp [rankLimitIntegrand, hprod0 i hi hz]
                                  rw [heq]
                                  exact intervalIntegrable_const
                                · have hpos : 0 < t 1 := lt_of_le_of_ne (ht0 1) (Ne.symm hz)
                                  apply ContinuousOn.intervalIntegrable
                                  rw [Set.uIcc_of_le (htmon (Nat.le_succ i))]
                                  unfold rankLimitIntegrand
                                  apply continuousOn_finsetSum
                                  intro l hl
                                  apply ContinuousOn.mul
                                  · apply ContinuousOn.mul
                                    · apply ContinuousOn.mul
                                      · apply ContinuousOn.div continuousOn_const (continuousOn_id.pow i)
                                        intro x hx
                                        exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le hpos ((htmon hi).trans hx.1)))
                                      · exact continuousOn_const
                                    · exact (continuousOn_const.sub continuousOn_id).pow _
                                  · exact continuousOn_id.pow _
                              have hprod_nonneg (i : ℕ) : 0 ≤ thresholdProd t i := by
                                apply Finset.prod_nonneg
                                intro k hk
                                exact ht0 k
                              have hprod_le (i : ℕ) (x : ℝ) (hx : t i ≤ x) :
                                  thresholdProd t i ≤ x ^ i := by
                                unfold thresholdProd
                                calc
                                  (∏ k ∈ Finset.Icc 1 i, t k) ≤ ∏ k ∈ Finset.Icc 1 i, x := by
                                    apply Finset.prod_le_prod
                                    · intro k hk
                                      exact ht0 k
                                    · intro k hk
                                      exact (htmon (Finset.mem_Icc.mp hk).2).trans hx
                                  _ = x ^ i := by simp
                              let C : ℝ := ∑ l ∈ Finset.Icc 1 j, ((j - 1).choose (l - 1) : ℝ)
                              have hC : 0 ≤ C := by positivity
                              have hbound (i : ℕ) (hi : 1 ≤ i) (x : ℝ) (hx : x ∈ Set.Icc (t i) (t (i + 1))) :
                                  0 ≤ rankLimitIntegrand t j i x ∧ rankLimitIntegrand t j i x ≤ C := by
                                have hx0 : 0 ≤ x := (ht0 i).trans hx.1
                                have hx1 : x ≤ 1 := hx.2.trans (ht1 (i + 1))
                                have hratio0 : 0 ≤ thresholdProd t i / x ^ i :=
                                  div_nonneg (hprod_nonneg i) (pow_nonneg hx0 _)
                                have hratio1 : thresholdProd t i / x ^ i ≤ 1 := by
                                  by_cases hzero : x = 0
                                  · simp [hzero, Nat.ne_of_gt hi]
                                  · exact (div_le_one (pow_pos (lt_of_le_of_ne hx0 (Ne.symm hzero)) _)).mpr (hprod_le i x hx.1)
                                constructor
                                · unfold rankLimitIntegrand
                                  apply Finset.sum_nonneg
                                  intro l hl
                                  exact mul_nonneg (mul_nonneg (mul_nonneg hratio0 (Nat.cast_nonneg _))
                                    (pow_nonneg (sub_nonneg.mpr hx1) _)) (pow_nonneg hx0 _)
                                · calc
                                    rankLimitIntegrand t j i x ≤ ∑ l ∈ Finset.Icc 1 (min j i),
                                        ((j - 1).choose (l - 1) : ℝ) := by
                                      unfold rankLimitIntegrand
                                      apply Finset.sum_le_sum
                                      intro l hl
                                      calc
                                        _ ≤ 1 * ((j - 1).choose (l - 1) : ℝ) * 1 * 1 := by
                                          apply mul_le_mul
                                          · apply mul_le_mul
                                            · exact mul_le_mul_of_nonneg_right hratio1 (Nat.cast_nonneg _)
                                            · exact pow_le_one₀ (sub_nonneg.mpr hx1) (by linarith)
                                            · positivity
                                            · positivity
                                          · exact pow_le_one₀ hx0 hx1
                                          · positivity
                                          · positivity
                                        _ = _ := by ring
                                    _ ≤ C := by
                                      apply Finset.sum_le_sum_of_subset_of_nonneg
                                      · intro l hl
                                        obtain ⟨hl1, hl2⟩ := Finset.mem_Icc.mp hl
                                        exact Finset.mem_Icc.mpr ⟨hl1, hl2.trans (min_le_left _ _)⟩
                                      · intro l hl hln
                                        positivity
                              have hterm0 (i : ℕ) (hi : 1 ≤ i) : 0 ≤ rankLimitTerm t j i := by
                                exact intervalIntegral.integral_nonneg (htmon (Nat.le_succ i))
                                  (fun x hx => (hbound i hi x hx).1)
                              have hterm_le (i : ℕ) (hi : 1 ≤ i) :
                                  rankLimitTerm t j i ≤ (t (i + 1) - t i) * C := by
                                calc
                                  rankLimitTerm t j i ≤ ∫ _ in t i..t (i + 1), C := by
                                    exact intervalIntegral.integral_mono_on (htmon (Nat.le_succ i)) (hint i hi)
                                      intervalIntegrable_const (fun x hx => (hbound i hi x hx).2)
                                  _ = _ := by simp
                              have hsum : Summable (fun i : ℕ => rankLimitTerm t j (i + 1)) := by
                                apply summable_of_sum_range_le (fun i => hterm0 (i + 1) (by omega))
                                  (c := C)
                                intro n
                                calc
                                  (∑ i ∈ Finset.range n, rankLimitTerm t j (i + 1)) ≤
                                      ∑ i ∈ Finset.range n, (t (i + 1 + 1) - t (i + 1)) * C := by
                                    apply Finset.sum_le_sum
                                    intro i hi
                                    exact hterm_le (i + 1) (by omega)
                                  _ = (t (n + 1) - t 1) * C := by
                                    rw [← Finset.sum_mul]
                                    congr 1
                                    exact Finset.sum_range_sub (fun k => t (k + 1)) n
                                  _ ≤ C := by
                                    calc
                                      _ ≤ 1 * C := mul_le_mul_of_nonneg_right (by linarith [ht1 (n + 1), ht0 1]) hC
                                      _ = _ := one_mul _
                              have hfirst {N : ℕ} (A : Finset (Fin N)) (u : Fin N → ℝ) (a : Fin N) :
                                  firstItem A u = some a ↔ a ∈ A ∧ (∀ b ∈ A, u a ≤ u b) ∧
                                    ∀ b ∈ A, u b ≤ u a → a ≤ b := by
                                unfold firstItem
                                dsimp only
                                split
                                · rename_i h
                                  constructor
                                  · intro heq
                                    have heq' := Option.some.inj heq
                                    have hmem := Finset.min'_mem (A.filter (fun a => ∀ b ∈ A, u a ≤ u b)) h
                                    rw [heq'] at hmem
                                    obtain ⟨ha, hmin⟩ := Finset.mem_filter.mp hmem
                                    refine ⟨ha, hmin, ?_⟩
                                    intro b hb hba
                                    have hbmem : b ∈ A.filter (fun a => ∀ b ∈ A, u a ≤ u b) := by
                                      exact Finset.mem_filter.mpr ⟨hb, fun c hc => hba.trans (hmin c hc)⟩
                                    simpa only [heq'] using Finset.min'_le _ b hbmem
                                  · rintro ⟨ha, hmin, hties⟩
                                    apply congrArg some
                                    apply le_antisymm
                                    · exact Finset.min'_le _ a (Finset.mem_filter.mpr ⟨ha, hmin⟩)
                                    · obtain ⟨hb, hbmin⟩ := Finset.mem_filter.mp (Finset.min'_mem _ h)
                                      exact hties _ hb (hbmin a ha)
                                · rename_i h
                                  constructor
                                  · simp
                                  · rintro ⟨ha, hmin, _⟩
                                    exact (h ⟨a, Finset.mem_filter.mpr ⟨ha, hmin⟩⟩).elim
                              have hchoice {N : ℕ} (u : Fin N → ℝ) (a : Fin N) :
                                  thresholdChoice N p t u = some a ↔
                                    (p ≤ u a ∧ t (clockRank u a) ≤ u a) ∧
                                    (∀ b : Fin N, p ≤ u b → t (clockRank u b) ≤ u b → u a ≤ u b) ∧
                                    (∀ b : Fin N, p ≤ u b → t (clockRank u b) ≤ u b → u b ≤ u a → a ≤ b) := by
                                rw [thresholdChoice, hfirst]
                                simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_imp]
                              have hnostop {N : ℕ} (u : Fin N → ℝ) (τ : ℝ) :
                                  (∀ a, u a < τ → u a < t (clockRank u a)) ↔
                                  ∀ a, u a < τ → u a < t (1 + (Finset.univ.filter
                                    (fun b : Fin N => b < a ∧ u b < τ)).card) := by
                                constructor
                                · intro h a ha
                                  apply lt_of_lt_of_le (h a ha)
                                  apply htmon
                                  apply Nat.add_le_add_left
                                  apply Finset.card_le_card
                                  intro b hb
                                  obtain ⟨_, hba, hub⟩ := Finset.mem_filter.mp hb
                                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba, hub.trans_lt ha⟩
                                · intro h a ha
                                  let B := Finset.univ.filter (fun b : Fin N => b < a ∧ u b < τ ∧ u a < u b)
                                  by_cases hB : B.Nonempty
                                  · let b := B.min' hB
                                    have hbB : b ∈ B := Finset.min'_mem B hB
                                    obtain ⟨_, hba, hbτ, hab⟩ := Finset.mem_filter.mp hbB
                                    have hsub : Finset.univ.filter (fun c : Fin N => c < b ∧ u c < τ) ⊆
                                        Finset.univ.filter (fun c : Fin N => c < a ∧ u c ≤ u a) := by
                                      intro c hc
                                      obtain ⟨_, hcb, hcτ⟩ := Finset.mem_filter.mp hc
                                      have hca := hcb.trans hba
                                      have hcu : u c ≤ u a := by
                                        by_contra hcu
                                        have hcB : c ∈ B := Finset.mem_filter.mpr
                                          ⟨Finset.mem_univ _, hca, hcτ, lt_of_not_ge hcu⟩
                                        have hbc : b ≤ c := Finset.min'_le B c hcB
                                        exact (not_lt_of_ge hbc) hcb
                                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca, hcu⟩
                                    exact lt_of_lt_of_le (hab.trans (h b hbτ))
                                      (htmon (Nat.add_le_add_left (Finset.card_le_card hsub) 1))
                                  · have hsub : Finset.univ.filter (fun c : Fin N => c < a ∧ u c < τ) ⊆
                                        Finset.univ.filter (fun c : Fin N => c < a ∧ u c ≤ u a) := by
                                      intro c hc
                                      obtain ⟨_, hca, hcτ⟩ := Finset.mem_filter.mp hc
                                      have hcu : u c ≤ u a := by
                                        by_contra hcu
                                        exact hB ⟨c, Finset.mem_filter.mpr
                                          ⟨Finset.mem_univ _, hca, hcτ, lt_of_not_ge hcu⟩⟩
                                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca, hcu⟩
                                    exact lt_of_lt_of_le (h a ha)
                                      (htmon (Nat.add_le_add_left (Finset.card_le_card hsub) 1))
                              have hchoice_nostop {N : ℕ} (u : Fin N → ℝ) (a : Fin N)
                                  (hne : ∀ b, b ≠ a → u b ≠ u a) :
                                  thresholdChoice N p t u = some a ↔
                                    t (clockRank u a) ≤ u a ∧ ∀ b, u b < u a → u b < t (clockRank u b) := by
                                rw [hchoice]
                                constructor
                                · rintro ⟨ha, hmin, hties⟩
                                  refine ⟨ha.2, ?_⟩
                                  intro b hba
                                  by_contra hbt
                                  have hb := le_of_not_gt hbt
                                  have hbp : p ≤ u b := ((ht.2.2 _).1).trans hb
                                  exact (not_lt_of_ge (hmin b hbp hb)) hba
                                · rintro ⟨ha, hbefore⟩
                                  refine ⟨⟨((ht.2.2 _).1).trans ha, ha⟩, ?_, ?_⟩
                                  · intro b hbp hb
                                    by_contra hba
                                    exact (not_lt_of_ge hb) (hbefore b (lt_of_not_ge hba))
                                  · intro b hbp hb hba
                                    by_cases heq : b = a
                                    · subst b; rfl
                                    · have hne' := hne b heq
                                      have hlt : u b < u a := lt_of_le_of_ne hba hne'
                                      exact ((not_lt_of_ge hb) (hbefore b hlt)).elim
                              have hlaw (N : ℕ) : arrivalLaw N Set.univ = 1 := by
                                simp [arrivalLaw, Measure.pi_univ, Measure.restrict_apply_univ]
                              have hrank_meas (N : ℕ) (a : Fin N) : Measurable (fun u : Fin N → ℝ => clockRank u a) := by
                                unfold clockRank
                                simp_rw [Finset.card_filter]
                                apply measurable_const.add
                                apply Finset.measurable_sum
                                intro b hb
                                exact Measurable.ite ((MeasurableSet.const (b < a)).inter
                                  (measurableSet_le (measurable_pi_apply b) (measurable_pi_apply a)))
                                  measurable_const measurable_const
                              have ht_meas (N : ℕ) (a : Fin N) : Measurable (fun u : Fin N → ℝ => t (clockRank u a)) :=
                                (measurable_of_countable t).comp (hrank_meas N a)
                              have hevent_meas (N : ℕ) : MeasurableSet {u : Fin N → ℝ |
                                  ∃ a : Fin N, a.val + 1 = j ∧ thresholdChoice N p t u = some a} := by
                                simp_rw [hchoice]
                                measurability
                              have hind_meas (N : ℕ) : Measurable (fun u : Fin N → ℝ =>
                                  if ∃ a : Fin N, a.val + 1 = j ∧ thresholdChoice N p t u = some a
                                    then (1 : ENNReal) else 0) :=
                                Measurable.ite (hevent_meas N) measurable_const measurable_const
                              let S : ℕ → ℕ → ℝ → ℝ := fun n => Nat.rec (fun _ _ => 1)
                                (fun _ f k τ => (1 - τ) * f k τ + min (t (k + 1)) τ * f (k + 1) τ) n
                              have hS0 (k : ℕ) (τ : ℝ) : S 0 k τ = 1 := rfl
                              have hSs (n k : ℕ) (τ : ℝ) : S (n + 1) k τ =
                                  (1 - τ) * S n k τ + min (t (k + 1)) τ * S n (k + 1) τ := rfl
                              have hSbounds (n k : ℕ) (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
                                  0 ≤ S n k τ ∧ S n k τ ≤ 1 := by
                                induction n generalizing k with
                                | zero => simp [hS0]
                                | succ n ih =>
                                  rw [hSs]
                                  have hk := ih k
                                  have hks := ih (k + 1)
                                  have hmin0 : 0 ≤ min (t (k + 1)) τ := le_min (ht0 _) hτ.1
                                  constructor
                                  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hτ.2) hk.1) (mul_nonneg hmin0 hks.1)
                                  · calc
                                      _ ≤ (1 - τ) * 1 + min (t (k + 1)) τ * 1 :=
                                        add_le_add (mul_le_mul_of_nonneg_left hk.2 (sub_nonneg.mpr hτ.2))
                                          (mul_le_mul_of_nonneg_left hks.2 hmin0)
                                      _ ≤ 1 := by have := min_le_right (t (k + 1)) τ; linarith
                              have hSanti (k : ℕ) (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
                                  Antitone (fun n => S n k τ) := by
                                apply antitone_nat_of_succ_le
                                intro n
                                induction n generalizing k with
                                | zero => simpa [hS0] using (hSbounds 1 k τ hτ).2
                                | succ n ih =>
                                  rw [hSs (n + 1), hSs n]
                                  exact add_le_add (mul_le_mul_of_nonneg_left (ih k) (sub_nonneg.mpr hτ.2))
                                    (mul_le_mul_of_nonneg_left (ih (k + 1)) (le_min (ht0 _) hτ.1))
                              have hSconv (k : ℕ) (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
                                  Tendsto (fun n => S n k τ) atTop (𝓝 (⨅ n, S n k τ)) := by
                                apply tendsto_atTop_ciInf (hSanti k τ hτ)
                                exact ⟨0, by rintro _ ⟨n, rfl⟩; exact (hSbounds n k τ hτ).1⟩
                              have hSfixed (k : ℕ) (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
                                  (⨅ n, S n k τ) = (1 - τ) * (⨅ n, S n k τ) +
                                    min (t (k + 1)) τ * (⨅ n, S n (k + 1) τ) := by
                                have hlim := (((tendsto_const_nhds (x := (1 - τ))).mul (hSconv k τ hτ)).add
                                  ((tendsto_const_nhds (x := min (t (k + 1)) τ)).mul (hSconv (k + 1) τ hτ)))
                                have hlim' : Tendsto (fun n => S (n + 1) k τ) atTop (𝓝 (⨅ n, S n k τ)) :=
                                  (tendsto_add_atTop_iff_nat 1).mpr (hSconv k τ hτ)
                                exact tendsto_nhds_unique hlim' (by simpa only [hSs] using hlim)
                              have hSone (n k : ℕ) (τ : ℝ) (hk : τ ≤ t (k + 1)) : S n k τ = 1 := by
                                induction n generalizing k with
                                | zero => exact hS0 k τ
                                | succ n ih =>
                                  rw [hSs, ih k hk, ih (k + 1) (hk.trans (htmon (by omega))), min_eq_right hk]
                                  ring
                              have hScont (n k : ℕ) : Continuous (fun τ => S n k τ) := by
                                induction n generalizing k with
                                | zero => exact continuous_const
                                | succ n ih =>
                                  simp_rw [hSs]
                                  exact (continuous_const.sub continuous_id).mul (ih k) |>.add
                                    ((continuous_const.min continuous_id).mul (ih (k + 1)))
                              let count : (n : ℕ) → ℝ → (Fin n → ℝ) → ℕ :=
                                fun n τ u => (Finset.univ.filter (fun b : Fin n => u b < τ)).card
                              let good : (n : ℕ) → ℕ → ℝ → (Fin n → ℝ) → Prop :=
                                fun n k τ u => ∀ a : Fin n, u a < τ → u a <
                                  t (k + 1 + (Finset.univ.filter (fun b : Fin n => b < a ∧ u b < τ)).card)
                              let scan : (n : ℕ) → ℕ → ℝ → (ℕ → ℝ) → (Fin n → ℝ) → ℝ :=
                                fun n k τ f u => if good n k τ u then f (k + count n τ u) else 0
                              have hcount_meas (n : ℕ) (τ : ℝ) : Measurable (count n τ) := by
                                dsimp only [count]
                                simp_rw [Finset.card_filter]
                                apply Finset.measurable_sum
                                intro b hb
                                exact Measurable.ite (measurableSet_lt (measurable_pi_apply b) measurable_const)
                                  measurable_const measurable_const
                              have hgood_meas (n k : ℕ) (τ : ℝ) : MeasurableSet {u | good n k τ u} := by
                                have hcount a : Measurable (fun u : Fin n → ℝ => k + 1 +
                                    (Finset.univ.filter (fun b : Fin n => b < a ∧ u b < τ)).card) := by
                                  simp_rw [Finset.card_filter]
                                  apply measurable_const.add
                                  apply Finset.measurable_sum
                                  intro b hb
                                  exact Measurable.ite ((MeasurableSet.const (b < a)).inter
                                    (measurableSet_lt (measurable_pi_apply b) measurable_const))
                                    measurable_const measurable_const
                                have hth a := (measurable_of_countable t).comp (hcount a)
                                dsimp only [good]
                                rw [Set.setOf_forall]
                                apply MeasurableSet.iInter
                                intro a
                                have hi := (measurableSet_lt (measurable_pi_apply a) (measurable_const (a := τ))).compl.union
                                  (measurableSet_lt (measurable_pi_apply a) (hth a))
                                convert hi using 1
                                ext u
                                simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_setOf_eq, imp_iff_not_or, Function.comp_apply]
                              have hscan_meas (n k : ℕ) (τ : ℝ) (f : ℕ → ℝ) : Measurable (scan n k τ f) := by
                                exact Measurable.ite (hgood_meas n k τ)
                                  ((measurable_of_countable f).comp (measurable_const.add (hcount_meas n τ))) measurable_const
                              have hscan_bound (n k : ℕ) (τ : ℝ) (f : ℕ → ℝ)
                                  (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (u : Fin n → ℝ) :
                                  0 ≤ scan n k τ f u ∧ scan n k τ f u ≤ 1 := by
                                dsimp only [scan]
                                split
                                · exact hf _
                                · norm_num
                              have hscan_int (n k : ℕ) (τ : ℝ) (f : ℕ → ℝ)
                                  (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) : Integrable (scan n k τ f) (arrivalLaw n) := by
                                letI : IsProbabilityMeasure (arrivalLaw n) := ⟨hlaw n⟩
                                apply (integrable_const (1 : ℝ)).mono' (hscan_meas n k τ f).aestronglyMeasurable
                                exact Filter.Eventually.of_forall fun u => by
                                  rw [Real.norm_eq_abs, abs_of_nonneg (hscan_bound n k τ f hf u).1]
                                  exact (hscan_bound n k τ f hf u).2
                              have hcount_cons (n : ℕ) (τ x : ℝ) (u : Fin n → ℝ) :
                                  count (n + 1) τ (Fin.cons (α := fun _ => ℝ) x u) = (if x < τ then 1 else 0) + count n τ u := by
                                simp only [count, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
                              have hcount_before_cons (n : ℕ) (τ x : ℝ) (u : Fin n → ℝ) (a : Fin n) :
                                  (Finset.univ.filter (fun b : Fin (n + 1) => b < a.succ ∧ Fin.cons (α := fun _ => ℝ) x u b < τ)).card =
                                  (if x < τ then 1 else 0) +
                                    (Finset.univ.filter (fun b : Fin n => b < a ∧ u b < τ)).card := by
                                simp only [Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
                                  (show (0 : Fin (n + 1)) < a.succ by change 0 < a.val + 1; omega), true_and, Fin.succ_lt_succ_iff]
                              have hgood_cons (n k : ℕ) (τ x : ℝ) (u : Fin n → ℝ) :
                                  good (n + 1) k τ (Fin.cons (α := fun _ => ℝ) x u) ↔
                                  if x < τ then x < t (k + 1) ∧ good n (k + 1) τ u else good n k τ u := by
                                dsimp only [good]
                                rw [Fin.forall_fin_succ]
                                simp only [Fin.cons_zero, Fin.cons_succ, Fin.not_lt_zero, false_and,
                                  Finset.filter_false, Finset.card_empty, Nat.add_zero, hcount_before_cons]
                                by_cases hx : x < τ
                                · simp only [hx, if_true, true_implies, Nat.add_assoc]
                                · simp only [hx, if_false, false_implies, true_and, Nat.zero_add]
                              have hscan_cons (n k : ℕ) (τ x : ℝ) (u : Fin n → ℝ) (f : ℕ → ℝ) :
                                  scan (n + 1) k τ f (Fin.cons (α := fun _ => ℝ) x u) =
                                    (if τ ≤ x then (1 : ℝ) else 0) * scan n k τ f u +
                                    (if x < min (t (k + 1)) τ then (1 : ℝ) else 0) * scan n (k + 1) τ f u := by
                                dsimp only [scan]
                                simp only [hgood_cons, hcount_cons]
                                by_cases hx : x < τ
                                · simp only [hx, if_true, not_le.mpr hx, if_false]
                                  by_cases hxt : x < t (k + 1)
                                  · have hxm : x < min (t (k + 1)) τ := lt_min hxt hx
                                    simp only [hxt, hxm, if_true, true_and, zero_mul, zero_add, one_mul, Nat.add_assoc]
                                  · have hxm : ¬ x < min (t (k + 1)) τ := fun h => hxt (lt_of_lt_of_le h (min_le_left _ _))
                                    simp [hxt, hxm]
                                · have hτx : τ ≤ x := le_of_not_gt hx
                                  have hxm : ¬ x < min (t (k + 1)) τ := fun h => hx (lt_of_lt_of_le h (min_le_right _ _))
                                  simp only [hx, if_false, hτx, if_true, hxm, Nat.zero_add, one_mul, zero_mul, add_zero]
                              have hcons_integral (n : ℕ) (g : (Fin (n + 1) → ℝ) → ℝ) :
                                  (∫ u, g u ∂arrivalLaw (n + 1)) =
                                  ∫ z : ℝ × (Fin n → ℝ), g (Fin.cons (α := fun _ => ℝ) z.1 z.2)
                                    ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (arrivalLaw n)) := by
                                have hmp := measurePreserving_piFinSuccAbove
                                  (fun _ : Fin (n + 1) => volume.restrict (Set.Icc (0 : ℝ) 1)) (0 : Fin (n + 1))
                                simpa only [arrivalLaw, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
                                  Fin.insertNth_zero, cast_eq, Fin.zero_succAbove, Equiv.coe_fn_mk] using (hmp.symm.integral_comp' g).symm
                              have hmix_integral (n k : ℕ) (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
                                  (g h : (Fin n → ℝ) → ℝ) (hg : Integrable g (arrivalLaw n)) (hh : Integrable h (arrivalLaw n)) :
                                  (∫ z : ℝ × (Fin n → ℝ),
                                    (if τ ≤ z.1 then (1 : ℝ) else 0) * g z.2 +
                                    (if z.1 < min (t (k + 1)) τ then (1 : ℝ) else 0) * h z.2
                                    ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (arrivalLaw n))) =
                                  (1 - τ) * (∫ u, g u ∂arrivalLaw n) +
                                    min (t (k + 1)) τ * (∫ u, h u ∂arrivalLaw n) := by
                                let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
                                letI : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
                                letI : IsProbabilityMeasure (arrivalLaw n) := ⟨hlaw n⟩
                                have hmin0 : 0 ≤ min (t (k + 1)) τ := le_min (ht0 _) hτ.1
                                have hmin1 : min (t (k + 1)) τ ≤ 1 := (min_le_right _ _).trans hτ.2
                                have hset1 : Set.Ici τ ∩ Set.Icc (0 : ℝ) 1 = Set.Icc τ 1 := by
                                  ext x
                                  constructor
                                  · rintro ⟨hτx, hx0, hx1⟩; exact ⟨hτx, hx1⟩
                                  · rintro ⟨hτx, hx1⟩; exact ⟨hτx, hτ.1.trans hτx, hx1⟩
                                have hset2 : Set.Iio (min (t (k + 1)) τ) ∩ Set.Icc (0 : ℝ) 1 =
                                    Set.Ico 0 (min (t (k + 1)) τ) := by
                                  ext x
                                  constructor
                                  · rintro ⟨hxm, hx0, hx1⟩; exact ⟨hx0, hxm⟩
                                  · rintro ⟨hx0, hxm⟩; exact ⟨hxm, hx0, hxm.le.trans hmin1⟩
                                have hcoeff1 : (∫ x : ℝ, (if τ ≤ x then (1 : ℝ) else 0) ∂μ) = 1 - τ := by
                                  change (∫ x : ℝ, (Set.Ici τ).indicator (fun _ => (1 : ℝ)) x ∂μ) = _
                                  rw [integral_indicator_const _ measurableSet_Ici]
                                  change (μ (Set.Ici τ)).toReal * 1 = _
                                  rw [Measure.restrict_apply measurableSet_Ici, hset1, Real.volume_Icc,
                                    ENNReal.toReal_ofReal (sub_nonneg.mpr hτ.2), mul_one]
                                have hcoeff2 : (∫ x : ℝ, (if x < min (t (k + 1)) τ then (1 : ℝ) else 0) ∂μ) =
                                    min (t (k + 1)) τ := by
                                  change (∫ x : ℝ, (Set.Iio (min (t (k + 1)) τ)).indicator (fun _ => (1 : ℝ)) x ∂μ) = _
                                  rw [integral_indicator_const _ measurableSet_Iio]
                                  change (μ (Set.Iio (min (t (k + 1)) τ))).toReal * 1 = _
                                  rw [Measure.restrict_apply measurableSet_Iio, hset2, Real.volume_Ico, sub_zero,
                                    ENNReal.toReal_ofReal hmin0, mul_one]
                                have hfi : Integrable (fun x : ℝ => if τ ≤ x then (1 : ℝ) else 0) μ :=
                                  (integrable_const (1 : ℝ)).indicator measurableSet_Ici
                                have hgi : Integrable (fun x : ℝ => if x < min (t (k + 1)) τ then (1 : ℝ) else 0) μ :=
                                  (integrable_const (1 : ℝ)).indicator measurableSet_Iio
                                rw [integral_add (hfi.mul_prod hg)
                                  (hgi.mul_prod hh),
                                  integral_prod_mul (fun x : ℝ => if τ ≤ x then (1 : ℝ) else 0) g,
                                  integral_prod_mul (fun x : ℝ => if x < min (t (k + 1)) τ then (1 : ℝ) else 0)
                                    h, hcoeff1, hcoeff2]
                              have hscan_step (n k : ℕ) (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (f : ℕ → ℝ)
                                  (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) :
                                  (∫ u, scan (n + 1) k τ f u ∂arrivalLaw (n + 1)) =
                                    (1 - τ) * (∫ u, scan n k τ f u ∂arrivalLaw n) +
                                    min (t (k + 1)) τ * (∫ u, scan n (k + 1) τ f u ∂arrivalLaw n) := by
                                rw [hcons_integral]
                                simp_rw [hscan_cons]
                                exact hmix_integral n k τ hτ _ _ (hscan_int n k τ f hf) (hscan_int n (k + 1) τ f hf)
                              let P : ℕ → ℕ → ℝ → (ℕ → ℝ) → ℝ := fun n => Nat.rec (fun k _ f => f k)
                                (fun _ q k τ f => (1 - τ) * q k τ f + min (t (k + 1)) τ * q (k + 1) τ f) n
                              have hP0 (k : ℕ) (τ : ℝ) (f : ℕ → ℝ) : P 0 k τ f = f k := rfl
                              have hPs (n k : ℕ) (τ : ℝ) (f : ℕ → ℝ) : P (n + 1) k τ f =
                                  (1 - τ) * P n k τ f + min (t (k + 1)) τ * P n (k + 1) τ f := rfl
                              have hscan_integral (n k : ℕ) (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (f : ℕ → ℝ)
                                  (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) :
                                  (∫ u, scan n k τ f u ∂arrivalLaw n) = P n k τ f := by
                                induction n generalizing k with
                                | zero => simp [scan, good, count, hP0, integral_const, Measure.real, hlaw]
                                | succ n ih => rw [hscan_step n k τ hτ f hf, ih k, ih (k + 1), hPs]
                              have hPS (n k : ℕ) (τ : ℝ) : P n k τ (fun _ => 1) = S n k τ := by
                                induction n generalizing k with
                                | zero => rfl
                                | succ n ih => rw [hPs, hSs, ih k, ih (k + 1)]
                              let before : (n : ℕ) → ℕ → ℝ → (Fin n → ℝ) → ℕ :=
                                fun n m τ u => (Finset.univ.filter (fun b : Fin n => b.val < m ∧ u b < τ)).card
                              let joint : (n m : ℕ) → ℕ → ℝ → (Fin (n + m) → ℝ) → ℝ :=
                                fun n m k τ u => if good (n + m) k τ u ∧ t (k + 1 + before (n + m) m τ u) ≤ τ then 1 else 0
                              have hbefore_meas (n m : ℕ) (τ : ℝ) : Measurable (before n m τ) := by
                                dsimp only [before]
                                simp_rw [Finset.card_filter]
                                apply Finset.measurable_sum
                                intro b hb
                                exact Measurable.ite ((MeasurableSet.const (b.val < m)).inter
                                  (measurableSet_lt (measurable_pi_apply b) measurable_const)) measurable_const measurable_const
                              have hjoint_meas (n m k : ℕ) (τ : ℝ) : Measurable (joint n m k τ) := by
                                apply Measurable.ite ((hgood_meas (n + m) k τ).inter ?_) measurable_const measurable_const
                                exact measurableSet_le ((measurable_of_countable t).comp
                                  (measurable_const.add (hbefore_meas (n + m) m τ))) measurable_const
                              have hjoint_int (n m k : ℕ) (τ : ℝ) : Integrable (joint n m k τ) (arrivalLaw (n + m)) := by
                                letI : IsProbabilityMeasure (arrivalLaw (n + m)) := ⟨hlaw _⟩
                                apply (integrable_const (1 : ℝ)).mono' (hjoint_meas n m k τ).aestronglyMeasurable
                                exact Filter.Eventually.of_forall fun u => by dsimp only [joint]; split <;> norm_num
                              have hbefore_cons (n m : ℕ) (τ x : ℝ) (u : Fin (n + m) → ℝ) :
                                  before (n + (m + 1)) (m + 1) τ (Fin.cons (α := fun _ => ℝ) x u) =
                                    (if x < τ then 1 else 0) + before (n + m) m τ u := by
                                simp only [Nat.add_succ, before, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
                                  Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, true_and, Nat.succ_lt_succ_iff]
                              have hjoint_cons (n m k : ℕ) (τ x : ℝ) (u : Fin (n + m) → ℝ) :
                                  joint n (m + 1) k τ (Fin.cons (α := fun _ => ℝ) x u) =
                                    (if τ ≤ x then (1 : ℝ) else 0) * joint n m k τ u +
                                    (if x < min (t (k + 1)) τ then (1 : ℝ) else 0) * joint n m (k + 1) τ u := by
                                dsimp only [joint]
                                simp only [hbefore_cons]
                                simp only [Nat.add_succ, Nat.add_zero, hgood_cons]
                                by_cases hx : x < τ
                                · have hτx : ¬τ ≤ x := not_le.mpr hx
                                  by_cases hxt : x < t (k + 1)
                                  · have hxm : x < min (t (k + 1)) τ := lt_min hxt hx
                                    simp only [hx, hτx, hxt, hxm, if_true, if_false, true_and,
                                      zero_mul, zero_add, one_mul, Nat.add_assoc]
                                    simp only [← Nat.add_assoc, Nat.add_one]
                                  · have hxm : ¬x < min (t (k + 1)) τ := fun h => hxt (h.trans_le (min_le_left _ _))
                                    simp [hx, hτx, hxt, hxm]
                                · have hτx : τ ≤ x := le_of_not_gt hx
                                  have hxm : ¬x < min (t (k + 1)) τ := fun h => hx (h.trans_le (min_le_right _ _))
                                  simp only [hx, hτx, hxm, if_true, if_false, zero_mul, one_mul, add_zero,
                                    Nat.zero_add]
                              have hjoint_integral (n m k : ℕ) (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
                                  (∫ u, joint n m k τ u ∂arrivalLaw (n + m)) =
                                    P m k τ (fun r => if t (r + 1) ≤ τ then S n r τ else 0) := by
                                induction m generalizing k with
                                | zero =>
                                  have heq : joint n 0 k τ = fun u => if t (k + 1) ≤ τ then scan n k τ (fun _ => 1) u else 0 := by
                                    funext u
                                    simp only [joint, before, Nat.not_lt_zero, false_and, Finset.filter_false,
                                      Finset.card_empty, Nat.add_zero, scan]
                                    by_cases hg : good n k τ u <;> by_cases hgk : t (k + 1) ≤ τ <;> simp [hg, hgk]
                                  rw [heq, hP0]
                                  split
                                  · change (∫ u, scan n k τ (fun _ => 1) u ∂arrivalLaw n) = S n k τ
                                    rw [hscan_integral n k τ hτ (fun _ => 1) (by intro r; norm_num), hPS]
                                  · simp
                                | succ m ih =>
                                  have heq := hcons_integral (n + m) (joint n (m + 1) k τ)
                                  simp only [Nat.add_succ, Nat.add_zero] at heq ⊢
                                  rw [heq]
                                  simp_rw [hjoint_cons]
                                  rw [hmix_integral (n + m) k τ hτ _ _ (hjoint_int n m k τ) (hjoint_int n m (k + 1) τ),
                                    ih k, ih (k + 1), hPs]
                              have hcard_delete (M : ℕ) (a : Fin (M + 1)) (Q : Fin (M + 1) → Prop) [DecidablePred Q] (ha : ¬Q a) :
                                  (Finset.univ.filter Q).card =
                                    (Finset.univ.filter (fun b : Fin M => Q (a.succAbove b))).card := by
                                rw [Finset.card_filter, Fin.sum_univ_succAbove _ a]
                                simp only [ha, if_false, zero_add, add_zero, Finset.card_filter]
                              have hdelete_choice (M : ℕ) (a : Fin (M + 1)) (τ : ℝ) (u : Fin M → ℝ)
                                  (hne : ∀ b, u b ≠ τ) :
                                  thresholdChoice (M + 1) p t (a.insertNth (α := fun _ => ℝ) τ u) = some a ↔
                                    good M 0 τ u ∧ t (1 + before M a.val τ u) ≤ τ := by
                                let v : Fin (M + 1) → ℝ := a.insertNth τ u
                                have hva : v a = τ := Fin.insertNth_apply_same _ _ _
                                have hvb (b : Fin M) : v (a.succAbove b) = u b := Fin.insertNth_apply_succAbove _ _ _ _
                                have hvne : ∀ b, b ≠ a → v b ≠ v a := by
                                  intro b hb
                                  obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq_iff.mpr hb
                                  simpa only [hvb, hva] using hne c
                                have hcut (b : Fin M) :
                                    (Finset.univ.filter (fun c : Fin (M + 1) => c < a.succAbove b ∧ v c < τ)).card =
                                      (Finset.univ.filter (fun c : Fin M => c < b ∧ u c < τ)).card := by
                                  rw [hcard_delete M a (fun c => c < a.succAbove b ∧ v c < τ) (by simp only [hva, lt_self_iff_false, and_false, not_false_eq_true])]
                                  simp only [hvb, Fin.succAbove_lt_succAbove_iff]
                                have hrank : clockRank v a = 1 + before M a.val τ u := by
                                  unfold clockRank
                                  rw [hcard_delete M a (fun b => b < a ∧ v b ≤ v a) (by simp)]
                                  dsimp only [before]
                                  congr 1
                                  apply congrArg Finset.card
                                  ext b
                                  simp only [before, Finset.mem_filter, Finset.mem_univ, true_and, hvb, hva,
                                    Fin.succAbove_lt_iff_castSucc_lt, Fin.lt_iff_val_lt_val, Fin.coe_castSucc,
                                    le_iff_lt_or_eq, hne b, or_false]
                                  exact and_congr (Fin.succAbove_lt_iff_castSucc_lt a b) Iff.rfl
                                have hg : (∀ b, v b < τ → v b < t (1 +
                                    (Finset.univ.filter (fun c : Fin (M + 1) => c < b ∧ v c < τ)).card)) ↔ good M 0 τ u := by
                                  constructor
                                  · intro h b hb
                                    have hh := h (a.succAbove b) (by simpa only [hvb] using hb)
                                    simpa only [hvb, hcut, good, Nat.zero_add] using hh
                                  · intro h b hb
                                    have hba : b ≠ a := by intro he; subst b; exact (lt_irrefl τ) (hva ▸ hb)
                                    obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq_iff.mpr hba
                                    have hh := h c (by simpa only [hvb] using hb)
                                    simpa only [hvb, hcut, good, Nat.zero_add] using hh
                                change thresholdChoice (M + 1) p t v = some a ↔ _
                                rw [hchoice_nostop v a hvne, hva, hnostop, hrank, hg, and_comm]
                              have hprob_real (N : ℕ) : selectionProbability N p t j =
                                  ∫ u, (if ∃ a : Fin N, a.val + 1 = j ∧ thresholdChoice N p t u = some a
                                    then (1 : ℝ) else 0) ∂arrivalLaw N := by
                                unfold selectionProbability
                                have hh := integral_toReal (μ := arrivalLaw N) (hind_meas N).aemeasurable
                                  (Filter.Eventually.of_forall fun u => (by split <;> simp :
                                    (if ∃ a : Fin N, a.val + 1 = j ∧ thresholdChoice N p t u = some a
                                      then (1 : ENNReal) else 0) < ⊤))
                                rw [← hh]
                                apply integral_congr_ae
                                exact Filter.Eventually.of_forall fun u => by
                                  by_cases h : ∃ a : Fin N, a.val + 1 = j ∧ thresholdChoice N p t u = some a
                                  · simp only [h, if_true, ENNReal.toReal_one]
                                  · simp only [h, if_false, ENNReal.toReal_zero]
                              have hPbounds (m k : ℕ) (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (f : ℕ → ℝ)
                                  (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) : 0 ≤ P m k τ f ∧ P m k τ f ≤ 1 := by
                                induction m generalizing k with
                                | zero => exact hf k
                                | succ m ih =>
                                  rw [hPs]
                                  have hk := ih k
                                  have hks := ih (k + 1)
                                  have ha0 := sub_nonneg.mpr hτ.2
                                  have hb0 := le_min (ht0 (k + 1)) hτ.1
                                  refine ⟨add_nonneg (mul_nonneg ha0 hk.1) (mul_nonneg hb0 hks.1), ?_⟩
                                  calc
                                    _ ≤ (1 - τ) * 1 + min (t (k + 1)) τ * 1 :=
                                      add_le_add (mul_le_mul_of_nonneg_left hk.2 ha0) (mul_le_mul_of_nonneg_left hks.2 hb0)
                                    _ ≤ 1 := by have := min_le_right (t (k + 1)) τ; linarith
                              have hPlimit (m k : ℕ) (τ : ℝ) (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ)
                                  (hf : ∀ r, Tendsto (fun n => f n r) atTop (𝓝 (g r))) :
                                  Tendsto (fun n => P m k τ (f n)) atTop (𝓝 (P m k τ g)) := by
                                induction m generalizing k with
                                | zero => exact hf k
                                | succ m ih =>
                                  simpa only [hPs] using
                                    (((tendsto_const_nhds (x := 1 - τ)).mul (ih k)).add
                                      ((tendsto_const_nhds (x := min (t (k + 1)) τ)).mul (ih (k + 1))))
                              have hPmeas (m k : ℕ) (f : ℝ → ℕ → ℝ) (hf : ∀ r, Measurable (fun τ => f τ r)) :
                                  Measurable (fun τ => P m k τ (f τ)) := by
                                induction m generalizing k with
                                | zero => exact hf k
                                | succ m ih =>
                                  simp_rw [hPs]
                                  exact ((measurable_const.sub measurable_id).mul (ih k)).add
                                    ((measurable_const.min measurable_id).mul (ih (k + 1)))
                              let D : ℕ → ℝ → ℝ := fun n τ => P (j - 1) 0 τ (fun r => if t (r + 1) ≤ τ then S n r τ else 0)
                              let G : ℝ → ℝ := fun τ => P (j - 1) 0 τ (fun r => if t (r + 1) ≤ τ then ⨅ n, S n r τ else 0)
                              have hDmeas (n : ℕ) : Measurable (D n) := by
                                apply hPmeas
                                intro r
                                exact Measurable.ite (measurableSet_le measurable_const measurable_id)
                                  (hScont n r).measurable measurable_const
                              have hDconv (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
                                  Tendsto (fun n => D n τ) atTop (𝓝 (G τ)) := by
                                apply hPlimit
                                intro r
                                split
                                · exact hSconv r τ hτ
                                · exact tendsto_const_nhds
                              have hDbounds (n : ℕ) (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ D n τ ∧ D n τ ≤ 1 := by
                                apply hPbounds (j - 1) 0 τ hτ
                                intro r
                                split
                                · exact hSbounds n r τ hτ
                                · norm_num
                              have hGbounds (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ G τ ∧ G τ ≤ 1 :=
                                isClosed_Icc.mem_of_tendsto (hDconv τ hτ) (Filter.Eventually.of_forall fun n => hDbounds n τ hτ)
                              let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
                              letI : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
                              have hDconv_ae : ∀ᵐ τ ∂μ, Tendsto (fun n => D n τ) atTop (𝓝 (G τ)) := by
                                filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
                                exact hDconv τ hτ
                              have hGmeas : AEStronglyMeasurable G μ :=
                                aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hDmeas n).aestronglyMeasurable) hDconv_ae
                              have hGint : Integrable G μ := by
                                apply (integrable_const (1 : ℝ)).mono' hGmeas
                                filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
                                rw [Real.norm_eq_abs, abs_of_nonneg (hGbounds τ hτ).1]
                                exact (hGbounds τ hτ).2
                              have hD_integral_conv : Tendsto (fun n => ∫ τ, D n τ ∂μ) atTop (𝓝 (∫ τ, G τ ∂μ)) := by
                                apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
                                  (fun n => (hDmeas n).aestronglyMeasurable) (integrable_const (1 : ℝ))
                                · intro n
                                  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
                                  rw [Real.norm_eq_abs, abs_of_nonneg (hDbounds n τ hτ).1]
                                  exact (hDbounds n τ hτ).2
                                · exact hDconv_ae
                              have hprob_integral (n : ℕ) : selectionProbability (n + (j - 1) + 1) p t j = ∫ τ, D n τ ∂μ := by
                                let M := n + (j - 1)
                                letI : IsProbabilityMeasure (arrivalLaw M) := ⟨hlaw M⟩
                                let a : Fin (M + 1) := ⟨j - 1, by dsimp only [M]; omega⟩
                                have haj : a.val + 1 = j := by dsimp only [a]; omega
                                have hevent (u : Fin (M + 1) → ℝ) :
                                    (∃ b : Fin (M + 1), b.val + 1 = j ∧ thresholdChoice (M + 1) p t u = some b) ↔
                                      thresholdChoice (M + 1) p t u = some a := by
                                  constructor
                                  · rintro ⟨b, hbj, hb⟩
                                    have hba : b = a := Fin.ext (by omega)
                                    simpa only [hba] using hb
                                  · intro h; exact ⟨a, haj, h⟩
                                let F : (Fin (M + 1) → ℝ) → ℝ := fun u => if thresholdChoice (M + 1) p t u = some a then 1 else 0
                                have hFmeas : Measurable F := by
                                  apply Measurable.ite ?_ measurable_const measurable_const
                                  have hs : {u : Fin (M + 1) → ℝ | thresholdChoice (M + 1) p t u = some a} =
                                      {u | ∃ b : Fin (M + 1), b.val + 1 = j ∧ thresholdChoice (M + 1) p t u = some b} := by
                                    ext u; exact (hevent u).symm
                                  rw [hs]; exact hevent_meas (M + 1)
                                have hFint : Integrable F (arrivalLaw (M + 1)) := by
                                  letI : IsProbabilityMeasure (arrivalLaw (M + 1)) := ⟨hlaw _⟩
                                  apply (integrable_const (1 : ℝ)).mono' hFmeas.aestronglyMeasurable
                                  exact Filter.Eventually.of_forall fun u => by dsimp only [F]; split <;> norm_num
                                let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) => ℝ) a
                                have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) => μ) a
                                have hcomp_int : Integrable (fun z : ℝ × (Fin M → ℝ) => F (a.insertNth (α := fun _ => ℝ) z.1 z.2))
                                    (μ.prod (arrivalLaw M)) := by
                                  have hi := (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hFint
                                  simpa only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply,
                                    Fin.insertNthEquiv, Equiv.coe_fn_mk, arrivalLaw] using hi
                                calc
                                  selectionProbability (n + (j - 1) + 1) p t j = ∫ u, F u ∂arrivalLaw (M + 1) := by
                                    rw [hprob_real]
                                    apply integral_congr_ae
                                    exact Filter.Eventually.of_forall fun u => by
                                      change (if ∃ b : Fin (M + 1), b.val + 1 = j ∧ thresholdChoice (M + 1) p t u = some b
                                        then (1 : ℝ) else 0) = F u
                                      simp only [F, hevent u]
                                  _ = ∫ z : ℝ × (Fin M → ℝ), F (a.insertNth (α := fun _ => ℝ) z.1 z.2)
                                      ∂(μ.prod (arrivalLaw M)) := by
                                    simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
                                      Equiv.coe_fn_mk, arrivalLaw] using (hmp.symm.integral_comp' F).symm
                                  _ = ∫ τ, ∫ u, F (a.insertNth (α := fun _ => ℝ) τ u) ∂arrivalLaw M ∂μ :=
                                    integral_prod _ hcomp_int
                                  _ = ∫ τ, D n τ ∂μ := by
                                    apply integral_congr_ae
                                    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
                                    have hinner : (∫ u, F (a.insertNth (α := fun _ => ℝ) τ u) ∂arrivalLaw M) =
                                        ∫ u, joint n (j - 1) 0 τ u ∂arrivalLaw M := by
                                      apply integral_congr_ae
                                      have hall : ∀ᵐ u : Fin M → ℝ ∂arrivalLaw M, ∀ b, u b ≠ τ := by
                                        apply ae_all_iff.mpr
                                        intro b
                                        exact Measure.ae_eval_ne (fun _ : Fin M => volume.restrict (Set.Icc (0 : ℝ) 1)) b τ
                                      filter_upwards [hall] with u hu
                                      have hc := hdelete_choice M a τ u hu
                                      simp only [F, hc, joint, Nat.zero_add]
                                      rfl
                                    rw [hinner, hjoint_integral n (j - 1) 0 τ hτ]
                              have hTs (k : ℕ) : thresholdProd t (k + 1) =
                                  thresholdProd t k * t (k + 1) := by
                                exact Finset.prod_Icc_succ_top (by omega) t
                              have hSweighted (i : ℕ) (τ : ℝ) (hτ : τ ∈ Set.Ioc (0 : ℝ) 1)
                                  (hlo : t i ≤ τ) (hhi : τ ≤ t (i + 1)) (k : ℕ) (hk : k ≤ i) :
                                  thresholdProd t k * (⨅ n, S n k τ) =
                                    thresholdProd t i / τ ^ i * τ ^ k := by
                                have hτcc : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
                                apply Nat.decreasingInduction (motive := fun k _ =>
                                  thresholdProd t k * (⨅ n, S n k τ) =
                                    thresholdProd t i / τ ^ i * τ ^ k) ?_ ?_ hk
                                · intro k hki ih
                                  have htk : t (k + 1) ≤ τ := (htmon hki).trans hlo
                                  have hfixed := hSfixed k τ hτcc
                                  rw [min_eq_left htk] at hfixed
                                  apply mul_left_cancel₀ (ne_of_gt hτ.1)
                                  calc
                                    τ * (thresholdProd t k * (⨅ n, S n k τ)) =
                                        thresholdProd t (k + 1) * (⨅ n, S n (k + 1) τ) := by
                                      rw [hTs]
                                      linear_combination thresholdProd t k * hfixed
                                    _ = thresholdProd t i / τ ^ i * τ ^ (k + 1) := ih
                                    _ = τ * (thresholdProd t i / τ ^ i * τ ^ k) := by
                                      rw [pow_succ]; ring
                                · have hone : (⨅ n, S n i τ) = 1 := by simp_rw [hSone _ i τ hhi]; simp
                                  rw [hone, mul_one, div_mul_cancel₀ _ (pow_ne_zero _ (ne_of_gt hτ.1))]
                              have hSgeometric (c τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
                                  (hc : ∀ k, t k ≤ c) (n k : ℕ) : S n k τ ≤ (1 - τ + c) ^ n := by
                                have hc0 : 0 ≤ c := (ht0 0).trans (hc 0)
                                have hr0 : 0 ≤ 1 - τ + c := add_nonneg (sub_nonneg.mpr hτ.2) hc0
                                induction n generalizing k with
                                | zero => simp [hS0]
                                | succ n ih =>
                                  rw [hSs, pow_succ]
                                  calc
                                    _ ≤ (1 - τ) * (1 - τ + c) ^ n +
                                        min (t (k + 1)) τ * (1 - τ + c) ^ n :=
                                      add_le_add (mul_le_mul_of_nonneg_left (ih k) (sub_nonneg.mpr hτ.2))
                                        (mul_le_mul_of_nonneg_left (ih (k + 1)) (le_min (ht0 _) hτ.1))
                                    _ ≤ (1 - τ + c) ^ n * (1 - τ + c) := by
                                      have hm : min (t (k + 1)) τ ≤ c := (min_le_left _ _).trans (hc _)
                                      have hp := pow_nonneg hr0 n
                                      nlinarith
                              have hSabove (c τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
                                  (hc : ∀ k, t k ≤ c) (hct : c < τ) (k : ℕ) :
                                  Tendsto (fun n => S n k τ) atTop (𝓝 0) := by
                                have hc0 : 0 ≤ c := (ht0 0).trans (hc 0)
                                apply squeeze_zero (fun n => (hSbounds n k τ hτ).1) (hSgeometric c τ hτ hc · k)
                                exact tendsto_pow_atTop_nhds_zero_of_lt_one
                                  (add_nonneg (sub_nonneg.mpr hτ.2) hc0) (by linarith)
                              have hPzero (m k : ℕ) (τ : ℝ) (f : ℕ → ℝ) (hf : ∀ r, k ≤ r → f r = 0) : P m k τ f = 0 := by
                                induction m generalizing k with
                                | zero => exact hf k le_rfl
                                | succ m ih =>
                                  rw [hPs, ih k hf, ih (k + 1) (fun r hr => hf r (by omega))]
                                  ring
                              have hQstep (m k : ℕ) (τ : ℝ) (f : ℕ → ℝ)
                                  (hf : ∀ r, τ < t (r + 1) → f r = 0) :
                                  thresholdProd t k * P (m + 1) k τ f =
                                    (1 - τ) * (thresholdProd t k * P m k τ f) +
                                    thresholdProd t (k + 1) * P m (k + 1) τ f := by
                                by_cases hk : t (k + 1) ≤ τ
                                · rw [hPs, min_eq_left hk, hTs]; ring
                                · have hz : P m (k + 1) τ f = 0 := by
                                    apply hPzero
                                    intro r hr
                                    exact hf r ((lt_of_not_ge hk).trans_le (htmon (by omega)))
                                  rw [hPs, hz, hTs]; ring
                              have hQsum (m k : ℕ) (τ : ℝ) (f : ℕ → ℝ)
                                  (hf : ∀ r, τ < t (r + 1) → f r = 0) :
                                  thresholdProd t k * P m k τ f =
                                    ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) *
                                      ((1 - τ) ^ (m - r) * (thresholdProd t (k + r) * f (k + r))) := by
                                induction m generalizing k with
                                | zero => simp [hP0]
                                | succ m ih =>
                                  rw [hQstep m k τ f hf, ih k, ih (k + 1),
                                    Finset.sum_choose_succ_mul (fun r s => (1 - τ) ^ s *
                                      (thresholdProd t (k + r) * f (k + r))) m]
                                  congr 1
                                  · rw [Finset.mul_sum]
                                    apply Finset.sum_congr rfl
                                    intro r hr
                                    have hrm : r ≤ m := by have := Finset.mem_range.mp hr; omega
                                    rw [show m + 1 - r = (m - r) + 1 by omega, pow_succ]
                                    ring
                                  · apply Finset.sum_congr rfl
                                    intro r hr
                                    rw [show k + 1 + r = k + (r + 1) by omega]
                              have hGinterval (i : ℕ) (hi : 1 ≤ i) (τ : ℝ) (hτ0 : 0 < τ)
                                  (hlo : t i ≤ τ) (hhi : τ < t (i + 1)) : G τ = rankLimitIntegrand t j i τ := by
                                have hτ1 : τ ≤ 1 := hhi.le.trans (ht1 _)
                                let f : ℕ → ℝ := fun r => if t (r + 1) ≤ τ then ⨅ n, S n r τ else 0
                                have hf : ∀ r, τ < t (r + 1) → f r = 0 := by intro r hr; simp only [f, not_le.mpr hr, if_false]
                                have hexp := hQsum (j - 1) 0 τ f hf
                                have hj' : j - 1 + 1 = j := by omega
                                have hT0 : thresholdProd t 0 = 1 := by
                                  simp [thresholdProd]
                                simp only [hT0, one_mul, Nat.zero_add, hj'] at hexp
                                let H : ℕ → ℝ := fun l => thresholdProd t i / τ ^ i *
                                  ((j - 1).choose (l - 1) : ℝ) * (1 - τ) ^ (j - l) * τ ^ (l - 1)
                                calc
                                  G τ = ∑ r ∈ Finset.range j, if r < i then H (r + 1) else 0 := by
                                    change P (j - 1) 0 τ f = _
                                    rw [hexp]
                                    apply Finset.sum_congr rfl
                                    intro r hr
                                    by_cases hri : r < i
                                    · have htr : t (r + 1) ≤ τ := (htmon hri).trans hlo
                                      simp only [f, htr, if_true, hri]
                                      rw [hSweighted i τ ⟨hτ0, hτ1⟩ hlo hhi.le r (by omega)]
                                      dsimp only [H]
                                      simp only [Nat.add_sub_cancel]
                                      rw [show j - 1 - r = j - (r + 1) by omega]
                                      ring
                                    · have htr : τ < t (r + 1) := hhi.trans_le (htmon (by omega))
                                      simp only [f, not_le.mpr htr, if_false, hri, mul_zero]
                                  _ = ∑ r ∈ (Finset.range j).filter (fun r => r < i), H (r + 1) := by rw [Finset.sum_filter]
                                  _ = ∑ l ∈ Finset.Icc 1 (min j i), H l := by
                                    apply Finset.sum_bij (fun r _ => r + 1)
                                    · intro r hr
                                      obtain ⟨hrj, hri⟩ := Finset.mem_filter.mp hr
                                      have hrj' := Finset.mem_range.mp hrj
                                      exact Finset.mem_Icc.mpr ⟨by omega, le_min (by omega) (by omega)⟩
                                    · intro r hr s hs heq
                                      omega
                                    · intro l hl
                                      obtain ⟨hl1, hl2⟩ := Finset.mem_Icc.mp hl
                                      have hlj := hl2.trans (min_le_left j i)
                                      have hli := hl2.trans (min_le_right j i)
                                      refine ⟨l - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
                                    · intro r hr; rfl
                                  _ = rankLimitIntegrand t j i τ := rfl
                              have hGbelow (τ : ℝ) (hτ : τ < t 1) : G τ = 0 := by
                                apply hPzero
                                intro r hr
                                have htr : τ < t (r + 1) := hτ.trans_le (htmon (by omega))
                                simp only [not_le.mpr htr, if_false]
                              let c : ℝ := sSup (Set.range t)
                              have hcbdd : BddAbove (Set.range t) := ⟨1, by rintro _ ⟨k, rfl⟩; exact ht1 k⟩
                              have hcle (k : ℕ) : t k ≤ c := le_csSup hcbdd ⟨k, rfl⟩
                              have hGabove (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hcτ : c < τ) : G τ = 0 := by
                                have hL (r : ℕ) : (⨅ n, S n r τ) = 0 :=
                                  tendsto_nhds_unique (hSconv r τ hτ) (hSabove c τ hτ hcle hcτ r)
                                apply hPzero
                                intro r hr
                                split <;> simp only [hL, if_true]
                              let E : ℕ → Set ℝ := fun i => Set.Ioc (t (i + 1)) (t (i + 1 + 1))
                              have hEmeas (i : ℕ) : MeasurableSet (E i) := measurableSet_Ioc
                              have hEsub (i : ℕ) : E i ⊆ Set.Icc (0 : ℝ) 1 := by
                                intro τ hτ
                                exact ⟨(ht0 _).trans hτ.1.le, hτ.2.trans (ht1 _)⟩
                              have hEdisj : Pairwise (Function.onFun Disjoint E) := by
                                intro i k hik
                                apply Set.disjoint_left.mpr
                                intro τ hτi hτk
                                rcases lt_or_gt_of_ne hik with hik | hki
                                · have hle : t (i + 1 + 1) ≤ t (k + 1) := htmon (by omega)
                                  exact (not_lt_of_ge (hτi.2.trans hle)) hτk.1
                                · have hle : t (k + 1 + 1) ≤ t (i + 1) := htmon (by omega)
                                  exact (not_lt_of_ge (hτk.2.trans hle)) hτi.1
                              have hEcover (τ : ℝ) (hlo : t 1 < τ) (hhi : τ < c) : ∃ i, τ ∈ E i := by
                                have hex : ∃ k : ℕ, τ ≤ t k := by
                                  by_contra h
                                  have hle : c ≤ τ := csSup_le (Set.range_nonempty t) (by
                                    rintro _ ⟨k, rfl⟩
                                    exact le_of_lt (lt_of_not_ge (fun hk => h ⟨k, hk⟩)))
                                  exact (not_le_of_gt hhi) hle
                                let k := Nat.find hex
                                have hkτ : τ ≤ t k := Nat.find_spec hex
                                have hk2 : 2 ≤ k := by
                                  by_contra h
                                  have hk1 : k ≤ 1 := by omega
                                  exact (not_le_of_gt hlo) (hkτ.trans (htmon hk1))
                                have hprev : t (k - 1) < τ :=
                                  lt_of_not_ge (Nat.find_min hex (show k - 1 < Nat.find hex by dsimp only [k] at hk2 ⊢; omega))
                                refine ⟨k - 2, ?_⟩
                                change t (k - 2 + 1) < τ ∧ τ ≤ t (k - 2 + 1 + 1)
                                rw [show k - 2 + 1 = k - 1 by omega, show k - 1 + 1 = k by omega]
                                exact ⟨hprev, hkτ⟩
                              have hGoff : ∀ᵐ τ ∂μ, τ ∉ ⋃ i, E i → G τ = 0 := by
                                filter_upwards [ae_restrict_mem measurableSet_Icc, Measure.ae_ne μ (t 1), Measure.ae_ne μ c]
                                  with τ hτ hne1 hnec
                                intro hn
                                by_cases hbelow : τ < t 1
                                · exact hGbelow τ hbelow
                                · have hlo : t 1 < τ := lt_of_le_of_ne (le_of_not_gt hbelow) (Ne.symm hne1)
                                  by_cases hbefore : τ < c
                                  · obtain ⟨i, hi⟩ := hEcover τ hlo hbefore
                                    exact (hn (Set.mem_iUnion.mpr ⟨i, hi⟩)).elim
                                  · exact hGabove τ hτ (lt_of_le_of_ne (le_of_not_gt hbefore) (Ne.symm hnec))
                              have hEint (i : ℕ) : (∫ τ in E i, G τ ∂μ) = rankLimitTerm t j (i + 1) := by
                                have hre : μ.restrict (E i) = volume.restrict (E i) :=
                                  Measure.restrict_restrict_of_subset (hEsub i)
                                change (∫ τ, G τ ∂μ.restrict (E i)) = _
                                rw [hre]
                                rw [rankLimitTerm, intervalIntegral.integral_of_le (htmon (Nat.le_succ (i + 1)))]
                                apply integral_congr_ae
                                filter_upwards [ae_restrict_mem (hEmeas i),
                                  ae_restrict_of_ae (Measure.ae_ne volume (t (i + 1 + 1)))] with τ hτ hne
                                exact hGinterval (i + 1) (by omega) τ ((ht0 _).trans_lt hτ.1) hτ.1.le
                                  (lt_of_le_of_ne hτ.2 hne)
                              have hGsum : (∫ τ, G τ ∂μ) = ∑' i : ℕ, rankLimitTerm t j (i + 1) := by
                                rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hGoff,
                                  integral_iUnion hEmeas hEdisj hGint.integrableOn]
                                exact tsum_congr hEint
                              have hPmono (m k : ℕ) (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
                                  (f g : ℕ → ℝ) (hfg : ∀ r, f r ≤ g r) : P m k τ f ≤ P m k τ g := by
                                induction m generalizing k with
                                | zero => exact hfg k
                                | succ m ih =>
                                  rw [hPs, hPs]
                                  exact add_le_add
                                    (mul_le_mul_of_nonneg_left (ih k) (sub_nonneg.mpr hτ.2))
                                    (mul_le_mul_of_nonneg_left (ih (k + 1)) (le_min (ht0 _) hτ.1))
                              have hGleD (n : ℕ) (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : G τ ≤ D n τ := by
                                apply hPmono (j - 1) 0 τ hτ
                                intro r
                                split
                                · have hlow : BddBelow (Set.range (fun n => S n r τ)) :=
                                    ⟨0, by rintro _ ⟨k, rfl⟩; exact (hSbounds k r τ hτ).1⟩
                                  exact ciInf_le hlow n
                                · exact le_rfl
                              let R : ℝ → ℝ := fun τ => ∑ l ∈ Finset.Icc 1 j,
                                SampleDrivenOS.Limit.thresholdQ t τ l *
                                  ((j - 1).choose (l - 1) : ℝ) * (1 - τ) ^ (j - l) * τ ^ l
                              have hQform (i : ℕ) (τ : ℝ) (hi : t i ≤ τ ∧ τ < t (i + 1)) (l : ℕ) :
                                  SampleDrivenOS.Limit.thresholdQ t τ l =
                                    if l ≤ i then thresholdProd t i / τ ^ (i + 1) else 0 := by
                                have hex : ∃ k : ℕ, t k ≤ τ ∧ τ < t (k + 1) := ⟨i, hi⟩
                                have hfi := Nat.find_spec hex
                                have hfind : Nat.find hex = i := by
                                  apply le_antisymm (Nat.find_min' hex hi)
                                  by_contra hn
                                  have hsmall : Nat.find hex + 1 ≤ i := by omega
                                  exact (not_lt_of_ge ((htmon hsmall).trans hi.1)) hfi.2
                                unfold SampleDrivenOS.Limit.thresholdQ
                                rw [dif_pos hex, hfind]
                              have hCover (τ : ℝ) (hτp : p ≤ τ) (hτc : τ < c) :
                                  ∃ i : ℕ, t i ≤ τ ∧ τ < t (i + 1) := by
                                have hex : ∃ k : ℕ, τ < t k := by
                                  by_contra hn
                                  have hle : c ≤ τ := csSup_le (Set.range_nonempty t) (by
                                    rintro _ ⟨k, rfl⟩
                                    exact le_of_not_gt (fun h => hn ⟨k, h⟩))
                                  exact (not_le_of_gt hτc) hle
                                let k := Nat.find hex
                                have hk : τ < t k := Nat.find_spec hex
                                have hkpos : 0 < k := by
                                  by_contra hn
                                  have he : k = 0 := by omega
                                  rw [he, ht.1] at hk
                                  exact (not_lt_of_ge hτp) hk
                                have hprev : t (k - 1) ≤ τ :=
                                  le_of_not_gt (Nat.find_min hex (show k - 1 < Nat.find hex by dsimp only [k] at hkpos ⊢; omega))
                                exact ⟨k - 1, hprev, by simpa only [Nat.sub_add_cancel hkpos] using hk⟩
                              have hGR : G =ᵐ[μ] R := by
                                filter_upwards [ae_restrict_mem measurableSet_Icc, Measure.ae_ne μ 0, Measure.ae_ne μ c]
                                  with τ hτ hne0 hnec
                                have hτpos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hne0)
                                by_cases hex : ∃ i : ℕ, t i ≤ τ ∧ τ < t (i + 1)
                                · let i := Nat.find hex
                                  have hi : t i ≤ τ ∧ τ < t (i + 1) := Nat.find_spec hex
                                  by_cases hi0 : i = 0
                                  · have hg : G τ = 0 := hGbelow τ (by simpa only [hi0] using hi.2)
                                    rw [hg]
                                    symm
                                    apply Finset.sum_eq_zero
                                    intro l hl
                                    have hl1 := (Finset.mem_Icc.mp hl).1
                                    rw [hQform i τ hi l]
                                    have hn : ¬l ≤ i := by omega
                                    simp only [if_neg hn, zero_mul]
                                  · rw [hGinterval i (by omega) τ hτpos hi.1 hi.2]
                                    unfold rankLimitIntegrand
                                    symm
                                    calc
                                      R τ = ∑ l ∈ Finset.Icc 1 j, if l ≤ i then
                                          thresholdProd t i / τ ^ i * ((j - 1).choose (l - 1) : ℝ) *
                                            (1 - τ) ^ (j - l) * τ ^ (l - 1) else 0 := by
                                        apply Finset.sum_congr rfl
                                        intro l hl
                                        rw [hQform i τ hi l]
                                        by_cases hli : l ≤ i
                                        · simp only [if_pos hli]
                                          have hl1 := (Finset.mem_Icc.mp hl).1
                                          have hpw : τ ^ l = τ ^ (l - 1) * τ := by
                                            rw [← pow_succ, Nat.sub_add_cancel hl1]
                                          rw [hpw, pow_succ]
                                          field_simp [ne_of_gt hτpos]
                                        · simp only [if_neg hli, zero_mul]
                                      _ = ∑ l ∈ (Finset.Icc 1 j).filter (fun l => l ≤ i),
                                          thresholdProd t i / τ ^ i * ((j - 1).choose (l - 1) : ℝ) *
                                            (1 - τ) ^ (j - l) * τ ^ (l - 1) := by rw [Finset.sum_filter]
                                      _ = _ := by
                                        congr 1
                                        ext l
                                        simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff, and_assoc]
                                · have hr : R τ = 0 := by
                                    apply Finset.sum_eq_zero
                                    intro l _
                                    simp only [R, SampleDrivenOS.Limit.thresholdQ, dif_neg hex, zero_mul]
                                  rw [hr]
                                  by_cases hb : τ < t 1
                                  · exact hGbelow τ hb
                                  · have hafter : c < τ := by
                                      by_contra hn
                                      have hbefore : τ < c := lt_of_le_of_ne (le_of_not_gt hn) hnec
                                      exact hex (hCover τ ((ht.2.2 1).1.trans (le_of_not_gt hb)) hbefore)
                                    exact hGabove τ hτ hafter
                              have hRbelow (τ : ℝ) (hτ : τ < p) : R τ = 0 := by
                                have hn : ¬∃ i : ℕ, t i ≤ τ ∧ τ < t (i + 1) := by
                                  rintro ⟨i, hi, _⟩
                                  exact (not_le_of_gt hτ) ((ht.2.2 i).1.trans hi)
                                apply Finset.sum_eq_zero
                                intro l _
                                simp only [SampleDrivenOS.Limit.thresholdQ, dif_neg hn, zero_mul]
                              have hInd : (Set.Icc p 1).indicator R = (Set.Icc (0 : ℝ) 1).indicator R := by
                                funext τ
                                by_cases ha : τ ∈ Set.Icc p 1
                                · have hb : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.trans ha.1, ha.2⟩
                                  simp only [Set.indicator_of_mem ha, Set.indicator_of_mem hb]
                                · by_cases hb : τ ∈ Set.Icc (0 : ℝ) 1
                                  · have hτp : τ < p := lt_of_not_ge (fun h => ha ⟨h, hb.2⟩)
                                    simp only [Set.indicator_of_notMem ha, Set.indicator_of_mem hb, hRbelow τ hτp]
                                  · simp only [Set.indicator_of_notMem ha, Set.indicator_of_notMem hb]
                              have hRep : (∑' i : ℕ, rankLimitTerm t j (i + 1)) = ∫ τ in p..1, R τ := by
                                calc
                                  _ = ∫ τ, G τ ∂μ := hGsum.symm
                                  _ = ∫ τ, R τ ∂μ := integral_congr_ae hGR
                                  _ = ∫ τ in Set.Icc p 1, R τ := by
                                    change (∫ τ in Set.Icc (0 : ℝ) 1, R τ) = _
                                    rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
                                    exact congrArg (fun f : ℝ → ℝ => ∫ τ, f τ) hInd.symm
                                  _ = _ := by rw [intervalIntegral.integral_of_le hp.2.le, integral_Icc_eq_integral_Ioc]
                              refine ⟨hint, hsum, ?_, ?_, hRep⟩
                              · apply (tendsto_add_atTop_iff_nat (j - 1)).mp
                                simpa only [hprob_integral, hGsum] using hD_integral_conv
                              · intro M hM
                                have hDint : Integrable (D (M - j)) μ := by
                                  apply Integrable.of_bound (hDmeas (M - j)).aestronglyMeasurable 1
                                  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
                                  rw [Real.norm_eq_abs, abs_of_nonneg (hDbounds _ τ hτ).1]
                                  exact (hDbounds _ τ hτ).2
                                calc
                                  (∑' i : ℕ, rankLimitTerm t j (i + 1)) = ∫ τ, G τ ∂μ := hGsum.symm
                                  _ ≤ ∫ τ, D (M - j) τ ∂μ := by
                                    apply integral_mono_ae hGint hDint
                                    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
                                    exact hGleD _ τ hτ
                                  _ = selectionProbability ((M - j) + (j - 1) + 1) p t j :=
                                    (hprob_integral (M - j)).symm
                                  _ = selectionProbability M p t j := by congr 1; omega

            have hQPowerBound (l : ℕ) (hl : 1 ≤ l) (τ : ℝ) (hτ : τ ∈ Set.Icc p 1) :
                0 ≤ SampleDrivenOS.Limit.thresholdQ t τ l * τ ^ l ∧
                  SampleDrivenOS.Limit.thresholdQ t τ l * τ ^ l ≤ 1 := by
              have hτ0 : 0 ≤ τ := hp.1.trans hτ.1
              constructor
              · exact mul_nonneg (hQNonneg t ht.1 τ hτ.1 l) (pow_nonneg hτ0 _)
              by_cases hz : τ = 0
              · simp [hz, Nat.ne_of_gt (show 0 < l by omega)]
              have hτpos : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hz)
              unfold SampleDrivenOS.Limit.thresholdQ
              split_ifs with hex hli
              · let i := Nat.find hex
                have hi : t i ≤ τ := (Nat.find_spec hex).1
                have hprod : SampleDrivenOS.Structure.thresholdProd t i ≤ τ ^ i := by
                  unfold SampleDrivenOS.Structure.thresholdProd
                  calc
                    (∏ r ∈ Finset.Icc 1 i, t r) ≤ ∏ r ∈ Finset.Icc 1 i, τ := by
                      apply Finset.prod_le_prod
                      · intro r _; exact hp.1.trans (ht.1.2.2 r).1
                      · intro r hr; exact ((ht.1.2.1) (Finset.mem_Icc.mp hr).2).trans hi
                    _ = τ ^ i := by simp
                have hratio : 0 ≤ SampleDrivenOS.Structure.thresholdProd t i / τ ^ i :=
                  div_nonneg (Finset.prod_nonneg (fun r _ => hp.1.trans (ht.1.2.2 r).1)) (pow_nonneg hτ0 _)
                have hratio1 : SampleDrivenOS.Structure.thresholdProd t i / τ ^ i ≤ 1 :=
                  (div_le_one (pow_pos hτpos i)).mpr hprod
                have hpw : τ ^ l = τ ^ (l - 1) * τ := by rw [← pow_succ, Nat.sub_add_cancel hl]
                calc
                  SampleDrivenOS.Structure.thresholdProd t i / τ ^ (i + 1) * τ ^ l =
                      (SampleDrivenOS.Structure.thresholdProd t i / τ ^ i) * τ ^ (l - 1) := by
                        rw [hpw, pow_succ]
                        field_simp [hz]
                  _ ≤ 1 * 1 := mul_le_mul hratio1 (pow_le_one₀ hτ0 hτ.2)
                    (pow_nonneg hτ0 _) zero_le_one
                  _ = 1 := mul_one _
              all_goals simp only [zero_mul, zero_le_one]
            open MeasureTheory in
              have hQPowerInt (l : ℕ) (hl : 1 ≤ l) : IntervalIntegrable
                  (fun τ => SampleDrivenOS.Limit.thresholdQ t τ l * τ ^ l) volume p 1 := by
                rw [intervalIntegrable_iff_integrableOn_Icc_of_le hp.2.le]
                apply IntegrableOn.of_bound (by simp only [Real.volume_Icc, ENNReal.ofReal_lt_top]) (by fun_prop) 1
                filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
                rw [Real.norm_eq_abs, abs_of_nonneg (hQPowerBound l hl τ hτ).1]
                exact (hQPowerBound l hl τ hτ).2
            open MeasureTheory in
              have hRankTermInt (l j : ℕ) (hl : 1 ≤ l) : IntervalIntegrable
                  (fun τ => SampleDrivenOS.Limit.thresholdQ t τ l *
                    ((j - 1).choose (l - 1) : ℝ) * (1 - τ) ^ (j - l) * τ ^ l) volume p 1 := by
                have h := (hQPowerInt l hl).mul_continuousOn
                  (show ContinuousOn (fun τ : ℝ => ((j - 1).choose (l - 1) : ℝ) * (1 - τ) ^ (j - l))
                    (Set.uIcc p 1) from by fun_prop)
                convert h using 1
                ext τ
                ring
            have hTriangular (k : ℕ) (F : ℕ → ℕ → ℝ) :
                (∑ l ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc l k, F l j) =
                  ∑ j ∈ Finset.Icc 1 k, ∑ l ∈ Finset.Icc 1 j, F l j := by
              calc
                _ = ∑ l ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 k, if l ≤ j then F l j else 0 := by
                  apply Finset.sum_congr rfl
                  intro l hl
                  rw [← Finset.sum_filter]
                  congr 1
                  ext j
                  simp only [Finset.mem_filter, Finset.mem_Icc]
                  have := Finset.mem_Icc.mp hl
                  omega
                _ = ∑ j ∈ Finset.Icc 1 k, ∑ l ∈ Finset.Icc 1 k, if l ≤ j then F l j else 0 := Finset.sum_comm
                _ = _ := by
                  apply Finset.sum_congr rfl
                  intro j hj
                  rw [← Finset.sum_filter]
                  congr 1
                  ext l
                  simp only [Finset.mem_filter, Finset.mem_Icc]
                  have := Finset.mem_Icc.mp hj
                  omega
            open MeasureTheory in
              have hFkRankSum (k : ℕ) :
                  SampleDrivenOS.Structure.Fk p (SampleDrivenOS.Limit.thresholdQ t) k =
                    ∑ j ∈ Finset.Icc 1 k, ∑' i : ℕ, rankLimitTerm t j (i + 1) := by
                calc
                  _ = ∑ l ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc l k,
                      ∫ τ in p..1, SampleDrivenOS.Limit.thresholdQ t τ l *
                        ((j - 1).choose (l - 1) : ℝ) * (1 - τ) ^ (j - l) * τ ^ l := by
                    apply Finset.sum_congr rfl
                    intro l hl
                    have heq : (fun τ => SampleDrivenOS.Limit.thresholdQ t τ l * SampleDrivenOS.Structure.nbTerm k l τ) =
                        (fun τ => ∑ j ∈ Finset.Icc l k, SampleDrivenOS.Limit.thresholdQ t τ l *
                          ((j - 1).choose (l - 1) : ℝ) * (1 - τ) ^ (j - l) * τ ^ l) := by
                      funext τ
                      unfold SampleDrivenOS.Structure.nbTerm
                      rw [Finset.mul_sum]
                      apply Finset.sum_congr rfl
                      intro j _
                      ring
                    rw [heq, intervalIntegral.integral_finsetSum]
                    exact fun j _ => hRankTermInt l j (Finset.mem_Icc.mp hl).1
                  _ = ∑ j ∈ Finset.Icc 1 k, ∑ l ∈ Finset.Icc 1 j,
                      ∫ τ in p..1, SampleDrivenOS.Limit.thresholdQ t τ l *
                        ((j - 1).choose (l - 1) : ℝ) * (1 - τ) ^ (j - l) * τ ^ l := hTriangular k _
                  _ = _ := by
                    apply Finset.sum_congr rfl
                    intro j hj
                    rw [← intervalIntegral.integral_finsetSum]
                    · exact (hRankLimit ht.1 j (Finset.mem_Icc.mp hj).1).2.2.2.2.symm
                    · exact fun l hl => hRankTermInt l j (Finset.mem_Icc.mp hl).1
            open MeasureTheory in
              have hUnitOnline : (∫ x : ℝ, (if p ≤ x then (1 : ℝ) else 0)
                  ∂volume.restrict (Set.Icc (0 : ℝ) 1)) = 1 - p := by
                have he : (fun x : ℝ => if p ≤ x then (1 : ℝ) else 0) =
                    (Set.Ici p).indicator (fun _ : ℝ => (1 : ℝ)) := by funext x; simp [Set.indicator_apply]
                rw [he, integral_indicator measurableSet_Ici, setIntegral_const]
                have hset : Set.Ici p ∩ Set.Icc (0 : ℝ) 1 = Set.Icc p 1 := by
                  ext x
                  simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
                  constructor
                  · rintro ⟨hpx, h0x, hx1⟩; exact ⟨hpx, hx1⟩
                  · rintro ⟨hpx, hx1⟩; exact ⟨hpx, hp.1.trans hpx, hx1⟩
                simp only [measureReal_def, Measure.restrict_apply measurableSet_Ici, hset,
                  Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [hp.2] : 0 ≤ 1 - p), smul_eq_mul, mul_one]
            open MeasureTheory in
              have hUnitSample : (∫ x : ℝ, (if x < p then (1 : ℝ) else 0)
                  ∂volume.restrict (Set.Icc (0 : ℝ) 1)) = p := by
                have he : (fun x : ℝ => if x < p then (1 : ℝ) else 0) =
                    (Set.Iio p).indicator (fun _ : ℝ => (1 : ℝ)) := by funext x; simp [Set.indicator_apply]
                rw [he, integral_indicator measurableSet_Iio, setIntegral_const]
                have hset : Set.Iio p ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 p := by
                  ext x
                  simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
                  constructor
                  · rintro ⟨hxp, h0x, hx1⟩; exact ⟨h0x, hxp⟩
                  · rintro ⟨h0x, hxp⟩; exact ⟨hxp, h0x, hxp.le.trans hp.2.le⟩
                simp only [measureReal_def, Measure.restrict_apply measurableSet_Iio, hset,
                  Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hp.1, smul_eq_mul, mul_one]
            open MeasureTheory in
              have hFirstOnlineIntegral (M : ℕ) (a : Fin M) :
                  (∫ u : Fin M → ℝ, (if p ≤ u a ∧ ∀ b : Fin M, b < a → u b < p
                    then (1 : ℝ) else 0) ∂arrivalLaw M) = (1 - p) * p ^ a.val := by
                let K (b : Fin M) (x : ℝ) : ℝ := if b < a then (if x < p then 1 else 0)
                  else if b = a then (if p ≤ x then 1 else 0) else 1
                have hProd (u : Fin M → ℝ) : (∏ b : Fin M, K b (u b)) =
                    if p ≤ u a ∧ ∀ b : Fin M, b < a → u b < p then 1 else 0 := by
                  by_cases hE : p ≤ u a ∧ ∀ b : Fin M, b < a → u b < p
                  · rw [if_pos hE]
                    apply Finset.prod_eq_one
                    intro b _
                    by_cases hba : b < a
                    · simp [K, hba, hE.2 b hba]
                    · by_cases hbe : b = a
                      · subst b; simp [K, hE.1]
                      · simp [K, hba, hbe]
                  · rw [if_neg hE]
                    by_cases ha : p ≤ u a
                    · have hex : ∃ b : Fin M, b < a ∧ ¬u b < p := by
                        by_contra hn
                        apply hE
                        refine ⟨ha, ?_⟩
                        intro b hb
                        exact not_not.mp (fun h => hn ⟨b, hb, h⟩)
                      obtain ⟨b, hb, hub⟩ := hex
                      apply Finset.prod_eq_zero (Finset.mem_univ b)
                      simp [K, hb, hub]
                    · apply Finset.prod_eq_zero (Finset.mem_univ a)
                      simp [K, ha]
                have hFun : (fun u : Fin M → ℝ => if p ≤ u a ∧ ∀ b : Fin M, b < a → u b < p
                    then (1 : ℝ) else 0) = fun u => ∏ b : Fin M, K b (u b) := by
                  funext u; exact (hProd u).symm
                rw [hFun]
                unfold arrivalLaw
                rw [integral_fintype_prod_eq_prod]
                have hInt (b : Fin M) : (∫ x, K b x ∂volume.restrict (Set.Icc (0 : ℝ) 1)) =
                    if b < a then p else if b = a then 1 - p else 1 := by
                  by_cases hb : b < a
                  · simpa only [K, if_pos hb] using hUnitSample
                  · by_cases he : b = a
                    · simpa only [K, if_neg hb, if_pos he] using hUnitOnline
                    · simp [K, hb, he]
                simp_rw [hInt]
                rw [Finset.prod_ite]
                simp only [Finset.prod_const, Finset.prod_ite_eq', Finset.mem_filter, Finset.mem_univ,
                  true_and, lt_self_iff_false, not_false_eq_true, if_true]
                have hset : Finset.univ.filter (fun b : Fin M => b < a) = Finset.Iio a := by ext b; simp
                rw [hset, Fin.card_Iio]
                ring
            open MeasureTheory in
              have hOfflineWeightSum (M : ℕ) (v : Fin M → ℝ) (hv : IsWeights v) :
                  clockOfflineMean p v = ∑ a : Fin M, ((1 - p) * p ^ a.val) * v a := by
                let F (a : Fin M) (u : Fin M → ℝ) : ℝ :=
                  if p ≤ u a ∧ ∀ b : Fin M, b < a → u b < p then 1 else 0
                have hPoint (u : Fin M → ℝ) : clockOffline p v u = ∑ a : Fin M, F a u * v a := by
                  let S := Finset.univ.filter (fun a : Fin M => p ≤ u a)
                  by_cases hS : S.Nonempty
                  · let a0 := S.min' hS
                    have ha0S : a0 ∈ S := Finset.min'_mem _ _
                    have ha0 : p ≤ u a0 := (Finset.mem_filter.mp ha0S).2
                    have hFirst (a : Fin M) : (p ≤ u a ∧ ∀ b : Fin M, b < a → u b < p) ↔ a = a0 := by
                      constructor
                      · intro ha
                        have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.1⟩
                        apply le_antisymm
                        · by_contra hn
                          exact (not_lt_of_ge ha0) (ha.2 a0 (lt_of_not_ge hn))
                        · exact Finset.min'_le _ _ haS
                      · rintro rfl
                        refine ⟨ha0, ?_⟩
                        intro b hb
                        by_contra hn
                        have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hn⟩
                        exact (not_lt_of_ge (Finset.min'_le S b hbS)) hb
                    have hMax : clockOffline p v u = v a0 := by
                      apply le_antisymm
                      · apply Finset.max'_le
                        intro z hz
                        rcases Finset.mem_insert.mp hz with rfl | hz
                        · exact hv.1 a0
                        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
                          exact hv.2 (Finset.min'_le S b hb)
                      · apply Finset.le_max'
                        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a0, ha0S, rfl⟩)
                    rw [hMax]
                    simp only [F, hFirst, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
                  · have hEmpty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
                    have hNone (a : Fin M) : ¬p ≤ u a := by
                      intro ha
                      exact hS ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
                    have hMax : clockOffline p v u = 0 := by
                      unfold clockOffline
                      change (insert 0 (S.image v)).max' _ = 0
                      simp [hEmpty]
                    rw [hMax]
                    simp only [F, hNone, false_and, if_false, zero_mul, Finset.sum_const_zero]
                have hFmeas (a : Fin M) : Measurable (F a) := by
                  apply Measurable.ite _ measurable_const measurable_const
                  apply (measurableSet_le measurable_const (measurable_pi_apply a)).inter
                  apply measurableSet_setOfPred.mpr
                  apply Measurable.forall
                  intro b
                  exact measurableSet_setOfPred.mp ((MeasurableSet.const _).imp
                    (measurableSet_lt (measurable_pi_apply b) measurable_const))
                have hFint (a : Fin M) : Integrable (fun u => F a u * v a) (arrivalLaw M) := by
                  have : IsFiniteMeasure (arrivalLaw M) := by unfold arrivalLaw; infer_instance
                  apply Integrable.of_bound ((hFmeas a).mul measurable_const).aestronglyMeasurable |v a|
                  apply Filter.Eventually.of_forall
                  intro u
                  change ‖F a u * v a‖ ≤ |v a|
                  dsimp only [F]
                  split <;> simp
                unfold clockOfflineMean
                simp_rw [hPoint]
                rw [integral_finsetSum _ (fun a _ => hFint a)]
                apply Finset.sum_congr rfl
                intro a _
                rw [integral_mul_const]
                congr 1
                exact hFirstOnlineIntegral M a
            have hShiftSum (k : ℕ) (f : ℕ → ℝ) :
                (∑ i ∈ Finset.range k, f (i + 1)) = ∑ j ∈ Finset.Icc 1 k, f j := by
              apply Finset.sum_bij (fun i _ => i + 1)
              · intro i hi; simp only [Finset.mem_range] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              · intro i _ j _ he; omega
              · intro j hj
                have hj' := Finset.mem_Icc.mp hj
                exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
              · intro i _; rfl
            have hWeightedDom (M : ℕ) (v : Fin M → ℝ) (hv : IsWeights v) (b : ℕ → ℝ)
                (hCum : ∀ k : ℕ, k ≤ M → 0 ≤ ∑ i ∈ Finset.range k, b i) :
                0 ≤ ∑ a : Fin M, v a * b a.val := by
              let V (i : ℕ) : ℝ := if hi : i < M then v ⟨i, hi⟩ else 0
              have hV0 (i : ℕ) : 0 ≤ V i := by
                dsimp only [V]
                split_ifs
                · exact hv.1 _
                · exact le_rfl
              have hVstep (i : ℕ) : V (i + 1) ≤ V i := by
                by_cases hi : i + 1 < M
                · have hi' : i < M := by omega
                  simp only [V, dif_pos hi, dif_pos hi']
                  exact hv.2 (by change i ≤ i + 1; omega)
                · have he : V (i + 1) = 0 := dif_neg hi
                  rw [he]
                  exact hV0 i
              have heq : (∑ a : Fin M, v a * b a.val) = ∑ i ∈ Finset.range M, V i * b i := by
                rw [Finset.sum_range]
                apply Finset.sum_congr rfl
                intro a _
                simp only [V, dif_pos a.isLt]
              rw [heq]
              have hp := Finset.sum_range_by_parts V b M
              simp only [smul_eq_mul] at hp
              rw [hp]
              apply sub_nonneg.mpr
              calc
                (∑ i ∈ Finset.range (M - 1), (V (i + 1) - V i) * ∑ j ∈ Finset.range (i + 1), b j) ≤ 0 := by
                  apply Finset.sum_nonpos
                  intro i hi
                  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hVstep i))
                    (hCum (i + 1) (by have := Finset.mem_range.mp hi; omega))
                _ ≤ V (M - 1) * ∑ j ∈ Finset.range M, b j :=
                  mul_nonneg (hV0 _) (hCum M le_rfl)
            have hObjectiveCumulative (k : ℕ) (hk : 1 ≤ k) :
                thresholdObjective p t * (1 - p ^ k) ≤
                  SampleDrivenOS.Structure.Fk p (SampleDrivenOS.Limit.thresholdQ t) k := by
              have hden : 0 < 1 - p ^ k := sub_pos.mpr (pow_lt_one₀ hp.1 hp.2 (by omega))
              have hbdd : BddBelow {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧
                  r = SampleDrivenOS.Structure.Fk p (SampleDrivenOS.Limit.thresholdQ t) j / (1 - p ^ j)} := by
                refine ⟨0, ?_⟩
                rintro r ⟨j, hj, rfl⟩
                exact div_nonneg (hFkNonneg t ht.1 j) (sub_nonneg.mpr (pow_le_one₀ hp.1 hp.2.le))
              have hle : thresholdObjective p t ≤
                  SampleDrivenOS.Structure.Fk p (SampleDrivenOS.Limit.thresholdQ t) k / (1 - p ^ k) :=
                csInf_le hbdd ⟨k, hk, rfl⟩
              exact (le_div_iff₀ hden).mp hle
            have hFiniteObjectiveSelection (M : ℕ) (v : Fin M → ℝ) (hv : IsWeights v) :
                thresholdObjective p t * clockOfflineMean p v ≤ thresholdReward M p t v := by
              let B (j : ℕ) := ∑' i : ℕ, rankLimitTerm t j (i + 1)
              let ρ := thresholdObjective p t
              let b (i : ℕ) : ℝ := B (i + 1) - ρ * ((1 - p) * p ^ i)
              have hCum (k : ℕ) (hk : k ≤ M) : 0 ≤ ∑ i ∈ Finset.range k, b i := by
                by_cases hk0 : k = 0
                · simp [hk0]
                have hk1 : 1 ≤ k := by omega
                have heq : (∑ i ∈ Finset.range k, b i) =
                    SampleDrivenOS.Structure.Fk p (SampleDrivenOS.Limit.thresholdQ t) k - ρ * (1 - p ^ k) := by
                  simp only [b, Finset.sum_sub_distrib]
                  rw [hShiftSum, ← hFkRankSum]
                  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_neg_geom_sum]
                rw [heq]
                exact sub_nonneg.mpr (hObjectiveCumulative k hk1)
              have hW := hWeightedDom M v hv b hCum
              have heq : (∑ a : Fin M, v a * b a.val) =
                  (∑ a : Fin M, B (a.val + 1) * v a) -
                    ρ * (∑ a : Fin M, ((1 - p) * p ^ a.val) * v a) := by
                calc
                  _ = ∑ a : Fin M, (B (a.val + 1) * v a - ρ * (((1 - p) * p ^ a.val) * v a)) := by
                    apply Finset.sum_congr rfl
                    intro a _
                    dsimp only [b]
                    ring
                  _ = _ := by rw [Finset.sum_sub_distrib, Finset.mul_sum]
              rw [heq] at hW
              calc
                thresholdObjective p t * clockOfflineMean p v =
                    ρ * (∑ a : Fin M, ((1 - p) * p ^ a.val) * v a) := by rw [hOfflineWeightSum M v hv]
                _ ≤ ∑ a : Fin M, B (a.val + 1) * v a := sub_nonneg.mp hW
                _ ≤ ∑ a : Fin M, selectionProbability M p t (a.val + 1) * v a := by
                  apply Finset.sum_le_sum
                  intro a _
                  exact mul_le_mul_of_nonneg_right
                    ((hRankLimit ht.1 (a.val + 1) (by omega)).2.2.2.1 M (by omega)) (hv.1 a)
                _ = thresholdReward M p t v := (hSelectionWeightSum M v).symm
            have hFiniteSelection (M : ℕ) (v : Fin M → ℝ) (hv : IsWeights v) :
                SampleDrivenOS.Limit.sdclpValue p * clockOfflineMean p v ≤
                  thresholdReward M p t v := by
              have hComparison : SampleDrivenOS.Limit.sdclpValue p ≤ thresholdObjective p t := by
                clear * - p hp t ht hZeroFeasible hShiftSum hShiftSum hShiftSum
                open MeasureTheory Set Filter in
                  have hApprox (α : ℝ) (q : ℝ → ℕ → ℝ)
                      (hq : SampleDrivenOS.Limit.IsSDFeasible p q α) (ε : ℝ) (hε : 0 < ε) :
                      ∃ s : ℕ → ℝ, IsThresholds p s ∧ α - ε ≤ thresholdObjective p s := by
                    clear * - p hp α q hq ε hε hShiftSum
                    by_cases hαε : α ≤ ε
                    · let s : ℕ → ℝ := fun i => if i = 0 then p else 1
                      have hs : IsThresholds p s := by
                        refine ⟨by simp [s], ?_, ?_⟩
                        · intro i j hij
                          by_cases hi : i = 0
                          · subst i
                            by_cases hj : j = 0 <;> simp [s, hj, hp.2.le]
                          · have hj : j ≠ 0 := by omega
                            simp [s, hi, hj]
                        · intro i
                          by_cases hi : i = 0 <;> simp [s, hi, hp.2.le]
                      have hQ (l : ℕ) (hl : 1 ≤ l) (τ : ℝ) : SampleDrivenOS.Limit.thresholdQ s τ l = 0 := by
                        unfold SampleDrivenOS.Limit.thresholdQ
                        split_ifs with hex hli
                        · have hi := Nat.find_spec hex
                          have hn : Nat.find hex = 0 := by
                            by_contra hn
                            have hsucc : Nat.find hex + 1 ≠ 0 := by omega
                            simp only [s, if_neg hn, if_neg hsucc] at hi
                            exact (not_lt_of_ge hi.1) hi.2
                          omega
                        all_goals rfl
                      have hFk (k : ℕ) : SampleDrivenOS.Structure.Fk p (SampleDrivenOS.Limit.thresholdQ s) k = 0 := by
                        apply Finset.sum_eq_zero
                        intro l hl
                        have heq : (fun τ => SampleDrivenOS.Limit.thresholdQ s τ l *
                            SampleDrivenOS.Structure.nbTerm k l τ) = fun _ => (0 : ℝ) := by
                          funext τ
                          rw [hQ l (Finset.mem_Icc.mp hl).1 τ, zero_mul]
                        rw [heq]
                        simp
                      have hObj : thresholdObjective p s = 0 := by
                        unfold thresholdObjective
                        have hset : {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧
                            r = SampleDrivenOS.Structure.Fk p (SampleDrivenOS.Limit.thresholdQ s) k / (1 - p ^ k)} = {0} := by
                          ext r
                          constructor
                          · rintro ⟨k, hk, rfl⟩
                            simp only [hFk, zero_div, Set.mem_singleton_iff]
                          · intro hr
                            have hr0 : r = 0 := Set.mem_singleton_iff.mp hr
                            subst r
                            exact ⟨1, le_rfl, by rw [hFk, zero_div]⟩
                        rw [hset, csInf_singleton]
                      exact ⟨s, hs, by rw [hObj]; linarith⟩
                    · have hαpos : 0 < α := hε.trans (lt_of_not_ge hαε)
                      let μ : Measure ℝ := volume.restrict (Set.Icc p 1)
                      have hCumBound (τ : ℝ) (hτ : τ ∈ Set.Icc p 1) :
                          SampleDrivenOS.Structure.cumMass p q τ ≤ 1 := by
                        have hcon := hq.1.2.2 τ hτ 1 le_rfl
                        exact (le_add_of_nonneg_left (show (0 : ENNReal) ≤ ENNReal.ofReal (τ * q τ 1) from bot_le)).trans hcon
                      let Q (τ : ℝ) : ENNReal := ∑' n : ℕ, ENNReal.ofReal (q τ (n + 1))
                      have hIntQ : (∫⁻ τ, Q τ ∂μ) ≤ 1 := hCumBound 1 ⟨hp.2.le, le_rfl⟩
                      have hIntQne : (∫⁻ τ, Q τ ∂μ) ≠ ⊤ := ne_of_lt (hIntQ.trans_lt ENNReal.one_lt_top)
                      have hCompInt (n : ℕ) : Integrable (fun τ => q τ (n + 1)) μ := hq.1.2.1 (n + 1) (by omega)
                      have hCompNonneg (n : ℕ) : 0 ≤ᵐ[μ] (fun τ => q τ (n + 1)) := by
                        filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
                        exact hq.1.1 τ hτ (n + 1) (by omega)
                      have hQmeas : AEMeasurable Q μ :=
                        AEMeasurable.ennreal_tsum (fun n => (hCompInt n).aemeasurable.ennreal_ofReal)
                      have hTotalInt : Integrable (fun τ => (Q τ).toReal) μ :=
                        integrable_toReal_of_lintegral_ne_top hQmeas hIntQne
                      let m (n : ℕ) : ℝ := ∫ τ, q τ (n + 1) ∂μ
                      have hm0 (n : ℕ) : 0 ≤ m n := integral_nonneg_of_ae (hCompNonneg n)
                      have hmEq (n : ℕ) : ENNReal.ofReal (m n) = ∫⁻ τ, ENNReal.ofReal (q τ (n + 1)) ∂μ :=
                        ofReal_integral_eq_lintegral_ofReal (hCompInt n) (hCompNonneg n)
                      have hmSum : (∑' n : ℕ, ENNReal.ofReal (m n)) ≤ 1 := by
                        simp_rw [hmEq]
                        rw [← lintegral_tsum (fun n => (hCompInt n).aemeasurable.ennreal_ofReal)]
                        exact hIntQ
                      have hmSummable : Summable m := by
                        have h := ENNReal.summable_toReal (ne_of_lt (hmSum.trans_lt ENNReal.one_lt_top))
                        simpa only [ENNReal.toReal_ofReal (hm0 _)] using h
                      have hmTotal : (∑' n : ℕ, m n) ≤ 1 := by
                        rw [← ENNReal.ofReal_tsum_of_nonneg hm0 hmSummable] at hmSum
                        exact ENNReal.ofReal_le_one.mp hmSum
                      have ab_step : ∀ (k m : ℕ) (t : ℝ), SampleDrivenOS.Structure.nbTerm (k+1) (m+1) t =
                          SampleDrivenOS.Structure.nbTerm k (m+1) t + t * ((k.choose m : ℝ) * t ^ m * (1 - t) ^ (k - m)) := by
                        intro k m t
                        unfold SampleDrivenOS.Structure.nbTerm
                        by_cases h : m ≤ k
                        · rw [Finset.sum_Icc_succ_top (by omega)]
                          have e1 : k + 1 - 1 = k := by omega
                          have e2 : m + 1 - 1 = m := by omega
                          have e3 : k + 1 - (m + 1) = k - m := by omega
                          rw [e1, e2, e3]
                          ring
                        · have e1 : Finset.Icc (m+1) (k+1) = ∅ := Finset.Icc_eq_empty (by omega)
                          have e2 : Finset.Icc (m+1) k = ∅ := Finset.Icc_eq_empty (by omega)
                          rw [e1, e2, Nat.choose_eq_zero_of_lt (by omega)]
                          simp
                      have ab_zero : ∀ (ℓ : ℕ) (t : ℝ), SampleDrivenOS.Structure.nbTerm 0 (ℓ+1) t = 0 := by
                        intro ℓ t
                        unfold SampleDrivenOS.Structure.nbTerm
                        have e1 : Finset.Icc (ℓ+1) 0 = ∅ := Finset.Icc_eq_empty (by omega)
                        rw [e1]; simp
                      have ab_diff : ∀ (k m : ℕ) (t : ℝ),
                          (if m = 0 then 1 else SampleDrivenOS.Structure.nbTerm k m t) - SampleDrivenOS.Structure.nbTerm k (m+1) t
                            = (k.choose m : ℝ) * t ^ m * (1 - t) ^ (k - m) := by
                        intro k
                        induction k with
                        | zero =>
                          intro m t
                          rw [ab_zero]
                          cases m with
                          | zero => simp
                          | succ m => rw [if_neg (by omega), ab_zero]; simp
                        | succ k ih =>
                          intro m t
                          cases m with
                          | zero =>
                            have h := ih 0 t
                            rw [if_pos rfl] at h ⊢
                            rw [ab_step]
                            have h2 : (1:ℝ) - SampleDrivenOS.Structure.nbTerm k (0+1) t = (1-t)^k := by rw [h]; simp
                            simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul]
                            rw [pow_succ]
                            linear_combination h2
                          | succ m =>
                            have h := ih (m+1) t
                            have hs1 := ab_step k m t
                            have hs2 := ab_step k (m+1) t
                            rw [if_neg (by omega)] at h ⊢
                            rw [hs1, hs2, Nat.choose_succ_succ, Nat.cast_add]
                            by_cases hm : m + 1 ≤ k
                            · have e1 : k - m = (k - (m+1)) + 1 := by omega
                              have e2 : k + 1 - (m+1) = (k - (m+1)) + 1 := by omega
                              rw [e2, e1]
                              rw [show SampleDrivenOS.Structure.nbTerm k (m+1) t = SampleDrivenOS.Structure.nbTerm k (m+1+1) t + (k.choose (m+1) : ℝ) * t ^ (m+1) * (1 - t) ^ (k - (m+1)) by linarith]
                              ring
                            · have hc : (k.choose (m+1) : ℝ) = 0 := by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
                              have e2 : k + 1 - (m+1) = k - m := by omega
                              rw [hc] at h ⊢
                              rw [e2]
                              linear_combination h
                      have nb_rec : ∃ b : ℕ → ℕ → ℝ → ℝ,
                          (∀ k ℓ t, 1 ≤ ℓ → SampleDrivenOS.Structure.nbTerm k ℓ t = b k ℓ t) ∧
                          (∀ k t, b k 0 t = 1) ∧ (∀ ℓ t, b 0 (ℓ + 1) t = 0) ∧
                          (∀ k ℓ t, b (k + 1) (ℓ + 1) t = (1 - t) * b k (ℓ + 1) t + t * b k ℓ t) := by
                        refine ⟨fun k ℓ t => if ℓ = 0 then 1 else SampleDrivenOS.Structure.nbTerm k ℓ t, ?_, ?_, ?_, ?_⟩
                        · intro k ℓ t h
                          show _ = if ℓ = 0 then (1:ℝ) else SampleDrivenOS.Structure.nbTerm k ℓ t
                          rw [if_neg (by omega)]
                        · intro k t
                          exact if_pos rfl
                        · intro ℓ t
                          show (if ℓ + 1 = 0 then (1:ℝ) else SampleDrivenOS.Structure.nbTerm 0 (ℓ+1) t) = 0
                          rw [if_neg (by omega), ab_zero]
                        · intro k ℓ t
                          show (if ℓ + 1 = 0 then (1:ℝ) else SampleDrivenOS.Structure.nbTerm (k+1) (ℓ+1) t) =
                            (1-t) * (if ℓ + 1 = 0 then (1:ℝ) else SampleDrivenOS.Structure.nbTerm k (ℓ+1) t) +
                            t * (if ℓ = 0 then (1:ℝ) else SampleDrivenOS.Structure.nbTerm k ℓ t)
                          rw [if_neg (by omega), if_neg (by omega), ab_step, ← ab_diff k ℓ t]
                          ring
                      have nb_cont : ∀ k ℓ : ℕ, Continuous (fun t : ℝ => SampleDrivenOS.Structure.nbTerm k ℓ t) := by
                        intro k ℓ
                        unfold SampleDrivenOS.Structure.nbTerm
                        fun_prop
                      have ab_nonneg : ∀ (k ℓ : ℕ) (t : ℝ), 0 ≤ t → t ≤ 1 → 0 ≤ SampleDrivenOS.Structure.nbTerm k ℓ t := by
                        intro k ℓ t h0 h1
                        unfold SampleDrivenOS.Structure.nbTerm
                        refine Finset.sum_nonneg fun j _ => ?_
                        have : 0 ≤ 1 - t := by linarith
                        positivity
                      have nb_bd : ∀ (k ℓ : ℕ) (t : ℝ), 1 ≤ ℓ → 0 ≤ t → t ≤ 1 →
                          0 ≤ SampleDrivenOS.Structure.nbTerm k ℓ t ∧ SampleDrivenOS.Structure.nbTerm k ℓ t ≤ 1 := by
                        intro k ℓ t hl h0 h1
                        refine ⟨ab_nonneg k ℓ t h0 h1, ?_⟩
                        obtain ⟨b, hb, hb0, hb1, hb2⟩ := nb_rec
                        have key : ∀ k ℓ, b k ℓ t ≤ 1 := by
                          intro k
                          induction k with
                          | zero => intro ℓ; cases ℓ with
                            | zero => rw [hb0]
                            | succ ℓ => rw [hb1]; norm_num
                          | succ k ih => intro ℓ; cases ℓ with
                            | zero => rw [hb0]
                            | succ ℓ =>
                              rw [hb2]
                              have i1 := ih ℓ
                              have i2 := ih (ℓ+1)
                              nlinarith
                        rw [hb _ _ _ hl]; exact key k ℓ
                      have nb_monok : ∀ (k k' ℓ : ℕ) (t : ℝ), k ≤ k' → 1 ≤ ℓ → 0 ≤ t → t ≤ 1 →
                          SampleDrivenOS.Structure.nbTerm k ℓ t ≤ SampleDrivenOS.Structure.nbTerm k' ℓ t := by
                        intro k k' ℓ t hk hl h0 h1
                        unfold SampleDrivenOS.Structure.nbTerm
                        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hk) fun j _ _ => ?_
                        have : 0 ≤ 1 - t := by linarith
                        positivity
                      have nb_lip : ∀ (k ℓ : ℕ) (t t' : ℝ), 1 ≤ ℓ → 0 ≤ t → t ≤ t' → t' ≤ 1 →
                          SampleDrivenOS.Structure.nbTerm k ℓ t ≤ SampleDrivenOS.Structure.nbTerm k ℓ t' ∧
                          SampleDrivenOS.Structure.nbTerm k ℓ t' ≤ SampleDrivenOS.Structure.nbTerm k ℓ t + k * (t' - t) := by
                        intro k ℓ t t' hl h0 htt h1
                        obtain ⟨b, hb, hb0, hb1, hb2⟩ := nb_rec
                        have hd : ∀ k ℓ, 0 ≤ b k ℓ t - b k (ℓ+1) t ∧ b k ℓ t - b k (ℓ+1) t ≤ 1 := by
                          intro k ℓ
                          have hn : ∀ m, 0 ≤ b k m t ∧ b k m t ≤ 1 := by
                            intro m
                            cases m with
                            | zero => rw [hb0]; norm_num
                            | succ m => rw [← hb _ _ _ (by omega)]; exact nb_bd k (m+1) t (by omega) h0 (by linarith)
                          have e := ab_diff k ℓ t
                          have e2 : b k ℓ t = if ℓ = 0 then 1 else SampleDrivenOS.Structure.nbTerm k ℓ t := by
                            by_cases hz : ℓ = 0
                            · rw [if_pos hz, hz, hb0]
                            · rw [if_neg hz, hb _ _ _ (by omega)]
                          rw [← e2, hb _ _ _ (by omega)] at e
                          have hp : 0 ≤ 1 - t := by linarith
                          refine ⟨?_, ?_⟩
                          · rw [e]; positivity
                          · have := (hn ℓ).2; have := (hn (ℓ+1)).1; linarith
                        have key : ∀ k ℓ, b k ℓ t ≤ b k ℓ t' ∧ b k ℓ t' ≤ b k ℓ t + k * (t' - t) := by
                          intro k
                          induction k with
                          | zero => intro ℓ; cases ℓ with
                            | zero => rw [hb0, hb0]; norm_num
                            | succ ℓ => rw [hb1, hb1]; norm_num
                          | succ k ih => intro ℓ; cases ℓ with
                            | zero => rw [hb0, hb0]; refine ⟨le_refl _, ?_⟩; have : 0 ≤ t' - t := by linarith
                                      have : 0 ≤ ((k+1 : ℕ):ℝ) * (t' - t) := by positivity
                                      linarith
                            | succ ℓ =>
                              obtain ⟨a1, a2⟩ := ih ℓ
                              obtain ⟨c1, c2⟩ := ih (ℓ+1)
                              obtain ⟨d1, d2⟩ := hd k ℓ
                              rw [hb2, hb2]
                              push_cast
                              have hp : 0 ≤ 1 - t' := by linarith
                              have ht' : 0 ≤ t' := by linarith
                              have hdt : 0 ≤ t' - t := by linarith
                              have m1 := mul_le_mul_of_nonneg_left c1 hp
                              have m2 := mul_le_mul_of_nonneg_left c2 hp
                              have m3 := mul_le_mul_of_nonneg_left a1 ht'
                              have m4 := mul_le_mul_of_nonneg_left a2 ht'
                              have m5 := mul_nonneg hdt d1
                              have m6 := mul_le_mul_of_nonneg_left d2 hdt
                              constructor
                              · nlinarith
                              · nlinarith
                        rw [hb _ _ _ hl, hb _ _ _ hl]; exact key k ℓ
                      let η : ℝ := ε * (1 - p) / 4
                      have hη : 0 < η := by
                        dsimp [η]
                        exact div_pos (mul_pos hε (sub_pos.mpr hp.2)) (by norm_num)
                      have hMlim : Tendsto (fun K : ℕ => ∑ n ∈ Finset.range K, m n) atTop (nhds (∑' n, m n)) :=
                        hmSummable.hasSum.tendsto_sum_nat
                      have hLarge : ∀ᶠ K : ℕ in atTop, (∑' n, m n) - η < ∑ n ∈ Finset.range K, m n :=
                        (tendsto_order.mp hMlim).1 _ (sub_lt_self _ hη)
                      obtain ⟨K, hK1, hKtail⟩ := ((eventually_ge_atTop 1).and hLarge).exists
                      have hTail : (∑' n, m n) - ∑ n ∈ Finset.range K, m n < η := by linarith
                      have hQI (l : ℕ) (hl : 1 ≤ l) : IntervalIntegrable (fun τ => q τ l) volume p 1 :=
                        (intervalIntegrable_iff_integrableOn_Icc_of_le hp.2.le).mpr (hq.1.2.1 l hl)
                      have hWeightedInt (k l : ℕ) (hl : 1 ≤ l) : IntervalIntegrable
                          (fun τ => q τ l * SampleDrivenOS.Structure.nbTerm k l τ) volume p 1 :=
                        (hQI l hl).mul_continuousOn (nb_cont k l).continuousOn
                      have hIntegralMass (k l : ℕ) (hl : 1 ≤ l) :
                          0 ≤ (∫ τ in p..1, q τ l * SampleDrivenOS.Structure.nbTerm k l τ) ∧
                            (∫ τ in p..1, q τ l * SampleDrivenOS.Structure.nbTerm k l τ) ≤ m (l - 1) := by
                        constructor
                        · apply intervalIntegral.integral_nonneg hp.2.le
                          intro τ hτ
                          exact mul_nonneg (hq.1.1 τ hτ l hl) (nb_bd k l τ hl (hp.1.trans hτ.1) hτ.2).1
                        · calc
                            _ ≤ ∫ τ in p..1, q τ l := by
                              apply intervalIntegral.integral_mono_on hp.2.le (hWeightedInt k l hl) (hQI l hl)
                              intro τ hτ
                              have hq0 := hq.1.1 τ hτ l hl
                              have hb := (nb_bd k l τ hl (hp.1.trans hτ.1) hτ.2).2
                              nlinarith
                            _ = m (l - 1) := by
                              rw [intervalIntegral.integral_of_le hp.2.le, ← integral_Icc_eq_integral_Ioc]
                              simp only [m, μ, Nat.sub_add_cancel hl]
                      let qK (τ : ℝ) (l : ℕ) : ℝ := if l ≤ K then q τ l else 0
                      have hKI (k l : ℕ) :
                          (∫ τ in p..1, qK τ l * SampleDrivenOS.Structure.nbTerm k l τ) =
                            if l ≤ K then (∫ τ in p..1, q τ l * SampleDrivenOS.Structure.nbTerm k l τ) else 0 := by
                        by_cases hl : l ≤ K <;> simp [qK, hl]
                      have hRankApprox (k : ℕ) : SampleDrivenOS.Structure.Fk p q k ≤
                          SampleDrivenOS.Structure.Fk p qK k + η := by
                        let A := (Finset.Icc 1 k).filter (fun l => K < l)
                        let T := A.image (fun l => l - 1)
                        have hSumMap : (∑ l ∈ A, m (l - 1)) = ∑ n ∈ T, m n := by
                          dsimp only [T]
                          rw [Finset.sum_image]
                          intro a ha b hb hab
                          change a - 1 = b - 1 at hab
                          obtain ⟨ha, _⟩ := Finset.mem_filter.mp ha
                          obtain ⟨hb, _⟩ := Finset.mem_filter.mp hb
                          have := Finset.mem_Icc.mp ha
                          have := Finset.mem_Icc.mp hb
                          omega
                        have hDisj : Disjoint T (Finset.range K) := by
                          apply Finset.disjoint_left.mpr
                          intro n hn hnK
                          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hn
                          have hKl := (Finset.mem_filter.mp hl).2
                          have hnK' := Finset.mem_range.mp hnK
                          omega
                        have hSumBound : (∑ n ∈ T, m n) + (∑ n ∈ Finset.range K, m n) ≤ ∑' n, m n := by
                          rw [← Finset.sum_union hDisj]
                          exact hmSummable.sum_le_tsum _ (fun n _ => hm0 n)
                        have hTailBound : (∑ l ∈ A, ∫ τ in p..1, q τ l * SampleDrivenOS.Structure.nbTerm k l τ) ≤
                            (∑' n, m n) - ∑ n ∈ Finset.range K, m n := by
                          calc
                            _ ≤ ∑ l ∈ A, m (l - 1) := by
                              apply Finset.sum_le_sum
                              intro l hl
                              exact (hIntegralMass k l (Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1).1).2
                            _ = ∑ n ∈ T, m n := hSumMap
                            _ ≤ _ := by linarith
                        have hSplit : SampleDrivenOS.Structure.Fk p q k =
                            SampleDrivenOS.Structure.Fk p qK k +
                              ∑ l ∈ A, ∫ τ in p..1, q τ l * SampleDrivenOS.Structure.nbTerm k l τ := by
                          unfold SampleDrivenOS.Structure.Fk
                          dsimp only [A]
                          rw [Finset.sum_filter]
                          rw [← Finset.sum_add_distrib]
                          apply Finset.sum_congr rfl
                          intro l hl
                          rw [hKI]
                          by_cases hKl : l ≤ K
                          · simp only [if_pos hKl, not_lt.mpr hKl, if_false, add_zero]
                          · simp only [if_neg hKl, lt_of_not_ge hKl, if_true, zero_add]
                        linarith
                      have hqK : SampleDrivenOS.Structure.IsFeasible p qK := by
                        refine ⟨?_, ?_, ?_⟩
                        · intro τ hτ l hl
                          by_cases hKl : l ≤ K
                          · simpa only [qK, if_pos hKl] using hq.1.1 τ hτ l hl
                          · simp only [qK, if_neg hKl, le_refl]
                        · intro l hl
                          by_cases hKl : l ≤ K
                          · simpa only [qK, if_pos hKl] using hq.1.2.1 l hl
                          · simpa only [qK, if_neg hKl] using (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Set.Icc p 1))
                        · intro τ hτ l hl
                          have hval : qK τ l ≤ q τ l := by
                            by_cases hKl : l ≤ K
                            · simp only [qK, if_pos hKl, le_refl]
                            · simpa only [qK, if_neg hKl] using hq.1.1 τ hτ l hl
                          have hCum : SampleDrivenOS.Structure.cumMass p qK τ ≤ SampleDrivenOS.Structure.cumMass p q τ := by
                            apply lintegral_mono
                            intro σ
                            apply ENNReal.tsum_le_tsum
                            intro n
                            by_cases hKn : n + 1 ≤ K
                            · simp only [qK, if_pos hKn, le_refl]
                            · simp only [qK, if_neg hKn, ENNReal.ofReal_zero, zero_le]
                          exact (add_le_add (ENNReal.ofReal_le_ofReal
                            (mul_le_mul_of_nonneg_left hval (hp.1.trans hτ.1))) hCum).trans (hq.1.2.2 τ hτ l hl)
                      let g (τ : ℝ) : ℝ := ∑ n ∈ Finset.range K, q τ (n + 1)
                      have hgInt : Integrable g μ := integrable_finsetSum _ (fun n _ => hCompInt n)
                      have hgI : IntervalIntegrable g volume p 1 :=
                        (intervalIntegrable_iff_integrableOn_Icc_of_le hp.2.le).mpr hgInt
                      have hgCont : ContinuousOn (fun x : ℝ => ∫ τ in p..x, g τ) (Set.Icc p 1) := by
                        have h := intervalIntegral.continuousOn_primitive_interval' hgI left_mem_uIcc
                        simpa only [Set.uIcc_of_le hp.2.le] using h
                      let d (n : ℕ) : ℝ := p + (1 - p) / ((n + 1 : ℕ) : ℝ)
                      have hdIn (n : ℕ) : d n ∈ Set.Icc p 1 := by
                        have hden : (0 : ℝ) < (n + 1 : ℕ) := by positivity
                        have hden1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (Nat.succ_pos n)
                        have hnum : 0 < 1 - p := sub_pos.mpr hp.2
                        have hquot : (1 - p) / ((n + 1 : ℕ) : ℝ) ≤ 1 - p :=
                          (div_le_iff₀ hden).mpr (by nlinarith)
                        dsimp [d]
                        constructor
                        · exact le_add_of_nonneg_right (div_nonneg hnum.le hden.le)
                        · linarith
                      have hdPos (n : ℕ) : 0 < d n := by
                        have hqpos : 0 < (1 - p) / ((n + 1 : ℕ) : ℝ) := div_pos (sub_pos.mpr hp.2) (by positivity)
                        dsimp [d]
                        linarith [hp.1]
                      have hdLt (n : ℕ) (hn : 1 ≤ n) : d n < 1 := by
                        have hden : (0 : ℝ) < (n + 1 : ℕ) := by positivity
                        have hden1 : (1 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast (show 1 < n + 1 by omega)
                        have hnum : 0 < 1 - p := sub_pos.mpr hp.2
                        have hquot : (1 - p) / ((n + 1 : ℕ) : ℝ) < 1 - p :=
                          (div_lt_iff₀ hden).mpr (by nlinarith)
                        dsimp [d]
                        linarith
                      have hdLim : Tendsto d atTop (nhds p) := by
                        have hdiv : Tendsto (fun n : ℕ => (1 - p) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
                          (tendsto_add_atTop_iff_nat 1).mpr (tendsto_const_div_atTop_nhds_zero_nat (1 - p))
                        simpa only [d, add_zero] using (tendsto_const_nhds (x := p)).add hdiv
                      have hdWithin : Tendsto d atTop (nhdsWithin p (Set.Icc p 1)) :=
                        tendsto_nhdsWithin_iff.mpr ⟨hdLim, Filter.Eventually.of_forall hdIn⟩
                      have hPrimLim : Tendsto (fun n : ℕ => ∫ τ in p..d n, g τ) atTop (nhds 0) := by
                        have h := (hgCont p ⟨le_rfl, hp.2.le⟩).tendsto.comp hdWithin
                        simpa only [Function.comp_def, intervalIntegral.integral_same] using h
                      have hSmall : ∀ᶠ n : ℕ in atTop, (∫ τ in p..d n, g τ) < η :=
                        (tendsto_order.mp hPrimLim).2 η hη
                      obtain ⟨r, hr1, hrSmall⟩ := ((eventually_ge_atTop 1).and hSmall).exists
                      let δ := d r
                      have hδpos : 0 < δ := hdPos r
                      have hpδ : p ≤ δ := (hdIn r).1
                      have hδ1 : δ < 1 := hdLt r hr1
                      have hInitial : (∫ τ in p..δ, g τ) < η := hrSmall
                      let qD (τ : ℝ) (l : ℕ) : ℝ := if δ ≤ τ then qK τ l else 0
                      have hqD : SampleDrivenOS.Structure.IsFeasible p qD := by
                        refine ⟨?_, ?_, ?_⟩
                        · intro τ hτ l hl
                          by_cases hδτ : δ ≤ τ
                          · simpa only [qD, if_pos hδτ] using hqK.1 τ hτ l hl
                          · simp only [qD, if_neg hδτ, le_refl]
                        · intro l hl
                          have he : (fun τ => qD τ l) = (Set.Ici δ).indicator (fun τ => qK τ l) := by
                            funext τ; simp only [qD, Set.indicator_apply, Set.mem_Ici]
                          rw [he]
                          exact (hqK.2.1 l hl).indicator measurableSet_Ici
                        · intro τ hτ l hl
                          have hval : qD τ l ≤ qK τ l := by
                            by_cases hδτ : δ ≤ τ
                            · simp only [qD, if_pos hδτ, le_refl]
                            · simpa only [qD, if_neg hδτ] using hqK.1 τ hτ l hl
                          have hCum : SampleDrivenOS.Structure.cumMass p qD τ ≤ SampleDrivenOS.Structure.cumMass p qK τ := by
                            apply lintegral_mono
                            intro σ
                            apply ENNReal.tsum_le_tsum
                            intro n
                            by_cases hδσ : δ ≤ σ
                            · simp only [qD, if_pos hδσ, le_refl]
                            · simp only [qD, if_neg hδσ, ENNReal.ofReal_zero, zero_le]
                          exact (add_le_add (ENNReal.ofReal_le_ofReal
                            (mul_le_mul_of_nonneg_left hval (hp.1.trans hτ.1))) hCum).trans (hqK.2.2 τ hτ l hl)
                      have hJInt (J : ℝ → ℕ → ℝ) (hJ : SampleDrivenOS.Structure.IsFeasible p J)
                          (k l : ℕ) (hl : 1 ≤ l) : IntervalIntegrable
                            (fun τ => J τ l * SampleDrivenOS.Structure.nbTerm k l τ) volume p 1 :=
                        ((intervalIntegrable_iff_integrableOn_Icc_of_le hp.2.le).mpr (hJ.2.1 l hl)).mul_continuousOn
                          (nb_cont k l).continuousOn
                      have hPrefix (k : ℕ) (τ : ℝ) (hτ : τ ∈ Set.Icc p 1) :
                          (∑ l ∈ Finset.Icc 1 k, qK τ l) ≤ g τ := by
                        have he : (∑ l ∈ Finset.Icc 1 k, qK τ l) =
                            ∑ l ∈ (Finset.Icc 1 k).filter (fun l => l ≤ K), q τ l := by
                          rw [Finset.sum_filter]
                        rw [he]
                        calc
                          _ ≤ ∑ l ∈ Finset.Icc 1 K, q τ l := by
                            apply Finset.sum_le_sum_of_subset_of_nonneg
                            · intro l hl
                              obtain ⟨hl, hKl⟩ := Finset.mem_filter.mp hl
                              exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hl).1, hKl⟩
                            · intro l hl _
                              exact hq.1.1 τ hτ l (Finset.mem_Icc.mp hl).1
                          _ = g τ := (hShiftSum K (fun l => q τ l)).symm
                      have hTimeApprox (k : ℕ) : SampleDrivenOS.Structure.Fk p qK k ≤
                          SampleDrivenOS.Structure.Fk p qD k + η := by
                        let H (τ : ℝ) : ℝ := ∑ l ∈ Finset.Icc 1 k, (qK τ l - qD τ l) * SampleDrivenOS.Structure.nbTerm k l τ
                        have hHI : IntervalIntegrable H volume p 1 := by
                          apply (intervalIntegrable_iff_integrableOn_Icc_of_le hp.2.le).mpr
                          apply integrable_finsetSum
                          intro l hl
                          have hA := (intervalIntegrable_iff_integrableOn_Icc_of_le hp.2.le).mp (hJInt qK hqK k l (Finset.mem_Icc.mp hl).1)
                          have hB := (intervalIntegrable_iff_integrableOn_Icc_of_le hp.2.le).mp (hJInt qD hqD k l (Finset.mem_Icc.mp hl).1)
                          exact (hA.sub' hB).congr (Filter.Eventually.of_forall (fun τ => by ring))
                        have hBound (τ : ℝ) (hτ : τ ∈ Set.Icc p 1) : H τ ≤ (Set.Iio δ).indicator g τ := by
                          by_cases hδτ : δ ≤ τ
                          · simp only [H, qD, if_pos hδτ, sub_self, zero_mul, Finset.sum_const_zero,
                              Set.indicator_of_notMem (show τ ∉ Set.Iio δ from not_lt.mpr hδτ), le_refl]
                          · rw [Set.indicator_of_mem (show τ ∈ Set.Iio δ from lt_of_not_ge hδτ)]
                            calc
                              H τ ≤ ∑ l ∈ Finset.Icc 1 k, qK τ l := by
                                apply Finset.sum_le_sum
                                intro l hl
                                simp only [qD, if_neg hδτ, sub_zero]
                                have h0 := hqK.1 τ hτ l (Finset.mem_Icc.mp hl).1
                                have h1 := (nb_bd k l τ (Finset.mem_Icc.mp hl).1 (hp.1.trans hτ.1) hτ.2).2
                                nlinarith
                              _ ≤ g τ := hPrefix k τ hτ
                        have hIndInt : IntervalIntegrable ((Set.Iio δ).indicator g) volume p 1 :=
                          (intervalIntegrable_iff_integrableOn_Icc_of_le hp.2.le).mpr (hgInt.indicator measurableSet_Iio)
                        have hIndEq : (∫ τ in p..1, (Set.Iio δ).indicator g τ) = ∫ τ in p..δ, g τ := by
                          rw [intervalIntegral.integral_of_le hp.2.le, integral_indicator measurableSet_Iio,
                            Measure.restrict_restrict measurableSet_Iio, intervalIntegral.integral_of_le hpδ]
                          have hset : Set.Iio δ ∩ Set.Ioc p 1 = Set.Ioo p δ := by
                            ext τ
                            simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
                            constructor
                            · rintro ⟨hτδ, hpτ, hτ1⟩; exact ⟨hpτ, hτδ⟩
                            · rintro ⟨hpτ, hτδ⟩; exact ⟨hτδ, hpτ, hτδ.le.trans hδ1.le⟩
                          rw [hset, ← integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioc]
                        have hDiff : SampleDrivenOS.Structure.Fk p qK k - SampleDrivenOS.Structure.Fk p qD k =
                            ∫ τ in p..1, H τ := by
                          unfold SampleDrivenOS.Structure.Fk
                          rw [← Finset.sum_sub_distrib]
                          calc
                            _ = ∑ l ∈ Finset.Icc 1 k, ∫ τ in p..1,
                                (qK τ l - qD τ l) * SampleDrivenOS.Structure.nbTerm k l τ := by
                              apply Finset.sum_congr rfl
                              intro l hl
                              rw [← intervalIntegral.integral_sub
                                (hJInt qK hqK k l (Finset.mem_Icc.mp hl).1)
                                (hJInt qD hqD k l (Finset.mem_Icc.mp hl).1)]
                              congr 1
                              funext τ
                              ring
                            _ = _ := by
                              rw [intervalIntegral.integral_finsetSum]
                              intro l hl
                              simp_rw [sub_mul]
                              exact (hJInt qK hqK k l (Finset.mem_Icc.mp hl).1).sub (hJInt qD hqD k l (Finset.mem_Icc.mp hl).1)
                        have hLe : (∫ τ in p..1, H τ) ≤ ∫ τ in p..δ, g τ := by
                          rw [← hIndEq]
                          exact intervalIntegral.integral_mono_on hp.2.le hHI hIndInt hBound
                        linarith
                      have hPurification : ∃ s : ℕ → ℝ, IsThresholds p s ∧ ∀ k : ℕ, 1 ≤ k →
                          SampleDrivenOS.Structure.Fk p qD k ≤ SampleDrivenOS.Structure.Fk p (SampleDrivenOS.Limit.thresholdQ s) k := by
                        have hδ : 0 < δ := hδpos
                        have hNbCont := nb_cont
                        have hNbMono : ∀ k l, 1 ≤ l → MonotoneOn (fun x => SampleDrivenOS.Structure.nbTerm k l x) (Set.Icc δ 1) := by
                          intro k l hl x hx y hy hxy
                          exact (nb_lip k l x y hl (hδ.le.trans hx.1) hxy hy.2).1
                        have hNbAnti : ∀ k x, x ∈ Set.Icc δ 1 → Antitone (fun i : Fin K => SampleDrivenOS.Structure.nbTerm k (i.val+1) x) := by
                          intro k x hx
                          have ha : Antitone (fun n : ℕ => SampleDrivenOS.Structure.nbTerm k (n+1) x) := by
                            apply antitone_nat_of_succ_le
                            intro n
                            have hd := ab_diff k (n+1) x
                            rw [if_neg (by omega)] at hd
                            have hz : 0 ≤ (k.choose (n+1) : ℝ) * x ^ (n+1) * (1-x) ^ (k-(n+1)) := by
                              have hx0 := hδ.le.trans hx.1
                              have hx1 : 0 ≤ 1-x := by linarith [hx.2]
                              positivity
                            linarith
                          intro i j hij
                          exact ha (show i.val ≤ j.val from hij)
                        have hPurificationAux (q : ℝ → ℕ → ℝ) (hq : SampleDrivenOS.Structure.IsFeasible p q)
                            (hTrunc : ∀ x l, K < l → q x l = 0) (hStart : ∀ x l, x < δ → q x l = 0) :
                            ∃ s : ℕ → ℝ, IsThresholds p s ∧ ∀ k : ℕ, 1 ≤ k →
                              SampleDrivenOS.Structure.Fk p q k ≤ SampleDrivenOS.Structure.Fk p (SampleDrivenOS.Limit.thresholdQ s) k := by
                            clear * - p δ hpδ hδ hδ1 K q hq hTrunc hStart hNbCont hNbMono hNbAnti
                            have hp1 : p < 1 := hpδ.trans_lt hδ1
                            let f (i : Fin K) (x : ℝ) := q x (i.val + 1)
                            let μ : Measure ℝ := volume.restrict (Icc δ 1)
                            have hfInt (i : Fin K) : Integrable (f i) μ :=
                              (hq.2.1 (i.val + 1) (by omega)).mono_set (by intro x hx; exact ⟨hpδ.trans hx.1, hx.2⟩)
                            have hf0 (i : Fin K) (x : ℝ) (hx : x ∈ Icc δ 1) : 0 ≤ f i x :=
                              hq.1 x ⟨hpδ.trans hx.1, hx.2⟩ _ (by omega)
                            let m (i : Fin K) : ℝ := ∫ x, f i x ∂μ
                            have hm0 (i : Fin K) : 0 ≤ m i := integral_nonneg_of_ae
                              ((ae_restrict_mem measurableSet_Icc).mono (fun x hx => hf0 i x hx))
                            let F (x : ℝ) : ℝ := ∑ i : Fin K, ∫ y in Icc δ x, f i y
                            have hFiniteDensity (x : ℝ) : (∑' n : ℕ, ENNReal.ofReal (q x (n + 1))) =
                                ∑ i : Fin K, ENNReal.ofReal (f i x) := by
                              change _ = ∑ i : Fin K, ENNReal.ofReal (q x (i.val + 1))
                              rw [← Finset.sum_range (fun n => ENNReal.ofReal (q x (n + 1))) (n := K)]
                              apply tsum_eq_sum
                              intro n hn
                              rw [hTrunc x (n + 1) (by
                                have hn' : ¬ n < K := by simpa only [Finset.mem_range] using hn
                                omega), ENNReal.ofReal_zero]
                            have hF0 (x : ℝ) (hx : x ∈ Icc δ 1) : 0 ≤ F x := by
                              apply Finset.sum_nonneg
                              intro i _
                              exact setIntegral_nonneg measurableSet_Icc (fun y hy => hf0 i y ⟨hy.1, hy.2.trans hx.2⟩)
                            have hFInt (i : Fin K) (x : ℝ) (hx : x ∈ Icc δ 1) :
                                IntegrableOn (f i) (Icc δ x) :=
                              by
                                have hi : IntegrableOn (f i) (Icc δ 1) := hfInt i
                                exact hi.mono_set (by intro y hy; exact ⟨hy.1, hy.2.trans hx.2⟩)
                            have hFCum (x : ℝ) (hx : x ∈ Icc δ 1) : ENNReal.ofReal (F x) ≤
                                SampleDrivenOS.Structure.cumMass p q x := by
                              have he : ENNReal.ofReal (F x) = ∫⁻ y in Icc δ x, ∑ i : Fin K, ENNReal.ofReal (f i y) := by
                                rw [lintegral_finsetSum']
                                · rw [ENNReal.ofReal_sum_of_nonneg]
                                  · apply Finset.sum_congr rfl
                                    intro i _
                                    exact ofReal_integral_eq_lintegral_ofReal (hFInt i x hx)
                                      ((ae_restrict_mem measurableSet_Icc).mono (fun y hy => hf0 i y ⟨hy.1, hy.2.trans hx.2⟩))
                                  · intro i _
                                    exact setIntegral_nonneg measurableSet_Icc (fun y hy => hf0 i y ⟨hy.1, hy.2.trans hx.2⟩)
                                · intro i _
                                  exact (hFInt i x hx).aestronglyMeasurable.aemeasurable.ennreal_ofReal
                              rw [he]
                              unfold SampleDrivenOS.Structure.cumMass
                              simp_rw [hFiniteDensity]
                              exact lintegral_mono_set (by intro y hy; exact ⟨hpδ.trans hy.1,hy.2⟩)
                            have hCap (x : ℝ) (hx : x ∈ Icc δ 1) (i : Fin K) : x * f i x + F x ≤ 1 := by
                              have h := hq.2.2 x ⟨hpδ.trans hx.1,hx.2⟩ (i.val + 1) (by omega)
                              have h' := (add_le_add_right (hFCum x hx) (ENNReal.ofReal (x * f i x))).trans h
                              rw [← ENNReal.ofReal_add (mul_nonneg (hδ.le.trans hx.1) (hf0 i x hx)) (hF0 x hx),
                                ENNReal.ofReal_le_one] at h'
                              exact h'
                            have hF1 (x : ℝ) (hx : x ∈ Icc δ 1) : F x ≤ 1 := by
                              have h := (hFCum x hx).trans ((le_add_of_nonneg_left zero_le).trans
                                (hq.2.2 x ⟨hpδ.trans hx.1,hx.2⟩ 1 le_rfl))
                              exact ENNReal.ofReal_le_one.mp h
                            let Time := Set.Icc δ (1 : ℝ)
                            let B (x : Time) := Set.Icc (0 : ℝ) (F x)
                            letI (x : Time) : Fact ((0 : ℝ) ≤ F x) := ⟨hF0 x x.property⟩
                            let D := (x : Time) → B x
                            let E (C : D) (x : ℝ) : ℝ := if hx : x ∈ Icc δ 1 then (1 - (C ⟨x,hx⟩).val) / x else 0
                            have hE0 (C : D) (x : ℝ) : 0 ≤ E C x := by
                              dsimp only [E]
                              split_ifs with hx
                              · exact div_nonneg (by have := (C ⟨x,hx⟩).property.2; have := hF1 x hx; linarith) (hδ.le.trans hx.1)
                              · exact le_rfl
                            have hEBound (C : D) (x : ℝ) : E C x ≤ 1 / δ := by
                              dsimp only [E]
                              split_ifs with hx
                              · have hC := (C ⟨x,hx⟩).property.1
                                exact (div_le_div_of_nonneg_right (by linarith : 1 - (C ⟨x,hx⟩).val ≤ 1)
                                  (hδ.le.trans hx.1)).trans (one_div_le_one_div_of_le hδ hx.1)
                              · positivity
                            have hEge (C : D) (x : ℝ) (hx : x ∈ Icc δ 1) (i : Fin K) : f i x ≤ E C x := by
                              simp only [E,dif_pos hx]
                              apply (le_div_iff₀ (hδ.trans_le hx.1)).mpr
                              have h := hCap x hx i
                              have hc := (C ⟨x,hx⟩).property.2
                              nlinarith
                            let ν (C : D) : Measure ℝ := μ.withDensity (fun x => ENNReal.ofReal (E C x))
                            have hνFinite (C : D) : IsFiniteMeasure (ν C) := by
                              apply isFiniteMeasure_withDensity
                              apply ne_of_lt
                              calc
                                (∫⁻ x, ENNReal.ofReal (E C x) ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (1 / δ) ∂μ :=
                                  lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hEBound C x))
                                _ < ⊤ := by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by dsimp [μ]; simp)
                            let R (C : D) (x : ℝ) : ℝ := (ν C).real (Ioc x 1)
                            have hR0 (C : D) (x : ℝ) : 0 ≤ R C x := measureReal_nonneg
                            have hTail (C : D) (x : Time) (i : Fin K) : m i - ∫ y in Icc δ x.val, f i y ≤ R C x := by
                              letI := hνFinite C
                              have hi : IntervalIntegrable (f i) volume δ 1 :=
                                (intervalIntegrable_iff_integrableOn_Icc_of_le hδ1.le).mpr (hfInt i)
                              have hil : IntervalIntegrable (f i) volume δ x :=
                                (intervalIntegrable_iff_integrableOn_Icc_of_le x.property.1).mpr (hFInt i x x.property)
                              have hir : IntervalIntegrable (f i) volume x 1 :=
                                (intervalIntegrable_iff_integrableOn_Icc_of_le x.property.2).mpr
                                  (show IntegrableOn (f i) (Icc x.val 1) volume from
                                    (show IntegrableOn (f i) (Icc δ 1) volume from hfInt i).mono_set
                                      (by intro y hy; exact ⟨x.property.1.trans hy.1,hy.2⟩))
                              calc
                                m i - ∫ y in Icc δ x.val, f i y = ∫ y in x.val..1, f i y := by
                                  have hadd := intervalIntegral.integral_add_adjacent_intervals hil hir
                                  rw [intervalIntegral.integral_of_le hδ1.le, ← integral_Icc_eq_integral_Ioc,
                                    intervalIntegral.integral_of_le x.property.1, ← integral_Icc_eq_integral_Ioc] at hadd
                                  change (∫ y in Icc δ 1, f i y) - _ = _
                                  linarith
                                _ ≤ R C x := by
                                  apply (ENNReal.ofReal_le_ofReal_iff (hR0 C x)).mp
                                  rw [intervalIntegral.integral_of_le x.property.2,
                                    ofReal_integral_eq_lintegral_ofReal hir.1]
                                  · dsimp only [R]
                                    rw [ofReal_measureReal, withDensity_apply _ measurableSet_Ioc,
                                      Measure.restrict_restrict measurableSet_Ioc]
                                    have hset : Ioc x.val 1 ∩ Icc δ 1 = Ioc x.val 1 := by
                                      apply Set.inter_eq_left.mpr
                                      intro y hy
                                      exact ⟨x.property.1.trans hy.1.le,hy.2⟩
                                    rw [hset]
                                    apply setLIntegral_mono' measurableSet_Ioc
                                    intro y hy
                                    exact ENNReal.ofReal_le_ofReal (hEge C y ⟨x.property.1.trans hy.1.le,hy.2⟩ i)
                                  · exact (ae_restrict_mem measurableSet_Ioc).mono (fun y hy => hf0 i y ⟨x.property.1.trans hy.1.le,hy.2⟩)
                            have hνAnti (C D' : D) (hCD : C ≤ D') : ν D' ≤ ν C := by
                              apply withDensity_mono
                              exact Filter.Eventually.of_forall (fun x => by
                                apply ENNReal.ofReal_le_ofReal
                                dsimp only [E]
                                split_ifs with hx
                                · exact div_le_div_of_nonneg_right (sub_le_sub_left (show (C ⟨x,hx⟩).val ≤ (D' ⟨x,hx⟩).val from hCD ⟨x,hx⟩) 1) (hδ.le.trans hx.1)
                                · exact le_rfl)
                            let T : D →o D := {
                              toFun := fun C x => ⟨∑ i : Fin K, max 0 (m i - R C x), by
                                constructor
                                · exact Finset.sum_nonneg (fun i _ => le_max_left _ _)
                                · apply Finset.sum_le_sum
                                  intro i _
                                  apply max_le
                                  · exact setIntegral_nonneg measurableSet_Icc (fun y hy => hf0 i y ⟨hy.1,hy.2.trans x.property.2⟩)
                                  · have ht := hTail C x i
                                    linarith⟩
                              monotone' := by
                                intro C D' hCD x
                                change (∑ i : Fin K, max 0 (m i - R C x)) ≤ ∑ i : Fin K, max 0 (m i - R D' x)
                                apply Finset.sum_le_sum
                                intro i _
                                apply max_le_max le_rfl
                                apply sub_le_sub_left
                                dsimp only [R]
                                apply ENNReal.toReal_mono
                                · letI := hνFinite C; finiteness
                                · exact hνAnti C D' hCD (Ioc x.val 1) }
                            obtain ⟨Cstar, hFixed⟩ : ∃ C : D, T C = C := ⟨T.lfp, T.map_lfp⟩
                            have hFixed' (x : Time) : (Cstar x).val = ∑ i : Fin K, max 0 (m i - R Cstar x) := by
                              exact congrArg (fun z : D => (z x).val) hFixed.symm
                            letI := hνFinite Cstar
                            have hRCont : ContinuousOn (R Cstar) (Icc δ 1) := by
                              have hi : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) (ν Cstar) δ 1 := intervalIntegrable_const
                              have hc := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
                              rw [Set.uIcc_of_le hδ1.le] at hc
                              apply ((continuousOn_const (c := ∫ y in δ..1, (1 : ℝ) ∂ν Cstar)).sub hc).congr
                              intro x hx
                              have hil : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) (ν Cstar) δ x := intervalIntegrable_const
                              have hir : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) (ν Cstar) x 1 := intervalIntegrable_const
                              have ha := intervalIntegral.integral_add_adjacent_intervals hil hir
                              rw [intervalIntegral.integral_of_le hx.2, integral_const, smul_eq_mul, mul_one] at ha
                              try simp only [measureReal_restrict_apply_univ] at ha
                              change (ν Cstar).real (Ioc x 1) = (∫ y in δ..1, (1 : ℝ) ∂ν Cstar) - (∫ y in δ..x, (1 : ℝ) ∂ν Cstar)
                              try simp only [measureReal_restrict_apply_univ] at ha
                              linarith
                            have hCCont : Continuous (fun x : Time => (Cstar x).val) := by
                              have hR := hRCont.restrict
                              have he : (fun x : Time => (Cstar x).val) =
                                  fun x : Time => ∑ i : Fin K, max 0 (m i - R Cstar x) := funext hFixed'
                              rw [he]
                              exact continuous_finset_sum _ (fun i _ => continuous_const.max (continuous_const.sub hR))
                            have hECont : ContinuousOn (E Cstar) (Icc δ 1) := by
                              rw [continuousOn_iff_continuous_domRestrict]
                              change Continuous (fun x : Time => E Cstar x)
                              have he : (fun x : Time => E Cstar x) = fun x => (1 - (Cstar x).val) / x.val := by
                                funext x
                                have hx : x.val ∈ Icc δ 1 := x.property
                                dsimp only [E]
                                rw [dif_pos hx]
                              rw [he]
                              exact (continuous_const.sub hCCont).div continuous_subtype_val (fun x => ne_of_gt (hδ.trans_le x.property.1))
                            have hEInt : Integrable (E Cstar) μ := hECont.integrableOn_Icc
                            have hR1 : R Cstar 1 = 0 := by simp [R]
                            have hRδ (i : Fin K) : m i ≤ R Cstar δ := by
                              have h := hTail Cstar ⟨δ,⟨le_rfl,hδ1.le⟩⟩ i
                              simpa using h
                            have hTheta (i : Fin K) : ∃ θ ∈ Icc δ 1, R Cstar θ = m i := by
                              apply intermediate_value_Icc' hδ1.le hRCont
                              exact ⟨by simpa only [hR1] using hm0 i, hRδ i⟩
                            choose θ hθ hθm using hTheta
                            have hRAnti : AntitoneOn (R Cstar) (Icc δ 1) := by
                              intro x hx y hy hxy
                              exact measureReal_mono (Set.Ioc_subset_Ioc_left hxy)
                            let qstar (x : ℝ) (i : Fin K) : ℝ := if θ i ≤ x then E Cstar x else 0
                            have hStarInt (i : Fin K) : Integrable (fun x => qstar x i) μ := by
                              exact hEInt.indicator measurableSet_Ici
                            have hStar0 (i : Fin K) (x : ℝ) : 0 ≤ qstar x i := by
                              dsimp only [qstar]
                              split_ifs
                              · exact hE0 Cstar x
                              · exact le_rfl
                            have hTailIntegral (x : ℝ) (hx : x ∈ Icc δ 1) :
                                R Cstar x = ∫ y in x..1, E Cstar y := by
                              rw [intervalIntegral.integral_of_le hx.2]
                              apply (ENNReal.ofReal_eq_ofReal_iff (hR0 Cstar x) (setIntegral_nonneg measurableSet_Ioc (fun y _ => hE0 Cstar y))).mp
                              dsimp only [R]
                              rw [ofReal_measureReal, withDensity_apply _ measurableSet_Ioc,
                                Measure.restrict_restrict measurableSet_Ioc]
                              have hset : Ioc x 1 ∩ Icc δ 1 = Ioc x 1 := by
                                apply Set.inter_eq_left.mpr
                                intro y hy
                                exact ⟨hx.1.trans hy.1.le,hy.2⟩
                              rw [hset, ofReal_integral_eq_lintegral_ofReal]
                              · exact hEInt.mono_measure (Measure.restrict_mono (by intro y hy; exact ⟨hx.1.trans hy.1.le,hy.2⟩) le_rfl)
                              · exact Filter.Eventually.of_forall (hE0 Cstar)
                            have hStarMass (i : Fin K) : (∫ x, qstar x i ∂μ) = m i := by
                              have hset : Ici (θ i) ∩ Icc δ 1 = Icc (θ i) 1 := by
                                ext x
                                simp only [Set.mem_inter_iff,Set.mem_Ici,Set.mem_Icc]
                                constructor
                                · rintro ⟨hxθ,hxδ,hx1⟩; exact ⟨hxθ,hx1⟩
                                · rintro ⟨hxθ,hx1⟩; exact ⟨hxθ,(hθ i).1.trans hxθ,hx1⟩
                              change (∫ x, (Ici (θ i)).indicator (E Cstar) x ∂μ) = _
                              rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
                                hset, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hθ i).2,
                                ← hTailIntegral (θ i) (hθ i), hθm i]
                            have hStarPrefix (x : ℝ) (hx : x ∈ Icc δ 1) (i : Fin K) :
                                (∫ y in Icc δ x, qstar y i) = max 0 (m i - R Cstar x) := by
                              have hset : Ici (θ i) ∩ Icc δ x = Icc (θ i) x := by
                                ext y
                                simp only [Set.mem_inter_iff,Set.mem_Ici,Set.mem_Icc]
                                constructor
                                · rintro ⟨hyθ,hyδ,hyx⟩; exact ⟨hyθ,hyx⟩
                                · rintro ⟨hyθ,hyx⟩; exact ⟨hyθ,(hθ i).1.trans hyθ,hyx⟩
                              change (∫ y in Icc δ x, (Ici (θ i)).indicator (E Cstar) y) = _
                              rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,hset]
                              by_cases hθx : θ i ≤ x
                              · have hil : IntervalIntegrable (E Cstar) volume (θ i) x :=
                                  (intervalIntegrable_iff_integrableOn_Icc_of_le hθx).mpr
                                    ((show IntegrableOn (E Cstar) (Icc δ 1) volume from hEInt).mono_set
                                      (by intro y hy; exact ⟨(hθ i).1.trans hy.1,hy.2.trans hx.2⟩))
                                have hir : IntervalIntegrable (E Cstar) volume x 1 :=
                                  (intervalIntegrable_iff_integrableOn_Icc_of_le hx.2).mpr
                                    ((show IntegrableOn (E Cstar) (Icc δ 1) volume from hEInt).mono_set
                                      (by intro y hy; exact ⟨hx.1.trans hy.1,hy.2⟩))
                                have ha := intervalIntegral.integral_add_adjacent_intervals hil hir
                                rw [← hTailIntegral x hx, ← hTailIntegral (θ i) (hθ i), hθm i] at ha
                                rw [max_eq_right (sub_nonneg.mpr (by rw [← hθm i]; exact hRAnti (hθ i) hx hθx)),
                                  integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hθx]
                                linarith
                              · rw [Set.Icc_eq_empty_of_lt (lt_of_not_ge hθx), Measure.restrict_empty,integral_zero_measure,
                                  max_eq_left (sub_nonpos.mpr (by rw [← hθm i]; exact hRAnti hx (hθ i) (le_of_not_ge hθx)))]
                            have hStarCDF (x : ℝ) (hx : x ∈ Icc δ 1) :
                                (∫ y in Icc δ x, ∑ i : Fin K, qstar y i) = (Cstar ⟨x,hx⟩).val := by
                              rw [integral_finsetSum]
                              · simp_rw [hStarPrefix x hx]
                                exact (hFixed' ⟨x,hx⟩).symm
                              · intro i _
                                exact (show IntegrableOn (fun y => qstar y i) (Icc δ 1) volume from hStarInt i).mono_set
                                  (by intro y hy; exact ⟨hy.1,hy.2.trans hx.2⟩)
                            let A := {z : ℝ ×ₗ Fin K // (ofLex z).1 = θ (ofLex z).2}
                            let key : A → Fin K := fun a => (ofLex a.val).2
                            have hkeyinj : Function.Injective key := by
                              intro a b hab
                              apply Subtype.ext
                              have hpair : ofLex a.val = ofLex b.val := by
                                apply Prod.ext
                                · rw [a.property,b.property]
                                  exact congrArg θ hab
                                · exact hab
                              exact congrArg toLex hpair
                            have hkeysurj : Function.Surjective key := by
                              intro i
                              exact ⟨⟨toLex (θ i,i),rfl⟩,rfl⟩
                            let keyEquiv : A ≃ Fin K := Equiv.ofBijective key ⟨hkeyinj,hkeysurj⟩
                            letI : Fintype A := Fintype.ofEquiv (Fin K) keyEquiv.symm
                            have hcard : Fintype.card A = K := by
                              rw [Fintype.card_congr keyEquiv,Fintype.card_fin]
                            let e : Fin K ≃o A := Fintype.orderIsoFinOfCardEq A hcard
                            let σ : Equiv.Perm (Fin K) := e.toEquiv.trans keyEquiv
                            let θs (i : Fin K) : ℝ := θ (σ i)
                            have hθsMono : Monotone θs := by
                              intro i j hij
                              have hlex : (e i).val ≤ (e j).val := e.monotone hij
                              have hfst := Prod.Lex.monotone_fst _ _ hlex
                              rw [(e i).property,(e j).property] at hfst
                              exact hfst
                            have hθs (i : Fin K) : θs i ∈ Icc δ 1 := hθ (σ i)
                            let s : ℕ → ℝ := fun n => if h0 : n = 0 then p else if hn : n ≤ K then θs ⟨n-1,by omega⟩ else 1
                            have hs : IsThresholds p s := by
                              refine ⟨by simp [s],?_,?_⟩
                              · intro a b hab
                                dsimp only [s]
                                split_ifs with ha hb hKa hKb
                                all_goals try rfl
                                all_goals try omega
                                all_goals try exact hpδ.trans (hθs _).1
                                all_goals try exact hpδ.trans hδ1.le
                                all_goals try exact (hθs _).2
                                all_goals apply hθsMono
                                all_goals change a - 1 ≤ b - 1
                                all_goals omega
                              · intro n
                                dsimp only [s]
                                split_ifs
                                · exact ⟨le_rfl,hp1.le⟩
                                · exact ⟨hpδ.trans (hθs _).1,(hθs _).2⟩
                                · exact ⟨hp1.le,le_rfl⟩
                            let qs (x : ℝ) (i : Fin K) : ℝ := qstar x (σ i)
                            have hqsCDF (x : ℝ) (hx : x ∈ Icc δ 1) :
                                (∫ y in Icc δ x, ∑ i : Fin K, qs y i) = (Cstar ⟨x,hx⟩).val := by
                              convert hStarCDF x hx using 1
                              congr 1
                              funext y
                              exact Equiv.sum_comp σ (fun i => qstar y i)
                            let Q (x : ℝ) := ∑ i : Fin K, qs x i
                            have hQInt : Integrable Q μ := integrable_finsetSum _ (fun i _ => hStarInt (σ i))
                            have hQI : IntervalIntegrable Q volume δ 1 :=
                              (intervalIntegrable_iff_integrableOn_Icc_of_le hδ1.le).mpr hQInt
                            let G (x : ℝ) : ℝ := 1 - ∫ y in δ..x, Q y
                            have hGRel (x : ℝ) (hx : x ∈ Icc δ 1) : G x = 1 - (Cstar ⟨x,hx⟩).val := by
                              dsimp only [G]
                              rw [intervalIntegral.integral_of_le hx.1,← integral_Icc_eq_integral_Ioc,hqsCDF x hx]
                            have hGE (x : ℝ) (hx : x ∈ Icc δ 1) : x * E Cstar x = G x := by
                              rw [hGRel x hx]
                              simp only [E,dif_pos hx]
                              field_simp [ne_of_gt (hδ.trans_le hx.1)]
                            have hGCont : ContinuousOn G (Icc δ 1) := by
                              have hc := intervalIntegral.continuousOn_primitive_interval' hQI left_mem_uIcc
                              rw [Set.uIcc_of_le hδ1.le] at hc
                              exact continuousOn_const.sub hc
                            let clamp (x : ℝ) := min (max x δ) 1
                            have hClamp (x : ℝ) : clamp x ∈ Icc δ 1 := by
                              exact ⟨le_min (le_max_right _ _) hδ1.le,min_le_right _ _⟩
                            let EE (x : ℝ) : ℝ := E Cstar (clamp x)
                            have hEECont : Continuous EE :=
                              hECont.comp_continuous ((continuous_id.max continuous_const).min continuous_const) hClamp
                            have hEEEq (x : ℝ) (hx : x ∈ Icc δ 1) : EE x = E Cstar x := by
                              simp only [EE,clamp,max_eq_left hx.1,min_eq_left hx.2]
                            have hODEConst (n : ℕ) (a b : ℝ) (hab : a ≤ b) (hδa : δ ≤ a) (hb1 : b ≤ 1)
                                (hactive : ∀ x ∈ Ico a b, Q x = (n : ℝ) * E Cstar x) :
                                ∀ x ∈ Icc a b, G x * x ^ n = G a * a ^ n := by
                              have hRep (x : ℝ) (hx : x ∈ Icc a b) :
                                  G x = G a - (n : ℝ) * ∫ y in a..x, EE y := by
                                have hQa : IntervalIntegrable Q volume δ a :=
                                  (intervalIntegrable_iff_integrableOn_Icc_of_le hδa).mpr
                                    ((show IntegrableOn Q (Icc δ 1) volume from hQInt).mono_set
                                      (by intro y hy; exact ⟨hy.1,hy.2.trans (hab.trans hb1)⟩))
                                have hQx : IntervalIntegrable Q volume a x :=
                                  (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
                                    ((show IntegrableOn Q (Icc δ 1) volume from hQInt).mono_set
                                      (by intro y hy; exact ⟨hδa.trans hy.1,hy.2.trans (hx.2.trans hb1)⟩))
                                have heq : (∫ y in a..x, Q y) = (n : ℝ) * ∫ y in a..x, EE y := by
                                  rw [← intervalIntegral.integral_const_mul]
                                  apply intervalIntegral.integral_congr_Ioo_of_le hx.1
                                  intro y hy
                                  dsimp only
                                  rw [hactive y ⟨hy.1.le,hy.2.trans_le hx.2⟩,hEEEq y ⟨hδa.trans hy.1.le,hy.2.le.trans (hx.2.trans hb1)⟩]
                                have hadd := intervalIntegral.integral_add_adjacent_intervals hQa hQx
                                dsimp only [G]
                                rw [heq] at hadd
                                linarith
                              apply constant_of_has_deriv_right_zero
                              · exact (hGCont.mono (by intro x hx; exact ⟨hδa.trans hx.1,hx.2.trans hb1⟩)).mul
                                  (continuousOn_id.pow n)
                              · intro x hx
                                have hxTime : x ∈ Icc δ 1 := ⟨hδa.trans hx.1,hx.2.le.trans hb1⟩
                                have hmem : Icc a b ∈ nhdsWithin x (Ici x) := by
                                  have hge : ∀ᶠ y in nhdsWithin x (Ici x), x ≤ y := self_mem_nhdsWithin
                                  have hlt : ∀ᶠ y in nhdsWithin x (Ici x), y < b :=
                                    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2)
                                  exact (hge.and hlt).mono (fun y hy => ⟨hx.1.trans hy.1,hy.2.le⟩)
                                have hP := intervalIntegral.integral_hasDerivAt_right (hEECont.intervalIntegrable a x)
                                  hEECont.stronglyMeasurable.stronglyMeasurableAtFilter hEECont.continuousAt
                                have hModel := (hasDerivAt_const x (G a)).sub (hP.const_mul (n : ℝ))
                                have hDG : HasDerivWithinAt G (-(n : ℝ) * E Cstar x) (Ici x) x := by
                                  have hevent : G =ᶠ[nhdsWithin x (Ici x)] (fun y => G a - (n : ℝ) * ∫ z in a..y, EE z) := by
                                    filter_upwards [hmem] with y hy
                                    exact hRep y hy
                                  have hM := hModel.hasDerivWithinAt.congr_of_eventuallyEq hevent (hRep x ⟨hx.1,hx.2.le⟩)
                                  simpa only [zero_sub,neg_mul,hEEEq x hxTime] using hM
                                have hPow : HasDerivWithinAt (fun y : ℝ => y ^ n) ((n : ℝ) * x ^ (n-1)) (Ici x) x :=
                                  (hasDerivAt_pow n x).hasDerivWithinAt
                                have hd := hDG.mul hPow
                                change HasDerivWithinAt (fun y : ℝ => G y * y ^ n)
                                  (-(n : ℝ) * E Cstar x * x ^ n + G x * ((n : ℝ) * x ^ (n-1))) (Ici x) x at hd
                                have hz : -(n : ℝ) * E Cstar x * x ^ n + G x * ((n : ℝ) * x ^ (n - 1) * 1) = 0 := by
                                  cases n with
                                  | zero => simp
                                  | succ n =>
                                    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
                                    nlinarith [congrArg (fun z : ℝ => z * x ^ n) (hGE x hxTime)]
                                exact hd.congr_deriv (by simpa only [mul_one] using hz)
                            let a (n : ℕ) : ℝ := if n = 0 then δ else s n
                            have ha0 : a 0 = δ := by simp [a]
                            have haPosEq (n : ℕ) (hn : 1 ≤ n) : a n = s n := by simp [a,show n ≠ 0 by omega]
                            have hsFin (i : Fin K) : s (i.val + 1) = θs i := by
                              simp only [s,dif_neg (show i.val + 1 ≠ 0 by omega),dif_pos (show i.val + 1 ≤ K by omega),Nat.add_sub_cancel]
                            have haIn (n : ℕ) : a n ∈ Icc δ 1 := by
                              by_cases hn : n = 0
                              · subst n; simpa only [ha0] using (show δ ∈ Icc δ 1 from ⟨le_rfl,hδ1.le⟩)
                              · rw [haPosEq n (by omega)]
                                dsimp only [s]
                                rw [dif_neg hn]
                                split_ifs
                                · exact hθs _
                                · exact ⟨hδ1.le,le_rfl⟩
                            have haMono : Monotone a := by
                              intro i j hij
                              by_cases hi : i = 0
                              · subst i; rw [ha0]; exact (haIn j).1
                              · have hj : 1 ≤ j := by omega
                                rw [haPosEq i (by omega),haPosEq j hj]
                                exact hs.2.1 hij
                            have haEnd : a (K + 1) = 1 := by simp [a,s]
                            have hActive (n : ℕ) (hn : n ≤ K) (x : ℝ) (hx : x ∈ Ico (a n) (a (n+1))) (i : Fin K) :
                                θs i ≤ x ↔ i.val < n := by
                              constructor
                              · intro hi
                                by_contra hh
                                have hni : n ≤ i.val := by omega
                                have hnK : n < K := lt_of_le_of_lt hni i.isLt
                                have hθnx : θs ⟨n,hnK⟩ ≤ x := (hθsMono (show (⟨n,hnK⟩ : Fin K) ≤ i from hni)).trans hi
                                have he := hsFin ⟨n,hnK⟩
                                rw [haPosEq (n+1) (by omega),he] at hx
                                exact (not_le_of_gt hx.2) hθnx
                              · intro hin
                                rw [← hsFin i]
                                have hn1 : 1 ≤ n := by omega
                                exact (hs.2.1 (show i.val + 1 ≤ n by omega)).trans (by
                                  rw [← haPosEq n hn1]
                                  exact hx.1)
                            have hQActive (n : ℕ) (hn : n ≤ K) (x : ℝ) (hx : x ∈ Ico (a n) (a (n+1))) :
                                Q x = (n : ℝ) * E Cstar x := by
                              change (∑ i : Fin K, if θs i ≤ x then E Cstar x else 0) = _
                              simp_rw [hActive n hn x hx]
                              rw [← Finset.sum_filter,Finset.sum_const,Fin.card_filter_val_lt,Nat.min_eq_right hn,nsmul_eq_mul]
                            have hBoundary : ∀ n : ℕ, n ≤ K → G (a n) * (a n) ^ n = SampleDrivenOS.Structure.thresholdProd s n := by
                              intro n
                              induction n with
                              | zero =>
                                intro _
                                simp [ha0,G,SampleDrivenOS.Structure.thresholdProd]
                              | succ n ih =>
                                intro hn
                                have hprev := ih (by omega)
                                have hc := hODEConst n (a n) (a (n+1)) (haMono (by omega))
                                  (haIn n).1 (haIn (n+1)).2 (hQActive n (by omega))
                                  (a (n+1)) ⟨haMono (by omega),le_rfl⟩
                                rw [hprev] at hc
                                have hprod : SampleDrivenOS.Structure.thresholdProd s (n+1) =
                                    SampleDrivenOS.Structure.thresholdProd s n * s (n+1) := by
                                  unfold SampleDrivenOS.Structure.thresholdProd
                                  rw [Finset.prod_Icc_succ_top (by omega)]
                                rw [hprod,pow_succ,← haPosEq (n+1) (by omega)]
                                nlinarith [congrArg (fun z : ℝ => z * a (n+1)) hc]
                            have hIntervalDensity (n : ℕ) (hn : n ≤ K) (x : ℝ) (hx : x ∈ Icc (a n) (a (n+1))) :
                                E Cstar x = SampleDrivenOS.Structure.thresholdProd s n / x ^ (n+1) := by
                              have hxTime : x ∈ Icc δ 1 := ⟨(haIn n).1.trans hx.1,hx.2.trans (haIn (n+1)).2⟩
                              have hxp : 0 < x := hδ.trans_le hxTime.1
                              apply (eq_div_iff (pow_ne_zero _ (ne_of_gt hxp))).mpr
                              have hc := hODEConst n (a n) (a (n+1)) (haMono (by omega))
                                (haIn n).1 (haIn (n+1)).2 (hQActive n hn) x hx
                              rw [hBoundary n hn] at hc
                              calc
                                E Cstar x * x ^ (n+1) = (x * E Cstar x) * x ^ n := by rw [pow_succ]; ring
                                _ = G x * x ^ n := by rw [hGE x hxTime]
                                _ = _ := hc
                            have hDensityIdentity : ∀ᵐ x ∂μ, ∀ i : Fin K,
                                qs x i = SampleDrivenOS.Limit.thresholdQ s x (i.val + 1) := by
                              filter_upwards [ae_restrict_mem measurableSet_Icc,
                                (ae_restrict_of_ae (volume.ae_ne 1))] with x hx hx1
                              have hxlt : x < 1 := lt_of_le_of_ne hx.2 hx1
                              have hex : ∃ n : ℕ, x < a (n+1) := ⟨K,by rw [haEnd]; exact hxlt⟩
                              let n := Nat.find hex
                              have hnK : n ≤ K := Nat.find_min' hex (by rw [haEnd]; exact hxlt)
                              have hxn : a n ≤ x := by
                                by_cases hn0 : n = 0
                                · simpa only [hn0,ha0] using hx.1
                                · have hm := Nat.find_min hex (show n-1 < n by omega)
                                  have he : n-1+1 = n := by omega
                                  rw [he] at hm
                                  exact le_of_not_gt hm
                              have hxup : x < a (n+1) := Nat.find_spec hex
                              have hxI : x ∈ Ico (a n) (a (n+1)) := ⟨hxn,hxup⟩
                              have hsx : s n ≤ x ∧ x < s (n+1) := by
                                refine ⟨?_,?_⟩
                                · by_cases hn0 : n = 0
                                  · rw [hn0,hs.1]; exact hpδ.trans hx.1
                                  · rwa [← haPosEq n (by omega)]
                                · rwa [← haPosEq (n+1) (by omega)]
                              have hext : ∃ j : ℕ, s j ≤ x ∧ x < s (j+1) := ⟨n,hsx⟩
                              have hfind : Nat.find hext = n := by
                                apply le_antisymm (Nat.find_min' hext hsx)
                                by_contra hh
                                have hspec := Nat.find_spec hext
                                have hsj := hs.2.1 (show Nat.find hext + 1 ≤ n by omega)
                                linarith [hspec.2,hsx.1]
                              intro i
                              unfold SampleDrivenOS.Limit.thresholdQ
                              rw [dif_pos hext,hfind]
                              change (if θs i ≤ x then E Cstar x else 0) = _
                              by_cases hin : i.val < n
                              · rw [if_pos ((hActive n hnK x hxI i).mpr hin),if_pos (show i.val+1 ≤ n by omega)]
                                exact hIntervalDensity n hnK x ⟨hxn,hxup.le⟩
                              · rw [if_neg (fun h => hin ((hActive n hnK x hxI i).mp h)),if_neg (show ¬ i.val+1 ≤ n by omega)]
                            have hWeightedInt (i : Fin K) (k : ℕ) :
                                Integrable (fun x => f i x * SampleDrivenOS.Structure.nbTerm k (i.val+1) x) μ ∧
                                Integrable (fun x => qstar x i * SampleDrivenOS.Structure.nbTerm k (i.val+1) x) μ := by
                              constructor
                              · apply (intervalIntegrable_iff_integrableOn_Icc_of_le hδ1.le).mp
                                exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hδ1.le).mpr (hfInt i)).mul_continuousOn (hNbCont k _).continuousOn
                              · apply (intervalIntegrable_iff_integrableOn_Icc_of_le hδ1.le).mp
                                exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hδ1.le).mpr (hStarInt i)).mul_continuousOn (hNbCont k _).continuousOn
                            have hSingleDom (i : Fin K) (k : ℕ) :
                                (∫ x, f i x * SampleDrivenOS.Structure.nbTerm k (i.val+1) x ∂μ) ≤
                                ∫ x, qstar x i * SampleDrivenOS.Structure.nbTerm k (i.val+1) x ∂μ := by
                              clear * - i k μ f qstar θ m hfInt hStarInt hStarMass hNbMono hWeightedInt hf0 hEge hθ
                              let B (x : ℝ) := SampleDrivenOS.Structure.nbTerm k (i.val+1) x
                              have hfB : Integrable (fun x => f i x * B x) μ := (hWeightedInt i k).1
                              have hqB : Integrable (fun x => qstar x i * B x) μ := (hWeightedInt i k).2
                              have hpoint : ∀ᵐ x ∂μ,
                                  (f i x * B x - qstar x i * B x) - B (θ i) * (f i x - qstar x i) ≤ 0 := by
                                filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
                                have he : (f i x * B x - qstar x i * B x) - B (θ i) * (f i x - qstar x i) =
                                    (f i x - qstar x i) * (B x - B (θ i)) := by ring
                                rw [he]
                                by_cases hθx : θ i ≤ x
                                · apply mul_nonpos_of_nonpos_of_nonneg
                                  · dsimp only [qstar]; rw [if_pos hθx]
                                    exact sub_nonpos.mpr (hEge Cstar x hx i)
                                  · exact sub_nonneg.mpr (hNbMono k _ (by omega) (hθ i) hx hθx)
                                · apply mul_nonpos_of_nonneg_of_nonpos
                                  · dsimp only [qstar]; rw [if_neg hθx,sub_zero]
                                    exact hf0 i x hx
                                  · exact sub_nonpos.mpr (hNbMono k _ (by omega) hx (hθ i) (le_of_not_ge hθx))
                              have h := integral_nonpos_of_ae hpoint
                              rw [integral_sub (hfB.sub' hqB) ((hfInt i |>.sub' (hStarInt i)).const_mul (B (θ i))),
                                integral_sub hfB hqB,integral_const_mul,integral_sub (hfInt i) (hStarInt i),hStarMass] at h
                              change (∫ x, f i x * B x ∂μ) - (∫ x, qstar x i * B x ∂μ) - B (θ i) * (m i - m i) ≤ 0 at h
                              linarith
                            have hSortedDom (k : ℕ) (x : ℝ) (hx : x ∈ Icc δ 1) :
                                (∑ i : Fin K, qstar x i * SampleDrivenOS.Structure.nbTerm k (i.val+1) x) ≤
                                  ∑ i : Fin K, qs x i * SampleDrivenOS.Structure.nbTerm k (i.val+1) x := by
                              clear * - k x hx qs θs qstar σ hθsMono hE0 hNbAnti
                              have hanti : Antitone (fun i : Fin K => qs x i) := by
                                intro i j hij
                                change (if θs j ≤ x then E Cstar x else 0) ≤ (if θs i ≤ x then E Cstar x else 0)
                                by_cases hj : θs j ≤ x
                                · rw [if_pos hj,if_pos ((hθsMono hij).trans hj)]
                                · rw [if_neg hj]
                                  split_ifs
                                  · exact hE0 Cstar x
                                  · exact le_rfl
                              have h := ((hNbAnti k x hx).monovary hanti).sum_mul_comp_perm_le_sum_mul (σ := σ.symm)
                              change (∑ i : Fin K, SampleDrivenOS.Structure.nbTerm k (i.val+1) x * qs x (σ.symm i)) ≤
                                ∑ i : Fin K, SampleDrivenOS.Structure.nbTerm k (i.val+1) x * qs x i at h
                              calc
                                _ = ∑ i : Fin K, SampleDrivenOS.Structure.nbTerm k (i.val+1) x * qs x (σ.symm i) := by
                                  apply Finset.sum_congr rfl
                                  intro i _
                                  have he : qs x (σ.symm i) = qstar x i := by
                                    change qstar x (σ (σ.symm i)) = qstar x i
                                    exact congrArg (qstar x) (Equiv.apply_symm_apply σ i)
                                  rw [he,mul_comm]
                                _ ≤ ∑ i : Fin K, SampleDrivenOS.Structure.nbTerm k (i.val+1) x * qs x i := h
                                _ = _ := by
                                  apply Finset.sum_congr rfl
                                  intro i _
                                  exact mul_comm _ _
                            have hNbZero (k l : ℕ) (hl : k < l) (x : ℝ) : SampleDrivenOS.Structure.nbTerm k l x = 0 := by
                              simp [SampleDrivenOS.Structure.nbTerm,Finset.Icc_eq_empty (not_le.mpr hl)]
                            have hShift (r : ℕ) (f : ℕ → ℝ) : (∑ i ∈ Finset.range r, f (i+1)) = ∑ j ∈ Finset.Icc 1 r, f j := by
                              apply Finset.sum_bij (fun i _ => i+1)
                              · intro i hi; have := Finset.mem_range.mp hi; exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
                              · intro i _ j _ h; omega
                              · intro j hj; have := Finset.mem_Icc.mp hj; exact ⟨j-1,Finset.mem_range.mpr (by omega),by omega⟩
                              · intro i _; rfl
                            have hFkFin (J : ℝ → ℕ → ℝ) (hJtr : ∀ x l, K < l → J x l = 0)
                                (hJst : ∀ x l, 1 ≤ l → x < δ → J x l = 0)
                                (hJI : ∀ k l, 1 ≤ l → IntervalIntegrable (fun x => J x l * SampleDrivenOS.Structure.nbTerm k l x) volume δ 1)
                                (k : ℕ) : SampleDrivenOS.Structure.Fk p J k =
                                  ∑ i : Fin K, ∫ x in δ..1, J x (i.val+1) * SampleDrivenOS.Structure.nbTerm k (i.val+1) x := by
                              clear * - p δ hpδ hδ1 K J hJtr hJst hJI k hNbZero hShift
                              let A (l : ℕ) := ∫ x in δ..1, J x l * SampleDrivenOS.Structure.nbTerm k l x
                              have hI (l : ℕ) (hl : 1 ≤ l) :
                                  (∫ x in p..1, J x l * SampleDrivenOS.Structure.nbTerm k l x) = A l := by
                                have he : (Set.uIoo p δ).EqOn (fun _ : ℝ => (0 : ℝ))
                                    (fun x => J x l * SampleDrivenOS.Structure.nbTerm k l x) := by
                                  rw [Set.uIoo_of_le hpδ]
                                  intro x hx
                                  dsimp only
                                  rw [hJst x l hl hx.2,zero_mul]
                                have hlo : IntervalIntegrable (fun x => J x l * SampleDrivenOS.Structure.nbTerm k l x) volume p δ :=
                                  (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume p δ).congr_uIoo he
                                have hzero : (∫ x in p..δ, J x l * SampleDrivenOS.Structure.nbTerm k l x) = 0 := by
                                  rw [← intervalIntegral.integral_zero]
                                  exact intervalIntegral.integral_congr_uIoo he.symm
                                have hadd := intervalIntegral.integral_add_adjacent_intervals hlo (hJI k l hl)
                                rw [hzero,zero_add] at hadd
                                exact hadd.symm
                              calc
                                _ = ∑ l ∈ Finset.Icc 1 k, A l := Finset.sum_congr rfl (fun l hl => hI l (Finset.mem_Icc.mp hl).1)
                                _ = ∑ l ∈ Finset.Icc 1 K, A l := by
                                  by_cases hkK : k ≤ K
                                  · apply Finset.sum_subset (Finset.Icc_subset_Icc_right hkK)
                                    intro l hl hnot
                                    have hlk : k < l := by have := Finset.mem_Icc.mp hl; simp only [Finset.mem_Icc,not_and] at hnot; omega
                                    simp only [A,hNbZero k l hlk,mul_zero,intervalIntegral.integral_zero]
                                  · symm
                                    apply Finset.sum_subset (Finset.Icc_subset_Icc_right (le_of_not_ge hkK))
                                    intro l hl hnot
                                    have hKl : K < l := by have := Finset.mem_Icc.mp hl; simp only [Finset.mem_Icc,not_and] at hnot; omega
                                    simp only [A,hJtr _ l hKl,zero_mul,intervalIntegral.integral_zero]
                                _ = _ := by rw [← hShift K A,Finset.sum_range]
                            let J := SampleDrivenOS.Limit.thresholdQ s
                            have hsBig (n : ℕ) (hn : K < n) : s n = 1 := by
                              have hn0 : n ≠ 0 := by omega
                              have hnK : ¬ n ≤ K := not_le.mpr hn
                              simp only [s,dif_neg hn0,dif_neg hnK,if_neg hn0,if_neg hnK]
                            have hJtr (x : ℝ) (l : ℕ) (hKl : K < l) : J x l = 0 := by
                              dsimp only [J,SampleDrivenOS.Limit.thresholdQ]
                              split_ifs with hex hl
                              · have hi := (Nat.find_spec hex).1
                                have hiK : Nat.find hex ≤ K := by
                                  by_contra hh
                                  have he : s (Nat.find hex) = 1 := hsBig _ (lt_of_not_ge hh)
                                  rw [he] at hi
                                  have hnext := (hs.2.2 (Nat.find hex+1)).2
                                  linarith [(Nat.find_spec hex).2]
                                omega
                              · rfl
                              · rfl
                            have hJst (x : ℝ) (l : ℕ) (hxδ : x < δ) (hl : 1 ≤ l) : J x l = 0 := by
                              dsimp only [J,SampleDrivenOS.Limit.thresholdQ]
                              split_ifs with hex hli
                              · have hi : 1 ≤ Nat.find hex := by omega
                                have hδs : δ ≤ s (Nat.find hex) := by rw [← haPosEq _ hi]; exact (haIn _).1
                                linarith [(Nat.find_spec hex).1]
                              · rfl
                              · rfl
                            have hJInt (k l : ℕ) (hl : 1 ≤ l) : IntervalIntegrable
                                (fun x => J x l * SampleDrivenOS.Structure.nbTerm k l x) volume δ 1 := by
                              by_cases hKl : K < l
                              · simpa only [hJtr _ l hKl,zero_mul] using
                                  (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume δ 1)
                              · let i : Fin K := ⟨l-1,by omega⟩
                                have hi : i.val+1 = l := by dsimp only [i]; omega
                                have hInt : Integrable (fun x => qs x i * SampleDrivenOS.Structure.nbTerm k l x) μ := by
                                  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hδ1.le).mp
                                  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hδ1.le).mpr (hStarInt (σ i))).mul_continuousOn (hNbCont k l).continuousOn
                                apply (intervalIntegrable_iff_integrableOn_Icc_of_le hδ1.le).mpr
                                exact hInt.congr (hDensityIdentity.mono (fun x hx => by dsimp only; rw [hx i,hi]))
                            have hFkOld (k : ℕ) : SampleDrivenOS.Structure.Fk p q k =
                                ∑ i : Fin K, ∫ x, f i x * SampleDrivenOS.Structure.nbTerm k (i.val+1) x ∂μ := by
                              rw [hFkFin q hTrunc (fun x l _ hx => hStart x l hx) (fun k l hl =>
                                ((intervalIntegrable_iff_integrableOn_Icc_of_le hδ1.le).mpr
                                  ((hq.2.1 l hl).mono_set (by intro x hx; exact ⟨hpδ.trans hx.1,hx.2⟩))).mul_continuousOn (hNbCont k l).continuousOn)]
                              apply Finset.sum_congr rfl
                              intro i _
                              rw [intervalIntegral.integral_of_le hδ1.le,← integral_Icc_eq_integral_Ioc]
                            have hFkNew (k : ℕ) : SampleDrivenOS.Structure.Fk p J k =
                                ∑ i : Fin K, ∫ x, qs x i * SampleDrivenOS.Structure.nbTerm k (i.val+1) x ∂μ := by
                              have hFin : SampleDrivenOS.Structure.Fk p J k =
                                  ∑ i : Fin K, ∫ x in δ..1, J x (i.val+1) * SampleDrivenOS.Structure.nbTerm k (i.val+1) x :=
                                hFkFin J hJtr (fun x l hl hx => hJst x l hx hl) hJInt k
                              rw [hFin]
                              apply Finset.sum_congr rfl
                              intro i _
                              rw [intervalIntegral.integral_of_le hδ1.le,← integral_Icc_eq_integral_Ioc]
                              exact integral_congr_ae (hDensityIdentity.mono (fun x hx => by rw [hx i])) |>.symm
                            refine ⟨s,hs,?_⟩
                            intro k hk
                            rw [hFkOld k,hFkNew k]
                            calc
                              _ ≤ ∑ i : Fin K, ∫ x, qstar x i * SampleDrivenOS.Structure.nbTerm k (i.val+1) x ∂μ :=
                                Finset.sum_le_sum (fun i _ => hSingleDom i k)
                              _ ≤ _ := by
                                rw [← integral_finsetSum,← integral_finsetSum]
                                · apply integral_mono_ae
                                  · exact integrable_finsetSum _ (fun i _ => (hWeightedInt i k).2)
                                  · apply integrable_finsetSum
                                    intro i _
                                    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hδ1.le).mp
                                    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hδ1.le).mpr (hStarInt (σ i))).mul_continuousOn (hNbCont k _).continuousOn
                                  · exact (ae_restrict_mem measurableSet_Icc).mono (fun x hx => hSortedDom k x hx)
                                · intro i _
                                  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hδ1.le).mp
                                  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hδ1.le).mpr (hStarInt (σ i))).mul_continuousOn (hNbCont k _).continuousOn
                                · intro i _
                                  exact (hWeightedInt i k).2
                        apply hPurificationAux qD hqD
                        · intro x l hl
                          dsimp only [qD,qK]
                          split_ifs <;> simp_all only [not_le.mpr hl,if_false]
                        · intro x l hx
                          simp only [qD,if_neg (not_le.mpr hx)]
                      obtain ⟨s, hs, hDom⟩ := hPurification
                      refine ⟨s, hs, ?_⟩
                      unfold thresholdObjective
                      refine le_csInf ?_ ?_
                      · exact ⟨_, 1, le_rfl, rfl⟩
                      · rintro z ⟨k, hk, rfl⟩
                        have hden : 0 < 1 - p ^ k := sub_pos.mpr (pow_lt_one₀ hp.1 hp.2 (by omega))
                        apply (le_div_iff₀ hden).mpr
                        have hOrig := (le_div_iff₀ hden).mp (hq.2.2.2 k hk)
                        have hRank := hRankApprox k
                        have hTime := hTimeApprox k
                        have hFinal := hDom k hk
                        have hPow : p ^ k ≤ p := by
                          have he : k = (k - 1) + 1 := by omega
                          rw [he, pow_succ]
                          exact mul_le_of_le_one_left hp.1 (pow_le_one₀ hp.1 hp.2.le)
                        have hErr : 2 * η ≤ ε * (1 - p ^ k) := by
                          dsimp [η]
                          nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hPow)]
                        nlinarith
                unfold SampleDrivenOS.Limit.sdclpValue
                apply csSup_le (show {α : ℝ | ∃ q : ℝ → ℕ → ℝ,
                  SampleDrivenOS.Limit.IsSDFeasible p q α}.Nonempty from
                    ⟨0, fun _ _ => 0, hZeroFeasible⟩)
                rintro α ⟨q, hq⟩
                apply le_of_forall_pos_le_add
                intro ε hε
                obtain ⟨s, hs, hαs⟩ := hApprox α q hq ε hε
                have hsopt := ht.2 s hs
                linarith
              have hOffNonneg : 0 ≤ clockOfflineMean p v := by
                apply MeasureTheory.integral_nonneg
                intro u
                apply Finset.le_max'
                exact Finset.mem_insert_self _ _
              exact (mul_le_mul_of_nonneg_right hComparison hOffNonneg).trans
                (hFiniteObjectiveSelection M v hv)
            have hSinglePartBound (c : UnitPartition N) (w : Fin N → ℝ)
                (hw : ∀ a, 0 ≤ w a) (l : Fin (N + 1)) (hl : l ≠ 0) :
                SampleDrivenOS.Limit.sdclpValue p *
                  (∫ u, partMax c w (onlineSet u) l ∂arrivalLaw N) ≤
                    ∫ u, (firstItem (Finset.univ.filter (fun a =>
                      c a = l ∧ p ≤ u a ∧ t (partRank c w u a) ≤ u a)) u).elim 0 w
                        ∂arrivalLaw N := by
              have hOffNonneg : 0 ≤ ∫ u, partMax c w (onlineSet u) l ∂arrivalLaw N :=
                MeasureTheory.integral_nonneg (fun u => hPartMaxNonneg c w (onlineSet u) l)
              have hRewardNonneg : 0 ≤ ∫ u,
                  (firstItem (Finset.univ.filter (fun a =>
                    c a = l ∧ p ≤ u a ∧ t (partRank c w u a) ≤ u a)) u).elim 0 w
                      ∂arrivalLaw N := by
                apply MeasureTheory.integral_nonneg
                intro u
                change 0 ≤ (firstItem (Finset.univ.filter (fun a =>
                  c a = l ∧ p ≤ u a ∧ t (partRank c w u a) ≤ u a)) u).elim 0 w
                cases firstItem (Finset.univ.filter (fun a =>
                  c a = l ∧ p ≤ u a ∧ t (partRank c w u a) ≤ u a)) u with
                | none => exact le_rfl
                | some a => exact hw a
              by_cases hz : (∫ u, partMax c w (onlineSet u) l ∂arrivalLaw N) = 0
              · simpa only [hz, mul_zero] using hRewardNonneg
              have hOffPos : 0 < ∫ u, partMax c w (onlineSet u) l ∂arrivalLaw N :=
                lt_of_le_of_ne hOffNonneg (Ne.symm hz)
              obtain ⟨m, e, he, hRange, hAnti, hBetter⟩ := hEnumerate c w l
              have hOffEq : (∫ u, partMax c w (onlineSet u) l ∂arrivalLaw N) =
                  clockOfflineMean p (fun i => w (e i)) := by
                calc
                  _ = ∫ u, clockOffline p (fun i => w (e i)) (fun i => u (e i))
                      ∂arrivalLaw N := by
                    apply MeasureTheory.integral_congr_ae
                    exact Filter.Eventually.of_forall (hOfflineReindex c w l hl m e hRange)
                  _ = _ := hIntegralProjection m e he _ (hClockOfflineMeas m _)
              have hRewardEq : (∫ u, (firstItem (Finset.univ.filter (fun a =>
                  c a = l ∧ p ≤ u a ∧ t (partRank c w u a) ≤ u a)) u).elim 0 w
                    ∂arrivalLaw N) = thresholdReward m p t (fun i => w (e i)) := by
                calc
                  _ = ∫ u, (thresholdChoice m p t (fun i => u (e i))).elim 0 (fun i => w (e i))
                      ∂arrivalLaw N := by
                    apply MeasureTheory.integral_congr_ae
                    exact hClocksInjective.mono (fun u hu => hRewardReindex c w l m e he hRange hBetter u hu)
                  _ = _ := hIntegralProjection m e he _ (hThresholdRewardMeas m _)
              rw [hOffEq, hRewardEq]
              exact hFiniteSelection m (fun i => w (e i)) ⟨fun i => hw (e i), hAnti⟩

            have core : ∀ c : UnitPartition N, ∀ w : Fin N → ℝ, (∀ a, 0 ≤ w a) →
                SampleDrivenOS.Limit.sdclpValue p * sampledOpt (PartitionIndependent c) (1 - p) w ≤
                  ∫ u, setWeight w (parallelOutput p t c w u) ∂arrivalLaw N := by
              intro c w hw
              rw [hSampleDecomp c w hw, hRewardDecomp c w, Finset.mul_sum]
              apply Finset.sum_le_sum
              intro l _
              by_cases hl : l = 0
              · have he (u : Fin N → ℝ) :
                    (parallelOutput p t c w u).filter (fun a => c a = l) = ∅ := by
                  apply Finset.eq_empty_of_forall_notMem
                  intro a ha
                  obtain ⟨ha, hca⟩ := Finset.mem_filter.mp ha
                  simp only [parallelOutput, Finset.mem_filter, Finset.mem_univ, true_and] at ha
                  exact ha.1 (hca.trans hl)
                have hLeft : SampleDrivenOS.Limit.sdclpValue p *
                    ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
                      (1 - p) ^ S.card * (1 - (1 - p)) ^ (N - S.card) * partMax c w S l = 0 := by
                  simp [partMax, hl]
                rw [hLeft]
                exact MeasureTheory.integral_nonneg (fun u => Finset.sum_nonneg (fun a _ => hw a))
              have hAvg := hOnlineAverage (fun S => partMax c w S l)
              rw [show 1 - (1 - p) = p by ring, ← hAvg]
              simp_rw [hPartReward c w l hl]
              exact hSinglePartBound c w hw l hl
            have h2 : ∀ w : Fin N → ℝ, (∀ a, 0 ≤ w a) →
                SampleDrivenOS.Limit.sdclpValue p * γ * sampledOpt I (1 - p) w ≤ parallelMean p t L w := by
              intro w hw
              have hq : (1 - p) ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
              calc SampleDrivenOS.Limit.sdclpValue p * γ * sampledOpt I (1 - p) w
                  = SampleDrivenOS.Limit.sdclpValue p * (γ * sampledOpt I (1 - p) w) := by ring
                _ ≤ SampleDrivenOS.Limit.sdclpValue p *
                      ∑ c : UnitPartition N, L.mass c * sampledOpt (PartitionIndependent c) (1 - p) w :=
                    mul_le_mul_of_nonneg_left (hL.2 (1 - p) hq w hw) hα
                _ = ∑ c : UnitPartition N, L.mass c *
                      (SampleDrivenOS.Limit.sdclpValue p * sampledOpt (PartitionIndependent c) (1 - p) w) := by
                    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
                _ ≤ parallelMean p t L w := by
                    unfold parallelMean
                    apply Finset.sum_le_sum
                    intro c _
                    exact mul_le_mul_of_nonneg_left (core c w hw) (L.nonneg c)
            exact ⟨h1, h2, h2⟩
