-- Prove2me | solution 1 for AdaptiveDynMIS.Main.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:35:24.796294+00:00
-- url     : https://prove2.me/submissions/c73ee8d4-a2ee-4f37-9ce9-39a77cabc1af

import Mathlib
import Definitions.hex_79.hex_71.Def_SpectralSparsify_Sampling_BernoulliSubset
import Definitions.hex_0a.hex_cf.Def_AdaptiveDynMIS_Main_BernoulliSample

open MeasureTheory ProbabilityTheory
namespace AdaptiveDynMIS.Main

section loop
variable {α : Type*} [DecidableEq α] (S : List α)

/-- every selected element sits at a position `≥ i` -/
lemma loop_mem (g : ℕ → ℕ) : ∀ (f i j : ℕ) (x : α), x ∈ (sampleLoop S g f i j).1 →
    ∃ k, ∃ hk : k < S.length, i ≤ k ∧ S[k] = x := by
  intro f
  induction f with
  | zero => intro i j x hx; simp [sampleLoop] at hx
  | succ f ih =>
    intro i j x hx
    unfold sampleLoop at hx
    split_ifs at hx with h1 h2
    · simp only [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact ⟨i + g j, by omega, by omega, rfl⟩
      · obtain ⟨k, hk, h3, h4⟩ := ih _ _ _ hx
        exact ⟨k, hk, by omega, h4⟩
    · obtain ⟨k, hk, h3, h4⟩ := ih _ _ _ hx
      exact ⟨k, hk, by omega, h4⟩
    · simp at hx

lemma loop_counts (hS : S.Nodup) (g : ℕ → ℕ) : ∀ (f i j : ℕ),
    (sampleLoop S g f i j).2.1 ≤ j + (sampleLoop S g f i j).1.card + 1 ∧
    (sampleLoop S g f i j).2.2 = (sampleLoop S g f i j).1.card := by
  intro f
  induction f with
  | zero => intro i j; simp [sampleLoop]
  | succ f ih =>
    intro i j
    unfold sampleLoop
    split_ifs with h1 h2
    · obtain ⟨ih1, ih2⟩ := ih (i + g j + 1) (j + 1)
      have hnot : S[i + g j]'(by omega) ∉ (sampleLoop S g f (i + g j + 1) (j + 1)).1 := by
        intro hm
        obtain ⟨k, hk, h3, h4⟩ := loop_mem S g _ _ _ _ hm
        have := (List.Nodup.getElem_inj_iff hS).1 h4
        omega
      simp only [Finset.card_insert_of_notMem hnot]
      refine ⟨by omega, by omega⟩
    · have h0 : ∀ ff, sampleLoop S g ff (i + g j + 1) (j + 1) = (∅, j + 1, 0) := by
        intro ff
        cases ff with
        | zero => simp [sampleLoop]
        | succ ff => simp [sampleLoop]; intro h; omega
      rw [h0]; simp
    · simp

lemma loop_shift (g : ℕ → ℕ) (k : ℕ) : ∀ (f i j : ℕ),
    (sampleLoop S g f i (j + k)).1 = (sampleLoop S (fun m => g (m + k)) f i j).1 := by
  intro f
  induction f with
  | zero => intro i j; simp [sampleLoop]
  | succ f ih =>
    intro i j
    unfold sampleLoop
    have e : j + k + 1 = (j + 1) + k := by omega
    rw [e]
    split_ifs with h1 h2
    · simp only [ih]
    · exact ih _ _
    · rfl


lemma loop_meas : ∀ (f i j : ℕ) (B : Finset α),
    MeasurableSet {g : ℕ → ℕ | (sampleLoop S g f i j).1 = B} := by
  intro f
  induction f with
  | zero => intro i j B; simp only [sampleLoop]; exact MeasurableSet.const _
  | succ f ih =>
    intro i j B
    by_cases h1 : i < S.length
    · have hset : {g : ℕ → ℕ | (sampleLoop S g (f+1) i j).1 = B} =
          ⋃ a : ℕ, ({g : ℕ → ℕ | g j = a} ∩
            (if h : i + a + 1 ≤ S.length then
              {g : ℕ → ℕ | insert (S[i + a]'(by omega)) (sampleLoop S g f (i + a + 1) (j + 1)).1 = B}
             else {g : ℕ → ℕ | (sampleLoop S g f (i + a + 1) (j + 1)).1 = B})) := by
        ext g
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
        constructor
        · intro hg
          refine ⟨g j, rfl, ?_⟩
          unfold sampleLoop at hg
          rw [if_pos h1] at hg
          by_cases h : i + g j + 1 ≤ S.length
          · rw [dif_pos h] at hg; rw [dif_pos h]; exact hg
          · rw [dif_neg h] at hg; rw [dif_neg h]; exact hg
        · rintro ⟨a, rfl, hg⟩
          unfold sampleLoop
          rw [if_pos h1]
          by_cases h : i + g j + 1 ≤ S.length
          · rw [dif_pos h]; rw [dif_pos h] at hg; exact hg
          · rw [dif_neg h]; rw [dif_neg h] at hg; exact hg
      rw [hset]
      refine MeasurableSet.iUnion fun a => ?_
      refine MeasurableSet.inter ?_ ?_
      · exact measurableSet_eq_fun (measurable_pi_apply j) measurable_const
      · by_cases h : i + a + 1 ≤ S.length
        · rw [dif_pos h]
          have : {g : ℕ → ℕ | insert (S[i + a]'(by omega)) (sampleLoop S g f (i + a + 1) (j + 1)).1 = B}
              = ⋃ C ∈ B.powerset.filter (fun C => insert (S[i + a]'(by omega)) C = B),
                  {g : ℕ → ℕ | (sampleLoop S g f (i + a + 1) (j + 1)).1 = C} := by
            ext g
            simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
              exists_prop]
            constructor
            · intro hg
              refine ⟨_, ⟨?_, hg⟩, rfl⟩
              rw [← hg]; exact Finset.subset_insert _ _
            · rintro ⟨C, ⟨_, hC⟩, rfl⟩; exact hC
          rw [this]
          exact Finset.measurableSet_biUnion _ fun C _ => ih _ _ _
        · rw [dif_neg h]; exact ih _ _ _
    · have : {g : ℕ → ℕ | (sampleLoop S g (f+1) i j).1 = B} = {g : ℕ → ℕ | (∅ : Finset α) = B} := by
        ext g; simp [sampleLoop, h1]
      rw [this]; exact MeasurableSet.const _

end loop

section key

lemma shift_map (p : ℝ) :
    (geoSeqMeasure p).map (fun (g : ℕ → ℕ) (m : ℕ) => g (m + 1)) = geoSeqMeasure p := by
  unfold geoSeqMeasure
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => geometricMeasure (toUnit p))
    (f := fun m : ℕ => m + 1) (add_left_injective 1)

lemma key (p : ℝ) (E : Set (ℕ → ℕ)) (hE : MeasurableSet E) (a : ℕ) :
    geoSeqMeasure p ({g | g 0 = a} ∩ {g | (fun m => g (m + 1)) ∈ E}) =
      geometricMeasure (toUnit p) {a} * geoSeqMeasure p E := by
  have hind : iIndepFun (fun (i : ℕ) (ω : ℕ → ℕ) => ω i) (geoSeqMeasure p) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => geometricMeasure (toUnit p))
      (X := fun _ (x : ℕ) => x) (fun _ => measurable_id)
  have h1 := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hind
    (S := ({0} : Set ℕ)) (T := Set.Ici 1) (by
      rw [Set.disjoint_left]; intro x hx hx'; simp at hx hx'; omega)
  rw [Indep_iff] at h1
  have hA : MeasurableSet[⨆ i ∈ ({0} : Set ℕ), MeasurableSpace.comap (fun (ω : ℕ → ℕ) => ω i) inferInstance]
      {g : ℕ → ℕ | g 0 = a} := by
    have : MeasurableSet[MeasurableSpace.comap (fun (ω : ℕ → ℕ) => ω 0) inferInstance]
        {g : ℕ → ℕ | g 0 = a} := ⟨{a}, measurableSet_singleton a, rfl⟩
    refine (le_iSup₂ (f := fun i (_ : i ∈ ({0} : Set ℕ)) =>
      MeasurableSpace.comap (fun (ω : ℕ → ℕ) => ω i) inferInstance) 0 rfl) _ this
  have hB : MeasurableSet[⨆ i ∈ Set.Ici 1, MeasurableSpace.comap (fun (ω : ℕ → ℕ) => ω i) inferInstance]
      {g : ℕ → ℕ | (fun m => g (m + 1)) ∈ E} := by
    have hm : @Measurable _ _ (⨆ i ∈ Set.Ici 1, MeasurableSpace.comap (fun (ω : ℕ → ℕ) => ω i) inferInstance)
        inferInstance (fun (g : ℕ → ℕ) (m : ℕ) => g (m + 1)) := by
      rw [@measurable_pi_iff]
      intro m
      exact Measurable.of_comap_le (le_iSup₂ (f := fun i (_ : i ∈ Set.Ici 1) =>
        MeasurableSpace.comap (fun (ω : ℕ → ℕ) => ω i) inferInstance) (m + 1) (by simp))
    exact hm hE
  rw [h1 _ _ hA hB]
  have e1 : geoSeqMeasure p {g | (fun m => g (m + 1)) ∈ E} = geoSeqMeasure p E := by
    have := Measure.map_apply (μ := geoSeqMeasure p)
      (f := fun (g : ℕ → ℕ) (m : ℕ) => g (m + 1)) (by fun_prop) hE
    rw [shift_map] at this
    exact this.symm
  have e2 : geoSeqMeasure p {g | g 0 = a} = geometricMeasure (toUnit p) {a} := by
    have := (measurePreserving_eval_infinitePi (μ := fun _ : ℕ => geometricMeasure (toUnit p)) 0).measure_preimage
      (s := {a}) (measurableSet_singleton a).nullMeasurableSet
    exact this
  rw [e1, e2]

end key

section aux
variable {α : Type*} [DecidableEq α] (S : List α)

lemma loop_empty_of_ge (g : ℕ → ℕ) (f i j : ℕ) (h : S.length ≤ i) :
    (sampleLoop S g f i j).1 = ∅ := by
  cases f with
  | zero => simp [sampleLoop]
  | succ f => have : ¬ i < S.length := by omega
              simp [sampleLoop, this]

lemma idx_eq (hS : S.Nodup) (k : ℕ) (hk : k < S.length) : S.idxOf S[k] = k := by
  have hm : S[k] ∈ S := List.getElem_mem hk
  have hlt : S.idxOf S[k] < S.length := List.idxOf_lt_length_iff.2 hm
  have := List.getElem_idxOf hlt
  exact (hS.getElem_inj_iff).1 this

lemma card_le_of_pos (hS : S.Nodup) (i : ℕ) (A : Finset α)
    (hA : ∀ x ∈ A, ∃ k, ∃ hk : k < S.length, i ≤ k ∧ S[k] = x) : A.card ≤ S.length - i := by
  have : A.card ≤ (Finset.Ico i S.length).card := by
    refine Finset.card_le_card_of_injOn S.idxOf ?_ ?_
    · intro x hx
      obtain ⟨k, hk, h1, h2⟩ := hA x hx
      have := idx_eq S hS k hk
      rw [h2] at this
      simp only [Finset.coe_Ico, Set.mem_Ico]
      omega
    · intro x hx y hy hxy
      obtain ⟨k, hk, h1, h2⟩ := hA x hx
      obtain ⟨k', hk', h1', h2'⟩ := hA y hy
      have e1 := idx_eq S hS k hk
      have e2 := idx_eq S hS k' hk'
      rw [h2] at e1; rw [h2'] at e2
      simp only at hxy
      have : k = k' := by omega
      subst this; rw [← h2, ← h2']
  simpa using this

lemma geo_Ici (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (m : ℕ) :
    geometricMeasure (toUnit p) (Set.Ici m) = ENNReal.ofReal ((1 - p) ^ m) := by
  have hu : ((toUnit p : unitInterval) : ℝ) = p := by
    unfold toUnit; rw [Set.projIcc_of_mem _ ⟨hp0.le, hp1⟩]
  have hne : toUnit p ≠ 0 := by
    intro h; rw [h] at hu; simp at hu; linarith
  rw [geometricMeasure_eq hne, Measure.sum_apply _ measurableSet_Ici]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [hu]
  have hr0 : 0 ≤ 1 - p := by linarith
  have hr1 : 1 - p < 1 := by linarith
  set f : ℕ → ℝ := fun n => if m ≤ n then (1 - p) ^ n * p else 0 with hf
  have hsum : HasSum f ((1 - p) ^ m) := by
    rw [← hasSum_nat_add_iff' m]
    have h0 : ∑ i ∈ Finset.range m, f i = 0 := by
      apply Finset.sum_eq_zero; intro i hi; simp at hi; simp [hf]; omega
    rw [h0, sub_zero]
    have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (((1 - p) ^ m) * p)
    have hp : (1 - (1 - p))⁻¹ = p⁻¹ := by congr 1; ring
    rw [hp] at hg
    have e : (1 - p) ^ m * p * p⁻¹ = (1 - p) ^ m := by field_simp
    rw [e] at hg
    have hfun : (fun n => f (n + m)) = fun i => (1 - p) ^ m * p * (1 - p) ^ i := by
      funext n
      have : f (n + m) = (1 - p) ^ (n + m) * p := by simp only [hf]; rw [if_pos (by omega)]
      rw [this]; ring
    rw [hfun]; exact hg
  have hnn : ∀ n, 0 ≤ f n := by
    intro n; simp only [hf]; split_ifs
    · positivity
    · exact le_refl _
  have hterm : ∀ i : ℕ, ENNReal.ofReal ((1 - p) ^ i * p) * (Measure.dirac i) (Set.Ici m) =
      ENNReal.ofReal (f i) := by
    intro i
    rw [Measure.dirac_apply' _ measurableSet_Ici]
    simp only [hf, Set.indicator, Set.mem_Ici, Pi.one_apply]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable, hsum.tsum_eq]

lemma geo_singleton (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (a : ℕ) :
    geometricMeasure (toUnit p) {a} = ENNReal.ofReal ((1 - p) ^ a * p) := by
  have hu : ((toUnit p : unitInterval) : ℝ) = p := by
    unfold toUnit; rw [Set.projIcc_of_mem _ ⟨hp0.le, hp1⟩]
  have hne : toUnit p ≠ 0 := by
    intro h; rw [h] at hu; simp at hu; linarith
  rw [geometricMeasure_singleton hne, hu]

end aux

section main
variable {α : Type*} [DecidableEq α] (S : List α)

lemma main_loop (hS : S.Nodup) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∀ (f i : ℕ), S.length - i < f → ∀ A : Finset α,
      (∀ x ∈ A, ∃ k, ∃ hk : k < S.length, i ≤ k ∧ S[k] = x) →
      geoSeqMeasure p {g | (sampleLoop S g f i 0).1 = A} =
        ENNReal.ofReal (p ^ A.card * (1 - p) ^ (S.length - i - A.card)) := by
  intro f
  induction f with
  | zero => intro i hf; omega
  | succ f ih =>
    intro i hf A hA
    haveI : IsProbabilityMeasure (geoSeqMeasure p) := by unfold geoSeqMeasure; infer_instance
    by_cases hi : S.length ≤ i
    · have hA0 : A = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨k, hk, h1, _⟩ := hA x hx
        omega
      subst hA0
      have : {g : ℕ → ℕ | (sampleLoop S g (f+1) i 0).1 = ∅} = Set.univ := by
        ext g; simp [loop_empty_of_ge S g _ _ _ hi]
      rw [this]
      have : S.length - i = 0 := by omega
      simp [this]
    · push_neg at hi
      by_cases hA0 : A = ∅
      · subst hA0
        have hset : {g : ℕ → ℕ | (sampleLoop S g (f+1) i 0).1 = ∅} =
            (fun g : ℕ → ℕ => g 0) ⁻¹' (Set.Ici (S.length - i)) := by
          ext g
          simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ici]
          unfold sampleLoop
          rw [if_pos hi]
          by_cases h : i + g 0 + 1 ≤ S.length
          · rw [dif_pos h]
            simp only [Finset.insert_ne_empty, false_iff, not_le]
            omega
          · rw [dif_neg h]
            have : S.length - i ≤ g 0 := by omega
            simp only [this, iff_true]
            exact loop_empty_of_ge S g _ _ _ (by omega)
        rw [hset]
        have := (measurePreserving_eval_infinitePi
          (μ := fun _ : ℕ => geometricMeasure (toUnit p)) 0).measure_preimage
          (s := Set.Ici (S.length - i)) measurableSet_Ici.nullMeasurableSet
        unfold geoSeqMeasure
        rw [this, geo_Ici p hp0 hp1]
        simp
      · -- nonempty case
        have ne : A.Nonempty := Finset.nonempty_iff_ne_empty.2 hA0
        have hpos : ∀ x ∈ A, i ≤ S.idxOf x ∧ ∃ hk : S.idxOf x < S.length, S[S.idxOf x] = x := by
          intro x hx
          obtain ⟨k, hk, h1, h2⟩ := hA x hx
          have e := idx_eq S hS k hk
          rw [h2] at e
          refine ⟨by omega, by omega, ?_⟩
          simp only [e]; exact h2
        obtain ⟨q, x0, hx0A, hx0q, hqle⟩ : ∃ q x0, x0 ∈ A ∧ S.idxOf x0 = q ∧
            ∀ x ∈ A, q ≤ S.idxOf x := by
          have hqmem : (A.image S.idxOf).min' (ne.image _) ∈ A.image S.idxOf := Finset.min'_mem _ _
          obtain ⟨x0, hx0A, hx0q⟩ := Finset.mem_image.1 hqmem
          exact ⟨_, x0, hx0A, hx0q, fun x hx =>
            Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)⟩
        obtain ⟨hiq, hqL, hSq⟩ := hpos x0 hx0A
        have hiq' : i ≤ q := hx0q ▸ hiq
        have hqL' : q < S.length := hx0q ▸ hqL
        have hSq' : S[q]'hqL' = x0 := by cases hx0q; exact hSq
        -- the event
        have hE : MeasurableSet {h : ℕ → ℕ | (sampleLoop S h f (q + 1) 0).1 = A.erase x0} :=
          loop_meas S f (q + 1) 0 _
        have hset : {g : ℕ → ℕ | (sampleLoop S g (f+1) i 0).1 = A} =
            {g : ℕ → ℕ | g 0 = q - i} ∩
              {g : ℕ → ℕ | (fun m => g (m + 1)) ∈
                {h : ℕ → ℕ | (sampleLoop S h f (q + 1) 0).1 = A.erase x0}} := by
          ext g
          simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
          have hsh := loop_shift S g 1 f (q + 1) 0
          rw [Nat.zero_add] at hsh
          rw [← hsh]
          constructor
          · intro hg
            unfold sampleLoop at hg
            rw [if_pos hi] at hg
            by_cases h : i + g 0 + 1 ≤ S.length
            · rw [dif_pos h] at hg
              have hy : S[i + g 0]'(by omega) ∈ A := by rw [← hg]; exact Finset.mem_insert_self _ _
              have hyi : S.idxOf (S[i + g 0]'(by omega)) = i + g 0 := idx_eq S hS _ _
              have hq1 : q ≤ i + g 0 := hyi ▸ hqle _ hy
              have hx0y : x0 = S[i + g 0]'(by omega) := by
                rw [← hg] at hx0A
                rcases Finset.mem_insert.1 hx0A with h1 | h1
                · exact h1
                · exfalso
                  obtain ⟨k, hk, h3, h4⟩ := loop_mem S g _ _ _ _ h1
                  have := idx_eq S hS k hk
                  rw [h4, hx0q] at this
                  omega
              have hqe : q = i + g 0 := by
                have := congrArg S.idxOf hx0y
                rw [hyi, hx0q] at this; exact this
              refine ⟨by omega, ?_⟩
              have hnot : S[i + g 0]'(by omega) ∉ (sampleLoop S g f (i + g 0 + 1) (0 + 1)).1 := by
                intro hm
                obtain ⟨k, hk, h3, h4⟩ := loop_mem S g _ _ _ _ hm
                have := (List.Nodup.getElem_inj_iff hS).1 h4
                omega
              rw [← hg, hx0y, Finset.erase_insert hnot, hqe]
            · rw [dif_neg h] at hg
              exfalso
              have := loop_empty_of_ge S g f (i + g 0 + 1) (0 + 1) (by omega)
              rw [this] at hg
              exact hA0 hg.symm
          · rintro ⟨hg0, hg⟩
            unfold sampleLoop
            rw [if_pos hi]
            have hqe : i + g 0 = q := by omega
            have h : i + g 0 + 1 ≤ S.length := by omega
            rw [dif_pos h]
            have e1 : S[i + g 0]'(by omega) = x0 := by
              rw [← hSq']; congr 1
            rw [e1, hqe]
            show insert x0 (sampleLoop S g f (q + 1) 1).1 = A
            rw [hg]
            exact Finset.insert_erase hx0A
        rw [hset, key p _ hE, geo_singleton p hp0 hp1]
        have hih := ih (q + 1) (by omega) (A.erase x0) (by
          intro x hx
          have hxA := Finset.mem_of_mem_erase hx
          have hxne := Finset.ne_of_mem_erase hx
          obtain ⟨_, hk, hSx⟩ := hpos x hxA
          refine ⟨S.idxOf x, hk, ?_, hSx⟩
          have h1 := hqle x hxA
          have h2 : S.idxOf x ≠ q := by
            intro h; apply hxne; rw [← hSx, ← hSq']; congr 1
          omega)
        rw [hih]
        have hcard : A.card ≤ S.length - q := card_le_of_pos S hS q A (by
          intro x hx
          obtain ⟨_, hk, hSx⟩ := hpos x hx
          exact ⟨S.idxOf x, hk, hqle x hx, hSx⟩)
        have hc : (A.erase x0).card + 1 = A.card := Finset.card_erase_add_one hx0A
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hp' : (1 - p) ^ (q - i) * p * (p ^ (A.erase x0).card * (1 - p) ^ (S.length - (q + 1) - (A.erase x0).card))
            = p ^ A.card * ((1 - p) ^ (q - i) * (1 - p) ^ (S.length - (q + 1) - (A.erase x0).card)) := by
          rw [← hc]; ring
        rw [hp', ← pow_add]
        congr 3
        omega

end main
end AdaptiveDynMIS.Main

open AdaptiveDynMIS.Main

theorem solution {α : Type*} [DecidableEq α] (S : List α) (hS : S.Nodup) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p ≤ 1) :
    (∀ A ⊆ S.toFinset,
      geoSeqMeasure p {g | (bernoulliSample S g).1 = A} =
        ENNReal.ofReal (SpectralSparsify.Sampling.outcomeProb S.toFinset (fun _ => p) A)) ∧
    ∀ g : ℕ → ℕ,
      (bernoulliSample S g).2.1 ≤ (bernoulliSample S g).1.card + 1 ∧
        (bernoulliSample S g).2.2 ≤ (bernoulliSample S g).1.card := by
  refine ⟨?_, ?_⟩
  · intro A hA
    have hpos : ∀ x ∈ A, ∃ k, ∃ hk : k < S.length, 0 ≤ k ∧ S[k] = x := by
      intro x hx
      have := List.mem_toFinset.1 (hA hx)
      obtain ⟨k, hk, h⟩ := List.getElem_of_mem this
      exact ⟨k, hk, Nat.zero_le _, h⟩
    have := main_loop S hS p hp0 hp1 (S.length + 1) 0 (by omega) A hpos
    unfold bernoulliSample
    rw [this]
    congr 1
    unfold SpectralSparsify.Sampling.outcomeProb
    simp only [Finset.prod_const]
    rw [Finset.card_sdiff_of_subset hA, List.toFinset_card_of_nodup hS]
    simp
  · intro g
    obtain ⟨h1, h2⟩ := loop_counts S hS g (S.length + 1) 0 0
    unfold bernoulliSample
    exact ⟨by simpa using h1, h2.le⟩
