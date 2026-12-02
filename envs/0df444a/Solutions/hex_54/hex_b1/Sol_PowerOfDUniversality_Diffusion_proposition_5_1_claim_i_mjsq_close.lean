-- Prove2me | solution 1 for PowerOfDUniversality.Diffusion.proposition_5_1_claim_i_mjsq_close
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:50:37.004855+00:00
-- url     : https://prove2.me/submissions/29ec0191-f75e-444e-a06c-269ef010beff
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_bc.hex_d1.Def_PowerOfDUniversality_Diffusion_HalfinWhitt
import Definitions.hex_2d.hex_89.Def_PowerOfDUniversality_Diffusion_Loss
import Theorems.hex_79.hex_57.Thm_PowerOfDUniversality_Diffusion_proposition_3_1_rule
import Theorems.hex_a4.hex_e3.Thm_PowerOfDUniversality_Diffusion_diffusionProcessRule_regular
import Theorems.hex_46.hex_58.Thm_PowerOfDUniversality_Diffusion_diffusion_limit_coord_bound
import Theorems.hex_72.hex_2d.Thm_PowerOfDUniversality_Diffusion_close_of_ordered_common_limit
import Theorems.hex_6f.hex_62.Thm_PowerOfDUniversality_Diffusion_proposition_5_1_claim_i_mjsq_limit

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion.MjsqCloseD

open PowerOfDUniversality.Diffusion BellWilliams2001.ThresholdPolicy

lemma le_orderedLen_iff (N : ℕ) (b : ℕ∞) (Q : ℕ → ℕ) (hQ : IsOccupancy N b Q)
    (c : ℕ) (hc1 : 1 ≤ c) (hcN : c ≤ N) (i : ℕ) :
    i ≤ orderedLen N Q c ↔ N + 1 ≤ Q i + c := by
  obtain ⟨h0, hanti, _, M, hM⟩ := hQ
  have hbdd : BddAbove {i : ℕ | N + 1 ≤ Q i + c} := by
    refine ⟨M, fun j hj => ?_⟩
    by_contra h
    push Not at h
    have := hM j h.le
    simp only [Set.mem_ofPred_eq] at hj
    omega
  have hne : ({i : ℕ | N + 1 ≤ Q i + c}).Nonempty := ⟨0, by simp [h0]; omega⟩
  constructor
  · intro hi
    have hmem := Nat.sSup_mem hne hbdd
    have := hanti hi
    simp only [Set.mem_ofPred_eq] at hmem
    unfold orderedLen at this
    omega
  · intro hi
    exact le_csSup hbdd hi

lemma orderedLen_le_b (N : ℕ) (b : ℕ∞) (Q : ℕ → ℕ) (hQ : IsOccupancy N b Q)
    (c : ℕ) (hc1 : 1 ≤ c) (hcN : c ≤ N) : ((orderedLen N Q c : ℕ) : ℕ∞) ≤ b := by
  by_contra h
  push Not at h
  have h1 := (le_orderedLen_iff N b Q hQ c hc1 hcN (orderedLen N Q c)).mp le_rfl
  have h2 := hQ.2.2.1 _ h
  omega

lemma arrive_apply (b : ℕ∞) (N : ℕ) (Q : ℕ → ℕ) (c : ℕ) (i : ℕ) :
    arrive b N Q c i = Q i +
      (if ((orderedLen N Q c : ℕ) : ℕ∞) < b ∧ i = orderedLen N Q c + 1 then 1 else 0) := by
  unfold arrive
  by_cases h : ((orderedLen N Q c : ℕ) : ℕ∞) < b
  · rw [if_pos h]
    by_cases hi : i = orderedLen N Q c + 1
    · subst hi; simp [h]
    · rw [Function.update_of_ne hi, if_neg (fun e => hi e.2)]; simp
  · rw [if_neg h, if_neg (fun e => h e.1)]; simp

lemma depart_apply (N : ℕ) (Q : ℕ → ℕ) (k : ℕ) (i : ℕ) :
    depart N Q k i = Q i -
      (if 1 ≤ orderedLen N Q k ∧ i = orderedLen N Q k then 1 else 0) := by
  unfold depart
  by_cases h : 1 ≤ orderedLen N Q k
  · rw [if_pos h]
    by_cases hi : i = orderedLen N Q k
    · subst hi; simp [h]
    · rw [Function.update_of_ne hi, if_neg (fun e => hi e.2)]; simp
  · rw [if_neg h, if_neg (fun e => h e.1)]; simp

lemma occ_arrive (N : ℕ) (b : ℕ∞) (Q : ℕ → ℕ) (hQ : IsOccupancy N b Q)
    (c : ℕ) (hc1 : 1 ≤ c) (hcN : c ≤ N) : IsOccupancy N b (arrive b N Q c) := by
  obtain ⟨I, hI⟩ : ∃ I, orderedLen N Q c = I := ⟨_, rfl⟩
  have hl := le_orderedLen_iff N b Q hQ c hc1 hcN
  have f1 := (hl I).mp (le_of_eq hI.symm)
  have f2 : ¬ N + 1 ≤ Q (I + 1) + c := fun h => by have := (hl (I + 1)).mpr h; omega
  obtain ⟨h0, hanti, hzero, M, hM⟩ := hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [arrive_apply, hI, h0]; simp
  · intro i j hij
    show arrive b N Q c j ≤ arrive b N Q c i
    rw [arrive_apply, arrive_apply, hI]
    have := hanti hij
    by_cases hj : j = I + 1
    · subst hj
      by_cases hi : i = I + 1
      · subst hi; exact le_rfl
      · have : Q I ≤ Q i := hanti (by omega)
        split_ifs <;> omega
    · split_ifs <;> omega
  · intro i hi
    rw [arrive_apply, hI, hzero i hi]
    rw [if_neg]
    rintro ⟨h1, rfl⟩
    have : ((I : ℕ∞) + 1) ≤ b := Order.add_one_le_of_lt h1
    push_cast at hi
    exact absurd (lt_of_le_of_lt this hi) (lt_irrefl _)
  · refine ⟨M + I + 2, fun i hi => ?_⟩
    rw [arrive_apply, hI, hM i (by omega)]
    rw [if_neg (fun e => by omega)]

lemma occ_depart (N : ℕ) (b : ℕ∞) (Q : ℕ → ℕ) (hQ : IsOccupancy N b Q)
    (k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) : IsOccupancy N b (depart N Q k) := by
  obtain ⟨I, hI⟩ : ∃ I, orderedLen N Q k = I := ⟨_, rfl⟩
  have hl := le_orderedLen_iff N b Q hQ k hk1 hkN
  have f1 := (hl I).mp (le_of_eq hI.symm)
  have f2 : ¬ N + 1 ≤ Q (I + 1) + k := fun h => by have := (hl (I + 1)).mpr h; omega
  obtain ⟨h0, hanti, hzero, M, hM⟩ := hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [depart_apply, hI, h0]; split_ifs <;> omega
  · intro i j hij
    show depart N Q k j ≤ depart N Q k i
    rw [depart_apply, depart_apply, hI]
    have := hanti hij
    by_cases hi : i = I
    · subst hi
      by_cases hj : j = i
      · subst hj; exact le_rfl
      · have : Q j ≤ Q (i + 1) := hanti (by omega)
        split_ifs <;> omega
    · split_ifs <;> omega
  · intro i hi
    rw [depart_apply, hzero i hi]
    simp
  · exact ⟨M, fun i hi => by rw [depart_apply, hM i hi]; simp⟩


lemma occ_state (b : ℕ∞) (N : ℕ) (pos : Mark → ℕ) (Q₀ : ℕ → ℕ) (hQ : IsOccupancy N b Q₀)
    (M : ℕ → Mark) (n : ℕ)
    (hM : ∀ r, 1 ≤ r → r ≤ n → ((M r).arrival = true → 1 ≤ pos (M r) ∧ pos (M r) ≤ N) ∧
      ((M r).arrival = false → 1 ≤ (M r).pos ∧ (M r).pos ≤ N)) :
    ∀ j, j ≤ n → IsOccupancy N b (stateAfterRule b N pos Q₀ M j) := by
  intro j
  induction j with
  | zero => intro _; exact hQ
  | succ j ih =>
    intro hj
    have ox := ih (by omega)
    obtain ⟨ha, hd⟩ := hM (j + 1) (by omega) hj
    show IsOccupancy N b (stepRule b N pos (stateAfterRule b N pos Q₀ M j) (M (j + 1)))
    unfold stepRule
    by_cases h : (M (j + 1)).arrival = true
    · rw [if_pos h]; exact occ_arrive N b _ ox _ (ha h).1 (ha h).2
    · rw [if_neg h]
      have h' : (M (j + 1)).arrival = false := by simpa using h
      exact occ_depart N b _ ox _ (hd h').1 (hd h').2

/-- A mark in the support of the mark law. -/
def ValidMark (N : ℕ) (m : Mark) : Prop :=
  (m.arrival = true → m.sample ⊆ Finset.Icc 1 N ∧ m.sample.Nonempty) ∧
  (m.arrival = false → 1 ≤ m.pos ∧ m.pos ≤ N)


lemma jsqd_mem (N : ℕ) (m : Mark) (hm : ValidMark N m) (ha : m.arrival = true) :
    1 ≤ jsqdPosition m ∧ jsqdPosition m ≤ N := by
  obtain ⟨hsub, hne⟩ := hm.1 ha
  have hmem : jsqdPosition m ∈ m.sample := by
    unfold jsqdPosition
    have := Nat.sInf_mem (s := (m.sample : Set ℕ)) (by exact_mod_cast hne)
    exact_mod_cast this
  exact Finset.mem_Icc.mp (hsub hmem)

lemma markLaw_prob (N d : ℕ) (lam : ℝ) (hN : 1 ≤ N) (hdN : d ≤ N) (hlam : 0 ≤ lam) :
    IsProbabilityMeasure (markLaw N d lam) := by
  constructor
  unfold markLaw
  rw [Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.coe_finsetSum,
    Finset.sum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_powersetCard, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : (0 : ℝ) < N.choose d := by exact_mod_cast Nat.choose_pos hdN
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast N,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [show ((N.choose d : ℕ) : ℝ) * (lam / (lam + N) / (N.choose d)) + (N : ℝ) * (1 / (lam + N)) = 1
    by field_simp]
  simp

lemma expMeasure_Iio (ρ : ℝ) : ProbabilityTheory.expMeasure ρ (Set.Iio 0) = 0 := by
  unfold ProbabilityTheory.expMeasure ProbabilityTheory.gammaMeasure
  rw [withDensity_apply _ measurableSet_Iio]
  exact ProbabilityTheory.lintegral_exponentialPDF_of_nonpos le_rfl

lemma markLaw_invalid (N d : ℕ) (lam : ℝ) (hd1 : 1 ≤ d) :
    markLaw N d lam {m | ¬ ValidMark N m} = 0 := by
  have hmeas : MeasurableSet {m : Mark | ¬ ValidMark N m} := MeasurableSpace.measurableSet_top
  unfold markLaw
  rw [Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.coe_finsetSum,
    Finset.sum_apply]
  rw [add_eq_zero]
  constructor
  · apply Finset.sum_eq_zero
    intro S hS
    rw [Measure.smul_apply, Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem]
    · simp
    simp only [Set.mem_ofPred_eq, not_not]
    rw [Finset.mem_powersetCard] at hS
    refine ⟨fun _ => ⟨hS.1, ?_⟩, fun h => absurd h (by simp)⟩
    rw [← Finset.card_pos, hS.2]; omega
  · apply Finset.sum_eq_zero
    intro k hk
    rw [Measure.smul_apply, Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem]
    · simp
    simp only [Set.mem_ofPred_eq, not_not]
    rw [Finset.mem_Icc] at hk
    exact ⟨fun h => absurd h (by simp), fun _ => hk⟩

section Sys

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N d : ℕ} {lam : ℝ} {b : ℕ∞}
  {Q₀ : Ω → ℕ → ℕ} {E : Ω → ℕ → ℝ} {M : Ω → ℕ → Mark}

lemma sys_probs (h : IsJSQdSystem P N d lam b Q₀ E M) :
    IsProbabilityMeasure (ProbabilityTheory.expMeasure (lam + N)) ∧
      IsProbabilityMeasure (markLaw N d lam) := by
  have hN : 1 ≤ N := h.one_le_d.trans h.d_le_N
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  exact ⟨ProbabilityTheory.isProbabilityMeasure_expMeasure (by linarith [h.lam_nonneg]),
    markLaw_prob N d lam hN h.d_le_N h.lam_nonneg⟩

lemma law_EM (h : IsJSQdSystem P N d lam b Q₀ E M) :
    P.map (fun ω => (E ω, M ω)) =
      (Measure.infinitePi fun _ : ℕ => ProbabilityTheory.expMeasure (lam + N)).prod
        (Measure.infinitePi fun _ : ℕ => markLaw N d lam) := by
  obtain ⟨h1, h2⟩ := sys_probs h
  have := h.isProb
  have hm : Measurable (fun ω => (Q₀ ω, E ω, M ω)) :=
    h.meas_init.prodMk (h.meas_clock.prodMk h.meas_marks)
  have : (fun ω => (E ω, M ω)) = Prod.snd ∘ (fun ω => (Q₀ ω, E ω, M ω)) := rfl
  rw [this, ← Measure.map_map measurable_snd hm, h.law, Measure.map_snd_prod]
  have : (P.map Q₀) Set.univ = 1 := by
    rw [Measure.map_apply h.meas_init MeasurableSet.univ, Set.preimage_univ, measure_univ]
  rw [this, one_smul]
lemma ae_valid (h : IsJSQdSystem P N d lam b Q₀ E M) :
    ∀ᵐ ω ∂P, ∀ r, ValidMark N (M ω r) := by
  obtain ⟨h1, h2⟩ := sys_probs h
  have hlaw := law_EM h
  rw [ae_all_iff]
  intro r
  have hm : Measurable (fun ω => (E ω, M ω)) := h.meas_clock.prodMk h.meas_marks
  have hmeasf : Measurable (fun x : (ℕ → ℝ) × (ℕ → Mark) => x.2 r) :=
    (measurable_pi_apply r).comp measurable_snd
  have hset : MeasurableSet {x : (ℕ → ℝ) × (ℕ → Mark) | ¬ ValidMark N (x.2 r)} :=
    hmeasf (MeasurableSpace.measurableSet_top (s := {m : Mark | ¬ ValidMark N m}))
  have : P {ω | ¬ ValidMark N (M ω r)} = 0 := by
    have e1 : {ω | ¬ ValidMark N (M ω r)} =
        (fun ω => (E ω, M ω)) ⁻¹' {x | ¬ ValidMark N (x.2 r)} := rfl
    rw [e1, ← Measure.map_apply hm hset, hlaw]
    have e2 : {x : (ℕ → ℝ) × (ℕ → Mark) | ¬ ValidMark N (x.2 r)} =
        Set.univ ×ˢ {m : ℕ → Mark | ¬ ValidMark N (m r)} := by
      ext x; simp
    rw [e2, Measure.prod_prod]
    have : (Measure.infinitePi fun _ : ℕ => markLaw N d lam)
        {m : ℕ → Mark | ¬ ValidMark N (m r)} = 0 := by
      have e3 : {m : ℕ → Mark | ¬ ValidMark N (m r)} =
          (fun m => m r) ⁻¹' {m | ¬ ValidMark N m} := rfl
      rw [e3, ← Measure.map_apply (measurable_pi_apply r) MeasurableSpace.measurableSet_top,
        Measure.infinitePi_map_eval, markLaw_invalid N d lam h.one_le_d]
    rw [this, mul_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp this] with ω hω
  simpa using hω
end Sys

lemma eventually_n_le (n : ℕ → ℕ) (hn : Tendsto (fun N : ℕ => (n N : ℝ) / Real.sqrt N) atTop (𝓝 0)) :
    ∀ᶠ N in atTop, n N + 1 ≤ N := by
  have h1 : ∀ᶠ N in atTop, (n N : ℝ) / Real.sqrt N < 1 / 2 :=
    hn (Iio_mem_nhds (by norm_num))
  filter_upwards [h1, eventually_ge_atTop 4] with N hN h4
  have hs : 2 ≤ Real.sqrt N := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast h4)
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hlt : (n N : ℝ) < Real.sqrt N / 2 := by
    rw [div_lt_iff₀ (by linarith)] at hN; linarith
  have : (n N : ℝ) + 1 ≤ N := by nlinarith
  exact_mod_cast this


lemma expMeasure_Iic (ρ : ℝ) : ProbabilityTheory.expMeasure ρ (Set.Iic 0) = 0 := by
  refine measure_mono_null (t := Set.Iio 0 ∪ {0}) (fun x hx => ?_) ?_
  · rcases (Set.mem_Iic.mp hx).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr h
  · refine measure_union_null (expMeasure_Iio ρ) ?_
    unfold ProbabilityTheory.expMeasure ProbabilityTheory.gammaMeasure
    exact withDensity_absolutelyContinuous _ _ (Real.volume_singleton)

section Sys2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N d : ℕ} {lam : ℝ} {b : ℕ∞}
  {Q₀ : Ω → ℕ → ℕ} {E : Ω → ℕ → ℝ} {M : Ω → ℕ → Mark}

/-- Almost surely every clock increment is strictly positive. -/
lemma ae_E_pos (h : IsJSQdSystem P N d lam b Q₀ E M) : ∀ᵐ ω ∂P, ∀ r, 0 < E ω r := by
  have hlaw := law_EM h
  obtain ⟨h1, h2⟩ := sys_probs h
  rw [ae_all_iff]
  intro r
  have hm : Measurable (fun ω => (E ω, M ω)) := h.meas_clock.prodMk h.meas_marks
  have hset : MeasurableSet {x : (ℕ → ℝ) × (ℕ → Mark) | x.1 r ≤ 0} :=
    measurableSet_le ((measurable_pi_apply r).comp measurable_fst) measurable_const
  have : P {ω | E ω r ≤ 0} = 0 := by
    have e1 : {ω | E ω r ≤ 0} = (fun ω => (E ω, M ω)) ⁻¹' {x | x.1 r ≤ 0} := rfl
    rw [e1, ← Measure.map_apply hm hset, hlaw]
    have e2 : {x : (ℕ → ℝ) × (ℕ → Mark) | x.1 r ≤ 0} =
        {e : ℕ → ℝ | e r ≤ 0} ×ˢ Set.univ := by
      ext x; simp
    rw [e2, Measure.prod_prod]
    have : (Measure.infinitePi fun _ : ℕ => ProbabilityTheory.expMeasure (lam + N))
        {e : ℕ → ℝ | e r ≤ 0} = 0 := by
      have e3 : {e : ℕ → ℝ | e r ≤ 0} = (fun e => e r) ⁻¹' Set.Iic 0 := rfl
      rw [e3, ← Measure.map_apply (measurable_pi_apply r) measurableSet_Iic,
        Measure.infinitePi_map_eval, expMeasure_Iic]
    rw [this, zero_mul]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp this] with ω hω
  simpa using hω

end Sys2

lemma renewalCount_toNat (X : ℕ → ℝ) (t : ℝ) :
    (renewalCount X t).toNat = sSup {n | X n ≤ t} := by
  unfold renewalCount
  by_cases hb : BddAbove {n | X n ≤ t}
  · have key : (⨆ (n : ℕ) (_ : X n ≤ t), (n : ℕ∞)) = ((sSup {n | X n ≤ t} : ℕ) : ℕ∞) := by
      apply le_antisymm
      · apply iSup₂_le
        intro n hn
        exact_mod_cast le_csSup hb hn
      · rcases Set.eq_empty_or_nonempty {n | X n ≤ t} with he | hne
        · rw [he, csSup_empty]; simp
        · exact le_iSup₂_of_le (sSup {n | X n ≤ t}) (Nat.sSup_mem hne hb) le_rfl
    rw [key, ENat.toNat_natCast]
  · rw [csSup_of_not_bddAbove hb, csSup_empty]
    have : (⨆ (n : ℕ) (_ : X n ≤ t), (n : ℕ∞)) = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro m
      have : ¬ ∀ n, X n ≤ t → n ≤ m := fun h => hb ⟨m, h⟩
      push Not at this
      obtain ⟨n, hn, hmn⟩ := this
      exact le_iSup₂_of_le n hn (by exact_mod_cast hmn.le)
    rw [this]; rfl

lemma partialSum_succ (E : ℕ → ℝ) (n : ℕ) : partialSum E (n + 1) = partialSum E n + E (n + 1) := by
  unfold partialSum
  rw [Finset.sum_Icc_succ_top (by omega)]

lemma partialSum_zero (E : ℕ → ℝ) : partialSum E 0 = 0 := by
  unfold partialSum; simp

lemma partialSum_strictMono (E : ℕ → ℝ) (hE : ∀ r, 0 < E r) : StrictMono (partialSum E) :=
  strictMono_nat_of_lt_succ fun n => by rw [partialSum_succ]; linarith [hE (n + 1)]

/-- With positive increments, at the epoch of the `r`-th event the clock has counted exactly `r`
events. -/
lemma count_at (E : ℕ → ℝ) (hE : ∀ r, 0 < E r) (r : ℕ) :
    (renewalCount (partialSum E) (partialSum E r)).toNat = r := by
  rw [renewalCount_toNat]
  have hs := partialSum_strictMono E hE
  have : {n | partialSum E n ≤ partialSum E r} = Set.Iic r := by
    ext n; simp [hs.le_iff_le]
  rw [this]; exact csSup_Iic

/-- If more than `r` events have occurred by time `s`, then the `(r+1)`-th epoch is at most `s`. -/
lemma le_of_lt_count (X : ℕ → ℝ) (hX : Monotone X) (s : ℝ) (r : ℕ)
    (hr : r < (renewalCount X s).toNat) : X (r + 1) ≤ s := by
  rw [renewalCount_toNat] at hr
  have hne : {n | X n ≤ s}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, csSup_empty] at hr; simp at hr
  have hb : BddAbove {n | X n ≤ s} := by
    by_contra h
    rw [csSup_of_not_bddAbove h, csSup_empty] at hr; simp at hr
  exact (hX (by omega : r + 1 ≤ sSup {n | X n ≤ s})).trans (Nat.sSup_mem hne hb)

/-- A positive overflow count after `m` events comes from an overflow at some event `r + 1 ≤ m`. -/
lemma exists_overflow (b : ℕ∞) (N : ℕ) (pos : Mark → ℕ) (Q₀ : ℕ → ℕ) (M : ℕ → Mark) (m : ℕ)
    (h : 1 ≤ lossAfterRule b N pos Q₀ M m) :
    ∃ r < m, (M (r + 1)).arrival = true ∧
      ¬ (((orderedLen N (stateAfterRule b N pos Q₀ M r) (pos (M (r + 1))) : ℕ) : ℕ∞) < b) := by
  induction m with
  | zero => simp [lossAfterRule] at h
  | succ m ih =>
    by_cases hc : (M (m + 1)).arrival = true ∧
        ¬ (((orderedLen N (stateAfterRule b N pos Q₀ M m) (pos (M (m + 1))) : ℕ) : ℕ∞) < b)
    · exact ⟨m, by omega, hc⟩
    · have h' : 1 ≤ lossAfterRule b N pos Q₀ M m := by
        have := h
        simp only [lossAfterRule, if_neg hc, add_zero] at this
        exact this
      obtain ⟨r, hr, h2⟩ := ih h'
      exact ⟨r, by omega, h2⟩

/-- An overflow at ordered position `n + 1` forces at least `N − n` servers with two or more
tasks. -/
lemma overflow_Q2 (N : ℕ) (b : ℕ∞) (hb : 2 ≤ b) (Q : ℕ → ℕ) (hQ : IsOccupancy N b Q) (n : ℕ)
    (hnN : n + 1 ≤ N) (hov : ¬ (((orderedLen N Q (n + 1) : ℕ) : ℕ∞) < b)) : N ≤ Q 2 + n := by
  push Not at hov
  have h2 : 2 ≤ orderedLen N Q (n + 1) := by
    have : ((2 : ℕ) : ℕ∞) ≤ ((orderedLen N Q (n + 1) : ℕ) : ℕ∞) := hb.trans hov
    exact_mod_cast this
  have := (le_orderedLen_iff N b Q hQ (n + 1) (by omega) hnN 2).mp h2
  omega

lemma c_tendsto (n : ℕ → ℕ) (hn : Tendsto (fun N : ℕ => (n N : ℝ) / Real.sqrt N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ((N : ℝ) - n N) / Real.sqrt N - 1) atTop atTop := by
  have hsq : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have : Tendsto (fun N : ℕ => Real.sqrt N + (-((n N : ℝ) / Real.sqrt N) - 1)) atTop atTop :=
    hsq.atTop_add (hn.neg.sub_const 1)
  refine this.congr (fun N => ?_)
  rw [sub_div, Real.div_sqrt]; ring

/-- Finitely supported states. -/
def FinSupp (Q : ℕ → ℕ) : Prop := ∃ M : ℕ, ∀ i, M ≤ i → Q i = 0

lemma finSupp_update {Q : ℕ → ℕ} (hQ : FinSupp Q) (j v : ℕ) :
    FinSupp (Function.update Q j v) := by
  classical
  obtain ⟨M, hM⟩ := hQ
  refine ⟨max M (j + 1), fun i hi => ?_⟩
  have hij : i ≠ j := by omega
  rw [Function.update_of_ne hij]
  exact hM i (le_of_max_le_left hi)

lemma finSupp_stepRule (b : ℕ∞) (N : ℕ) (pos : Mark → ℕ) {Q : ℕ → ℕ} (hQ : FinSupp Q)
    (m : Mark) : FinSupp (stepRule b N pos Q m) := by
  unfold stepRule arrive depart
  split_ifs
  all_goals first | exact finSupp_update hQ _ _ | exact hQ

lemma finSupp_stateAfterRule (b : ℕ∞) (N : ℕ) (pos : Mark → ℕ) {Q₀ : ℕ → ℕ} (hQ : FinSupp Q₀)
    (M : ℕ → Mark) (k : ℕ) : FinSupp (stateAfterRule b N pos Q₀ M k) := by
  induction k with
  | zero => exact hQ
  | succ k ih => exact finSupp_stepRule b N pos ih _

lemma summable_diffScaled (N : ℕ) {Q : ℕ → ℕ} (hQ : FinSupp Q) : Summable (diffScaled N Q) := by
  obtain ⟨M, hM⟩ := hQ
  apply summable_of_ne_finset_zero (s := Finset.range (max M 2))
  intro i hi
  simp only [Finset.mem_range, not_lt] at hi
  unfold diffScaled
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ 1 := by omega
  simp [h0, h1, hM i (le_of_max_le_left hi)]


lemma tendsto_half : Tendsto (fun j : ℕ => j / 2) atTop atTop :=
  tendsto_atTop_atTop.mpr fun a => ⟨2 * a, fun b hb => by omega⟩

lemma tendsto_two_mul : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
  tendsto_atTop_atTop.mpr fun a => ⟨a, fun b hb => by omega⟩

/-- Losses of MJSQ(n) on `[0, t]` are negligible: an overflow forces `Q̄^M_2 ≥ (N − n)/√N`, which
the common diffusion limit rules out. -/
theorem mjsq_loss_small (β : ℝ) (hβ : 0 < β) (b : ℕ∞) (hb : 2 ≤ b) (k : ℕ)
    (hk : 2 ≤ k) (ν : Measure (Fin k → ℝ)) (hJSQ : JSQDiffusionLimitStatement β b k ν)
    (d : ℕ → ℕ) (lam : ℕ → ℝ) {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (Q₀ : ∀ N, Ω N → ℕ → ℕ) (E : ∀ N, Ω N → ℕ → ℝ)
    (M : ∀ N, Ω N → ℕ → Mark)
    (hseq : IsHWSequence β b k ν (fun N => N) d lam P Q₀ E M) (n : ℕ → ℕ)
    (hn : Tendsto (fun N : ℕ => (n N : ℝ) / Real.sqrt N) atTop (𝓝 0)) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun N => P N {ω | ∃ s ∈ Set.Icc 0 t, 1 ≤ lossAfterRule b N (mjsqPosition (n N))
      (Q₀ N ω) (M N ω) (renewalCount (partialSum (E N ω)) s).toNat}) atTop (𝓝 0) := by
  have hlim := proposition_5_1_claim_i_mjsq_limit β hβ b hb k hk ν hJSQ d lam P Q₀ E M hseq n hn
  set Z := (fun (j : ℕ) (ω : Ω (j / 2)) => if j % 2 = 0 then
        diffusionProcessRule b (j / 2) (mjsqPosition (n (j / 2))) (Q₀ (j / 2) ω) (E (j / 2) ω)
          (M (j / 2) ω)
      else diffusionProcessRule b (j / 2) jsqPosition (Q₀ (j / 2) ω) (E (j / 2) ω)
          (M (j / 2) ω)) with hZ
  have hsysJ : ∀ᶠ j in atTop, IsJSQdSystem (P (j / 2)) (j / 2) (d (j / 2)) (lam (j / 2)) b
      (Q₀ (j / 2)) (E (j / 2)) (M (j / 2)) := tendsto_half.eventually hseq.system
  have hZm : ∀ᶠ j in atTop, AEMeasurable (fun ω (t : ℝ≥0) => Z j ω t) (P (j / 2)) :=
    hsysJ.mono fun j hj => by
      by_cases h : j % 2 = 0
      · simp only [hZ, h, if_true]
        exact (diffusionProcessRule_regular _ _ _ _ _ _ _ _ hj _).1
      · simp only [hZ, h, if_false]
        exact (diffusionProcessRule_regular _ _ _ _ _ _ _ _ hj _).1
  have hZc : ∀ᶠ j in atTop, ∀ᵐ ω ∂(P (j / 2)), IsCadlagL1 (Z j ω) :=
    hsysJ.mono fun j hj => by
      by_cases h : j % 2 = 0
      · simp only [hZ, h, if_true]
        exact (diffusionProcessRule_regular _ _ _ _ _ _ _ _ hj _).2
      · simp only [hZ, h, if_false]
        exact (diffusionProcessRule_regular _ _ _ _ _ _ _ _ hj _).2
  set c : ℕ → ℝ := fun N => ((N : ℝ) - n N) / Real.sqrt N - 1 with hcdef
  have hc' : Tendsto (fun j => c (j / 2)) atTop atTop := (c_tendsto n hn).comp tendsto_half
  have hK3 := diffusion_limit_coord_bound (Ω := fun j => Ω (j / 2)) β k ν (fun j => P (j / 2)) Z
    hlim hZm hZc 2 t ht (fun j => c (j / 2)) hc'
  have hK3' := hK3.comp tendsto_two_mul
  have key : ∀ (j N : ℕ), j / 2 = N → j % 2 = 0 →
      P (j / 2) {ω | ∃ s ∈ Set.Icc 0 t, c (j / 2) ≤ Z j ω s 2} =
      P N {ω | ∃ s ∈ Set.Icc 0 t, c N ≤
        diffusionProcessRule b N (mjsqPosition (n N)) (Q₀ N ω) (E N ω) (M N ω) s 2} := by
    intro j N h hj
    subst h
    simp only [hZ, hj, if_true]
  have hB : Tendsto (fun N => P N {ω | ∃ s ∈ Set.Icc 0 t, c N ≤
      diffusionProcessRule b N (mjsqPosition (n N)) (Q₀ N ω) (E N ω) (M N ω) s 2}) atTop (𝓝 0) :=
    hK3'.congr fun N => key (2 * N) N (by omega) (by omega)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hseq.system, eventually_n_le n hn] with N hsys hnN
  refine measure_mono_ae ?_
  filter_upwards [ae_E_pos hsys, ae_valid hsys] with ω hE hV hS
  obtain ⟨s, ⟨hs0, hst⟩, hloss⟩ := hS
  set m := (renewalCount (partialSum (E N ω)) s).toNat with hm
  obtain ⟨r, hrm, harr, hov⟩ := exists_overflow b N (mjsqPosition (n N)) (Q₀ N ω) (M N ω) m hloss
  have hpos : ∀ j, mjsqPosition (n N) (M N ω j) = n N + 1 := fun _ => rfl
  rw [hpos] at hov
  have hocc := occ_state b N (mjsqPosition (n N)) (Q₀ N ω) (hsys.init_occ ω) (M N ω) r
    (fun j _ _ => ⟨fun _ => by rw [hpos]; omega, fun hd => (hV j).2 hd⟩) r le_rfl
  have hQ2 := overflow_Q2 N b hb _ hocc (n N) hnN hov
  have hmono := (partialSum_strictMono (E N ω) hE).monotone
  set u := partialSum (E N ω) r with hu
  have hu0 : 0 ≤ u := by rw [← partialSum_zero (E N ω)]; exact hmono (Nat.zero_le r)
  have hut : u ≤ t :=
    (hmono (Nat.le_succ r)).trans ((le_of_lt_count _ hmono s r hrm).trans hst)
  refine ⟨u, ⟨hu0, hut⟩, ?_⟩
  have hX : diffusionProcessRule b N (mjsqPosition (n N)) (Q₀ N ω) (E N ω) (M N ω) u 2 =
      (stateAfterRule b N (mjsqPosition (n N)) (Q₀ N ω) (M N ω) r 2 : ℝ) / Real.sqrt N := by
    unfold diffusionProcessRule occupancyProcessRule
    rw [hu, count_at (E N ω) hE r]
    simp [diffScaled]
  show c N ≤ _
  rw [hX]
  have hle : ((N : ℝ) - n N) / Real.sqrt N ≤
      (stateAfterRule b N (mjsqPosition (n N)) (Q₀ N ω) (M N ω) r 2 : ℝ) / Real.sqrt N := by
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have : (N : ℝ) ≤ (stateAfterRule b N (mjsqPosition (n N)) (Q₀ N ω) (M N ω) r 2 : ℝ) + n N := by
      exact_mod_cast hQ2
    linarith
  simp only [hcdef]
  linarith

/-- The scaled tail difference of two finitely supported states whose tails are ordered. -/
lemma tsum_diff_nonneg (N : ℕ) (z y : ℕ → ℕ) (K m : ℕ) (hz : ∀ i, K ≤ i → z i = 0)
    (hy : ∀ i, K ≤ i → y i = 0)
    (hle : ∑ i ∈ Finset.Ico (max m 1) K, y i ≤ ∑ i ∈ Finset.Ico (max m 1) K, z i) :
    0 ≤ ∑' i, (if m ≤ i then diffScaled N z i - diffScaled N y i else 0) := by
  have hterm : ∀ i, (if m ≤ i then diffScaled N z i - diffScaled N y i else 0) =
      if i ∈ Finset.Ico (max m 1) K then ((z i : ℝ) - y i) / Real.sqrt N else 0 := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0
      have : (0 : ℕ) ∉ Finset.Ico (max m 1) K := by simp [Finset.mem_Ico]
      rw [if_neg this]
      split_ifs <;> simp [diffScaled]
    by_cases hmi : m ≤ i
    · by_cases hiK : i < K
      · have : i ∈ Finset.Ico (max m 1) K := Finset.mem_Ico.mpr ⟨by omega, hiK⟩
        rw [if_pos hmi, if_pos this]
        unfold diffScaled
        by_cases hi1 : i = 1
        · subst hi1; simp only [one_ne_zero, if_false, if_true]; ring
        · simp only [hi0, hi1, if_false]; ring
      · have : i ∉ Finset.Ico (max m 1) K := by simp [Finset.mem_Ico]; omega
        rw [if_pos hmi, if_neg this]
        have hzi := hz i (by omega)
        have hyi := hy i (by omega)
        unfold diffScaled
        simp only [hi0, if_false]
        split_ifs with h1
        · subst h1; rw [hzi, hyi]; ring
        · rw [hzi, hyi]; simp
    · have : i ∉ Finset.Ico (max m 1) K := by simp [Finset.mem_Ico]; omega
      rw [if_neg hmi, if_neg this]
  rw [tsum_congr hterm, tsum_eq_sum (s := Finset.Ico (max m 1) K) (fun i hi => if_neg hi),
    Finset.sum_congr rfl (fun i hi => if_pos hi), ← Finset.sum_div, Finset.sum_sub_distrib]
  apply div_nonneg _ (Real.sqrt_nonneg _)
  have : ((∑ i ∈ Finset.Ico (max m 1) K, y i : ℕ) : ℝ) ≤ ((∑ i ∈ Finset.Ico (max m 1) K, z i : ℕ) : ℝ) := by
    exact_mod_cast hle
  push_cast at this
  linarith

theorem mjsq_close (β : ℝ) (hβ : 0 < β) (b : ℕ∞) (hb : 2 ≤ b) (k : ℕ)
    (hk : 2 ≤ k) (ν : Measure (Fin k → ℝ)) (hJSQ : JSQDiffusionLimitStatement β b k ν)
    (d : ℕ → ℕ) (lam : ℕ → ℝ) {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (Q₀ : ∀ N, Ω N → ℕ → ℕ) (E : ∀ N, Ω N → ℕ → ℝ)
    (M : ∀ N, Ω N → ℕ → Mark)
    (hseq : IsHWSequence β b k ν (fun N => N) d lam P Q₀ E M) (n : ℕ → ℕ)
    (hn : Tendsto (fun N : ℕ => (n N : ℝ) / Real.sqrt N) atTop (𝓝 0)) :
    CloseInProb P
      (fun N ω => diffusionProcessRule b N (mjsqPosition (n N)) (Q₀ N ω) (E N ω) (M N ω))
      (fun N ω => diffusionProcessRule b N jsqPosition (Q₀ N ω) (E N ω) (M N ω)) := by
  have hreg := fun (pos : ℕ → Mark → ℕ) => hseq.system.mono fun N h =>
    diffusionProcessRule_regular (P N) N (d N) (lam N) b (Q₀ N) (E N) (M N) h (pos N)
  have hsum : ∀ᶠ N in atTop, ∀ᵐ ω ∂(P N), ∀ s : ℝ,
      Summable (diffusionProcessRule b N (mjsqPosition (n N)) (Q₀ N ω) (E N ω) (M N ω) s) ∧
      Summable (diffusionProcessRule b N jsqPosition (Q₀ N ω) (E N ω) (M N ω) s) := by
    filter_upwards [hseq.system] with N hsys
    refine ae_of_all _ fun ω s => ?_
    have hfin : FinSupp (Q₀ N ω) := (hsys.init_occ ω).2.2.2
    exact ⟨summable_diffScaled N (finSupp_stateAfterRule b N _ hfin (M N ω) _),
      summable_diffScaled N (finSupp_stateAfterRule b N _ hfin (M N ω) _)⟩
  refine close_of_ordered_common_limit β k ν P
    (fun N ω => diffusionProcessRule b N (mjsqPosition (n N)) (Q₀ N ω) (E N ω) (M N ω))
    (fun N ω => diffusionProcessRule b N jsqPosition (Q₀ N ω) (E N ω) (M N ω))
    (proposition_5_1_claim_i_mjsq_limit β hβ b hb k hk ν hJSQ d lam P Q₀ E M hseq n hn)
    (hseq.system.mono fun N h => h.isProb)
    ((hreg fun N => mjsqPosition (n N)).mono fun N h => h.1)
    ((hreg fun _ => jsqPosition).mono fun N h => h.1)
    ((hreg fun N => mjsqPosition (n N)).mono fun N h => h.2)
    ((hreg fun _ => jsqPosition).mono fun N h => h.2) hsum ?_
  intro t ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (mjsq_loss_small β hβ b hb k hk ν hJSQ d lam P Q₀ E M hseq n hn t ht)
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hseq.system, eventually_n_le n hn] with N hsys hnN
  refine measure_mono_ae ?_
  filter_upwards [ae_valid hsys] with ω hV hS
  obtain ⟨s, hs, m, hneg⟩ := hS
  refine ⟨s, hs, ?_⟩
  by_contra hL
  push Not at hL
  have hL0 : lossAfterRule b N (mjsqPosition (n N)) (Q₀ N ω) (M N ω)
      (renewalCount (partialSum (E N ω)) s).toNat = 0 := by omega
  apply absurd hneg
  push Not
  show 0 ≤ ∑' i, (if m ≤ i then
    diffScaled N (stateAfterRule b N (mjsqPosition (n N)) (Q₀ N ω) (M N ω)
      (renewalCount (partialSum (E N ω)) s).toNat) i -
    diffScaled N (stateAfterRule b N jsqPosition (Q₀ N ω) (M N ω)
      (renewalCount (partialSum (E N ω)) s).toNat) i else 0)
  set c := (renewalCount (partialSum (E N ω)) s).toNat with hc
  have hQ := hsys.init_occ ω
  have hMv : ∀ r, 1 ≤ r → r ≤ c →
      ((M N ω r).arrival = true → 1 ≤ jsqPosition (M N ω r) ∧
        jsqPosition (M N ω r) ≤ mjsqPosition (n N) (M N ω r) ∧
        mjsqPosition (n N) (M N ω r) ≤ N) ∧
      ((M N ω r).arrival = false → 1 ≤ (M N ω r).pos ∧ (M N ω r).pos ≤ N) :=
    fun r _ _ => ⟨fun _ => ⟨le_rfl, by simp [jsqPosition, mjsqPosition],
      by simp only [mjsqPosition]; omega⟩, fun hd => (hV r).2 hd⟩
  have oz := occ_state b N (mjsqPosition (n N)) (Q₀ N ω) hQ (M N ω) c
    (fun r h1 h2 => ⟨fun ha => ⟨by simp [mjsqPosition], by simp only [mjsqPosition]; omega⟩,
      (hMv r h1 h2).2⟩) c le_rfl
  have oy := occ_state b N jsqPosition (Q₀ N ω) hQ (M N ω) c
    (fun r h1 h2 => ⟨fun ha => ⟨le_rfl, by simp only [jsqPosition]; omega⟩,
      (hMv r h1 h2).2⟩) c le_rfl
  obtain ⟨Vz, hVz⟩ := oz.2.2.2
  obtain ⟨Vy, hVy⟩ := oy.2.2.2
  have p := proposition_3_1_rule b N jsqPosition (mjsqPosition (n N)) (Q₀ N ω) (Q₀ N ω) hQ hQ
    (M N ω) c hMv (fun _ _ _ _ => le_rfl) (max m 1) (max Vz Vy) (le_max_right _ _)
    (fun i hi => ⟨hVy i (le_of_max_le_right hi), hVz i (le_of_max_le_left hi)⟩)
  rw [hL0] at p
  exact tsum_diff_nonneg N _ _ (max Vz Vy) m (fun i hi => hVz i (le_of_max_le_left hi))
    (fun i hi => hVy i (le_of_max_le_right hi)) (by omega)

end PowerOfDUniversality.Diffusion.MjsqCloseD

open PowerOfDUniversality.Diffusion in
theorem solution (β : ℝ) (hβ : 0 < β) (b : ℕ∞) (hb : 2 ≤ b) (k : ℕ)
    (hk : 2 ≤ k) (ν : Measure (Fin k → ℝ)) (hJSQ : JSQDiffusionLimitStatement β b k ν)
    (d : ℕ → ℕ) (lam : ℕ → ℝ) {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (Q₀ : ∀ N, Ω N → ℕ → ℕ) (E : ∀ N, Ω N → ℕ → ℝ)
    (M : ∀ N, Ω N → ℕ → Mark)
    (hseq : IsHWSequence β b k ν (fun N => N) d lam P Q₀ E M) (n : ℕ → ℕ)
    (hn : Tendsto (fun N : ℕ => (n N : ℝ) / Real.sqrt N) atTop (𝓝 0)) :
    CloseInProb P
      (fun N ω => diffusionProcessRule b N (mjsqPosition (n N)) (Q₀ N ω) (E N ω) (M N ω))
      (fun N ω => diffusionProcessRule b N jsqPosition (Q₀ N ω) (E N ω) (M N ω)) :=
  PowerOfDUniversality.Diffusion.MjsqCloseD.mjsq_close β hβ b hb k hk ν hJSQ d lam P Q₀ E M hseq n hn
