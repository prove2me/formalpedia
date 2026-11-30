-- Prove2me | solution 1 for FoundationsML.ModelSelection.cv_vs_srm_selected_index_pi_sq_div_three
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:46:05.304221+00:00
-- url     : https://prove2.me/submissions/76bb079b-4378-4b97-819c-ce1ce089e955

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex
import Theorems.hex_e4.hex_48.Thm_FoundationsML_ModelSelection_binary_uniform_deviation_pointwise

open MeasureTheory

namespace FoundationsML.ModelSelection.SRMAux
open FoundationsML.ModelSelection

lemma compl_le_of_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {s : Set Ω} (hs : MeasurableSet s) {d : ℝ} (h : 1 - d ≤ (μ s).toReal) :
    μ sᶜ ≤ ENNReal.ofReal d := by
  rw [prob_compl_eq_one_sub hs]
  rw [← ENNReal.ofReal_toReal (a := 1 - μ s) (by simp)]
  apply ENNReal.ofReal_le_ofReal
  rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one]; linarith

lemma sum_sign_eq_zero {m : ℕ} (i : Fin m) :
    ∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) = 0 := by
  have hinv : Function.Involutive (fun σ : Fin m → Bool => fun j => !σ j) := by
    intro σ; funext j; simp
  have h := Fintype.sum_equiv (hinv.toPerm _) (fun σ : Fin m → Bool => (if σ i then (1 : ℝ) else -1))
    (fun σ => -(if σ i then (1 : ℝ) else -1)) (by
      intro σ; simp only [Function.Involutive.coe_toPerm]
      rcases Bool.eq_false_or_eq_true (σ i) with h | h <;> simp [h])
  rw [Finset.sum_neg_distrib] at h
  linarith

lemma sum_lin_eq_zero {X : Type*} {m : ℕ} (S : Fin m → X) (g : X → ℝ) :
    ∑ σ : Fin m → Bool, (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i) = 0 := by
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_sign_eq_zero, zero_mul, Finset.sum_const_zero, mul_zero]

lemma erc_nonneg {X : Type*} {m : ℕ} (H : Set (X → ℝ)) (hne : H.Nonempty)
    (hH : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1) (S : Fin m → X) :
    0 ≤ EmpiricalRademacherComplexity H S := by
  unfold EmpiricalRademacherComplexity
  obtain ⟨h0, hh0⟩ := hne
  apply mul_nonneg (by positivity)
  rw [← sum_lin_eq_zero S h0]
  apply Finset.sum_le_sum; intro σ _
  refine le_csSup ?_ (Set.mem_image_of_mem _ hh0)
  refine ⟨∑ i : Fin m, (1 / (m : ℝ)), ?_⟩
  rintro y ⟨p, hp, rfl⟩
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  have : 0 ≤ 1 / (m : ℝ) := by positivity
  rcases hH p hp (S i) with h | h <;> split_ifs <;> rw [h] <;> nlinarith

lemma rc_nonneg {X : Type*} [MeasurableSpace X] (D : Measure X) {m : ℕ} (H : Set (X → ℝ))
    (hne : H.Nonempty) (hH : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1) :
    0 ≤ RademacherComplexity D H m :=
  integral_nonneg (fun S => erc_nonneg H hne hH S)

lemma rc_singleton {X : Type*} [MeasurableSpace X] (D : Measure X) {m : ℕ} (g : X → ℝ) :
    RademacherComplexity D {g} m = 0 := by
  unfold RademacherComplexity EmpiricalRademacherComplexity
  simp only [Set.image_singleton, csSup_singleton]
  simp_rw [sum_lin_eq_zero, mul_zero, integral_zero]

lemma basel_le_two : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) ∧
    ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 ≤ 2 := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h
  refine ⟨h.summable, ?_⟩
  rw [h.tsum_eq]
  have := Real.pi_lt_d2
  have h0 := Real.pi_pos
  nlinarith

lemma leastIndex_spec {X Y : Type*} (Hk : ℕ → Set (X → Y)) (h : X → Y)
    (hh : ∃ k, 1 ≤ k ∧ h ∈ Hk k) : 1 ≤ LeastIndex Hk h ∧ h ∈ Hk (LeastIndex Hk h) :=
  Nat.sInf_mem (s := {k : ℕ | 1 ≤ k ∧ h ∈ Hk k}) hh

lemma leastIndex_le {X Y : Type*} (Hk : ℕ → Set (X → Y)) (h : X → Y) (k : ℕ)
    (hk : 1 ≤ k) (hh : h ∈ Hk k) : LeastIndex Hk h ≤ k :=
  Nat.sInf_le ⟨hk, hh⟩

lemma genErr_neg {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hh : ∀ x, h x = 1 ∨ h x = -1)
    (hcm : Measurable c) (hhm : Measurable h) :
    GeneralizationError D c (fun x => -h x) = 1 - GeneralizationError D c h := by
  unfold GeneralizationError
  have hs : {x | -h x ≠ c x} = {x | h x ≠ c x}ᶜ := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_not]
    rcases hc x with h1 | h1 <;> rcases hh x with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have hms : MeasurableSet {x | h x ≠ c x} := (measurableSet_eq_fun hhm hcm).compl
  rw [hs, prob_compl_eq_one_sub hms,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

lemma empErr_neg {X : Type*} {m : ℕ} (hm : 0 < m) (S : Fin m → X)
    (c h : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hh : ∀ x, h x = 1 ∨ h x = -1) :
    EmpiricalError S c (fun x => -h x) = 1 - EmpiricalError S c h := by
  classical
  unfold EmpiricalError
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hfilt : Finset.univ.filter (fun i : Fin m => -h (S i) ≠ c (S i)) =
      Finset.univ.filter (fun i : Fin m => ¬ (h (S i) ≠ c (S i))) := by
    apply Finset.filter_congr; intro i _
    rcases hc (S i) with h1 | h1 <;> rcases hh (S i) with h2 | h2 <;> rw [h1, h2] <;> norm_num
  rw [hfilt]
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin m => h (S i) ≠ c (S i))
  simp only [Finset.card_univ, Fintype.card_fin] at this
  have h2 : ((Finset.univ.filter (fun i : Fin m => ¬ (h (S i) ≠ c (S i)))).card : ℝ) =
      m - ((Finset.univ.filter (fun i : Fin m => h (S i) ≠ c (S i))).card : ℝ) := by
    have h3 := congrArg (fun n : ℕ => (n : ℝ)) this
    push_cast at h3; linarith
  rw [h2]; field_simp

end FoundationsML.ModelSelection.SRMAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.SRMAux in
theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (m m1 m2 : ℕ) (hm : 0 < m) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hm1 : (m1 : ℝ) = (1 - α) * m) (hm2 : (m2 : ℝ) = α * m)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1))
    (hCV : (Fin m1 → X) → (Fin m2 → X) → (X → ℝ))
    (hSRM1 : (Fin m1 → X) → (X → ℝ))
    (hERMk : (Fin m1 → X) → ℕ → (X → ℝ))
    (hERMk_mem : ∀ S1 k, 1 ≤ k → hERMk S1 k ∈ Hk k)
    (hERMk_min : ∀ S1 k, 1 ≤ k → ∀ h ∈ Hk k,
      EmpiricalError S1 c (hERMk S1 k) ≤ EmpiricalError S1 c h)
    (kCV : (Fin m1 → X) → (Fin m2 → X) → ℕ)
    (hkCV : ∀ S1 S2, 1 ≤ kCV S1 S2 ∧ hCV S1 S2 = hERMk S1 (kCV S1 S2))
    (hCV_min : ∀ S1 S2, ∀ k, 1 ≤ k →
      EmpiricalError S2 c (hCV S1 S2) ≤ EmpiricalError S2 c (hERMk S1 k))
    (hSRM1_mem : ∀ S1, ∃ k, 1 ≤ k ∧ hSRM1 S1 ∈ Hk k)
    (hSRM1_eq : ∀ S1, hSRM1 S1 = hERMk S1 (LeastIndex Hk (hSRM1 S1)))
    (hSRM1_min : ∀ S1, ∀ k, 1 ≤ k → ∀ h ∈ Hk k,
      EmpiricalError S1 c (hSRM1 S1) +
          RademacherComplexity D (Hk (LeastIndex Hk (hSRM1 S1))) m1 +
          Real.sqrt (Real.log (LeastIndex Hk (hSRM1 S1)) / m1) ≤
        EmpiricalError S1 c h + RademacherComplexity D (Hk k) m1 + Real.sqrt (Real.log k / m1))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))
      {p : (Fin m1 → X) × (Fin m2 → X) |
        GeneralizationError D c (hCV p.1 p.2) - GeneralizationError D c (hSRM1 p.1) ≤
          2 * Real.sqrt (Real.log
              (max (kCV p.1 p.2) (LeastIndex Hk (hSRM1 p.1))) / (α * m)) +
          2 * Real.sqrt (Real.log (Real.pi ^ 2 / (3 * δ)) / (2 * α * m))}).toReal := by
  classical
  set μ1 := Measure.pi (fun _ : Fin m1 => D) with hμ1
  set μ2 := Measure.pi (fun _ : Fin m2 => D) with hμ2
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm2pos : (0 : ℝ) < m2 := by rw [hm2]; positivity
  have hm2N : 0 < m2 := by exact_mod_cast hm2pos
  set L := Real.log (Real.pi ^ 2 / (3 * δ)) with hL
  have hpi9 : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hL0 : 0 < L := Real.log_pos (by rw [lt_div_iff₀ (by positivity)]; nlinarith)
  set e : ℕ → ℝ := fun k => Real.sqrt (Real.log k / (α * m)) + Real.sqrt (L / (2 * α * m)) with he
  have he_mono : ∀ k k', 1 ≤ k → k ≤ k' → e k ≤ e k' := by
    intro k k' hk hkk
    simp only [he]
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have : Real.log k ≤ Real.log k' := Real.log_le_log (by linarith) (by exact_mod_cast hkk)
    have : Real.log k / (α * m) ≤ Real.log k' / (α * m) :=
      div_le_div_of_nonneg_right this (by positivity)
    linarith [Real.sqrt_le_sqrt this]
  -- per-S1 good events
  set G : (Fin m1 → X) → Set (Fin m2 → X) := fun S1 => ⋂ k : ℕ,
    ({S2 | GeneralizationError D c (hERMk S1 (k+1)) ≤ EmpiricalError S2 c (hERMk S1 (k+1)) + e (k+1)} ∩
     {S2 | EmpiricalError S2 c (hERMk S1 (k+1)) ≤ GeneralizationError D c (hERMk S1 (k+1)) + e (k+1)})
    with hGdef
  have hGk : ∀ (S1 : Fin m1 → X) (k : ℕ), 1 ≤ k →
      μ2 ({S2 | GeneralizationError D c (hERMk S1 k) ≤ EmpiricalError S2 c (hERMk S1 k) + e k} ∩
        {S2 | EmpiricalError S2 c (hERMk S1 k) ≤ GeneralizationError D c (hERMk S1 k) + e k})ᶜ ≤
      ENNReal.ofReal (δ * (6 / Real.pi ^ 2) * (1 / (k:ℝ) ^ 2)) := by
    intro S1 k hk
    set h := hERMk S1 k with hh
    have hmem := hERMk_mem S1 k hk
    have hpm := hHk k hk h hmem
    have hmeas := hHk_meas k hk h hmem
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    set d := 3 * δ / (Real.pi ^ 2 * (k:ℝ) ^ 2) with hd
    have hd0 : 0 < d := by positivity
    have hd1 : d < 1 := by
      have hk2 : (1:ℝ) ≤ (k:ℝ) ^ 2 := by nlinarith
      rw [hd, div_lt_one (by positivity)]; nlinarith
    have hsq : Real.sqrt (Real.log (1 / d) / (2 * m2)) ≤ e k := by
      have hlog : Real.log (1 / d) = L + 2 * Real.log k := by
        have h1d : 1 / d = (Real.pi ^ 2 / (3 * δ)) * (k:ℝ) ^ 2 := by
          rw [hd]; field_simp
        rw [h1d, Real.log_mul (by positivity) (by positivity), Real.log_pow]
        simp only [hL]; push_cast; ring
      rw [hlog, hm2]
      simp only [he]
      rw [Real.sqrt_le_iff]
      have hlk : 0 ≤ Real.log k := Real.log_nonneg hk'
      refine ⟨by positivity, ?_⟩
      have h1 := Real.sq_sqrt (show 0 ≤ Real.log k / (α * m) by positivity)
      have h2 := Real.sq_sqrt (show 0 ≤ L / (2 * α * m) by positivity)
      have h3 : 0 ≤ Real.sqrt (Real.log k / (α * m)) * Real.sqrt (L / (2 * α * m)) := by positivity
      have e1 : (L + 2 * Real.log k) / (2 * (α * m)) = Real.log k / (α * m) + L / (2 * α * m) := by
        field_simp; ring
      rw [e1]; nlinarith
    -- upper deviation via {h}
    have hU1 := FoundationsML.ModelSelection.binary_uniform_deviation_pointwise D c hc hc_meas
      {h} (Set.singleton_nonempty _) (by intro g hg; rw [hg]; exact hpm)
      (by intro g hg; rw [hg]; exact hmeas) {h} (Set.countable_singleton _) le_rfl
      (by intro g hg; exact ⟨fun _ => g, fun _ => hg, fun x => tendsto_const_nhds⟩) m2 hm2N d hd0 hd1
    rw [rc_singleton] at hU1
    simp only [Set.mem_singleton_iff, forall_eq] at hU1
    -- lower deviation via {-h}
    have hnpm : ∀ x, (fun x => -h x) x = 1 ∨ (fun x => -h x) x = -1 := by
      intro x; rcases hpm x with h1 | h1 <;> simp [h1]
    have hU2 := FoundationsML.ModelSelection.binary_uniform_deviation_pointwise D c hc hc_meas
      {fun x => -h x} (Set.singleton_nonempty _) (by intro g hg; rw [hg]; exact hnpm)
      (by intro g hg; rw [hg]; exact hmeas.neg) {fun x => -h x} (Set.countable_singleton _) le_rfl
      (by intro g hg; exact ⟨fun _ => g, fun _ => hg, fun x => tendsto_const_nhds⟩) m2 hm2N d hd0 hd1
    rw [rc_singleton] at hU2
    simp only [Set.mem_singleton_iff, forall_eq] at hU2
    have hc1 := compl_le_of_prob μ2 hU1.1 hU1.2
    have hc2 := compl_le_of_prob μ2 hU2.1 hU2.2
    have hsub : ({S2 | GeneralizationError D c h ≤ EmpiricalError S2 c h + e k} ∩
        {S2 | EmpiricalError S2 c h ≤ GeneralizationError D c h + e k})ᶜ ⊆
        {S2 : Fin m2 → X | GeneralizationError D c h ≤ EmpiricalError S2 c h + 0 +
          Real.sqrt (Real.log (1 / d) / (2 * m2))}ᶜ ∪
        {S2 : Fin m2 → X | GeneralizationError D c (fun x => -h x) ≤
          EmpiricalError S2 c (fun x => -h x) + 0 + Real.sqrt (Real.log (1 / d) / (2 * m2))}ᶜ := by
      intro S2 hS
      by_contra hcon
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_setOf_eq, not_or, not_not] at hcon
      apply hS
      rw [genErr_neg D c h hc hpm hc_meas hmeas, empErr_neg hm2N S2 c h hc hpm] at hcon
      exact ⟨by simp only [Set.mem_setOf_eq]; linarith [hcon.1],
        by simp only [Set.mem_setOf_eq]; linarith [hcon.2]⟩
    calc _ ≤ _ := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal d + ENNReal.ofReal d := add_le_add hc1 hc2
      _ = ENNReal.ofReal (δ * (6 / Real.pi ^ 2) * (1 / (k:ℝ) ^ 2)) := by
          rw [← ENNReal.ofReal_add hd0.le hd0.le]; congr 1; rw [hd]; field_simp; ring
  have hGc : ∀ S1, μ2 (G S1)ᶜ ≤ ENNReal.ofReal δ := by
    intro S1
    rw [hGdef]; simp only; rw [Set.compl_iInter]
    refine (measure_iUnion_le _).trans ?_
    have hz := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at hz
    have hsum' : Summable (fun n : ℕ => δ * (6 / Real.pi ^ 2) * (1 / ((n : ℝ) + 1) ^ 2)) :=
      hz.summable.mul_left _
    calc ∑' k : ℕ, μ2 _ ≤ ∑' k : ℕ, ENNReal.ofReal (δ * (6 / Real.pi ^ 2) * (1 / ((k : ℝ) + 1) ^ 2)) := by
          apply ENNReal.tsum_le_tsum; intro k
          refine (hGk S1 (k + 1) (by omega)).trans (le_of_eq ?_)
          congr 1; push_cast; ring
      _ = ENNReal.ofReal (∑' k : ℕ, δ * (6 / Real.pi ^ 2) * (1 / ((k : ℝ) + 1) ^ 2)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum').symm
      _ ≤ ENNReal.ofReal δ := by
          apply le_of_eq; congr 1
          rw [tsum_mul_left, hz.tsum_eq]; field_simp
  -- deterministic step
  set E := {p : (Fin m1 → X) × (Fin m2 → X) |
        GeneralizationError D c (hCV p.1 p.2) - GeneralizationError D c (hSRM1 p.1) ≤
          2 * Real.sqrt (Real.log
              (max (kCV p.1 p.2) (LeastIndex Hk (hSRM1 p.1))) / (α * m)) +
          2 * Real.sqrt (Real.log (Real.pi ^ 2 / (3 * δ)) / (2 * α * m))} with hE
  have hsec : ∀ S1, G S1 ⊆ Prod.mk S1 ⁻¹' E := by
    intro S1 S2 hS2
    simp only [Set.mem_preimage, hE, Set.mem_setOf_eq]
    obtain ⟨hk1, hcveq⟩ := hkCV S1 S2
    obtain ⟨ks1, -⟩ := leastIndex_spec Hk (hSRM1 S1) (hSRM1_mem S1)
    set kc := kCV S1 S2
    set ks := LeastIndex Hk (hSRM1 S1)
    have hGmem : ∀ k, 1 ≤ k →
        GeneralizationError D c (hERMk S1 k) ≤ EmpiricalError S2 c (hERMk S1 k) + e k ∧
        EmpiricalError S2 c (hERMk S1 k) ≤ GeneralizationError D c (hERMk S1 k) + e k := by
      intro k hk
      have := Set.mem_iInter.1 hS2 (k - 1)
      rw [Nat.sub_add_cancel hk] at this
      exact this
    have a1 := (hGmem kc hk1).1
    have a2 := (hGmem ks ks1).2
    have a3 := hCV_min S1 S2 ks ks1
    rw [hcveq] at a3
    have hsr : hSRM1 S1 = hERMk S1 ks := hSRM1_eq S1
    have e1 := he_mono kc (max kc ks) hk1 (le_max_left _ _)
    have e2 := he_mono ks (max kc ks) ks1 (le_max_right _ _)
    rw [hcveq, hsr]
    have hmaxc : ((max kc ks : ℕ) : ℝ) = max (kc : ℝ) (ks : ℝ) := by push_cast; rfl
    have : e (max kc ks) = Real.sqrt (Real.log (max (kc:ℝ) (ks:ℝ)) / (α * m)) +
        Real.sqrt (Real.log (Real.pi ^ 2 / (3 * δ)) / (2 * α * m)) := by simp only [he, hmaxc, hL]
    rw [this] at e1 e2
    linarith
  -- outer-measure Fubini
  have hE_ge : ENNReal.ofReal (1 - δ) ≤ (μ1.prod μ2) E := by
    rw [← measure_toMeasurable E, Measure.prod_apply (measurableSet_toMeasurable _ _)]
    calc ENNReal.ofReal (1 - δ) = ∫⁻ _S1, ENNReal.ofReal (1 - δ) ∂μ1 := by simp
      _ ≤ ∫⁻ S1, μ2 (Prod.mk S1 ⁻¹' toMeasurable (μ1.prod μ2) E) ∂μ1 := by
        apply lintegral_mono; intro S1
        have hsub : G S1 ⊆ Prod.mk S1 ⁻¹' toMeasurable (μ1.prod μ2) E :=
          (hsec S1).trans (Set.preimage_mono (subset_toMeasurable _ _))
        refine le_trans ?_ (measure_mono hsub)
        have h1 : (1 : ENNReal) ≤ μ2 (G S1) + μ2 (G S1)ᶜ := by
          calc (1 : ENNReal) = μ2 Set.univ := measure_univ.symm
            _ = μ2 (G S1 ∪ (G S1)ᶜ) := by rw [Set.union_compl_self]
            _ ≤ _ := measure_union_le _ _
        have h2 := h1.trans (add_le_add le_rfl (hGc S1))
        rw [ENNReal.ofReal_sub _ hδ.le, ENNReal.ofReal_one]
        exact tsub_le_iff_right.2 h2
  have hfin : (μ1.prod μ2) E ≠ ⊤ := measure_ne_top _ _
  have := ENNReal.toReal_mono hfin hE_ge
  rwa [ENNReal.toReal_ofReal (by linarith)] at this
