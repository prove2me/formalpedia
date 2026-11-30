-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_learning_guarantee_pointwise_separable_pi_sq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:59:55.116931+00:00
-- url     : https://prove2.me/submissions/58efd2eb-f44b-4a68-8b61-0c8d1e84549a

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
theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1)
    (hc_meas : Measurable c) (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1))
    (m : ℕ) (hm : 0 < m)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (hsep : ∀ k, 1 ≤ k → ∃ H0 : Set (X → ℝ), H0.Countable ∧ H0 ⊆ Hk k ∧
      ∀ h ∈ Hk k, ∃ q : ℕ → (X → ℝ), (∀ n, q n ∈ H0) ∧
        ∀ x, Filter.Tendsto (fun n => q n x) Filter.atTop (nhds (h x)))
    (hSRM : (Fin m → X) → (X → ℝ))
    (hSRM_mem : ∀ S, ∃ k, 1 ≤ k ∧ hSRM S ∈ Hk k)
    (hSRM_min : ∀ S, ∀ k, 1 ≤ k → ∀ h ∈ Hk k,
      EmpiricalError S c (hSRM S) + RademacherComplexity D (Hk (LeastIndex Hk (hSRM S))) m +
          Real.sqrt (Real.log (LeastIndex Hk (hSRM S)) / m) ≤
        EmpiricalError S c h + RademacherComplexity D (Hk k) m + Real.sqrt (Real.log k / m))
    (hHne : (⋃ k ≥ 1, Hk k).Nonempty)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | GeneralizationError D c (hSRM S) ≤
        sInf ((fun h => GeneralizationError D c h +
            2 * RademacherComplexity D (Hk (LeastIndex Hk h)) m +
            Real.sqrt (Real.log (LeastIndex Hk h) / m)) '' (⋃ k ≥ 1, Hk k)) +
        Real.sqrt (2 * Real.log ((Real.pi ^ 2 + 6) / (6 * δ)) / m)}).toReal := by
  classical
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set L := Real.log ((Real.pi ^ 2 + 6) / (6 * δ)) with hL
  have hpi2 : 0 < Real.pi ^ 2 := by positivity
  have hL0 : 0 < L := Real.log_pos (by rw [lt_div_iff₀ (by positivity)]; linarith)
  set ε := Real.sqrt (2 * L / m) with hε
  have hε0 : 0 < ε := Real.sqrt_pos.2 (by positivity)
  have hε2 : ε ^ 2 = 2 * L / m := Real.sq_sqrt (by positivity)
  set a := 6 * δ / (Real.pi ^ 2 + 6) with ha
  have ha0 : 0 < a := by positivity
  have hexpL : Real.exp (-L) = a := by
    rw [hL, Real.exp_neg, Real.exp_log (by positivity)]; rw [ha]; field_simp
  -- uniform events
  set t : ℕ → ℝ := fun k => ε / 2 + Real.sqrt (Real.log k / m) with ht
  set A : ℕ → Set (Fin m → X) := fun k => {S | ∀ h ∈ Hk k, GeneralizationError D c h ≤
      EmpiricalError S c h + RademacherComplexity D (Hk k) m + t k} with hA
  have hAk : ∀ k, 1 ≤ k → MeasurableSet (A k) ∧ μ (A k)ᶜ ≤ ENNReal.ofReal (a / (k : ℝ) ^ 2) := by
    intro k hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hlogk : 0 ≤ Real.log k := Real.log_nonneg hk'
    have htk : 0 ≤ t k := by simp only [ht]; positivity
    set dk := Real.exp (-(2 * m * t k ^ 2)) with hdk
    have hdk0 : 0 < dk := Real.exp_pos _
    have hsq : Real.sqrt (Real.log k / m) ^ 2 = Real.log k / m := Real.sq_sqrt (by positivity)
    have htk2 : m * ε ^ 2 / 2 + 2 * Real.log k ≤ 2 * m * t k ^ 2 := by
      simp only [ht]
      have : 0 ≤ ε * Real.sqrt (Real.log k / m) := by positivity
      have e1 : 2 * m * (ε / 2 + Real.sqrt (Real.log k / m)) ^ 2 =
          m * ε ^ 2 / 2 + 2 * m * ε * Real.sqrt (Real.log k / m) +
            2 * m * (Real.sqrt (Real.log k / m) ^ 2) := by ring
      rw [e1, hsq]
      have e2 : 2 * (m : ℝ) * (Real.log k / m) = 2 * Real.log k := by field_simp
      rw [e2]; nlinarith
    have hdk_le : dk ≤ a / (k : ℝ) ^ 2 := by
      have hkpos : (0 : ℝ) < k := by linarith
      have e3 : a / (k : ℝ) ^ 2 = Real.exp (-(m * ε ^ 2 / 2 + 2 * Real.log k)) := by
        rw [neg_add, Real.exp_add, hε2]
        have : (m : ℝ) * (2 * L / m) / 2 = L := by field_simp
        rw [this, hexpL]
        rw [show -(2 * Real.log k) = Real.log ((k : ℝ) ^ 2)⁻¹ by
          rw [Real.log_inv, Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
        field_simp
      rw [e3, hdk]
      exact Real.exp_le_exp.2 (by linarith)
    have hdk1 : dk < 1 := by
      rw [hdk, Real.exp_lt_one_iff]
      have : 0 < t k := by simp only [ht]; positivity
      have : 0 < 2 * m * t k ^ 2 := by positivity
      linarith
    obtain ⟨H0, hH0c, hH0s, hH0d⟩ := hsep k hk
    by_cases hne : (Hk k).Nonempty
    · have hUD := FoundationsML.ModelSelection.binary_uniform_deviation_pointwise D c hc hc_meas
        (Hk k) hne (hHk k hk) (hHk_meas k hk) H0 hH0c hH0s hH0d m hm dk hdk0 hdk1
      have hsqrt : Real.sqrt (Real.log (1 / dk) / (2 * m)) = t k := by
        rw [hdk, one_div, ← Real.exp_neg, Real.log_exp, neg_neg]
        rw [show 2 * (m : ℝ) * t k ^ 2 / (2 * m) = t k ^ 2 by field_simp]
        exact Real.sqrt_sq htk
      rw [hsqrt] at hUD
      refine ⟨hUD.1, ?_⟩
      exact (compl_le_of_prob μ hUD.1 hUD.2).trans (ENNReal.ofReal_le_ofReal hdk_le)
    · have : A k = Set.univ := by
        ext S; simp only [hA, Set.mem_setOf_eq, Set.mem_univ, iff_true]
        intro h hh; exact absurd ⟨h, hh⟩ hne
      rw [this]; simp
  set Aall := ⋂ k : ℕ, A (k + 1) with hAall
  have hAall_meas : MeasurableSet Aall := MeasurableSet.iInter (fun k => (hAk (k + 1) (by omega)).1)
  have hAall_c : μ Aallᶜ ≤ ENNReal.ofReal (Real.pi ^ 2 / 6 * a) := by
    rw [hAall, Set.compl_iInter]
    refine (measure_iUnion_le _).trans ?_
    have hz := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at hz
    have hsum' : Summable (fun n : ℕ => a * (1 / ((n : ℝ) + 1) ^ 2)) := hz.summable.mul_left a
    calc ∑' k : ℕ, μ (A (k + 1))ᶜ ≤ ∑' k : ℕ, ENNReal.ofReal (a * (1 / ((k : ℝ) + 1) ^ 2)) := by
          apply ENNReal.tsum_le_tsum; intro k
          refine (hAk (k + 1) (by omega)).2.trans (le_of_eq ?_)
          congr 1; push_cast; ring
      _ = ENNReal.ofReal (∑' k : ℕ, a * (1 / ((k : ℝ) + 1) ^ 2)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum').symm
      _ ≤ ENNReal.ofReal (Real.pi ^ 2 / 6 * a) := by
          apply le_of_eq; congr 1
          rw [tsum_mul_left, hz.tsum_eq]; ring
  -- single-hypothesis events
  have hB : ∀ h ∈ (⋃ k ≥ 1, Hk k), MeasurableSet {S : Fin m → X | EmpiricalError S c h ≤
      GeneralizationError D c h + ε / 2} ∧
      μ {S : Fin m → X | EmpiricalError S c h ≤ GeneralizationError D c h + ε / 2}ᶜ ≤
        ENNReal.ofReal a := by
    intro h hh
    simp only [Set.mem_iUnion] at hh
    obtain ⟨k, hk, hhk⟩ := hh
    have hpm := hHk k hk h hhk
    have hmeas := hHk_meas k hk h hhk
    have hnpm : ∀ x, (fun x => -h x) x = 1 ∨ (fun x => -h x) x = -1 := by
      intro x; rcases hpm x with h1 | h1 <;> simp [h1]
    have hUD := FoundationsML.ModelSelection.binary_uniform_deviation_pointwise D c hc hc_meas
      {fun x => -h x} (Set.singleton_nonempty _) (by intro g hg; rw [hg]; exact hnpm)
      (by intro g hg; rw [hg]; exact hmeas.neg) {fun x => -h x} (Set.countable_singleton _)
      le_rfl (by intro g hg; exact ⟨fun _ => g, fun _ => hg, fun x => tendsto_const_nhds⟩)
      m hm a ha0 (by rw [ha, div_lt_one (by positivity)]; linarith)
    have hsqrt : Real.sqrt (Real.log (1 / a) / (2 * m)) = ε / 2 := by
      rw [hε, show 1 / a = (Real.pi ^ 2 + 6) / (6 * δ) by rw [ha]; field_simp, ← hL]
      rw [show (2 * L / m) = 4 * (L / (2 * m)) by field_simp; ring, Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      ring
    rw [hsqrt, rc_singleton] at hUD
    have hset : {S : Fin m → X | ∀ g ∈ ({fun x => -h x} : Set (X → ℝ)),
        GeneralizationError D c g ≤ EmpiricalError S c g + 0 + ε / 2} =
        {S : Fin m → X | EmpiricalError S c h ≤ GeneralizationError D c h + ε / 2} := by
      ext S
      simp only [Set.mem_singleton_iff, forall_eq, Set.mem_setOf_eq]
      rw [genErr_neg D c h hc hpm hc_meas hmeas, empErr_neg hm S c h hc hpm]
      constructor <;> intro H <;> linarith
    rw [hset] at hUD
    exact ⟨hUD.1, compl_le_of_prob μ hUD.1 hUD.2⟩
  -- deterministic step
  set U := ⋃ k ≥ 1, Hk k with hU
  set G : (X → ℝ) → ℝ := fun h => GeneralizationError D c h +
      2 * RademacherComplexity D (Hk (LeastIndex Hk h)) m +
      Real.sqrt (Real.log (LeastIndex Hk h) / m) with hG
  have hmemU : ∀ h ∈ U, 1 ≤ LeastIndex Hk h ∧ h ∈ Hk (LeastIndex Hk h) := by
    intro h hh
    simp only [hU, Set.mem_iUnion] at hh
    obtain ⟨k, hk, hhk⟩ := hh
    exact leastIndex_spec Hk h ⟨k, hk, hhk⟩
  have hdet : ∀ h ∈ U, ∀ S ∈ Aall,
      EmpiricalError S c h ≤ GeneralizationError D c h + ε / 2 →
      GeneralizationError D c (hSRM S) ≤ G h + ε := by
    intro h hh S hS hBS
    obtain ⟨k1, hk1⟩ := leastIndex_spec Hk (hSRM S) (hSRM_mem S)
    obtain ⟨kh1, hkh⟩ := hmemU h hh
    have hA1 : S ∈ A (LeastIndex Hk (hSRM S)) := by
      have := Set.mem_iInter.1 hS (LeastIndex Hk (hSRM S) - 1)
      rwa [Nat.sub_add_cancel k1] at this
    have h1 := hA1 (hSRM S) hk1
    have h2 := hSRM_min S (LeastIndex Hk h) kh1 h hkh
    have h3 : 0 ≤ RademacherComplexity D (Hk (LeastIndex Hk h)) m :=
      rc_nonneg D _ ⟨h, hkh⟩ (hHk _ kh1)
    simp only [ht] at h1
    simp only [hG]
    linarith
  -- the infimum
  have hGnn : ∀ h ∈ U, 0 ≤ G h := by
    intro h hh
    obtain ⟨kh1, hkh⟩ := hmemU h hh
    have h3 : 0 ≤ RademacherComplexity D (Hk (LeastIndex Hk h)) m :=
      rc_nonneg D _ ⟨h, hkh⟩ (hHk _ kh1)
    have : 0 ≤ GeneralizationError D c h := ENNReal.toReal_nonneg
    simp only [hG]; positivity
  have hbdd : BddBelow (G '' U) := ⟨0, by rintro y ⟨h, hh, rfl⟩; exact hGnn h hh⟩
  set I := sInf (G '' U) with hI
  set Good := {S : Fin m → X | GeneralizationError D c (hSRM S) ≤ I + ε} with hGood
  set Dn : ℕ → Set (Fin m → X) := fun n =>
    {S | I + 1 / ((n : ℝ) + 1) + ε < GeneralizationError D c (hSRM S)} with hDn
  have hDmono : Monotone Dn := by
    intro n1 n2 hn S hS
    simp only [hDn, Set.mem_setOf_eq] at hS ⊢
    have : 1 / ((n2 : ℝ) + 1) ≤ 1 / ((n1 : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (n1 : ℝ) ≤ n2 := by exact_mod_cast hn
      linarith
    linarith
  have hDle : ∀ n, μ (Dn n) ≤ ENNReal.ofReal δ := by
    intro n
    have hlt : I < I + 1 / ((n : ℝ) + 1) := by
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨y, ⟨h, hh, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (hHne.image G) hlt
    obtain ⟨hBm, hBc⟩ := hB h hh
    have hsub : Dn n ⊆ Aallᶜ ∪ {S : Fin m → X | EmpiricalError S c h ≤
        GeneralizationError D c h + ε / 2}ᶜ := by
      intro S hS
      by_contra hcon
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hcon
      have := hdet h hh S hcon.1 hcon.2
      simp only [hDn, Set.mem_setOf_eq] at hS
      linarith
    calc μ (Dn n) ≤ μ Aallᶜ + μ {S : Fin m → X | EmpiricalError S c h ≤
          GeneralizationError D c h + ε / 2}ᶜ := (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (Real.pi ^ 2 / 6 * a) + ENNReal.ofReal a := add_le_add hAall_c hBc
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; rw [ha]; field_simp
  have hGoodc : Goodᶜ ⊆ ⋃ n, Dn n := by
    intro S hS
    simp only [hGood, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hS
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < GeneralizationError D c (hSRM S) - (I + ε)
      by linarith)
    exact Set.mem_iUnion.2 ⟨n, by simp only [hDn, Set.mem_setOf_eq]; linarith⟩
  have hGoodc_le : μ Goodᶜ ≤ ENNReal.ofReal δ := by
    refine (measure_mono hGoodc).trans ?_
    rw [hDmono.measure_iUnion]
    exact iSup_le hDle
  have huniv : (1 : ENNReal) ≤ μ Good + ENNReal.ofReal δ := by
    calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
      _ = μ (Good ∪ Goodᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ Good + μ Goodᶜ := measure_union_le _ _
      _ ≤ μ Good + ENNReal.ofReal δ := add_le_add le_rfl hGoodc_le
  have hfin : μ Good ≠ ⊤ := measure_ne_top _ _
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩) huniv
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le,
    ENNReal.toReal_one] at this
  have hgoal : (1 - δ) ≤ (μ Good).toReal := by linarith
  exact hgoal
