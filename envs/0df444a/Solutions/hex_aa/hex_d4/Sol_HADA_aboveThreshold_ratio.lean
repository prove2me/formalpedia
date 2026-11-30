-- Prove2me | solution 1 for HADA.aboveThreshold_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:24:27.355356+00:00
-- url     : https://prove2.me/submissions/78ce37a9-8d48-46cb-9e4f-dbe7ba9f8161

import Definitions.hex_bd.hex_8a.Def_HADA_Defs
set_option autoImplicit false
open MeasureTheory
namespace HADA
theorem vecMeas_isProb (M : ℕ) (σ : ℝ) : IsProbabilityMeasure (vecMeas M σ) := by
  unfold vecMeas; infer_instance
theorem noiseMeas_isProb (C : Type) [Fintype C] (M : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (noiseMeas C M σ) := by
  have := vecMeas_isProb M σ
  unfold noiseMeas; infer_instance
theorem seed_measurableSet (C : Type) [Fintype C] (M : ℕ) (A : Set (C → Fin M → ℤ)) :
    MeasurableSet A := MeasurableSet.of_discrete
theorem seed_measurable (C : Type) [Fintype C] (M : ℕ) {β : Type} [MeasurableSpace β]
    (f : (C → Fin M → ℤ) → β) : Measurable f := Measurable.of_discrete
theorem noise_ratio_of_shift {α : Type} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) (A B : Set α) (φ : α → α) (hφ : Function.Injective φ)
    (hAB : ∀ x ∈ A, φ x ∈ B) (c : ENNReal) (hc : ∀ x ∈ A, μ {x} ≤ c * μ {φ x}) :
    μ A ≤ c * μ B := by
  rw [← Measure.tsum_indicator_apply_singleton μ A (Set.to_countable A).measurableSet,
    ← Measure.tsum_indicator_apply_singleton μ B (Set.to_countable B).measurableSet,
    ← ENNReal.tsum_mul_left]
  calc ∑' x, A.indicator (fun x => μ {x}) x
      ≤ ∑' x, c * B.indicator (fun x => μ {x}) (φ x) := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ A
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hAB x hx)]; exact hc x hx
        · rw [Set.indicator_of_notMem hx]; exact bot_le
    _ ≤ ∑' y, c * B.indicator (fun x => μ {x}) y :=
        ENNReal.tsum_comp_le_tsum_of_injective hφ (fun y => c * B.indicator (fun x => μ {x}) y)
theorem dlap_shift (σ : ℝ) (hσ : 1 ≤ σ) (z a : ℤ) :
    dlap σ z ≤ ENNReal.ofReal (Real.exp (|(a : ℝ)| / σ)) * dlap σ (z + a) := by
  unfold dlap
  rw [PMF.normalize_apply, PMF.normalize_apply, ← mul_assoc]
  gcongr
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  unfold dlapR
  rw [max_eq_left hσ, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hσ0 : 0 < σ := by linarith
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hσ0.le
  push_cast
  linarith [abs_add_le (z:ℝ) a]
theorem vecMeas_singleton (M : ℕ) (σ : ℝ) (η : Fin M → ℤ) :
    vecMeas M σ {η} = ∏ i, dlap σ (η i) := by
  unfold vecMeas
  rw [Measure.pi_singleton]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)
theorem noise_singleton_shift (M : ℕ) (σ : ℝ) (hσ : 1 ≤ σ) (η s : Fin M → ℤ) :
    vecMeas M σ {η} ≤ ENNReal.ofReal (Real.exp ((∑ i, |(s i : ℝ)|) / σ)) * vecMeas M σ {η + s} := by
  rw [vecMeas_singleton, vecMeas_singleton, Finset.sum_div, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod' fun i _ => dlap_shift σ hσ (η i) (s i)
theorem noise_sum_abs_le (M : ℕ) (σ : ℝ) (hσ : 1 ≤ σ) (η s : Fin M → ℤ) (B : ℝ)
    (hB : ∑ i, |(s i : ℝ)| ≤ B) :
    vecMeas M σ {η} ≤ ENNReal.ofReal (Real.exp (B / σ)) * vecMeas M σ {η + s} := by
  refine (noise_singleton_shift M σ hσ η s).trans ?_
  gcongr
theorem aboveThreshold_ratio (M : ℕ) (σ γ : ℝ) (hσ : 1 ≤ σ) (hγ : 0 < γ) (D : ℕ)
    (P : Finset (Fin (M + 1))) (h0 : (0 : Fin (M + 1)) ∉ P)
    (x x' : Fin (M + 1) → ℝ) (hx : ∀ i ∈ P, |x i - x' i| ≤ D * γ)
    (o : Fin (M + 1) → Bool) (ℓ : Fin (M + 1)) (ho : ∀ i ∈ P, i ≠ ℓ → o i = false) :
    vecMeas (M + 1) σ {η | ∀ i ∈ P, (γ * (η 0 : ℝ) ≤ x i + γ * (η i : ℝ) ↔ o i = true)} ≤
      ENNReal.ofReal (Real.exp (3 * D / σ)) *
        vecMeas (M + 1) σ {η | ∀ i ∈ P, (γ * (η 0 : ℝ) ≤ x' i + γ * (η i : ℝ) ↔ o i = true)} := by
  classical
  set t : Prop := ℓ ∈ P ∧ o ℓ = true with ht
  let s : Fin (M + 1) → ℤ := fun i => (if i = 0 then (D : ℤ) else 0) + (if t ∧ i = ℓ then 2 * (D : ℤ) else 0)
  have hℓ0 : t → ℓ ≠ 0 := fun h e => h0 (e ▸ h.1)
  have hs0 : s 0 = D := by
    by_cases h : t
    · simp [s, h, Ne.symm (hℓ0 h)]
    · simp [s, h]
  have hsi : ∀ i, i ≠ 0 → i ≠ ℓ → s i = 0 := by intro i h1 h2; simp [s, h1, h2]
  have hsl : t → s ℓ = 2 * D := by intro h; simp [s, h, hℓ0 h]
  apply noise_ratio_of_shift _ _ _ (fun η => η + s) (add_left_injective s)
  · intro η hη i hi
    have hxi := hx i hi
    rw [abs_le] at hxi
    have e1 := hη i hi
    simp only [Pi.add_apply, hs0, Int.cast_add, Int.cast_natCast]
    by_cases hoi : o i = true
    · have hil : i = ℓ := by
        by_contra hne; rw [ho i hi hne] at hoi; exact absurd hoi (by simp)
      subst hil
      have htt : t := ⟨hi, hoi⟩
      rw [hsl htt]
      simp only [hoi, iff_true] at e1 ⊢
      push_cast
      nlinarith
    · have hoi' : o i = false := by simpa using hoi
      have hsi0 : s i = 0 := by
        have hi0 : i ≠ 0 := fun e => h0 (e ▸ hi)
        have hn : ¬ (t ∧ i = ℓ) := by rintro ⟨htt, rfl⟩; exact hoi htt.2
        show (if i = 0 then (D : ℤ) else 0) + (if t ∧ i = ℓ then 2 * (D : ℤ) else 0) = 0
        rw [if_neg hi0, if_neg hn]; simp
      rw [hsi0]
      simp only [hoi', Bool.false_eq_true, iff_false] at e1 ⊢
      intro h; apply e1; push_cast at h; nlinarith
  · intro η _
    apply noise_sum_abs_le _ _ hσ
    have hnn : ∀ i, |((s i : ℤ) : ℝ)| = (if i = 0 then (D : ℝ) else 0) + (if t ∧ i = ℓ then 2 * (D : ℝ) else 0) := by
      intro i
      show |(((if i = 0 then (D : ℤ) else 0) + (if t ∧ i = ℓ then 2 * (D : ℤ) else 0) : ℤ) : ℝ)| = _
      push_cast
      rw [abs_of_nonneg (by positivity)]
    simp only [hnn, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases h : t
    · simp only [h, true_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]; linarith
    · simp only [h, false_and, if_false, Finset.sum_const_zero]; linarith [(Nat.cast_nonneg D : (0:ℝ) ≤ D)]
theorem answer_ratio (M : ℕ) (σ : ℝ) (hσ : 1 ≤ σ) (i : Fin M) (a a' v : ℤ) (D : ℕ)
    (h : |a - a'| ≤ D) :
    vecMeas M σ {η | a + η i = v} ≤
      ENNReal.ofReal (Real.exp (D / σ)) * vecMeas M σ {η | a' + η i = v} := by
  classical
  let s : Fin M → ℤ := Pi.single i (a - a')
  apply noise_ratio_of_shift _ _ _ (fun η => η + s) (add_left_injective s)
  · intro η hη
    simp only [Set.mem_ofPred_eq] at hη ⊢
    simp only [Pi.add_apply, s, Pi.single_eq_same]
    linarith
  · intro η _
    apply noise_sum_abs_le _ _ hσ
    have : ∀ j, |((s j : ℤ) : ℝ)| = if j = i then |((a - a' : ℤ) : ℝ)| else 0 := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [s]
      · simp [s, hj]
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact_mod_cast h
theorem noise_dlap_right (σ : ℝ) (hσ : 1 ≤ σ) (m z : ℤ) (hm : 0 ≤ m) (hz : m ≤ z) :
    dlap σ z ≤ ENNReal.ofReal (Real.exp (-(m : ℝ) / σ)) * dlap σ (z - m) := by
  unfold dlap
  rw [PMF.normalize_apply, PMF.normalize_apply, ← mul_assoc]
  gcongr
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  unfold dlapR
  rw [max_eq_left hσ, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [← add_div]
  have hz' : (0:ℝ) ≤ z := by exact_mod_cast hm.trans hz
  have hzm : (0:ℝ) ≤ ((z - m : ℤ) : ℝ) := by push_cast; exact_mod_cast sub_nonneg.mpr hz
  rw [abs_of_nonneg hz', abs_of_nonneg hzm]
  push_cast; apply le_of_eq; ring
theorem noise_dlap_left (σ : ℝ) (hσ : 1 ≤ σ) (m z : ℤ) (hm : 0 ≤ m) (hz : z ≤ -m) :
    dlap σ z ≤ ENNReal.ofReal (Real.exp (-(m : ℝ) / σ)) * dlap σ (z + m) := by
  unfold dlap
  rw [PMF.normalize_apply, PMF.normalize_apply, ← mul_assoc]
  gcongr
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  unfold dlapR
  rw [max_eq_left hσ, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [← add_div]
  have hz' : (z:ℝ) ≤ 0 := by exact_mod_cast hz.trans (by linarith)
  have hzm : ((z + m : ℤ) : ℝ) ≤ 0 := by push_cast; exact_mod_cast (by linarith : z + m ≤ 0)
  rw [abs_of_nonpos hz', abs_of_nonpos hzm]
  push_cast; apply le_of_eq; ring
theorem noise_dlap_tail (σ : ℝ) (hσ : 1 ≤ σ) (s : ℝ) (hs : 0 ≤ s) :
    (dlap σ).toMeasure {z | s < |(z : ℝ)|} ≤ ENNReal.ofReal (2 * Real.exp (-s / σ)) := by
  set m : ℤ := ⌈s⌉ with hmdef
  have hm0 : 0 ≤ m := Int.ceil_nonneg hs
  have hsm : s ≤ m := Int.le_ceil s
  have hsub : {z : ℤ | s < |(z : ℝ)|} ⊆ {z | m ≤ z} ∪ {z | z ≤ -m} := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    have h1 : m ≤ |z| := by
      rw [hmdef, Int.ceil_le]; push_cast; exact hz.le
    rcases le_abs'.mp h1 with h | h
    · right; exact h
    · left; exact h
  have hσ0 : 0 < σ := by linarith
  have hexp : Real.exp (-(m:ℝ) / σ) ≤ Real.exp (-s / σ) := by
    apply Real.exp_le_exp.mpr; apply div_le_div_of_nonneg_right _ hσ0.le; linarith
  have hR : (dlap σ).toMeasure {z | m ≤ z} ≤ ENNReal.ofReal (Real.exp (-s / σ)) := by
    calc (dlap σ).toMeasure {z | m ≤ z}
        ≤ ENNReal.ofReal (Real.exp (-(m:ℝ) / σ)) * (dlap σ).toMeasure {z | 0 ≤ z} := by
          apply noise_ratio_of_shift _ _ _ (fun z => z - m) (sub_left_injective)
          · intro z hz; simp only [Set.mem_ofPred_eq] at hz ⊢; linarith
          · intro z hz
            rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
              PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
            exact noise_dlap_right σ hσ m z hm0 hz
      _ ≤ ENNReal.ofReal (Real.exp (-(m:ℝ) / σ)) * 1 := by gcongr; exact prob_le_one
      _ ≤ _ := by rw [mul_one]; exact ENNReal.ofReal_le_ofReal hexp
  have hL : (dlap σ).toMeasure {z | z ≤ -m} ≤ ENNReal.ofReal (Real.exp (-s / σ)) := by
    calc (dlap σ).toMeasure {z | z ≤ -m}
        ≤ ENNReal.ofReal (Real.exp (-(m:ℝ) / σ)) * (dlap σ).toMeasure {z | z ≤ 0} := by
          apply noise_ratio_of_shift _ _ _ (fun z => z + m) (add_left_injective m)
          · intro z hz; simp only [Set.mem_ofPred_eq] at hz ⊢; linarith
          · intro z hz
            rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
              PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
            exact noise_dlap_left σ hσ m z hm0 hz
      _ ≤ ENNReal.ofReal (Real.exp (-(m:ℝ) / σ)) * 1 := by gcongr; exact prob_le_one
      _ ≤ _ := by rw [mul_one]; exact ENNReal.ofReal_le_ofReal hexp
  calc (dlap σ).toMeasure {z | s < |(z : ℝ)|}
      ≤ (dlap σ).toMeasure ({z | m ≤ z} ∪ {z | z ≤ -m}) := measure_mono hsub
    _ ≤ (dlap σ).toMeasure {z | m ≤ z} + (dlap σ).toMeasure {z | z ≤ -m} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-s / σ)) + ENNReal.ofReal (Real.exp (-s / σ)) := add_le_add hR hL
    _ = ENNReal.ofReal (2 * Real.exp (-s / σ)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; ring_nf
theorem noise_tail (C : Type) [Fintype C] (M : ℕ) (σ : ℝ) (hσ : 1 ≤ σ) (s : ℝ) (hs : 0 ≤ s) :
    noiseMeas C M σ {ω | ∃ c i, s < |(ω c i : ℝ)|} ≤
      ENNReal.ofReal (Fintype.card C * M * (2 * Real.exp (-s / σ))) := by
  have : IsProbabilityMeasure (vecMeas M σ) := vecMeas_isProb M σ
  have hmarg : ∀ (c : C) (i : Fin M), noiseMeas C M σ {ω | s < |(ω c i : ℝ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-s / σ)) := by
    intro c i
    have e1 : noiseMeas C M σ {ω | s < |(ω c i : ℝ)|} = vecMeas M σ {η | s < |(η i : ℝ)|} := by
      unfold noiseMeas
      exact (measurePreserving_eval (fun _ : C => vecMeas M σ) c).measure_preimage
        (s := {η : Fin M → ℤ | s < |(η i : ℝ)|}) (Set.to_countable _).measurableSet.nullMeasurableSet
    have e2 : vecMeas M σ {η | s < |(η i : ℝ)|} = (dlap σ).toMeasure {z | s < |(z : ℝ)|} := by
      unfold vecMeas
      exact (measurePreserving_eval (fun _ : Fin M => (dlap σ).toMeasure) i).measure_preimage
        (s := {z : ℤ | s < |(z : ℝ)|}) (Set.to_countable _).measurableSet.nullMeasurableSet
    rw [e1, e2]; exact noise_dlap_tail σ hσ s hs
  have hU : {ω : C → Fin M → ℤ | ∃ c i, s < |(ω c i : ℝ)|} = ⋃ c, ⋃ i, {ω | s < |(ω c i : ℝ)|} := by
    ext ω; simp
  rw [hU]
  calc noiseMeas C M σ (⋃ c, ⋃ i, {ω | s < |(ω c i : ℝ)|})
      ≤ ∑ c, noiseMeas C M σ (⋃ i, {ω : C → Fin M → ℤ | s < |(ω c i : ℝ)|}) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ c : C, ∑ i : Fin M, noiseMeas C M σ {ω | s < |(ω c i : ℝ)|} :=
        Finset.sum_le_sum fun c _ => measure_iUnion_fintype_le _ _
    _ ≤ ∑ c : C, ∑ i : Fin M, ENNReal.ofReal (2 * Real.exp (-s / σ)) :=
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun i _ => hmarg c i
    _ = ENNReal.ofReal (Fintype.card C * M * (2 * Real.exp (-s / σ))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        simp [ENNReal.ofReal_natCast, mul_assoc]
end HADA

open MeasureTheory IsRandomnessNecessaryADA.Plain
open HADA
theorem solution (M : ℕ) (σ γ : ℝ) (hσ : 1 ≤ σ) (hγ : 0 < γ) (D : ℕ)
    (P : Finset (Fin (M + 1))) (h0 : (0 : Fin (M + 1)) ∉ P)
    (x x' : Fin (M + 1) → ℝ) (hx : ∀ i ∈ P, |x i - x' i| ≤ D * γ)
    (o : Fin (M + 1) → Bool) (ℓ : Fin (M + 1)) (ho : ∀ i ∈ P, i ≠ ℓ → o i = false) :
    vecMeas (M + 1) σ {η | ∀ i ∈ P, (γ * (η 0 : ℝ) ≤ x i + γ * (η i : ℝ) ↔ o i = true)} ≤
      ENNReal.ofReal (Real.exp (3 * D / σ)) *
        vecMeas (M + 1) σ {η | ∀ i ∈ P, (γ * (η 0 : ℝ) ≤ x' i + γ * (η i : ℝ) ↔ o i = true)} := @HADA.aboveThreshold_ratio M σ γ hσ hγ D P h0 x x' hx o ℓ ho
