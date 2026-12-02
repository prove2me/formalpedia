-- Prove2me | solution 1 for SkipListConc.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:37:31.724081+00:00
-- url     : https://prove2.me/submissions/ce02ec5c-dca7-4a51-ad5d-4d1eeb705d6b

import Mathlib
import Definitions.hex_73.hex_d5.Def_SkipListConc_IsPromotionNoise
import Definitions.hex_7b.hex_08.Def_SkipListConc_height
import Theorems.hex_44.hex_41.Thm_SkipListConc_lemma_2_1

section
open MeasureTheory ProbabilityTheory

namespace SkipListConc.Dev.L22

lemma step_meas {Ω : Type*} {K : ℕ} [MeasurableSpace Ω] (p : ℝ)
    (ξ' : Ω → ℝ × (ℕ → Fin K) × ℕ) (h : Ω → ℕ)
    (hξ : Measurable ξ') (hh : Measurable h) :
    Measurable (fun ω => if (ξ' ω).1 ≤ p ^ h ω then
        h ω + (((ξ' ω).2.1 (h ω) : ℕ) + 1) + (ξ' ω).2.2 else h ω) := by
  have hU : Measurable fun ω => (ξ' ω).1 := measurable_fst.comp hξ
  have hJ : Measurable fun ω => (ξ' ω).2.1 := measurable_fst.comp (measurable_snd.comp hξ)
  have hG : Measurable fun ω => (ξ' ω).2.2 := measurable_snd.comp (measurable_snd.comp hξ)
  have hpow : Measurable fun ω => p ^ h ω :=
    (measurable_from_nat (f := fun n : ℕ => p ^ n)).comp hh
  have hev : Measurable fun ω => (((ξ' ω).2.1 (h ω) : Fin K) : ℕ) := by
    have : Measurable fun q : Ω × ℕ => (((ξ' q.1).2.1 q.2 : Fin K) : ℕ) :=
      measurable_from_prod_countable_left (fun n =>
        (measurable_from_top (f := fun a : Fin K => (a : ℕ))).comp
          ((measurable_pi_apply n).comp hJ))
    exact this.comp (measurable_id.prodMk hh)
  refine Measurable.ite (measurableSet_le hU hpow) ?_ hh
  exact (hh.add (hev.add_const 1)).add hG

lemma height_succ {α Ω : Type*} {K : ℕ} (p : ℝ) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (x : α) (k : ℕ) :
    height p ξ x (k + 2) = fun ω => if (ξ (x, k+2) ω).1 ≤ p ^ height p ξ x (k+1) ω then
          height p ξ x (k+1) ω + (((ξ (x, k+2) ω).2.1 (height p ξ x (k+1) ω) : ℕ) + 1)
            + (ξ (x, k+2) ω).2.2 else height p ξ x (k+1) ω := rfl

lemma meas_height {α Ω : Type*} {K : ℕ} [MeasurableSpace Ω] (p : ℝ)
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (hm : ∀ i, Measurable (ξ i))
    (x : α) : ∀ j : ℕ, Measurable (height p ξ x j) := by
  intro j
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    cases j with
    | zero =>
      have : height p ξ x 1 = fun ω => (((ξ (x, 1) ω).2.1 0 : ℕ) + 1) + (ξ (x, 1) ω).2.2 := rfl
      rw [this]
      have hJ : Measurable fun ω => (ξ (x, 1) ω).2.1 := measurable_fst.comp (measurable_snd.comp (hm _))
      have hG : Measurable fun ω => (ξ (x, 1) ω).2.2 := measurable_snd.comp (measurable_snd.comp (hm _))
      have h0 : Measurable fun ω => (((ξ (x, 1) ω).2.1 0 : Fin K) : ℕ) :=
        (measurable_from_top (f := fun a : Fin K => (a : ℕ))).comp ((measurable_pi_apply 0).comp hJ)
      exact (h0.add_const 1).add hG
    | succ j =>
      rw [height_succ]
      exact step_meas p (ξ (x, j+2)) _ (hm _) ih

lemma height_pos {α Ω : Type*} {K : ℕ} (p : ℝ) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (x : α) (ω : Ω) : ∀ j : ℕ, 1 ≤ height p ξ x j ω := by
  intro j
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    cases j with
    | zero => show 1 ≤ _ + 1 + _; omega
    | succ k =>
      rw [height_succ]
      dsimp only
      split_ifs <;> omega

theorem part_i (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) (hK : 1 ≤ K)
    {α Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μJ : Measure (ℕ → Fin K))
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (hξ : IsPromotionNoise p K μJ P ξ) (x : α) :
    ∀ j ℓ : ℕ, 1 ≤ j → 1 ≤ ℓ →
        P {ω | ℓ ≤ height p ξ x j ω} ≤ ENNReal.ofReal ((j : ℝ) * p ^ ((ℓ : ℤ) - K)) := by
  haveI := hξ.isProbabilityMeasure
  intro j ℓ hj hℓ
  have hq : 0 ≤ p ^ ((ℓ : ℤ) - K) := by positivity
  induction j, hj using Nat.le_induction with
  | base =>
    simpa using (lemma_2_1 p hp0 hp1 K hK P μJ ξ hξ x ℓ hℓ).1
  | succ j hj ih =>
    set q : ENNReal := ENNReal.ofReal (p ^ ((ℓ : ℤ) - K)) with hqdef
    have hcond := fun c (hc : c ∈ Finset.Ico 1 ℓ) =>
      (lemma_2_1 p hp0 hp1 K hK P μJ ξ hξ x ℓ hℓ).2 j c hj (Finset.mem_Ico.1 hc).1
        (Finset.mem_Ico.1 hc).2
    set A : ℕ → Set Ω := fun c => {ω | height p ξ x j ω = c} with hA
    have hAm : ∀ c, MeasurableSet (A c) := fun c =>
      (meas_height p ξ hξ.measurable x j) (measurableSet_singleton c)
    set B : Set Ω := {ω | ℓ ≤ height p ξ x (j + 1) ω} with hB
    have hsub : B ⊆ {ω | ℓ ≤ height p ξ x j ω} ∪ ⋃ c ∈ Finset.Ico 1 ℓ, (A c ∩ B) := by
      intro ω hω
      by_cases h : ℓ ≤ height p ξ x j ω
      · exact Or.inl h
      · refine Or.inr ?_
        simp only [Set.mem_iUnion]
        exact ⟨height p ξ x j ω, Finset.mem_Ico.2 ⟨height_pos p ξ x ω j, by omega⟩, rfl, hω⟩
    have hterm : ∀ c ∈ Finset.Ico 1 ℓ, P (A c ∩ B) ≤ P (A c) * q := by
      intro c hc
      have h1 := hcond c hc
      have h2 := cond_mul_eq_inter (hAm c) B P
      rw [← h2, mul_comm]
      gcongr
    have hdisj : ((Finset.Ico 1 ℓ : Finset ℕ) : Set ℕ).PairwiseDisjoint A := by
      intro c _ c' _ hne
      exact Set.disjoint_left.2 (fun ω h1 h2 => hne (h1.symm.trans h2))
    have hsum : ∑ c ∈ Finset.Ico 1 ℓ, P (A c) ≤ 1 := by
      rw [← measure_biUnion_finset hdisj (fun c _ => hAm c)]
      exact prob_le_one
    calc P B ≤ P ({ω | ℓ ≤ height p ξ x j ω} ∪ ⋃ c ∈ Finset.Ico 1 ℓ, (A c ∩ B)) :=
          measure_mono hsub
      _ ≤ P {ω | ℓ ≤ height p ξ x j ω} + P (⋃ c ∈ Finset.Ico 1 ℓ, (A c ∩ B)) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal ((j : ℝ) * p ^ ((ℓ : ℤ) - K)) + ∑ c ∈ Finset.Ico 1 ℓ, P (A c ∩ B) :=
          add_le_add ih (measure_biUnion_finset_le _ _)
      _ ≤ ENNReal.ofReal ((j : ℝ) * p ^ ((ℓ : ℤ) - K)) + ∑ c ∈ Finset.Ico 1 ℓ, P (A c) * q :=
          add_le_add le_rfl (Finset.sum_le_sum hterm)
      _ = ENNReal.ofReal ((j : ℝ) * p ^ ((ℓ : ℤ) - K)) + (∑ c ∈ Finset.Ico 1 ℓ, P (A c)) * q := by
          rw [Finset.sum_mul]
      _ ≤ ENNReal.ofReal ((j : ℝ) * p ^ ((ℓ : ℤ) - K)) + 1 * q := by gcongr
      _ = ENNReal.ofReal (((j + 1 : ℕ) : ℝ) * p ^ ((ℓ : ℤ) - K)) := by
          rw [one_mul, hqdef, ← ENNReal.ofReal_add (by positivity) hq]
          congr 1; push_cast; ring

end SkipListConc.Dev.L22

namespace SkipListConc

theorem chk_lemma_2_2 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) (hK : 1 ≤ K)
    {α Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μJ : Measure (ℕ → Fin K))
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (hξ : IsPromotionNoise p K μJ P ξ) (x : α) :
    (∀ j ℓ : ℕ, 1 ≤ j → 1 ≤ ℓ →
        P {ω | ℓ ≤ height p ξ x j ω} ≤ ENNReal.ofReal ((j : ℝ) * p ^ ((ℓ : ℤ) - K))) ∧
      ∀ j : ℕ, 1 ≤ j → ∀ a : ℝ, 0 ≤ a →
        P {ω | (K : ℝ) + Real.logb (1 / p) (j : ℝ) + a ≤ (height p ξ x j ω : ℝ)} ≤
          ENNReal.ofReal (p ^ a) := by
  have h1 := Dev.L22.part_i p hp0 hp1 K hK P μJ ξ hξ x
  refine ⟨h1, fun j hj a ha => ?_⟩
  set L : ℝ := Real.logb (1 / p) (j : ℝ) with hL
  have hjpos : (0:ℝ) < j := by exact_mod_cast hj
  have hb : 1 < 1 / p := by rw [lt_div_iff₀ hp0]; linarith
  have hL0 : 0 ≤ L := Real.logb_nonneg hb (by exact_mod_cast hj)
  set ℓ : ℕ := ⌈(K : ℝ) + L + a⌉₊ with hℓ
  have hℓK : (K : ℝ) + L + a ≤ ℓ := Nat.le_ceil _
  have hℓ1 : 1 ≤ ℓ := by
    have : (1 : ℝ) ≤ ℓ := by
      have : (1:ℝ) ≤ K := by exact_mod_cast hK
      linarith
    exact_mod_cast this
  refine (measure_mono ?_).trans ((h1 j ℓ hj hℓ1).trans ?_)
  · intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have : (ℓ : ℝ) ≤ height p ξ x j ω := by
      have := Nat.ceil_le.2 hω
      exact_mod_cast this
    exact_mod_cast this
  · apply ENNReal.ofReal_le_ofReal
    have e1 : p ^ ((ℓ : ℤ) - K) = p ^ (((ℓ : ℝ)) - K) := by
      rw [← Real.rpow_intCast]; push_cast; rfl
    have e2 : p ^ (((ℓ : ℝ)) - K) ≤ p ^ (L + a) :=
      Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le (by linarith)
    have e3 : (j : ℝ) * p ^ L = 1 := by
      have : (1 / p) ^ L = j := Real.rpow_logb (by linarith) hb.ne' hjpos
      have e4 : p ^ L = ((1 / p) ^ L)⁻¹ := by
        rw [← Real.inv_rpow (by positivity), one_div, inv_inv]
      rw [e4, this]; field_simp
    calc (j : ℝ) * p ^ ((ℓ : ℤ) - K) ≤ (j : ℝ) * p ^ (L + a) := by
          rw [e1]; gcongr
      _ = p ^ a := by
          rw [Real.rpow_add hp0, ← mul_assoc, e3, one_mul]

end SkipListConc
end

theorem solution : type_of% @SkipListConc.chk_lemma_2_2 := @SkipListConc.chk_lemma_2_2
