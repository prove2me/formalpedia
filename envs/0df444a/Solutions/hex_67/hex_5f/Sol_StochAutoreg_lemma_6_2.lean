-- Prove2me | solution 1 for StochAutoreg.lemma_6_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:33:33.651565+00:00
-- url     : https://prove2.me/submissions/9ea40eaf-28a3-439c-9ecb-ac9277bb7e3a

import Mathlib
open MeasureTheory InformationTheory

theorem L62_log (x : ℝ) (hx : 0 ≤ x) : x - 1 ≤ 5 * klFun x + x / 10 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [klFun]; norm_num
  have h1 : (18 : ℝ) / 100 ≤ Real.log (6 / 5) := by
    have h := Real.abs_log_sub_add_sum_range_le (x := (-1 / 5 : ℝ)) (by rw [abs_lt]; norm_num) 3
    rw [abs_le] at h
    have h2 := h.2
    norm_num [Finset.sum_range_succ] at h2
    have e : |(-1 / 5 : ℝ)| = 1 / 5 := by rw [abs_of_neg (by norm_num)]; norm_num
    norm_num at h2 ⊢
    linarith
  have h2 : Real.log ((6 / 5) / x) ≤ (6 / 5) / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by norm_num) hx.ne'] at h2
  have h3 : x * Real.log x ≥ x * (Real.log (6 / 5) + 1 - (6 / 5) / x) :=
    mul_le_mul_of_nonneg_left (by linarith) hx.le
  have h4 : x * (Real.log (6 / 5) + 1 - (6 / 5) / x) = x * Real.log (6 / 5) + x - 6 / 5 := by
    field_simp
  have h5 : x * (18 / 100) ≤ x * Real.log (6 / 5) := mul_le_mul_of_nonneg_left h1 hx.le
  rw [klFun_apply]
  linarith

theorem L62_tv {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : klDiv μ ν ≤ ENNReal.ofReal (1 / 50)) (A : Set α)
    (hA : MeasurableSet A) : μ.real A ≤ ν.real A + 1 / 5 := by
  have hne : klDiv μ ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp hne
  have hf : Integrable (fun x => (μ.rnDeriv ν x).toReal) ν := Measure.integrable_toReal_rnDeriv
  have hk : Integrable (fun x => klFun (μ.rnDeriv ν x).toReal) ν :=
    (integrable_klFun_rnDeriv_iff hac).mpr hint
  have hkl : ∫ x, klFun (μ.rnDeriv ν x).toReal ∂ν ≤ 1 / 50 := by
    rw [← toReal_klDiv_eq_integral_klFun hac]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) h
  have h1 : μ.real A = ∫ x in A, (μ.rnDeriv ν x).toReal ∂ν :=
    (Measure.setIntegral_toReal_rnDeriv hac A).symm
  have hg : Integrable (fun x => 5 * klFun (μ.rnDeriv ν x).toReal + (μ.rnDeriv ν x).toReal / 10) ν :=
    (hk.const_mul 5).add (hf.div_const 10)
  have h2 : ∫ x in A, (μ.rnDeriv ν x).toReal ∂ν ≤
      ∫ x in A, (1 + (5 * klFun (μ.rnDeriv ν x).toReal + (μ.rnDeriv ν x).toReal / 10)) ∂ν := by
    apply setIntegral_mono hf.integrableOn ((integrable_const 1).add hg).integrableOn
    intro x
    have := L62_log (μ.rnDeriv ν x).toReal ENNReal.toReal_nonneg
    show _ ≤ (1 : ℝ) + (5 * klFun (μ.rnDeriv ν x).toReal + (μ.rnDeriv ν x).toReal / 10)
    linarith
  have h3 : ∫ x in A, (1 + (5 * klFun (μ.rnDeriv ν x).toReal + (μ.rnDeriv ν x).toReal / 10)) ∂ν
      = ν.real A + ∫ x in A, (5 * klFun (μ.rnDeriv ν x).toReal + (μ.rnDeriv ν x).toReal / 10) ∂ν := by
    rw [integral_add (integrable_const 1).integrableOn hg.integrableOn]
    simp
  have h4 : ∫ x in A, (5 * klFun (μ.rnDeriv ν x).toReal + (μ.rnDeriv ν x).toReal / 10) ∂ν ≤
      ∫ x, (5 * klFun (μ.rnDeriv ν x).toReal + (μ.rnDeriv ν x).toReal / 10) ∂ν := by
    apply setIntegral_le_integral hg
    filter_upwards with x
    have : 0 ≤ klFun (μ.rnDeriv ν x).toReal := klFun_nonneg ENNReal.toReal_nonneg
    have : 0 ≤ (μ.rnDeriv ν x).toReal := ENNReal.toReal_nonneg
    positivity
  have h5 : ∫ x, (5 * klFun (μ.rnDeriv ν x).toReal + (μ.rnDeriv ν x).toReal / 10) ∂ν
      = 5 * ∫ x, klFun (μ.rnDeriv ν x).toReal ∂ν + 1 / 10 := by
    rw [integral_add (hk.const_mul 5) (hf.div_const 10), integral_const_mul, integral_div,
      Measure.integral_toReal_rnDeriv hac]
    simp
  linarith

theorem L62_prod {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] (μ μ' : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (ν : Measure Ω) [IsProbabilityMeasure ν] :
    klDiv (μ.prod ν) (μ'.prod ν) = klDiv μ μ' := by
  rw [← Measure.compProd_const, ← Measure.compProd_const]
  exact klDiv_compProd_left μ μ' (ProbabilityTheory.Kernel.const S ν)

theorem solution {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] (D : ℕ) (hD : 1 ≤ D)
    (Pw : (Fin D → ℤˣ) → Measure S) [∀ ω, IsProbabilityMeasure (Pw ω)]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hKL : ∀ (ω : Fin D → ℤˣ) (j : Fin D),
      InformationTheory.klDiv (Pw ω) (Pw (Function.update ω j (-ω j))) ≤ ENNReal.ofReal (1 / 50))
    (est : S × Ω → Fin D → ℤˣ) (hest : ∀ ω', MeasurableSet (est ⁻¹' {ω'})) :
    ∃ ω : Fin D → ℤˣ,
      ENNReal.ofReal (1 / 3) < ((Pw ω).prod ν)
        {w | (D : ℝ) ≤ 16 * (((Finset.univ.filter fun j => est w j ≠ ω j).card : ℕ) : ℝ)} := by
  classical
  have hm : ∀ T : Set (Fin D → ℤˣ), MeasurableSet (est ⁻¹' T) := by
    intro T
    have : est ⁻¹' T = ⋃ ω' ∈ T, est ⁻¹' {ω'} := by
      ext w; simp
    rw [this]
    exact T.toFinite.measurableSet_biUnion fun ω' _ => hest ω'
  set e : (Fin D → ℤˣ) → Fin D → ℝ := fun ω j => ((Pw ω).prod ν).real {w | est w j ≠ ω j} with he
  have hunit : ∀ u : ℤˣ, u ≠ -u := by decide
  have key1 : ∀ ω j, (4 : ℝ) / 5 ≤ e ω j + e (Function.update ω j (-ω j)) j := by
    intro ω j
    have hA : MeasurableSet {w | est w j = ω j} := hm {ω' | ω' j = ω j}
    have h1 := L62_tv ((Pw ω).prod ν) ((Pw (Function.update ω j (-ω j))).prod ν)
      (by rw [L62_prod]; exact hKL ω j) _ hA
    have h2 : ((Pw ω).prod ν).real {w | est w j = ω j} = 1 - e ω j := by
      have : {w | est w j = ω j} = {w | est w j ≠ ω j}ᶜ := by ext w; simp
      rw [this]
      exact probReal_compl_eq_one_sub (hm {ω' | ω' j ≠ ω j})
    have h3 : ((Pw (Function.update ω j (-ω j))).prod ν).real {w | est w j = ω j} ≤
        e (Function.update ω j (-ω j)) j := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro w hw
      simp only [Set.mem_setOf_eq, Function.update_self] at hw ⊢
      rw [hw]; exact hunit _
    linarith
  have hinv : ∀ j, Function.Involutive (fun ω : Fin D → ℤˣ => Function.update ω j (-ω j)) := by
    intro j ω
    simp
  have key2 : ∀ j, (2 : ℝ) / 5 * (Fintype.card (Fin D → ℤˣ)) ≤ ∑ ω, e ω j := by
    intro j
    have hs : ∑ ω, e (Function.update ω j (-ω j)) j = ∑ ω, e ω j :=
      Equiv.sum_comp (hinv j).toPerm (fun ω => e ω j)
    have : ∑ ω : Fin D → ℤˣ, (4 : ℝ) / 5 ≤ ∑ ω, (e ω j + e (Function.update ω j (-ω j)) j) :=
      Finset.sum_le_sum fun ω _ => key1 ω j
    rw [Finset.sum_add_distrib, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  have key3 : ∃ ω, (2 : ℝ) / 5 * D ≤ ∑ j, e ω j := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ ω, ∑ j, e ω j < ∑ ω : Fin D → ℤˣ, (2 : ℝ) / 5 * D :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ω _ => hcon ω
    rw [Finset.sum_comm] at h1
    have h2 : ∑ j : Fin D, (2 : ℝ) / 5 * (Fintype.card (Fin D → ℤˣ)) ≤ ∑ j, ∑ ω, e ω j :=
      Finset.sum_le_sum fun j _ => key2 j
    simp at h1 h2
    nlinarith
  obtain ⟨ω, hω⟩ := key3
  refine ⟨ω, ?_⟩
  by_contra hcon
  push Not at hcon
  set G : Set (S × Ω) :=
    {w | (D : ℝ) ≤ 16 * (((Finset.univ.filter fun j => est w j ≠ ω j).card : ℕ) : ℝ)} with hG
  set m := (Pw ω).prod ν with hmdef
  have hGm : MeasurableSet G :=
    hm {ω' | (D : ℝ) ≤ 16 * (((Finset.univ.filter fun j => ω' j ≠ ω j).card : ℕ) : ℝ)}
  have hGr : m.real G ≤ 1 / 3 := ENNReal.toReal_le_of_le_ofReal (by norm_num) hcon
  have hEm : ∀ j, MeasurableSet {w | est w j ≠ ω j} := fun j => hm {ω' | ω' j ≠ ω j}
  have h1 : ∑ j, e ω j = ∫ w, ∑ j, ({w | est w j ≠ ω j} : Set (S × Ω)).indicator (fun _ => (1 : ℝ)) w ∂m := by
    rw [integral_finsetSum _ fun j _ => (integrable_const (1 : ℝ)).indicator (hEm j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator_const _ (hEm j)]
    simp [he, hmdef]
  have h2 : ∫ w, ∑ j, ({w | est w j ≠ ω j} : Set (S × Ω)).indicator (fun _ => (1 : ℝ)) w ∂m ≤
      ∫ w, (G.indicator (fun _ => (D : ℝ)) w + (D : ℝ) / 16) ∂m := by
    apply integral_mono
    · exact integrable_finsetSum _ fun j _ => (integrable_const (1 : ℝ)).indicator (hEm j)
    · exact ((integrable_const (D : ℝ)).indicator hGm).add (integrable_const _)
    · intro w
      have hsum : ∑ j, ({w | est w j ≠ ω j} : Set (S × Ω)).indicator (fun _ => (1 : ℝ)) w
          = (((Finset.univ.filter fun j => est w j ≠ ω j).card : ℕ) : ℝ) := by
        simp [Set.indicator_apply, Finset.sum_ite]
      show ∑ j, ({w | est w j ≠ ω j} : Set (S × Ω)).indicator (fun _ => (1 : ℝ)) w ≤
        G.indicator (fun _ => (D : ℝ)) w + (D : ℝ) / 16
      rw [hsum]
      by_cases hw : w ∈ G
      · rw [Set.indicator_of_mem hw]
        have : (Finset.univ.filter fun j => est w j ≠ ω j).card ≤ D := by
          simpa using Finset.card_filter_le (Finset.univ : Finset (Fin D)) (fun j => est w j ≠ ω j)
        have : (((Finset.univ.filter fun j => est w j ≠ ω j).card : ℕ) : ℝ) ≤ D := by exact_mod_cast this
        have : (0 : ℝ) ≤ (D : ℝ) / 16 := by positivity
        linarith
      · rw [Set.indicator_of_notMem hw]
        have : ¬ ((D : ℝ) ≤ 16 * (((Finset.univ.filter fun j => est w j ≠ ω j).card : ℕ) : ℝ)) := hw
        linarith
  have h3 : ∫ w, (G.indicator (fun _ => (D : ℝ)) w + (D : ℝ) / 16) ∂m = m.real G * D + D / 16 := by
    rw [integral_add ((integrable_const (D : ℝ)).indicator hGm) (integrable_const _),
      integral_indicator_const _ hGm]
    simp
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  nlinarith
