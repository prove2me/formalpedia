-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_tilted_evalZero_eq
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T07:09:53.856912+00:00
-- url     : https://prove2.me/submissions/90040e8b-ab6b-4a95-ba10-fff79efd42e7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
import Theorems.hex_6c.hex_e9.Thm_Kyprianou_Ch09_stageC_result_9_10_bernstein_deriv
import Theorems.hex_de.hex_15.Thm_Kyprianou_Ch09_stageC_result_9_10_esscher_mgf
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
  ∀ {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ)
    (hY0 : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
    (hYsm : AEStronglyMeasurable Y μ)
    (a0 d0 : ℝ) (νH : Measure ℝ) (κ : ℝ → ℝ)
    (ha0 : 0 < a0) (hd0 : 0 ≤ d0) (hνH0 : νH (Set.Iic 0) = 0)
    (hνHint : IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH)
    (hκrep : ∀ θ : ℝ, 0 ≤ θ → κ θ = a0 + d0 * θ +
      ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH)
    (hident : ∀ θ : ℝ, 0 ≤ θ →
      (∫ ω, Real.exp (-θ * Y ω) ∂μ) = a0 / κ θ)
    (β : ℝ → ℕ → ℝ) (Q : ℝ → ℕ → Polynomial ℝ)
    (hβ0 : ∀ θ : ℝ, 0 < θ → β θ 0 = 1)
    (hβconv : ∀ θ : ℝ, 0 < θ → ∀ k : ℕ, 1 ≤ k →
        (∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * β θ (k - i) *
          (if i = 0 then 1 else
            (∫ ω, (Y ω) ^ i * Real.exp (-θ * Y ω) ∂μ) /
              (∫ ω, Real.exp (-θ * Y ω) ∂μ))) = 0)
    (hQform : ∀ θ : ℝ, 0 < θ → ∀ k : ℕ,
        Q θ k = ∑ i ∈ Finset.range (k + 1),
          Polynomial.C ((Nat.choose k i : ℝ) * β θ (k - i)) * Polynomial.X ^ i)
    (θ : ℝ) (hθ : 0 < θ) (k : ℕ),
    (Q θ k).eval 0 =
      (∫ ω, Real.exp (-θ * Y ω) ∂μ) * (-1 : ℝ) ^ k * iteratedDeriv k κ θ / a0 := by
  intro Ω _ μ _ Y hY0 hYsm a0 d0 νH κ ha0 hd0 hνH0 hνHint hκrep hident β Q
    hβ0 hβconv hQform θ hθ k
  -- Sibling data
  obtain ⟨hκcd, -, -⟩ :=
    Kyprianou.Ch09.stageC_result_9_10_bernstein_deriv a0 d0 νH κ hνH0 hνHint hκrep
  obtain ⟨hMcd, hMderiv, hMpos, -⟩ :=
    Kyprianou.Ch09.stageC_result_9_10_esscher_mgf μ Y hY0 hYsm
  -- Abbreviations
  set Mt : ℝ → ℝ := fun z => ∫ ω, Real.exp (z * Y ω) ∂μ with hMdef
  set Bt : ℝ → ℝ := fun z => κ (-z) / a0 with hBdef
  set φ : ℝ := ∫ ω, Real.exp (-θ * Y ω) ∂μ with hφdef
  have ha0ne : a0 ≠ 0 := ne_of_gt ha0
  -- Step 1: positivity
  have hφpos : 0 < φ := by
    have h1 : φ = Mt (-θ) := by
      rw [hφdef, hMdef]
    rw [h1]
    have h2 := hMpos (-θ) (by linarith)
    exact h2
  have hφne : φ ≠ 0 := ne_of_gt hφpos
  have hidθ : φ = a0 / κ θ := hident θ hθ.le
  have hκne : κ θ ≠ 0 := by
    intro h0
    apply hφne
    rw [hidθ, h0, div_zero]
  have hκpos : 0 < κ θ := by
    have : κ θ = a0 / φ := by
      rw [hidθ]
      field_simp
    rw [this]
    positivity
  -- Step 2: product identity on Iio 0
  have hprod : ∀ z : ℝ, z < 0 → Bt z * Mt z = 1 := by
    intro z hz
    have htpos : 0 < -z := neg_pos.mpr hz
    have hM : Mt z = ∫ ω, Real.exp (-(-z) * Y ω) ∂μ := by
      rw [neg_neg]
    have hMt : 0 < Mt z := by
      have h2 := hMpos z hz
      exact h2
    have hid : (∫ ω, Real.exp (-(-z) * Y ω) ∂μ) = a0 / κ (-z) :=
      hident (-z) htpos.le
    have hφne' : (∫ ω, Real.exp (-(-z) * Y ω) ∂μ) ≠ 0 := by
      rw [← hM]; exact ne_of_gt hMt
    have hκne' : κ (-z) ≠ 0 := by
      intro h0
      apply hφne'
      rw [hid, h0, div_zero]
    show κ (-z) / a0 * Mt z = 1
    rw [hM, hid]
    field_simp
  -- Step 3: ContDiffAt data
  have hMat : ∀ z : ℝ, z < 0 → ContDiffAt ℝ (⊤ : ℕ∞) Mt z := by
    intro z hz
    have h := hMcd.contDiffAt (isOpen_Iio.mem_nhds hz)
    rwa [hMdef] at h ⊢
  have hBat : ∀ z : ℝ, z < 0 → ContDiffAt ℝ (⊤ : ℕ∞) Bt z := by
    intro z hz
    have hκat : ContDiffAt ℝ (⊤ : ℕ∞) κ (-z) :=
      hκcd.contDiffAt (isOpen_Ioi.mem_nhds (neg_pos.mpr hz))
    have hneg : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ => -z) z := by fun_prop
    have hcomp : ContDiffAt ℝ (⊤ : ℕ∞) (κ ∘ (fun z : ℝ => -z)) z :=
      hκat.comp z hneg
    have hdiv : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ => κ (-z) / a0) z :=
      hcomp.div_const a0
    have hfun : (fun z : ℝ => κ (-z) / a0) = Bt := by
      rw [hBdef]
    rwa [hfun] at hdiv
  -- Derivative formulas at -θ
  have hMf : ∀ i : ℕ, iteratedDeriv i Mt (-θ) =
      ∫ ω, (Y ω) ^ i * Real.exp (-θ * Y ω) ∂μ := by
    intro i
    have h := hMderiv i (-θ) (by linarith)
    have hfun : Mt = (fun z : ℝ => ∫ ω, Real.exp (z * Y ω) ∂μ) := hMdef
    rw [hfun]
    rw [h]
  have hBf : ∀ j : ℕ, iteratedDeriv j Bt (-θ) =
      (-1 : ℝ) ^ j * iteratedDeriv j κ θ / a0 := by
    intro j
    have hfun : Bt = (fun z : ℝ => κ (-z) / a0) := hBdef.symm
    rw [hfun]
    rw [iteratedDeriv_div_const, iteratedDeriv_comp_neg]
    simp [smul_eq_mul]
  -- Step 4: Leibniz convolution vanishes
  have hLeib : ∀ m : ℕ, 1 ≤ m →
      (∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℝ) *
        iteratedDeriv i Mt (-θ) * iteratedDeriv (m - i) Bt (-θ)) = 0 := by
    intro m hm
    have hz : (-θ) < 0 := by linarith
    have hEq : (Mt * Bt) =ᶠ[nhds (-θ)] (fun _ => (1 : ℝ)) :=
      Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hz) (fun y hy => by
        rw [Pi.mul_apply, mul_comm]
        exact hprod y hy)
    have h1 : iteratedDeriv m (Mt * Bt) (-θ) = 0 := by
      rw [hEq.iteratedDeriv_eq, iteratedDeriv_const]
      simp [show m ≠ 0 by omega]
    have h2 := iteratedDeriv_mul (f := Mt) (g := Bt) (n := m) (x := -θ)
      ((hMat (-θ) hz).of_le (by exact_mod_cast le_top)) ((hBat (-θ) hz).of_le (by exact_mod_cast le_top))
    rw [h1] at h2
    exact h2.symm
  -- The candidate g
  set g : ℕ → ℝ := fun j =>
    φ * (-1 : ℝ) ^ j * iteratedDeriv j κ θ / a0 with hgdef
  -- Step 5a: g satisfies the same convolution
  have hgconv : ∀ m : ℕ, 1 ≤ m →
      (∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℝ) * g (m - i) *
        (if i = 0 then 1 else
          (∫ ω, (Y ω) ^ i * Real.exp (-θ * Y ω) ∂μ) / φ)) = 0 := by
    intro m hm
    have hL := hLeib m hm
    rw [← hL]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hMf i, hBf (m - i)]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [Nat.choose_zero_right, Nat.cast_one, tsub_zero, if_pos rfl,
        mul_one]
      rw [hgdef]
      simp only []
      have hw0 : (∫ ω, (Y ω) ^ 0 * Real.exp (-θ * Y ω) ∂μ) = φ := by
        rw [hφdef]
        congr 1
        funext ω
        simp
      rw [hw0]
      field_simp
      simp
    · have hwi : (if i = 0 then (1 : ℝ) else
          (∫ ω, (Y ω) ^ i * Real.exp (-θ * Y ω) ∂μ) / φ) =
          (∫ ω, (Y ω) ^ i * Real.exp (-θ * Y ω) ∂μ) / φ := if_neg hi0
      rw [hwi, hgdef]
      simp only []
      field_simp
  -- Step 5b: uniqueness
  have huniq : ∀ m : ℕ, β θ m = g m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m IH =>
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · rw [hβ0 θ hθ, hgdef]
        simp only [pow_zero, mul_one, iteratedDeriv_zero]
        rw [hidθ]
        field_simp
      · have hm1 : 1 ≤ m := hmpos
        have hβe := hβconv θ hθ m hm1
        have hge := hgconv m hm1
        rw [Finset.sum_range_succ'] at hβe hge
        have hβe2 : (∑ i ∈ Finset.range m, (Nat.choose m (i + 1) : ℝ) *
              β θ (m - (i + 1)) *
              (if i + 1 = 0 then 1 else
                (∫ ω, (Y ω) ^ (i + 1) * Real.exp (-θ * Y ω) ∂μ) /
                  (∫ ω, Real.exp (-θ * Y ω) ∂μ))) + β θ m = 0 := by
          simpa using hβe
        have hge2 : (∑ i ∈ Finset.range m, (Nat.choose m (i + 1) : ℝ) *
              g (m - (i + 1)) *
              (if i + 1 = 0 then 1 else
                (∫ ω, (Y ω) ^ (i + 1) * Real.exp (-θ * Y ω) ∂μ) / φ)) +
            g m = 0 := by
          simpa using hge
        have hsum : (∑ i ∈ Finset.range m, (Nat.choose m (i + 1) : ℝ) *
              β θ (m - (i + 1)) *
              (if i + 1 = 0 then 1 else
                (∫ ω, (Y ω) ^ (i + 1) * Real.exp (-θ * Y ω) ∂μ) / φ)) =
            (∑ i ∈ Finset.range m, (Nat.choose m (i + 1) : ℝ) *
              g (m - (i + 1)) *
              (if i + 1 = 0 then 1 else
                (∫ ω, (Y ω) ^ (i + 1) * Real.exp (-θ * Y ω) ∂μ) / φ)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [IH (m - (i + 1)) (by
            have : i < m := Finset.mem_range.mp hi
            omega)]
        have hsum' : (∑ i ∈ Finset.range m, (Nat.choose m (i + 1) : ℝ) *
              β θ (m - (i + 1)) *
              (if i + 1 = 0 then 1 else
                (∫ ω, (Y ω) ^ (i + 1) * Real.exp (-θ * Y ω) ∂μ) / φ)) =
            (∑ i ∈ Finset.range m, (Nat.choose m (i + 1) : ℝ) *
              β θ (m - (i + 1)) *
              (if i + 1 = 0 then 1 else
                (∫ ω, (Y ω) ^ (i + 1) * Real.exp (-θ * Y ω) ∂μ) /
                  (∫ ω, Real.exp (-θ * Y ω) ∂μ))) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hφdef]
        rw [hsum'] at hsum
        linarith
  -- Step 6: eval of Q
  have hQeval : (Q θ k).eval 0 = β θ k := by
    rw [hQform θ hθ k]
    rw [Polynomial.eval_finsetSum]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi0
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, zero_pow (Nat.pos_of_ne_zero hi0).ne', mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h
  rw [hQeval, huniq k, hgdef]
