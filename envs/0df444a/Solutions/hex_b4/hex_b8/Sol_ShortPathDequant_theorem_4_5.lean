-- Prove2me | solution 1 for ShortPathDequant.theorem_4_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:24:00.066523+00:00
-- url     : https://prove2.me/submissions/d4d6e9b1-cba4-4ff6-82af-1e95970aa420

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_03.hex_d0.Def_ShortPathDequant_CSP
import Theorems.hex_84.hex_43.Thm_ShortPathDequant_theorem_2_4
import Theorems.hex_a6.hex_30.Thm_ShortPathDequant_theorem_3_5
import Theorems.hex_54.hex_24.Thm_ShortPathDequant_proposition_4_4

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

open ShortPathDequant
open Filter Topology
/-- **Theorem 4.5** (Main result for weighted MAX-k-CSP), arXiv:2604.12131v1, p. 21 (PDF 23).

`H_min` is given. Fix `k` and `η ∈ (0, 1)`. There is `f = o(n)` (depending only on `k, η`) such
that for every weighted MAX-k-CSP instance with `m ≥ 1` constraints on `n` variables and every
`δ ∈ (0, 1)`, the algorithm `lipOutput`/`lipSteps` (rejection-sample a uniform point `x` of `T_η`
using `H_min`, enumerate `B_light(x, r^lip_η)`, stop at a point of value `H_min`) outputs an optimum
assignment within `2^{(1−c)n + f(n)}/δ` steps with probability at least `1 − δ`, where
`c = min{γ_η, ½ h(θ_η)}`, `γ_η = (2(1 − η)²/ln 2)(1/(Λ_max² D))(|H_min|/Σ)²` and
`θ_η = η|H_min|/(Λ_max Σ)`. -/
theorem solution (k : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ f : ℕ → ℝ, IsLittleON f ∧
      ∀ (n : ℕ) (I : WCSP n k), 0 < I.m →
        ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (Z : ℕ → Ω → Cube n), IsUniformSource P Z →
          1 - δ ≤ P.real {ω |
            (∃ y, I.lipOutput η (fun j => Z j ω) = some y ∧ I.H y = Hmin I.H) ∧
            I.lipSteps η (fun j => Z j ω)
              ≤ ENNReal.ofReal (2 ^ ((1 - I.c η) * n + f n) / δ)} := by
  classical
  obtain ⟨g, hg, h35⟩ := theorem_3_5 k η hη0 hη1
  obtain ⟨f0, hf0, h24⟩ := theorem_2_4 (fun _ => 0) (fun _ => 0)
    (by simp [IsLittleON]) (by simp [IsLittleON]) (fun _ => 1) ⟨1, 0, fun n => by simp⟩
  refine ⟨fun n => f0 n + |g n|, ?_, ?_⟩
  · -- `f = o(n)`
    unfold IsLittleON at hf0 hg ⊢
    have h1 : Tendsto (fun n : ℕ => |g n| / (n : ℝ)) atTop (𝓝 0) := by
      have h := hg.abs
      simp only [abs_zero] at h
      refine h.congr fun n => ?_
      rw [abs_div, Nat.abs_cast]
    have h2 := hf0.add h1
    simp only [add_zero] at h2
    refine h2.congr fun n => ?_
    rw [add_div]
  intro n I hm δ hδ0 hδ1 Ω _ P _ Z hZ
  obtain ⟨hZm, hZind, hZlaw⟩ := hZ
  have hall : ∀ s : Set (Cube n), MeasurableSet s := fun s => s.toFinite.measurableSet
  -- an optimum
  obtain ⟨xstar, -, hxmin⟩ := Finset.univ.exists_min_image I.H Finset.univ_nonempty
  have hxstar : I.H xstar = Hmin I.H := by
    apply le_antisymm
    · obtain ⟨y, -, hy⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty I.H
      rw [Hmin, hy]
      exact hxmin y (Finset.mem_univ y)
    · exact Finset.inf'_le _ (Finset.mem_univ xstar)
  obtain ⟨hS1, hS2, hS3, hS4⟩ := h35 n I hm xstar hxstar
  set S := I.lipSuccessfulSet η xstar with hSdef
  have hSne : 0 < S.card := by
    apply Finset.card_pos.mpr
    refine ⟨xstar, ?_⟩
    simp [hSdef, WCSP.lipSuccessfulSet, restrictedBall]
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hSne
  set κ : ℝ := Real.logb 2 S.card / n with hκ
  have hpowS : (2 : ℝ) ^ (κ * n) = S.card := by
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      have hle : S.card ≤ 1 := by
        have := Finset.card_le_univ S
        simpa [Cube] using this
      have : S.card = 1 := le_antisymm hle hSne
      simp [this]
    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
      rw [hκ, div_mul_cancel₀ _ hn', Real.rpow_logb two_pos (by norm_num) hSpos]
  have hT := proposition_4_4 I hm η hη0 hη1
  have key := h24 n I.H η (I.gamma η) κ hη0 hη1 S (fun x => restrictedBall I.light x (I.rLip η))
    (fun x => ((restrictedBall I.light x (I.rLip η)).card : ℝ≥0∞)) hS1 hS2 hT
    (by simp only [sub_zero]; rw [hpowS])
    (by
      intro x _
      simp only [add_zero]
      rw [hpowS, hS4 x, ENNReal.ofReal_natCast])
    P Z ⟨hZm, hZind, hZlaw⟩
  -- the exponent
  set c := I.c η with hc
  have hexpo : (1 - min (I.gamma η) κ) * n + f0 n ≤ (1 - c) * n + (f0 n + |g n|) := by
    have hlow : h (I.theta η) / 2 * n - g n ≤ κ * n := by
      have h1 : (2 : ℝ) ^ (h (I.theta η) / 2 * n - g n) ≤ 2 ^ (κ * n) := by rw [hpowS]; exact hS3
      exact (Real.rpow_le_rpow_left_iff one_lt_two).mp h1
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hcm : c * n - |g n| ≤ min (I.gamma η) κ * n := by
      rw [hc, WCSP.c]
      rcases le_total (I.gamma η) κ with hle | hle
      · rw [min_eq_left hle]
        have := min_le_left (I.gamma η) (h (I.theta η) / 2)
        nlinarith [abs_nonneg (g n)]
      · rw [min_eq_right hle]
        have := min_le_right (I.gamma η) (h (I.theta η) / 2)
        nlinarith [le_abs_self (g n), neg_abs_le (g n)]
    nlinarith
  set B : ℝ := 2 ^ ((1 - c) * n + (f0 n + |g n|)) with hB
  have hBpos : 0 < B := Real.rpow_pos_of_pos two_pos _
  have hsteps : ∀ ω, I.lipSteps η (fun j => Z j ω)
      = rsSteps (thresholdSet I.H η) (fun x => restrictedBall I.light x (I.rLip η))
          (fun y => decide (I.H y = Hmin I.H)) (((fun _ : ℕ => (1 : NNReal)) n : NNReal) : ℝ≥0∞)
          (fun x => ((restrictedBall I.light x (I.rLip η)).card : ℝ≥0∞)) (fun j => Z j ω) := by
    intro ω
    simp [WCSP.lipSteps]
  have hE : ∫⁻ ω, I.lipSteps η (fun j => Z j ω) ∂P ≤ ENNReal.ofReal B := by
    simp_rw [hsteps]
    refine key.trans (ENNReal.ofReal_le_ofReal ?_)
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hexpo
  -- measurability of the running time
  have hmeas : Measurable fun ω => I.lipSteps η (fun j => Z j ω) := by
    unfold WCSP.lipSteps rsSteps
    refine Measurable.ennreal_tsum fun j => ?_
    refine Measurable.ite ?_ ?_ measurable_const
    · have : {ω | ∀ i < j, ¬ rsAccepts (thresholdSet I.H η)
          (fun x => restrictedBall I.light x (I.rLip η)) (fun y => decide (I.H y = Hmin I.H))
          (Z i ω)} = ⋂ i ∈ Finset.range j, Z i ⁻¹' {x | ¬ rsAccepts (thresholdSet I.H η)
          (fun x => restrictedBall I.light x (I.rLip η)) (fun y => decide (I.H y = Hmin I.H)) x} := by
        ext ω
        simp
      rw [this]
      exact Finset.measurableSet_biInter _ fun i _ => (hZm i) (hall _)
    · apply Measurable.const_add
      apply Measurable.ite
      · exact (hZm j) (hall _)
      · exact (measurable_of_countable (fun x : Cube n =>
          ((restrictedBall I.light x (I.rLip η)).card : ℝ≥0∞))).comp (hZm j)
      · exact measurable_const
  -- Markov's inequality
  have hε0 : ENNReal.ofReal (B / δ) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact div_pos hBpos hδ0
  have hmarkov := meas_ge_le_lintegral_div (μ := P) hmeas.aemeasurable hε0 ENNReal.ofReal_ne_top
  have hratio : (∫⁻ ω, I.lipSteps η (fun j => Z j ω) ∂P) / ENNReal.ofReal (B / δ)
      ≤ ENNReal.ofReal δ := by
    calc (∫⁻ ω, I.lipSteps η (fun j => Z j ω) ∂P) / ENNReal.ofReal (B / δ)
        ≤ ENNReal.ofReal B / ENNReal.ofReal (B / δ) := by gcongr
      _ = ENNReal.ofReal (B / (B / δ)) := (ENNReal.ofReal_div_of_pos (div_pos hBpos hδ0)).symm
      _ = ENNReal.ofReal δ := by
          congr 1
          field_simp
  have hbad : P.real {ω | ENNReal.ofReal (B / δ) ≤ I.lipSteps η (fun j => Z j ω)} ≤ δ := by
    rw [measureReal_def]
    have := hmarkov.trans hratio
    calc (P {ω | ENNReal.ofReal (B / δ) ≤ I.lipSteps η (fun j => Z j ω)}).toReal
        ≤ (ENNReal.ofReal δ).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top this
      _ = δ := ENNReal.toReal_ofReal hδ0.le
  -- finite running time forces an optimal output
  have hgood : {ω | I.lipSteps η (fun j => Z j ω) ≤ ENNReal.ofReal (B / δ)} ⊆
      {ω | (∃ y, I.lipOutput η (fun j => Z j ω) = some y ∧ I.H y = Hmin I.H) ∧
        I.lipSteps η (fun j => Z j ω) ≤ ENNReal.ofReal (2 ^ ((1 - I.c η) * n +
          (fun n => f0 n + |g n|) n) / δ)} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    refine ⟨?_, hω⟩
    have hacc : ∃ j, rsAccepts (thresholdSet I.H η) (fun x => restrictedBall I.light x (I.rLip η))
        (fun y => decide (I.H y = Hmin I.H)) (Z j ω) := by
      by_contra hno
      push_neg at hno
      have htop : I.lipSteps η (fun j => Z j ω) = ⊤ := by
        unfold WCSP.lipSteps rsSteps
        apply eq_top_iff.mpr
        calc (⊤ : ℝ≥0∞) = ∑' _j : ℕ, (1 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
          _ ≤ _ := by
            apply ENNReal.tsum_le_tsum
            intro j
            rw [if_pos (fun i _ => hno i)]
            exact le_self_add
      rw [htop] at hω
      exact absurd hω (by simp)
    unfold WCSP.lipOutput rsOutput
    rw [dif_pos hacc]
    refine ⟨_, rfl, ?_⟩
    have hspec := Classical.choose_spec (Nat.find_spec hacc).2
    exact of_decide_eq_true hspec.2
  have hcompl : P.real {ω | I.lipSteps η (fun j => Z j ω) ≤ ENNReal.ofReal (B / δ)}ᶜ ≤ δ := by
    refine le_trans (measureReal_mono ?_) hbad
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hω ⊢
    exact hω.le
  have hfin : 1 - δ ≤ P.real {ω | I.lipSteps η (fun j => Z j ω) ≤ ENNReal.ofReal (B / δ)} := by
    have h1 : P.real ({ω | I.lipSteps η (fun j => Z j ω) ≤ ENNReal.ofReal (B / δ)} ∪
        {ω | I.lipSteps η (fun j => Z j ω) ≤ ENNReal.ofReal (B / δ)}ᶜ)
        ≤ P.real {ω | I.lipSteps η (fun j => Z j ω) ≤ ENNReal.ofReal (B / δ)} +
          P.real {ω | I.lipSteps η (fun j => Z j ω) ≤ ENNReal.ofReal (B / δ)}ᶜ :=
      measureReal_union_le _ _
    rw [Set.union_compl_self, probReal_univ] at h1
    linarith
  exact hfin.trans (measureReal_mono hgood)
