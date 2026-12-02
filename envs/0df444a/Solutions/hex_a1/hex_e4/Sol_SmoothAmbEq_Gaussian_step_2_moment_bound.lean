-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.step_2_moment_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:35:14.226754+00:00
-- url     : https://prove2.me/submissions/925619da-509a-4008-877e-8033eb42d831

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem
import Theorems.hex_f1.hex_94.Thm_SmoothAmbEq_Gaussian_lemma_C_1

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace S2Mom

open SmoothAmbEq.Gaussian

variable {Ω : Type*} [MeasurableSpace Ω]

lemma filt_le_null' (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (t : ℝ)
    (v : ℝ≥0) : ∀ A, MeasurableSet[shiftFiltration W t v] A → NullMeasurableSet A P := by
  have h0 : shiftFiltration W t v ≤
      (show MeasurableSpace Ω from NullMeasurableSpace.instMeasurableSpace (μ := P)) := by
    unfold shiftFiltration
    refine iSup₂_le fun u _ => ?_
    rw [MeasurableSpace.comap_le_iff_le_map]
    intro B hB
    have hae : AEMeasurable (shiftBM W t u) P := by
      unfold shiftBM
      exact (hW.aemeasurable _).sub (hW.aemeasurable _)
    exact hae.nullMeasurable hB
  intro A hA
  exact h0 A hA

lemma aem_slice (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (t : ℝ) (v : ℝ≥0)
    {f : Ω → ℝ} (hf : AEStronglyMeasurable[shiftFiltration W t v] f P) : AEMeasurable f P := by
  obtain ⟨g, hg, hfg⟩ := hf
  have hgn : NullMeasurable g P := fun B hB => filt_le_null' P W hW t v _ (hg.measurable hB)
  exact hgn.aemeasurable.congr hfg.symm

lemma betaZ_aem' {M : Model} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (z t β s : ℝ) : AEMeasurable (fun ω => betaZ M W z t β s ω) P := by
  have h1 := hW.aemeasurable s.toNNReal
  have h2 := hW.aemeasurable t.toNNReal
  unfold betaZ
  fun_prop

/-! ## Clamping to `[0, T]` -/

lemma exp_mono_le_one_add {δ δ' y : ℝ} (hδ' : 0 ≤ δ') (h : δ' ≤ δ) :
    Real.exp (δ' * y) ≤ 1 + Real.exp (δ * y) := by
  rcases le_total y 0 with hy | hy
  · have : Real.exp (δ' * y) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hδ' hy)
    have := Real.exp_pos (δ * y); linarith
  · have : Real.exp (δ' * y) ≤ Real.exp (δ * y) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hy)
    linarith

lemma young_exp {m : ℕ} (hm : 1 ≤ m) (y : ℝ) {V : ℝ} (hV : 0 ≤ V) :
    Real.exp y * V ≤ Real.exp ((1 + 1 / (m : ℝ)) * y) + V ^ (m + 1) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  by_cases h : V ≤ Real.exp (y / m)
  · have e : Real.exp ((1 + 1 / (m : ℝ)) * y) = Real.exp y * Real.exp (y / m) := by
      rw [← Real.exp_add]; congr 1; field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left h (Real.exp_pos y).le
    have : 0 ≤ V ^ (m + 1) := pow_nonneg hV _
    linarith
  · push Not at h
    have h1 : Real.exp y < V ^ m := by
      have e : Real.exp y = Real.exp (y / m) ^ m := by
        rw [← Real.exp_nat_mul]; congr 1; field_simp
      rw [e]
      exact pow_lt_pow_left₀ h (Real.exp_pos _).le (by omega)
    have hVp : 0 < V := lt_trans (Real.exp_pos _) h
    have : Real.exp y * V ≤ V ^ m * V := mul_le_mul_of_nonneg_right h1.le hVp.le
    rw [pow_succ]
    have : 0 < Real.exp ((1 + 1 / (m : ℝ)) * y) := Real.exp_pos _
    linarith

lemma choose_m {δ : ℝ} (hδ : 2 < δ) : ∃ m : ℕ, 1 ≤ m ∧ 2 * (1 + 1 / (m : ℝ)) ≤ δ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / (δ - 2))
  refine ⟨m + 1, by omega, ?_⟩
  have hd : 0 < δ - 2 := by linarith
  have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have h1 : 2 / (δ - 2) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h2 : 2 / ((m + 1 : ℕ) : ℝ) < δ - 2 := by
    rw [div_lt_iff₀ hd] at h1
    rw [div_lt_iff₀ hm1]; linarith
  have : 2 * (1 + 1 / ((m + 1 : ℕ) : ℝ)) = 2 + 2 / ((m + 1 : ℕ) : ℝ) := by ring
  linarith


lemma rpow_le_one_add {y a b : ℝ} (hy : 0 ≤ y) (ha : 0 ≤ a) (hab : a ≤ b) : y ^ a ≤ 1 + y ^ b := by
  rcases le_total y 1 with h | h
  · have := Real.rpow_le_one hy h ha; linarith [Real.rpow_nonneg hy b]
  · have := Real.rpow_le_rpow_of_exponent_le h hab; linarith

lemma pt_bound {k e X B p C ρ δ₁ : ℝ} {m : ℕ} (hm : 1 ≤ m) (hmδ : 2 * (1 + 1 / (m : ℝ)) ≤ δ₁)
    (hρ : 0 ≤ ρ) :
    Real.exp (-2 * k * e * X + C * B ^ 2) * |p| ^ ρ ≤
      (2 + Real.exp (-δ₁ * k * e * X)) + Real.exp (2 * ((m : ℝ) + 1) * C * B ^ 2)
        + |p| ^ (2 * ρ * ((m : ℝ) + 1) + 3) := by
  set V := Real.exp (C * B ^ 2) * |p| ^ ρ with hV
  have hV0 : 0 ≤ V := by positivity
  have hy := young_exp hm (-2 * k * e * X) hV0
  have e1 : Real.exp (-2 * k * e * X + C * B ^ 2) * |p| ^ ρ = Real.exp (-2 * k * e * X) * V := by
    rw [hV, Real.exp_add]; ring
  have h2 : Real.exp ((1 + 1 / (m : ℝ)) * (-2 * k * e * X)) ≤ 1 + Real.exp (-δ₁ * k * e * X) := by
    have := exp_mono_le_one_add (y := -(k * e * X)) (by positivity) hmδ
    have a1 : (1 + 1 / (m : ℝ)) * (-2 * k * e * X) = 2 * (1 + 1 / (m : ℝ)) * -(k * e * X) := by ring
    have a2 : -δ₁ * k * e * X = δ₁ * -(k * e * X) := by ring
    rw [a1, a2]; exact this
  set a := Real.exp (C * B ^ 2) ^ (m + 1) with ha
  set b := (|p| ^ ρ) ^ (m + 1) with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hVp : V ^ (m + 1) = a * b := by rw [hV, mul_pow]
  have hab : a * b ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have ha2 : a ^ 2 = Real.exp (2 * ((m : ℝ) + 1) * C * B ^ 2) := by
    rw [ha, ← pow_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hb2 : b ^ 2 = |p| ^ (2 * ρ * ((m : ℝ) + 1)) := by
    rw [hb, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg p)]; congr 1; push_cast; ring
  have hb3 : |p| ^ (2 * ρ * ((m : ℝ) + 1)) ≤ 1 + |p| ^ (2 * ρ * ((m : ℝ) + 1) + 3) :=
    rpow_le_one_add (abs_nonneg p) (by positivity) (by linarith)
  rw [e1]
  calc Real.exp (-2 * k * e * X) * V ≤ Real.exp ((1 + 1 / (m : ℝ)) * (-2 * k * e * X)) + V ^ (m + 1) :=
        hy
    _ ≤ (1 + Real.exp (-δ₁ * k * e * X)) + (a ^ 2 + b ^ 2) := by rw [hVp]; linarith
    _ ≤ _ := by rw [ha2, hb2]; linarith

theorem step2_moment (M : Model) (P : Measure Ω) [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ)
    (hW : IsBrownianReal W P) (π : Strategy) (hπ : AdmissibleII M P W π) {t : ℝ}
    (ht : t ∈ Ico 0 M.T) (x β ε C ρ : ℝ) (hε : 0 < ε) (hC : 0 < C) (hρ : 0 ≤ ρ) :
    ∃ tt ∈ Ioo t M.T, ∃ C₁ > (0 : ℝ), ∀ z : ℝ, ∀ X : ℝ → Ω → ℝ,
      IsInsideWealth M P W π z t x β X → ∀ s ∈ Icc t tt,
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-2 * M.k * Real.exp (M.r * (M.T - s)) * X s ω
            + C * betaZ M W z t β s ω ^ 2) * |π s (X s ω) (betaZ M W z t β s ω)| ^ ρ) ∂P
          ≤ ENNReal.ofReal (C₁ * Real.exp (ε * z ^ 2)) := by
  obtain ⟨δ₁, hδ₁, tt₁, htt₁, C₁', hC₁', h1⟩ := hπ t ht x β ε hε 3 (by norm_num)
  obtain ⟨m, hm, hmδ⟩ := choose_m hδ₁
  set ρ' := 2 * ρ * ((m : ℝ) + 1) + 3 with hρ'
  obtain ⟨δ₂, hδ₂, tt₂, htt₂, C₂, hC₂, h2⟩ := hπ t ht x β ε hε ρ'
    (by have : 0 ≤ 2 * ρ * ((m : ℝ) + 1) := by positivity
        rw [hρ']; linarith)
  set C' := 2 * ((m : ℝ) + 1) * C with hC'
  obtain ⟨h₁, hh₁, hL⟩ := SmoothAmbEq.Gaussian.lemma_C_1 M C' (by positivity) ε hε
  set K0 := Real.exp (3 * C' * M.σ₀ ^ 4 * (M.ζ M.T ^ 2)⁻¹ * β ^ 2) with hK0
  set tt := min (min tt₁ tt₂) (t + h₁ / 2) with htt
  have htt_gt : t < tt := lt_min (lt_min htt₁.1 htt₂.1) (by linarith)
  have htt_le1 : tt ≤ tt₁ := (min_le_left _ _).trans (min_le_left _ _)
  have htt_le2 : tt ≤ tt₂ := (min_le_left _ _).trans (min_le_right _ _)
  have htt_le3 : tt ≤ t + h₁ / 2 := min_le_right _ _
  refine ⟨tt, ⟨htt_gt, htt_le1.trans_lt htt₁.2⟩, 2 + C₁' + Real.sqrt 2 * K0 + C₂, by positivity, ?_⟩
  intro z X hX s hs
  have hs1 : s ∈ Icc t tt₁ := ⟨hs.1, hs.2.trans htt_le1⟩
  have hs2 : s ∈ Icc t tt₂ := ⟨hs.1, hs.2.trans htt_le2⟩
  have hs3 : s ∈ Ico t (min (t + h₁) M.T) :=
    ⟨hs.1, lt_min (by linarith [hs.2]) (lt_of_le_of_lt (hs.2.trans htt_le1) htt₁.2)⟩
  have e54 := (h1 z X hX s hs1).1
  have e55 := (h2 z X hX s hs2).2
  have eC1 := (hL P W hW t ht β z).2 s hs3
  set bt := fun ω => betaZ M W z t β s ω with hbt
  -- measurability
  have hsT : s ∈ Icc t M.T := ⟨hs.1, (hs.2.trans htt_le1).trans htt₁.2.le⟩
  have hXm : AEMeasurable (X s) P := aem_slice P W hW t _ (hX.1 s hsT)
  have hbm : AEMeasurable bt P := betaZ_aem' hW z t β s
  set F1 : Ω → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (Real.exp (-δ₁ * M.k * Real.exp (M.r * (M.T - s)) * X s ω)) with hF1
  set F2 : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (C' * bt ω ^ 2)) with hF2
  set F3 : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (|π s (X s ω) (bt ω)| ^ ρ') with hF3
  have hF1m : AEMeasurable F1 P := by
    have hmf : Measurable (fun y : ℝ =>
        ENNReal.ofReal (Real.exp (-δ₁ * M.k * Real.exp (M.r * (M.T - s)) * y))) := by fun_prop
    exact hmf.comp_aemeasurable hXm
  have hF2m : AEMeasurable F2 P := by
    have hmf : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (C' * y ^ 2))) := by fun_prop
    exact hmf.comp_aemeasurable hbm
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (-2 * M.k * Real.exp (M.r * (M.T - s)) * X s ω
        + C * betaZ M W z t β s ω ^ 2) * |π s (X s ω) (betaZ M W z t β s ω)| ^ ρ) ≤
      ENNReal.ofReal 2 + F1 ω + F2 ω + F3 ω := by
    intro ω
    have := pt_bound (k := M.k) (e := Real.exp (M.r * (M.T - s))) (X := X s ω) (B := bt ω)
      (p := π s (X s ω) (bt ω)) (C := C) hm hmδ hρ
    simp only [hF1, hF2, hF3, hC']
    rw [← ENNReal.ofReal_add (by norm_num) (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal this
  have hint : ∫⁻ ω, (ENNReal.ofReal 2 + F1 ω + F2 ω + F3 ω) ∂P =
      ENNReal.ofReal 2 + ∫⁻ ω, F1 ω ∂P + ∫⁻ ω, F2 ω ∂P + ∫⁻ ω, F3 ω ∂P := by
    have m12 : AEMeasurable (fun ω => ENNReal.ofReal 2 + F1 ω + F2 ω) P := by
      exact (aemeasurable_const.add hF1m).add hF2m
    have m1 : AEMeasurable (fun ω => ENNReal.ofReal 2 + F1 ω) P := by
      exact aemeasurable_const.add hF1m
    rw [lintegral_add_left' (f := fun ω => ENNReal.ofReal 2 + F1 ω + F2 ω) m12,
      lintegral_add_left' (f := fun ω => ENNReal.ofReal 2 + F1 ω) m1,
      lintegral_add_left' (f := fun _ => ENNReal.ofReal 2) aemeasurable_const,
      lintegral_const, measure_univ, mul_one]
  have hez : 1 ≤ Real.exp (ε * z ^ 2) := Real.one_le_exp (by positivity)
  have hE := Real.exp_pos (ε * z ^ 2)
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal 2 + F1 ω + F2 ω + F3 ω) ∂P := lintegral_mono hpt
    _ = _ := hint
    _ ≤ ENNReal.ofReal 2 + ENNReal.ofReal (C₁' * Real.exp (ε * z ^ 2))
        + ENNReal.ofReal (Real.sqrt 2 * Real.exp (ε * z ^ 2 + 3 * C' * M.σ₀ ^ 4 *
            (M.ζ M.T ^ 2)⁻¹ * β ^ 2)) + ENNReal.ofReal (C₂ * Real.exp (ε * z ^ 2)) := by
        gcongr
    _ = ENNReal.ofReal (2 + C₁' * Real.exp (ε * z ^ 2) + Real.sqrt 2 * K0 * Real.exp (ε * z ^ 2)
        + C₂ * Real.exp (ε * z ^ 2)) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [hK0, Real.exp_add]; ring
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        nlinarith

end S2Mom

open SmoothAmbEq.Gaussian in
theorem solution (M : Model) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (π : Strategy)
    (hπ : AdmissibleII M P W π) {t : ℝ} (ht : t ∈ Ico 0 M.T) (x β ε C ρ : ℝ) (hε : 0 < ε)
    (hC : 0 < C) (hρ : 0 ≤ ρ) :
    ∃ tt ∈ Ioo t M.T, ∃ C₁ > (0 : ℝ), ∀ z : ℝ, ∀ X : ℝ → Ω → ℝ,
      IsInsideWealth M P W π z t x β X → ∀ s ∈ Icc t tt,
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-2 * M.k * Real.exp (M.r * (M.T - s)) * X s ω
            + C * betaZ M W z t β s ω ^ 2) * |π s (X s ω) (betaZ M W z t β s ω)| ^ ρ) ∂P
          ≤ ENNReal.ofReal (C₁ * Real.exp (ε * z ^ 2)) :=
  S2Mom.step2_moment M P W hW π hπ ht x β ε C ρ hε hC hρ
