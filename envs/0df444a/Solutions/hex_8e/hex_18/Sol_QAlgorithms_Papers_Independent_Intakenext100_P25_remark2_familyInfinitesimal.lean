-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P25.remark2_familyInfinitesimal
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:55:03.212957+00:00
-- url     : https://prove2.me/submissions/d211c5af-d392-4b1a-8750-a5a749b5ae9f

import Definitions.hex_97.hex_10.Def_QAlgorithms_Papers_Independent_Intakenext100_P25

noncomputable section

open scoped ENNReal BigOperators

open QAlgorithms.Papers.Independent.Intakenext100.P25

open QAlgorithms.RealRegisters (Hilbert)

lemma r2_single_adm (G : EnergyObservable) (E : ℝ) (x : G.root.domain) (c : ℂ)
    (h1 : ‖c‖ ^ 2 * ‖(x : Hilbert ℕ)‖ ^ 2 ≤ 1)
    (h2 : ‖c‖ ^ 2 * ‖G.root x‖ ^ 2 ≤ E) :
    EnergyAdmissible G E (fun m : ℕ => if m = 0 then c • x else 0) := by
  have hE : 0 ≤ E := le_trans (by positivity) h2
  constructor
  · rw [tsum_eq_single 0 (by intro m hm; simp [hm])]
    simp only [if_true]
    have : ‖((c • x : G.root.domain) : Hilbert ℕ)‖ ^ 2 ≤ 1 := by
      have e : ((c • x : G.root.domain) : Hilbert ℕ) = c • (x : Hilbert ℕ) := rfl
      rw [e, norm_smul, mul_pow]; exact h1
    calc _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal this
      _ = 1 := ENNReal.ofReal_one
  · rw [tsum_eq_single 0 (by intro m hm; simp [hm])]
    simp only [if_true]
    rw [LinearPMap.map_smul]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_smul, mul_pow]; exact h2

lemma r2_term_le {K : Type*} [Countable K] (G : EnergyObservable)
    (V : K → (G.root.domain →ₗ[ℂ] Hilbert ℕ)) (E : ℝ) (k : K)
    (u : ℕ → G.root.domain) (hu : EnergyAdmissible G E u) :
    ∑' n : ℕ, ENNReal.ofReal (‖V k (u n)‖ ^ 2) ≤ familyEnergyMass G V E := by
  refine le_trans ?_ (le_iSup _ (⟨u, hu⟩ : {u : ℕ → G.root.domain // EnergyAdmissible G E u}))
  exact ENNReal.le_tsum (f := fun k => ∑' n : ℕ, ENNReal.ofReal (‖V k (u n)‖ ^ 2)) k

lemma r2_part2 {K : Type*} [Countable K]
    (G : EnergyObservable) (V : K → (G.root.domain →ₗ[ℂ] Hilbert ℕ))
    (h : FamilySublinear G V) (k : K) : SqrtEnergyInfinitesimal G (V k) := by
  intro b hb
  obtain ⟨E0, hE0, hE⟩ := h (b ^ 2) (by positivity)
  refine ⟨b * Real.sqrt E0, by positivity, ?_⟩
  intro x
  have hsq : (b * Real.sqrt E0) ^ 2 = b ^ 2 * E0 := by
    rw [mul_pow, Real.sq_sqrt hE0.le]
  rw [hsq]
  by_cases hx : (x : Hilbert ℕ) = 0
  · have : x = 0 := Subtype.ext hx
    subst this
    simp
  have hn : 0 < ‖(x : Hilbert ℕ)‖ := norm_pos_iff.mpr hx
  set n := ‖(x : Hilbert ℕ)‖ with hndef
  set r := ‖G.root x‖ ^ 2 / n ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  set E := max E0 r with hEdef
  have hEE0 : E0 ≤ E := le_max_left _ _
  have hEr : r ≤ E := le_max_right _ _
  have hcn : ‖((1 / n : ℝ) : ℂ)‖ = 1 / n := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hadm := r2_single_adm G E x ((1 / n : ℝ) : ℂ)
    (by rw [hcn]; field_simp; exact le_refl _)
    (by rw [hcn]; have : (1 / n) ^ 2 * ‖G.root x‖ ^ 2 = r := by rw [hr]; field_simp
        rw [this]; exact hEr)
  have h1 := r2_term_le G V E k _ hadm
  have h2 := le_trans h1 (hE E hEE0)
  rw [tsum_eq_single 0 (by intro m hm; simp [hm])] at h2
  simp only [if_true] at h2
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  rw [map_smul, norm_smul, hcn, mul_pow] at h2
  have h3 : ‖V k x‖ ^ 2 ≤ b ^ 2 * E * n ^ 2 := by
    have : (1 / n) ^ 2 * ‖V k x‖ ^ 2 ≤ b ^ 2 * E := h2
    have h4 := mul_le_mul_of_nonneg_left this (sq_nonneg n)
    have e1 : n ^ 2 * ((1 / n) ^ 2 * ‖V k x‖ ^ 2) = ‖V k x‖ ^ 2 := by field_simp
    rw [e1] at h4
    linarith
  have h5 : b ^ 2 * E * n ^ 2 ≤ b ^ 2 * (E0 + r) * n ^ 2 := by
    have : E ≤ E0 + r := max_le (by linarith) (by linarith)
    gcongr
  have e2 : b ^ 2 * (E0 + r) * n ^ 2 = b ^ 2 * E0 * n ^ 2 + b ^ 2 * ‖G.root x‖ ^ 2 := by
    rw [hr]; field_simp
  linarith

lemma r2_part3 {K : Type*} [Countable K] [Finite K]
    (G : EnergyObservable) (V : K → (G.root.domain →ₗ[ℂ] Hilbert ℕ))
    (h : ∀ k : K, SqrtEnergyInfinitesimal G (V k)) : FamilySublinear G V := by
  classical
  have := Fintype.ofFinite K
  intro ε hε
  set N : ℝ := (Fintype.card K : ℝ) + 1 with hN
  have hN0 : 0 < N := by positivity
  set δ : ℝ := ε / (2 * N) with hδ
  have hδ0 : 0 < δ := by positivity
  have hb : ∀ k, ∃ a : ℝ, 0 ≤ a ∧ ∀ x : G.root.domain,
      ‖V k x‖ ^ 2 ≤ a ^ 2 * ‖(x : Hilbert ℕ)‖ ^ 2 + (Real.sqrt δ) ^ 2 * ‖G.root x‖ ^ 2 :=
    fun k => h k (Real.sqrt δ) (Real.sqrt_pos.mpr hδ0)
  choose a ha0 ha using hb
  rw [Real.sq_sqrt hδ0.le] at ha
  set A : ℝ := ∑ k, a k ^ 2 with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun k _ => by positivity)
  refine ⟨max 1 (2 * A / ε), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro E hE
  have hE1 : 1 ≤ E := le_trans (le_max_left _ _) hE
  have hE2 : 2 * A / ε ≤ E := le_trans (le_max_right _ _) hE
  have hAE : A ≤ ε * E / 2 := by
    rw [div_le_iff₀ hε] at hE2; linarith
  apply iSup_le
  rintro ⟨u, hu1, hu2⟩
  have hper : ∀ k, ∑' n : ℕ, ENNReal.ofReal (‖V k (u n)‖ ^ 2) ≤
      ENNReal.ofReal (a k ^ 2) + ENNReal.ofReal (δ * E) := by
    intro k
    calc ∑' n : ℕ, ENNReal.ofReal (‖V k (u n)‖ ^ 2)
        ≤ ∑' n : ℕ, (ENNReal.ofReal (a k ^ 2) * ENNReal.ofReal (‖(u n : Hilbert ℕ)‖ ^ 2)
            + ENNReal.ofReal δ * ENNReal.ofReal (‖G.root (u n)‖ ^ 2)) := by
          refine ENNReal.tsum_le_tsum (fun n => ?_)
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hδ0.le,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (ha k (u n))
      _ = ENNReal.ofReal (a k ^ 2) * ∑' n : ℕ, ENNReal.ofReal (‖(u n : Hilbert ℕ)‖ ^ 2)
            + ENNReal.ofReal δ * ∑' n : ℕ, ENNReal.ofReal (‖G.root (u n)‖ ^ 2) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal (a k ^ 2) * 1 + ENNReal.ofReal δ * ENNReal.ofReal E := by
          gcongr
      _ = _ := by rw [mul_one, ← ENNReal.ofReal_mul hδ0.le]
  calc ∑' k : K, ∑' n : ℕ, ENNReal.ofReal (‖V k (u n)‖ ^ 2)
      ≤ ∑' k : K, (ENNReal.ofReal (a k ^ 2) + ENNReal.ofReal (δ * E)) :=
        ENNReal.tsum_le_tsum hper
    _ = ENNReal.ofReal A + (Fintype.card K : ℝ≥0∞) * ENNReal.ofReal (δ * E) := by
        rw [tsum_fintype, Finset.sum_add_distrib, hA,
          ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
        simp
    _ ≤ ENNReal.ofReal (ε * E / 2) + ENNReal.ofReal (ε * E / 2) := by
        gcongr
        · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have : (Fintype.card K : ℝ) * (δ * E) ≤ N * (δ * E) := by
            gcongr; linarith
          have e : N * (δ * E) = ε * E / 2 := by rw [hδ]; field_simp
          linarith
    _ = ENNReal.ofReal (ε * E) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

theorem solution {K : Type*} [Countable K]
    (G : EnergyObservable) (V : K → (G.root.domain →ₗ[ℂ] Hilbert ℕ))
    (hV : ∀ k : K, RelativelyBounded G (V k)) :
    (∀ (k : K) (E : ℝ), 0 < E →
      operatorEnergyNorm G (V k) E ≤ (familyEnergyMass G V E) ^ (1 / 2 : ℝ)) ∧
    (FamilySublinear G V → ∀ k : K, SqrtEnergyInfinitesimal G (V k)) ∧
    (Finite K → (∀ k : K, SqrtEnergyInfinitesimal G (V k)) → FamilySublinear G V) := by
  refine ⟨?_, fun h k => r2_part2 G V h k, fun hf h => ?_⟩
  · intro k E _
    unfold operatorEnergyNorm
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    unfold operatorEnergyMass
    refine iSup_mono (fun u => ?_)
    exact ENNReal.le_tsum (f := fun k => ∑' n : ℕ, ENNReal.ofReal (‖V k (u.val n)‖ ^ 2)) k
  · haveI := hf
    exact r2_part3 G V h

end
