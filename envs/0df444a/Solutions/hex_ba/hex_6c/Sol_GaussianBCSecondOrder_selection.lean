-- Prove2me | solution 1 for GaussianBCSecondOrder.selection
-- status  : ACCEPTED   (prove)
-- author  : @Glitzy
-- created : 2026-11-27T15:55:49.318896+00:00
-- url     : https://prove2.me/submissions/e1ee96e3-06e6-49e8-b64e-8f5ef78acc76

import Mathlib
import Definitions.hex_8d.hex_2b.Def_GaussianBCSecondOrder_Codes

open MeasureTheory ProbabilityTheory Filter Topology

namespace GaussianBCSecondOrder

namespace Selection

/-! ### Counting -/

/-- Counting step of Lemma 8. Let `s` be an `M₁ × M₂` array with entries at most `1` and average
at least `B + D`, where `θ (1 - B) ≤ D`, and let `q` be nonnegative weights on the columns with
total at most `1`. Then some column `k` has weight at most `2 / (θ M₂)` and contains at least
`θ M₁ / 2` entries that are at least `B`. -/
theorem exists_center {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (s : Fin M₁ → Fin M₂ → ℝ)
    (hs1 : ∀ a b, s a b ≤ 1) (q : Fin M₂ → ℝ) (hq : ∀ k, 0 ≤ q k) (hqsum : ∑ k, q k ≤ 1)
    (B D θ : ℝ) (hB : B < 1) (hθ : 0 < θ) (hθB : θ * (1 - B) ≤ D)
    (hsum : M₁ * M₂ * (B + D) ≤ ∑ m₁, ∑ m₂, s m₁ m₂) :
    ∃ k, θ / 2 * M₁ ≤ ((Finset.univ.filter fun m₁ => B ≤ s m₁ k).card : ℝ) ∧
      q k ≤ 2 / (θ * M₂) := by
  classical
  have hM₁' : (0 : ℝ) < M₁ := by exact_mod_cast hM₁
  have hM₂' : (0 : ℝ) < M₂ := by exact_mod_cast hM₂
  set cnt : Fin M₂ → ℝ := fun k => ((Finset.univ.filter fun m₁ => B ≤ s m₁ k).card : ℝ) with hcnt
  -- each column sum is at most `M₁ B + (1 - B) cnt`
  have hcol : ∀ k, ∑ m₁, s m₁ k ≤ M₁ * B + (1 - B) * cnt k := by
    intro k
    have h1 : ∀ m₁, s m₁ k ≤ B + (1 - B) * (if B ≤ s m₁ k then (1 : ℝ) else 0) := by
      intro m₁
      split_ifs with h
      · have := hs1 m₁ k
        linarith
      · push Not at h
        linarith
    have h2 : ∑ m₁ : Fin M₁, (B + (1 - B) * (if B ≤ s m₁ k then (1 : ℝ) else 0)) =
        M₁ * B + (1 - B) * cnt k := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
      simp [hcnt]
    rw [← h2]
    exact Finset.sum_le_sum fun m₁ _ => h1 m₁
  -- hence the number of entries that are at least `B` is at least `θ M₁ M₂`
  have htotal : θ * M₁ * M₂ ≤ ∑ k, cnt k := by
    have h1 : (M₁ : ℝ) * M₂ * (B + D) ≤ ∑ k : Fin M₂, ((M₁ : ℝ) * B + (1 - B) * cnt k) := by
      refine le_trans hsum ?_
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun k _ => hcol k
    have h2 : ∑ k : Fin M₂, ((M₁ : ℝ) * B + (1 - B) * cnt k) =
        M₂ * (M₁ * B) + (1 - B) * ∑ k, cnt k := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h2] at h1
    have h3 : (M₁ : ℝ) * M₂ * (θ * (1 - B)) ≤ M₁ * M₂ * D :=
      mul_le_mul_of_nonneg_left hθB (by positivity)
    have h4 : θ * M₁ * M₂ * (1 - B) ≤ (∑ k, cnt k) * (1 - B) := by nlinarith
    exact le_of_mul_le_mul_right h4 (by linarith)
  -- few columns are heavy
  have hheavy : (M₁ : ℝ) * ((Finset.univ.filter fun k => 2 / (θ * M₂) < q k).card : ℝ) ≤
      θ * M₁ * M₂ / 2 := by
    have h1 : ∀ k, 2 / (θ * M₂) * (if 2 / (θ * M₂) < q k then (1 : ℝ) else 0) ≤ q k := by
      intro k
      split_ifs with h
      · linarith
      · have := hq k
        linarith
    have h2 : 2 / (θ * M₂) * ((Finset.univ.filter fun k => 2 / (θ * M₂) < q k).card : ℝ) ≤ 1 := by
      refine le_trans ?_ hqsum
      rw [← Finset.sum_boole, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => h1 k
    have h3 : ((Finset.univ.filter fun k => 2 / (θ * M₂) < q k).card : ℝ) ≤ θ * M₂ / 2 := by
      have hpos : (0 : ℝ) < θ * M₂ := by positivity
      rw [div_mul_eq_mul_div, div_le_one hpos] at h2
      linarith
    nlinarith
  by_contra hcon
  push Not at hcon
  have hcnt_le : ∀ k, cnt k ≤ M₁ := by
    intro k
    have : (Finset.univ.filter fun m₁ => B ≤ s m₁ k).card ≤ M₁ := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin M₁)) fun m₁ => B ≤ s m₁ k
    have h' : cnt k = ((Finset.univ.filter fun m₁ => B ≤ s m₁ k).card : ℝ) := rfl
    rw [h']
    exact_mod_cast this
  have hstrict : ∀ k, cnt k <
      θ / 2 * M₁ + (M₁ : ℝ) * (if 2 / (θ * M₂) < q k then (1 : ℝ) else 0) := by
    intro k
    have hpos : 0 < θ / 2 * M₁ := by positivity
    split_ifs with h
    · have := hcnt_le k
      linarith
    · have : cnt k < θ / 2 * M₁ := by
        by_contra h'
        push Not at h'
        exact h (hcon k h')
      linarith
  have hne : (Finset.univ : Finset (Fin M₂)).Nonempty := ⟨⟨0, hM₂⟩, Finset.mem_univ _⟩
  have hlt : ∑ k, cnt k < ∑ k : Fin M₂,
      (θ / 2 * M₁ + (M₁ : ℝ) * (if 2 / (θ * M₂) < q k then (1 : ℝ) else 0)) :=
    Finset.sum_lt_sum_of_nonempty hne fun k _ => hstrict k
  have hboole : ∑ k : Fin M₂, (M₁ : ℝ) * (if 2 / (θ * M₂) < q k then (1 : ℝ) else 0) =
      M₁ * ((Finset.univ.filter fun k => 2 / (θ * M₂) < q k).card : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_boole]
  rw [Finset.sum_add_distrib, hboole] at hlt
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  nlinarith

/-! ### Gaussian measures -/

/-- The covariance matrix of a noise pair is positive semidefinite. -/
theorem noiseCov_posSemidef (S₁ S₂ ρ : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) : (noiseCov S₁ S₂ ρ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [noiseCov, Matrix.conjTranspose]
  · simp [noiseCov, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have e : x 0 * (S₁⁻¹ * x 0 + ρ / √(S₁ * S₂) * x 1) + x 1 * (ρ / √(S₁ * S₂) * x 0 + S₂⁻¹ * x 1) =
        (x 0 / √S₁ + ρ * (x 1 / √S₂)) ^ 2 + (1 - ρ ^ 2) * (x 1 / √S₂) ^ 2 := by
      have h1 : S₁⁻¹ = (√S₁)⁻¹ ^ 2 := by rw [inv_pow, Real.sq_sqrt hS₁.le]
      have h2 : S₂⁻¹ = (√S₂)⁻¹ ^ 2 := by rw [inv_pow, Real.sq_sqrt hS₂.le]
      have h3 : 0 < √S₁ := Real.sqrt_pos.2 hS₁
      have h4 : 0 < √S₂ := Real.sqrt_pos.2 hS₂
      rw [Real.sqrt_mul hS₁.le, h1, h2]
      field_simp
      ring
    rw [e]
    have : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
    positivity

/-- Absolute continuity passes to finite product measures. -/
theorem pi_const_absolutelyContinuous {μ ν : Measure ℝ} [SigmaFinite μ] [SigmaFinite ν]
    (h : μ ≪ ν) :
    ∀ n : ℕ, Measure.pi (fun _ : Fin n => μ) ≪ Measure.pi (fun _ : Fin n => ν)
  | 0 => by
    rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | n + 1 => by
    have hμ := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
    have hν := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0
    have ih := pi_const_absolutelyContinuous h n
    have hprod : μ.prod (Measure.pi fun _ : Fin n => μ) ≪ ν.prod (Measure.pi fun _ : Fin n => ν) :=
      h.prod ih
    intro t ht
    have ht' : t = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) ⁻¹'
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm ⁻¹' t) := by
      ext x
      simp
    rw [ht'] at ht ⊢
    rw [hμ.measure_preimage_equiv]
    rw [hν.measure_preimage_equiv] at ht
    exact hprod ht

/-- The receiver-2 noise vector has independent `N(0, 1/S₂)` coordinates. -/
theorem map_noiseLaw (S₁ S₂ ρ : ℝ) (n : ℕ) (hPSD : (noiseCov S₁ S₂ ρ).PosSemidef) :
    (noiseLaw S₁ S₂ ρ n).map (fun z i => z i 1) =
      Measure.pi (fun _ : Fin n => gaussianReal 0 (1 / S₂).toNNReal) := by
  have h1 : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (noiseCov S₁ S₂ ρ)).map
      (fun w => w 1) = gaussianReal 0 (1 / S₂).toNNReal := by
    have := (measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 2))) hPSD (i := (1 : Fin 2))).map_eq
    simpa [noiseCov] using this
  have : ∀ _ : Fin n, SigmaFinite
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (noiseCov S₁ S₂ ρ)).map
        (fun w => w 1)) := fun _ => by
    rw [h1]
    infer_instance
  have key := Measure.pi_map_pi
    (μ := fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (noiseCov S₁ S₂ ρ))
    (f := fun (_ : Fin n) (w : EuclideanSpace ℝ (Fin 2)) => w 1) (fun _ => by fun_prop)
  simp_rw [h1] at key
  exact key

/-- `N(0, c Iₙ)` is the law of `n` independent `N(0, c)` coordinates. -/
theorem multivariateGaussian_smul_one (n : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (c • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (Measure.pi (fun _ : Fin n => gaussianReal 0 c.toNNReal)).map (WithLp.toLp 2) := by
  have hPSD : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hc
  apply Measure.ext_of_charFun (E := EuclideanSpace ℝ (Fin n))
  ext t
  rw [charFun_multivariateGaussian hPSD, charFun_pi]
  simp_rw [charFun_gaussianReal]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, mul_zero, zero_sub,
    Real.coe_toNNReal c hc]
  rw [← Complex.exp_sum, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
  congr 1
  simp [dotProduct, Finset.sum_div, Finset.mul_sum, pow_two]

/-- A decoding region of receiver 2 that is hit with positive probability when some codeword is
sent has positive probability under `Q₀ = N(0, (1 + 1/S₂) Iₙ)`. -/
theorem Q0_pos (S₁ S₂ ρ : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    {n M₁ M₂ : ℕ} (c : Code n M₁ M₂) (m₁ : Fin M₁) (k : Fin M₂)
    (hpos : 0 < c.condSuccess S₁ S₂ ρ m₁ k) :
    0 < (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      ((1 + 1 / S₂) • (1 : Matrix (Fin n) (Fin n) ℝ))).real (c.decoder₂ ⁻¹' {k}) := by
  have hPSD := noiseCov_posSemidef S₁ S₂ ρ hS₁ hS₂ hρ
  have hprob : IsProbabilityMeasure (noiseLaw S₁ S₂ ρ n) := by
    unfold noiseLaw
    infer_instance
  have hBm : MeasurableSet (c.decoder₂ ⁻¹' {k}) := c.measurable_decoder₂ (measurableSet_singleton k)
  set C : Set (Fin n → ℝ) := (WithLp.toLp 2) ⁻¹' (c.decoder₂ ⁻¹' {k}) with hC
  have hCm : MeasurableSet C := hBm.preimage (by fun_prop)
  have hw : (1 + 1 / S₂).toNNReal ≠ 0 := by
    have : 0 < 1 + 1 / S₂ := by positivity
    exact (Real.toNNReal_pos.2 this).ne'
  have hv : (1 / S₂).toNNReal ≠ 0 := by
    have : 0 < 1 / S₂ := by positivity
    exact (Real.toNNReal_pos.2 this).ne'
  by_contra hcon
  have hzero : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      ((1 + 1 / S₂) • (1 : Matrix (Fin n) (Fin n) ℝ))) (c.decoder₂ ⁻¹' {k}) = 0 := by
    have h0 := le_antisymm (not_lt.1 hcon) measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0
  rw [multivariateGaussian_smul_one n _ (by positivity),
    Measure.map_apply (by fun_prop) hBm] at hzero
  have hvol : (volume : Measure (Fin n → ℝ)) C = 0 := by
    rw [volume_pi]
    exact pi_const_absolutelyContinuous (gaussianReal_absolutelyContinuous' 0 hw) n hzero
  have hvol' : (volume : Measure (Fin n → ℝ))
      ((fun u => (c.encoder m₁ k).ofLp + u) ⁻¹' C) = 0 := by
    rw [measure_preimage_add]
    exact hvol
  have hpi : Measure.pi (fun _ : Fin n => gaussianReal 0 (1 / S₂).toNNReal)
      ((fun u => (c.encoder m₁ k).ofLp + u) ⁻¹' C) = 0 := by
    rw [volume_pi] at hvol'
    exact pi_const_absolutelyContinuous (gaussianReal_absolutelyContinuous 0 hv) n hvol'
  rw [← map_noiseLaw S₁ S₂ ρ n hPSD, Measure.map_apply (by fun_prop)
    (hCm.preimage (measurable_const_add _))] at hpi
  have hle : c.condSuccess S₁ S₂ ρ m₁ k ≤ 0 := by
    unfold Code.condSuccess
    have hsub : {z : Fin n → EuclideanSpace ℝ (Fin 2) |
        c.decoder₁ (c.encoder m₁ k + noiseVec 0 z) = m₁ ∧
          c.decoder₂ (c.encoder m₁ k + noiseVec 1 z) = k} ⊆
        (fun z i => z i 1) ⁻¹' ((fun u => (c.encoder m₁ k).ofLp + u) ⁻¹' C) := by
      intro z hz
      have h2 := hz.2
      have heq : c.encoder m₁ k + noiseVec 1 z =
          WithLp.toLp 2 ((c.encoder m₁ k).ofLp + fun i => z i 1) := by
        ext i
        simp [noiseVec]
      rw [heq] at h2
      exact h2
    calc (noiseLaw S₁ S₂ ρ n).real _ ≤ (noiseLaw S₁ S₂ ρ n).real _ :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ = 0 := by simp [Measure.real, hpi]
  linarith

end Selection

end GaussianBCSecondOrder

open GaussianBCSecondOrder GaussianBCSecondOrder.Selection

theorem solution (S₁ S₂ ρ α ε ζ : ℝ) (hS₂ : 0 < S₂) (hS : S₂ < S₁)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hε : 0 < ε) (hζ : 0 < ζ) (hεζ : ε + ζ < 1)
    (n M₁ M₂ : ℕ) (code : Code n M₁ M₂)
    (_henergy : ∀ m₁ m₂, ‖code.encoder m₁ m₂‖ ^ 2 = (n : ℝ))
    (hsucc : 1 - ε - ζ / 2 ≤ code.avgSuccess S₁ S₂ ρ) :
    ∃ (k : Fin M₂) (I : Finset (Fin M₁)), I.Nonempty ∧
      (∀ m₁ ∈ I, 1 - ε - ζ ≤ code.condSuccess S₁ S₂ ρ m₁ k) ∧
      ζ / (2 * (ε + ζ)) / 2 * M₁ ≤ (I.card : ℝ) ∧
      0 < (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            ((1 + 1 / S₂) • (1 : Matrix (Fin n) (Fin n) ℝ))).real (code.decoder₂ ⁻¹' {k}) ∧
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            ((1 + 1 / S₂) • (1 : Matrix (Fin n) (Fin n) ℝ))).real (code.decoder₂ ⁻¹' {k}) ≤
        2 / (ζ / (2 * (ε + ζ)) * M₂) ∧
      1 - ε - ζ ≤ (1 / (I.card : ℝ)) * ∑ m₁ ∈ I, code.condSuccess S₁ S₂ ρ m₁ k ∧
      Real.log M₁ + mu S₁ S₂ α * Real.log M₂ -
          (1 + mu S₁ S₂ α) * Real.log (2 / (ζ / (2 * (ε + ζ)))) ≤
        Real.log (I.card : ℝ) - mu S₁ S₂ α *
          Real.log ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            ((1 + 1 / S₂) • (1 : Matrix (Fin n) (Fin n) ℝ))).real (code.decoder₂ ⁻¹' {k})) := by
  classical
  -- the message sets are nonempty because the decoders take values in them
  have hM₁ : 0 < M₁ := Fin.pos (code.decoder₁ 0)
  have hM₂ : 0 < M₂ := Fin.pos (code.decoder₂ 0)
  have hM₁' : (0 : ℝ) < M₁ := by exact_mod_cast hM₁
  have hM₂' : (0 : ℝ) < M₂ := by exact_mod_cast hM₂
  have hS₁ : 0 < S₁ := hS₂.trans hS
  have hprob : IsProbabilityMeasure (noiseLaw S₁ S₂ ρ n) := by
    unfold noiseLaw
    infer_instance
  have hθ : 0 < ζ / (2 * (ε + ζ)) := by positivity
  have hθB : ζ / (2 * (ε + ζ)) * (1 - (1 - ε - ζ)) ≤ ζ / 2 := by
    have : ζ / (2 * (ε + ζ)) * (1 - (1 - ε - ζ)) = ζ / 2 := by
      field_simp
      ring
    linarith
  have hpos : (0 : ℝ) < M₁ * M₂ := by positivity
  have hsum : (M₁ : ℝ) * M₂ * ((1 - ε - ζ) + ζ / 2) ≤
      ∑ m₁, ∑ m₂, code.condSuccess S₁ S₂ ρ m₁ m₂ := by
    have h := mul_le_mul_of_nonneg_left hsucc hpos.le
    unfold Code.avgSuccess at h
    rw [← mul_assoc, mul_one_div_cancel hpos.ne', one_mul] at h
    have e : (1 - ε - ζ) + ζ / 2 = 1 - ε - ζ / 2 := by ring
    rw [e]
    exact h
  have hqsum : ∑ k, (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      ((1 + 1 / S₂) • (1 : Matrix (Fin n) (Fin n) ℝ))).real (code.decoder₂ ⁻¹' {k}) ≤ 1 := by
    rw [sum_measureReal_preimage_singleton _
      (fun y _ => code.measurable_decoder₂ (measurableSet_singleton y))]
    exact measureReal_le_one
  obtain ⟨k, hk, hqk⟩ := exists_center hM₁ hM₂ (fun a b => code.condSuccess S₁ S₂ ρ a b)
    (fun _ _ => measureReal_le_one)
    (fun k => (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      ((1 + 1 / S₂) • (1 : Matrix (Fin n) (Fin n) ℝ))).real (code.decoder₂ ⁻¹' {k}))
    (fun _ => measureReal_nonneg) hqsum (1 - ε - ζ) (ζ / 2) (ζ / (2 * (ε + ζ))) (by linarith)
    hθ hθB hsum
  have hcard : (0 : ℝ) < ((Finset.univ.filter fun m₁ =>
      1 - ε - ζ ≤ code.condSuccess S₁ S₂ ρ m₁ k).card : ℝ) :=
    lt_of_lt_of_le (by positivity) hk
  have hne : (Finset.univ.filter fun m₁ =>
      1 - ε - ζ ≤ code.condSuccess S₁ S₂ ρ m₁ k).Nonempty :=
    Finset.card_pos.1 (by exact_mod_cast hcard)
  have hI : ∀ m₁ ∈ Finset.univ.filter fun m₁ =>
      1 - ε - ζ ≤ code.condSuccess S₁ S₂ ρ m₁ k,
      1 - ε - ζ ≤ code.condSuccess S₁ S₂ ρ m₁ k := fun m₁ hm => (Finset.mem_filter.1 hm).2
  obtain ⟨m₀, hm₀⟩ := hne
  have hq0 := Q0_pos S₁ S₂ ρ hS₁ hS₂ hρ code m₀ k (by linarith [hI m₀ hm₀])
  have hμ : 0 ≤ mu S₁ S₂ α := by
    unfold mu GaussianBCSecondOrder.condVar
    have := hα.1
    positivity
  refine ⟨k, _, ⟨m₀, hm₀⟩, hI, hk, hq0, hqk, ?_, ?_⟩
  · rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hcard]
    have := Finset.card_nsmul_le_sum _ _ _ hI
    rw [nsmul_eq_mul] at this
    linarith
  · have h1 := Real.log_le_log (by positivity) hk
    have h2 := Real.log_le_log hq0 hqk
    have hθ' := hθ.ne'
    have e1 : Real.log (ζ / (2 * (ε + ζ)) / 2 * M₁) =
        Real.log (ζ / (2 * (ε + ζ))) - Real.log 2 + Real.log M₁ := by
      rw [Real.log_mul (by positivity) hM₁'.ne', Real.log_div hθ' (by norm_num)]
    have e2 : Real.log (2 / (ζ / (2 * (ε + ζ)) * M₂)) =
        Real.log 2 - (Real.log (ζ / (2 * (ε + ζ))) + Real.log M₂) := by
      rw [Real.log_div (by norm_num) (by positivity), Real.log_mul hθ' hM₂'.ne']
    have e3 : Real.log (2 / (ζ / (2 * (ε + ζ)))) =
        Real.log 2 - Real.log (ζ / (2 * (ε + ζ))) := by
      rw [Real.log_div (by norm_num) hθ']
    rw [e1] at h1
    rw [e2] at h2
    rw [e3]
    have h3 := mul_le_mul_of_nonneg_left h2 hμ
    linarith
