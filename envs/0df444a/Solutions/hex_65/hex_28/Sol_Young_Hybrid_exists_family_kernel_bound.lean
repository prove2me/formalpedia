-- Prove2me | solution 1 for Young.Hybrid.exists_family_kernel_bound
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:15:10.849299+00:00
-- url     : https://prove2.me/submissions/f93afd1c-91fb-4cb4-9998-078cb68346a4

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_70.hex_57.Def_Young_Hybrid_SInftyFam
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_7b.hex_d0.Def_Young_Hybrid_SInftySep
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_f6.hex_5b.Thm_Young_Hybrid_contDiff_fSep
import Theorems.hex_e7.hex_3b.Thm_Young_Hybrid_contDiff_omega0
import Theorems.hex_fb.hex_b1.Thm_Young_Hybrid_fSep_eq_zero
import Theorems.hex_4a.hex_f3.Thm_Young_Hybrid_fourierChar_inner_eit
import Theorems.hex_3a.hex_4f.Thm_Young_Hybrid_isCompact_boxSep
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Theorems.hex_90.hex_e4.Thm_Young_Hybrid_norm_eitPair
import Theorems.hex_13.hex_96.Thm_Young_Hybrid_norm_family_fsep_le
import Theorems.hex_0a.hex_8e.Thm_Young_Hybrid_norm_phase
import Theorems.hex_fa.hex_7f.Thm_Young_Hybrid_separation
import Theorems.hex_a4.hex_97.Thm_Young_Hybrid_tsupport_omega0
import Mathlib

/-!
# The family bound with the separated kernel (blueprint, Prop. 5.5 Step 8)

`norm_family_fsep_le` applied to the separated kernel `fSep ω₀ ω₀ (V/M) s` at `ptSep(M, V, m₁, m₂)`,
`m₁ = u₁v₂`, `m₂ = v₁u₂`: by Fourier inversion (`separation`) and the phase split
(`fourierChar_inner_ptSep`), the kernel has the required form with `τ = (2π/L) Im z`,
`L = min(V/M, 1)`. The result (`exists_family_kernel_bound`) is
`φ(ℓ)|Σ_χ κ_c Σ_{u,v} [orth] A_uχ \bar{A'_vχ} ŵ_T(L(u,v)) f_s(u,v)| ≤
K C (1+|s|)^4 B T L · Δ(R, ℓ, 2s', N) (‖A‖² + ‖A'‖²)` for `s' ≥ max(4T, 2π/L)`, with `C` absolute.
-/

open Finset MeasureTheory Filter Complex
open scoped ComplexConjugate FourierTransform

namespace Young.Hybrid

theorem tsupport_omega0_sub : tsupport omega0 ⊆ Set.Icc (1 / 2) 8 :=
  tsupport_omega0.trans (Set.Icc_subset_Icc le_rfl (by norm_num))



theorem norm_fourier_le_sep {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {s : ℂ} {Fh : ℂ → ℂ}
    (h : ∀ z, (1 + ‖z‖) ^ 4 * ‖Fh z‖ ≤ C₀ * (1 + ‖s‖) ^ 4) (z : ℂ) :
    ‖Fh z‖ ≤ C₀ * (1 + ‖s‖) ^ 4 * ((1 + |z.re|) ^ 2)⁻¹ * ((1 + |z.im|) ^ 2)⁻¹ := by
  have h1 : (1 + |z.re|) ^ 2 * (1 + |z.im|) ^ 2 ≤ (1 + ‖z‖) ^ 4 := by
    have a := Complex.abs_re_le_norm z
    have b := Complex.abs_im_le_norm z
    have e : (1 + ‖z‖) ^ 4 = (1 + ‖z‖) ^ 2 * (1 + ‖z‖) ^ 2 := by ring
    rw [e]
    gcongr
  have hp : 0 < (1 + |z.re|) ^ 2 * (1 + |z.im|) ^ 2 := by positivity
  have h2 : (1 + |z.re|) ^ 2 * (1 + |z.im|) ^ 2 * ‖Fh z‖ ≤ C₀ * (1 + ‖s‖) ^ 4 :=
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (h z)
  rw [mul_assoc, ← mul_inv, le_mul_inv_iff₀ hp]
  linarith



end Young.Hybrid



open Finset MeasureTheory Filter Complex
open scoped ComplexConjugate FourierTransform
open Young
open Young.Hybrid

open scoped Classical in
/-- **The family bound with the separated kernel.** There is an absolute `C` such that, for
`0 ≤ Re s ≤ 2`, `M, V > 0`, `L = min(V/M, 1)` and `Δ(R, ℓ, 2s', N) ≤ D` with
`s' ≥ max(4T, 2π/L)`, the `χ`-family of bilinear forms with the weight
`ŵ_T(L(u,v)) fSep(ptSep(M, V, u₁v₂, v₁u₂))` is at most
`K C (1+|s|)^4 B T L D (‖A‖² + ‖A'‖²)`. -/
theorem solution : ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : YWeight) (T B : ℝ), 0 < T →
    (∀ x, w.w x ≤ B) → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ (R N : ℝ) (κ : ℕ → ℂ) (K : ℝ), (∀ c, ‖κ c‖ ≤ K) →
    ∀ (A A' : ℕ × ℕ → ℂ) (s : ℂ), 0 ≤ s.re → s.re ≤ 2 → ∀ M V : ℝ, 0 < M → 0 < V →
    ∀ sb D : ℝ, 4 * T ≤ sb → 2 * Real.pi / min (V / M) 1 ≤ sb →
    YoungBound allΘ R ℓ (2 * sb) N D →
    (ℓ.totient : ℝ) * ‖∑ x ∈ primFam R ℓ, κ x.1 * ∑ u ∈ pairs N, ∑ v ∈ pairs N,
        if orthCond ℓ u v then twist A x u * conj (twist A' x v) * wHat w T (logRatio u v) *
          fSep omega0 omega0 (V / M) s (ptSep M V (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ)) else 0‖ ≤
      K * (C * (1 + ‖s‖) ^ 4 * B * (T * min (V / M) 1) *
        (D * (∑ u ∈ pairs N, ‖A u‖ ^ 2 + ∑ u ∈ pairs N, ‖A' u‖ ^ 2))) := by
  obtain ⟨C₀, hC₀, hsep⟩ := separation contDiff_omega0 tsupport_omega0_sub contDiff_omega0
    tsupport_omega0
  set Iσ : ℝ := ∫ σ : ℝ, ((1 + |σ|) ^ 2)⁻¹ with hIσ
  have hI0 : 0 ≤ Iσ := integral_nonneg fun σ ↦ by positivity
  refine ⟨16 * C₀ * Iσ / Real.pi, by positivity, ?_⟩
  intro w T B hT hB ℓ hℓ R N κ K hκ A A' s hs0 hs2 M V hM hV sb D hs4 hsc hY
  have hL : 0 < min (V / M) 1 := lt_min (div_pos hV hM) one_pos
  set L := min (V / M) 1 with hLdef
  set c : ℝ := 2 * Real.pi / L with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨hFi, hinv, hFb⟩ := hsep (V / M) (div_pos hV hM) s hs0 hs2
  set Fh := 𝓕 (fSep omega0 omega0 (V / M) s) with hFh
  have hfi : Integrable (fSep omega0 omega0 (V / M) s) :=
    (contDiff_fSep contDiff_omega0 contDiff_omega0 tsupport_omega0 (V / M) s).continuous
      |>.integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_boxSep fun z hz ↦
        fSep_eq_zero tsupport_omega0_sub tsupport_omega0 (div_pos hV hM) s hz)
  have hFc : Continuous Fh := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    continuous_inner hfi
  set cw : ℂ → ℂ := fun z ↦
    phase (-(z.re * Real.log M) - z.im / L * Real.log (1 + V / M / 16)) with hcw
  set ψ : ℝ → ℕ × ℕ → ℂ := fun σ u ↦ phase (σ * Real.log u.2) with hψ
  set ψ' : ℝ → ℕ × ℕ → ℂ := fun σ v ↦ phase (-(σ * Real.log v.1)) with hψ'
  have hcont : ∀ u v : ℕ × ℕ, Continuous fun z : ℂ ↦ cw z * ((eitPair (c * z.im) u * ψ z.re u) *
      conj (eitPair (c * z.im) v * ψ' z.re v)) := fun u v ↦ by
    simp only [hcw, hψ, hψ', phase, eitPair]
    fun_prop
  have hnorm1 : ∀ u v (z : ℂ), ‖cw z * ((eitPair (c * z.im) u * ψ z.re u) *
      conj (eitPair (c * z.im) v * ψ' z.re v))‖ = 1 := fun u v z ↦ by
    simp only [hcw, hψ, hψ', norm_mul, Complex.norm_conj, norm_phase, norm_eitPair, mul_one]
  have hint : ∀ u v, Integrable fun z : ℂ ↦ cw z * ((eitPair (c * z.im) u * ψ z.re u) *
      conj (eitPair (c * z.im) v * ψ' z.re v)) * Fh z := fun u v ↦
    hFi.bdd_mul (c := 1) (hcont u v).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ (hnorm1 u v z).le)
  have hf : ∀ u ∈ pairs N, ∀ v ∈ pairs N,
      fSep omega0 omega0 (V / M) s (ptSep M V (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ)) =
        ∫ z : ℂ, cw z * ((eitPair (c * z.im) u * ψ z.re u) *
          conj (eitPair (c * z.im) v * ψ' z.re v)) * Fh z := by
    intro u hu v hv
    obtain ⟨hu1, hu2, -⟩ := mem_pairs hu
    obtain ⟨hv1, hv2, -⟩ := mem_pairs hv
    rw [hinv]
    congr 1; ext z
    rw [Circle.smul_def, smul_eq_mul, fourierChar_inner_eit hM z (by omega) (by omega) (by omega)
      (by omega)]
  have h := norm_family_fsep_le w hT hB hℓ R N κ hκ A A' Fh hFc.measurable
    (norm_fourier_le_sep hC₀ hFb) cw (fun z ↦ by simp only [hcw, norm_phase]; exact le_rfl)
    ψ ψ' (fun σ u ↦ norm_phase _) (fun σ v ↦ norm_phase _) hc0 hint _ hf hs4 hsc hY
  rw [← hIσ] at h
  refine h.trans (le_of_eq ?_)
  rw [hc]
  field_simp
  ring
