-- Prove2me | solution 1 for Young.Hybrid.fourierChar_inner_eit
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:02:38.100285+00:00
-- url     : https://prove2.me/submissions/e010784c-e8b2-4db8-ac80-1a9baab0e0be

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
import Theorems.hex_cc.hex_1d.Thm_Young_Hybrid_fourierChar_inner_ptSep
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









end Young.Hybrid



open Finset MeasureTheory Filter Complex
open scoped ComplexConjugate FourierTransform
open Young
open Young.Hybrid

/-- The phase split in the `eitPair` form: `e(⟨z, ptSep⟩) = c(z) · ((u₁/u₂)^{iτ} e(σ log u₂)) ·
\bar{((v₁/v₂)^{iτ} e(−σ log v₁))}` with `τ = (2π/L) Im z`, `σ = Re z`. -/
theorem solution {M V : ℝ} (hM : 0 < M) (z : ℂ) {u v : ℕ × ℕ}
    (hu1 : 0 < u.1) (hu2 : 0 < u.2) (hv1 : 0 < v.1) (hv2 : 0 < v.2) :
    ((𝐞 (inner ℝ z (ptSep M V (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ))) : Circle) : ℂ) =
      phase (-(z.re * Real.log M) - z.im / min (V / M) 1 * Real.log (1 + V / M / 16)) *
        ((eitPair (2 * Real.pi / min (V / M) 1 * z.im) u * phase (z.re * Real.log u.2)) *
          conj (eitPair (2 * Real.pi / min (V / M) 1 * z.im) v *
            phase (-(z.re * Real.log v.1)))) := by
  rw [fourierChar_inner_ptSep hM z hu1 hu2 hv1 hv2]
  congr 2
  · unfold eitPair phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  · congr 1
    unfold eitPair phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
