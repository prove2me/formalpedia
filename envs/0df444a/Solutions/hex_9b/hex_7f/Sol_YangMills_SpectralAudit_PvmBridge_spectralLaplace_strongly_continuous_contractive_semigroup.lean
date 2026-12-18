-- Prove2me | solution 1 for YangMills.SpectralAudit.PvmBridge.spectralLaplace_strongly_continuous_contractive_semigroup
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-18T07:59:57.438764+00:00
-- url     : https://prove2.me/submissions/bb99b65a-9448-4e61-9b8b-419de22de83b

import Definitions.hex_71.hex_44.Def_YangMillsPvmLaplaceGenerator_Defs
import Definitions.hex_64.hex_07.Def_Spectral_PVM_Unbounded
import Theorems.hex_66.hex_07.Thm_PVM_integral_mul
import Theorems.hex_93.hex_2c.Thm_PVM_proj_union
import Theorems.hex_cc.hex_22.Thm_PVM_integral_sub
import Theorems.hex_68.hex_ec.Thm_PVM_norm_integral_le
import Theorems.hex_20.hex_ba.Thm_PVM_simpleIntegral_piecewise_const
import Theorems.hex_df.hex_aa.Thm_PVM_tendsto_simpleIntegral_of_tendstoUniformly

open YangMills.SpectralAudit.PvmBridge

open MeasureTheory Set Filter Function Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]


/-- For a genuine projection-valued measure, annihilation of a vector at a measurable set
is equivalent to nullity of the scalar spectral measure at that set. -/
private theorem proj_apply_eq_zero_iff_scalarMeasure_eq_zero [CompleteSpace E]
    (E_pvm : PVM E) (x : E) (S : Set ℝ) (hS : MeasurableSet S) :
    E_pvm.proj S x = 0 ↔ E_pvm.scalarMeasure x S = 0 := by
  rw [E_pvm.scalarMeasure_apply x S hS, E_pvm.scalarContent_eq_norm_sq x S hS]
  constructor
  · intro hx
    simp [hx]
  · intro hmass
    have hzero : ‖E_pvm.proj S x‖ ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hmass
    have hsq : ‖E_pvm.proj S x‖ ^ 2 = 0 := le_antisymm hzero (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)


/-- The cutoff Laplace kernel has the pointwise semigroup law. -/
private theorem nonnegativeLaplaceKernel_mul (s t r : ℝ) :
    nonnegativeLaplaceKernel s r * nonnegativeLaplaceKernel t r =
      nonnegativeLaplaceKernel (s + t) r := by
  by_cases hr : r ∈ Ici (0 : ℝ)
  · simp only [nonnegativeLaplaceKernel, Set.indicator_of_mem hr,
      ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  · simp [nonnegativeLaplaceKernel, Set.indicator_of_notMem hr]

/-- The cutoff Laplace spectral operators satisfy multiplication in forward time. -/
private theorem spectralLaplace_mul [CompleteSpace E]
    (E_pvm : PVM E) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    spectralLaplace E_pvm s hs * spectralLaplace E_pvm t ht =
      spectralLaplace E_pvm (s + t) (add_nonneg hs ht) := by
  have hk : (nonnegativeLaplaceKernel s * nonnegativeLaplaceKernel t) =
      nonnegativeLaplaceKernel (s + t) := by
    funext r
    exact nonnegativeLaplaceKernel_mul s t r
  have hb : ∃ C, ∀ r, ‖(nonnegativeLaplaceKernel s * nonnegativeLaplaceKernel t) r‖ ≤ C := by
    refine ⟨1, fun r => ?_⟩
    change ‖nonnegativeLaplaceKernel s r * nonnegativeLaplaceKernel t r‖ ≤ 1
    rw [nonnegativeLaplaceKernel_mul]
    exact norm_nonnegativeLaplaceKernel_le_one (add_nonneg hs ht) r
  simpa only [spectralLaplace, hk] using
    (E_pvm.integral_mul (nonnegativeLaplaceKernel s) (nonnegativeLaplaceKernel t)
      (measurable_nonnegativeLaplaceKernel s) (measurable_nonnegativeLaplaceKernel t)
      ⟨1, norm_nonnegativeLaplaceKernel_le_one hs⟩
      ⟨1, norm_nonnegativeLaplaceKernel_le_one ht⟩ hb).symm

/-- The bounded cutoff Laplace spectral operator is a contraction for every
nonnegative forward time. -/
private theorem norm_spectralLaplace_le_one [CompleteSpace E]
    (E_pvm : PVM E) (t : ℝ) (ht : 0 ≤ t) :
    ‖spectralLaplace E_pvm t ht‖ ≤ 1 := by
  exact E_pvm.norm_integral_le _ _ (norm_nonnegativeLaplaceKernel_le_one ht)

/-- At time zero, the cutoff Laplace spectral integral is projection onto the
nonnegative sector. -/
private theorem spectralLaplace_zero [CompleteSpace E] (E_pvm : PVM E) :
    spectralLaplace E_pvm 0 (le_refl 0) = E_pvm.proj (Ici 0) := by
  let s : SimpleFunc ℝ ℂ :=
    SimpleFunc.piecewise (Ici 0) measurableSet_Ici
      (SimpleFunc.const ℝ 1) (SimpleFunc.const ℝ 0)
  have hs (r : ℝ) : s r = nonnegativeLaplaceKernel 0 r := by
    dsimp only [s]
    by_cases hr : r ∈ Ici (0 : ℝ)
    · simp [SimpleFunc.piecewise_apply, hr, nonnegativeLaplaceKernel]
    · simp [SimpleFunc.piecewise_apply, hr, nonnegativeLaplaceKernel]
  have hU : TendstoUniformly (fun (_n : ℕ) (r : ℝ) => s r)
      (nonnegativeLaplaceKernel 0) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    apply Eventually.of_forall
    intro n r
    rw [hs r, dist_self]
    exact hε
  have hlim := E_pvm.tendsto_simpleIntegral_of_tendstoUniformly
    (nonnegativeLaplaceKernel 0) (measurable_nonnegativeLaplaceKernel 0)
    ⟨1, norm_nonnegativeLaplaceKernel_le_one (le_refl 0)⟩ (fun _n : ℕ => s) hU
  apply tendsto_nhds_unique hlim
  have hsint : E_pvm.simpleIntegral s = E_pvm.proj (Ici 0) := by
    simpa only [one_smul] using E_pvm.simpleIntegral_piecewise_const (Ici 0) measurableSet_Ici 1
  simpa only [hsint] using
    (tendsto_const_nhds : Tendsto (fun _n : ℕ => E_pvm.proj (Ici 0)) atTop
      (nhds (E_pvm.proj (Ici 0))))

/-- Null negative scalar spectrum fixes the vector under projection onto the
nonnegative sector. -/
private theorem proj_nonnegSector_eq_self_of_scalarMeasure_Iio_zero [CompleteSpace E]
    (E_pvm : PVM E) (x : E) (hsupport : E_pvm.scalarMeasure x (Iio 0) = 0) :
    E_pvm.proj (Ici 0) x = x := by
  have hzero : E_pvm.proj (Iio 0) x = 0 :=
    (proj_apply_eq_zero_iff_scalarMeasure_eq_zero E_pvm x (Iio 0) measurableSet_Iio).mpr hsupport
  have hdisj : Disjoint (Iio (0 : ℝ)) (Ici 0) := by
    apply Set.disjoint_left.mpr
    intro r hneg hnonneg
    change r < 0 at hneg
    change 0 ≤ r at hnonneg
    linarith
  have hsum : E_pvm.proj (Iio 0) + E_pvm.proj (Ici 0) = 1 := by
    rw [← E_pvm.proj_union measurableSet_Iio measurableSet_Ici hdisj]
    have hunion : Iio (0 : ℝ) ∪ Ici 0 = Set.univ := by
      ext r
      simp
    rw [hunion, E_pvm.univ]
  have happ := congrArg (fun T : E →L[ℂ] E => T x) hsum
  simpa only [add_apply, hzero, zero_add, one_apply_eq_self] using happ

/-- On a vector with nonnegative scalar spectral support, time zero acts by
the identity. -/
private theorem spectralLaplace_zero_apply_of_support [CompleteSpace E]
    (E_pvm : PVM E) (x : E) (hsupport : E_pvm.scalarMeasure x (Iio 0) = 0) :
    spectralLaplace E_pvm 0 (le_refl 0) x = x := by
  rw [spectralLaplace_zero]
  exact proj_nonnegSector_eq_self_of_scalarMeasure_Iio_zero E_pvm x hsupport


/-- Norm-square convergence to zero in `ENNReal.ofReal` implies convergence in
any normed space.  This makes the PVM's exact squared-error identity directly
usable for strong operator convergence. -/
private theorem tendsto_of_tendsto_ofReal_norm_sq_sub_zero
    {ι : Type*} {l : Filter ι} {u : ι → E} {y : E}
    (h : Tendsto (fun i => ENNReal.ofReal (‖u i - y‖ ^ 2)) l (𝓝 0)) :
    Tendsto u l (𝓝 y) := by
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have hsq : Tendsto (fun i => ‖u i - y‖ ^ 2) l (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_zero] using hreal
  have hnorm := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_zero] using hnorm

/-- Two nonnegative-time cutoff Laplace kernels differ by at most two. -/
private theorem norm_nonnegativeLaplaceKernel_sub_le_two
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (r : ℝ) :
    ‖nonnegativeLaplaceKernel s r - nonnegativeLaplaceKernel t r‖ ≤ 2 := by
  calc
    _ ≤ ‖nonnegativeLaplaceKernel s r‖ + ‖nonnegativeLaplaceKernel t r‖ :=
      norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add
      (norm_nonnegativeLaplaceKernel_le_one hs r)
      (norm_nonnegativeLaplaceKernel_le_one ht r)
    _ = 2 := by norm_num

/-- Scalar dominated convergence identifies the squared norm of the difference
between the spectral Laplace operator at time `t` and at time zero. -/
private theorem ofReal_norm_sq_spectralLaplace_sub_zero [CompleteSpace E]
    (E_pvm : PVM E) (x : E) (t : NNReal) :
    ENNReal.ofReal
        (‖spectralLaplace E_pvm (t : ℝ) t.coe_nonneg x -
          spectralLaplace E_pvm 0 (le_refl 0) x‖ ^ 2) =
      ∫⁻ r, ‖nonnegativeLaplaceKernel (t : ℝ) r - nonnegativeLaplaceKernel 0 r‖₊ ^ 2
        ∂(E_pvm.scalarMeasure x) := by
  let f : ℝ → ℂ := nonnegativeLaplaceKernel (t : ℝ) - nonnegativeLaplaceKernel 0
  have hf : Measurable f := (measurable_nonnegativeLaplaceKernel (t : ℝ)).sub
    (measurable_nonnegativeLaplaceKernel 0)
  have hbdd : ∃ C, ∀ r, ‖f r‖ ≤ C :=
    ⟨2, norm_nonnegativeLaplaceKernel_sub_le_two t.coe_nonneg (le_refl 0)⟩
  have hsub := E_pvm.integral_sub (nonnegativeLaplaceKernel (t : ℝ))
    (nonnegativeLaplaceKernel 0)
    (measurable_nonnegativeLaplaceKernel (t : ℝ))
    (measurable_nonnegativeLaplaceKernel 0)
    ⟨1, norm_nonnegativeLaplaceKernel_le_one t.coe_nonneg⟩
    ⟨1, norm_nonnegativeLaplaceKernel_le_one (le_refl 0)⟩ hbdd
  have hop : spectralLaplace E_pvm (t : ℝ) t.coe_nonneg x -
      spectralLaplace E_pvm 0 (le_refl 0) x = E_pvm.integral f hf hbdd x := by
    calc
      _ = (spectralLaplace E_pvm (t : ℝ) t.coe_nonneg -
        spectralLaplace E_pvm 0 (le_refl 0)) x := rfl
      _ = _ := by
        simpa only [spectralLaplace, f, Pi.sub_apply] using
          congrArg (fun T : E →L[ℂ] E => T x) hsub.symm
  rw [hop]
  exact E_pvm.ofReal_norm_sq_integral f hf hbdd x

/-- On any vector, the bounded-sector spectral Laplace family is strongly
right-continuous at zero on the nonnegative-time half-line. -/
private theorem tendsto_spectralLaplace_zero_right [CompleteSpace E]
    (E_pvm : PVM E) (x : E) :
    Tendsto (fun t : NNReal => spectralLaplace E_pvm (t : ℝ) t.coe_nonneg x)
      (𝓝 0) (𝓝 (spectralLaplace E_pvm 0 (le_refl 0) x)) := by
  apply tendsto_of_tendsto_ofReal_norm_sq_sub_zero
  have hlimit : Tendsto
      (fun t : NNReal =>
        ∫⁻ r, ‖nonnegativeLaplaceKernel (t : ℝ) r - nonnegativeLaplaceKernel 0 r‖₊ ^ 2
          ∂(E_pvm.scalarMeasure x)) (𝓝 0) (𝓝 0) := by
    have h := tendsto_lintegral_filter_of_dominated_convergence
      (μ := E_pvm.scalarMeasure x) (l := 𝓝 (0 : NNReal))
      (F := fun (t : NNReal) (r : ℝ) =>
        (↑(‖nonnegativeLaplaceKernel (t : ℝ) r - nonnegativeLaplaceKernel 0 r‖₊ ^ 2) : ENNReal))
      (f := fun _ => 0) (fun _ => (4 : ENNReal))
      (Filter.Eventually.of_forall (fun t : NNReal =>
        (((measurable_nonnegativeLaplaceKernel (t : ℝ)).sub
          (measurable_nonnegativeLaplaceKernel 0)).nnnorm.pow_const 2).coe_nnreal_ennreal))
      (Filter.Eventually.of_forall (fun t : NNReal => ae_of_all _ (fun r => ?_)))
      (by
        rw [lintegral_const]
        exact ENNReal.mul_ne_top (by norm_num)
          (E_pvm.scalarMeasure_lt_top x Set.univ).ne)
      (ae_of_all _ (fun r => ?_))
    · convert h using 1 <;> simp
    · have hnorm := norm_nonnegativeLaplaceKernel_sub_le_two t.coe_nonneg (le_refl 0) r
      change ‖nonnegativeLaplaceKernel (t : ℝ) r - nonnegativeLaplaceKernel 0 r‖ₑ ^ 2 ≤ 4
      calc
        _ = ENNReal.ofReal
            (‖nonnegativeLaplaceKernel (t : ℝ) r - nonnegativeLaplaceKernel 0 r‖ ^ 2) := by
          rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ 2) := ENNReal.ofReal_le_ofReal
          ((sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mpr hnorm)
        _ = 4 := by norm_num
    · have hzero : Tendsto
          (fun t : NNReal =>
            nonnegativeLaplaceKernel (t : ℝ) r - nonnegativeLaplaceKernel 0 r)
          (𝓝 0) (𝓝 0) := by
        by_cases hr : r ∈ Ici (0 : ℝ)
        · have hc : Continuous (fun t : NNReal =>
              ((Real.exp (-(t : ℝ) * r) : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.comp (Real.continuous_exp.comp
              (continuous_subtype_val.neg.mul continuous_const))
          simpa [nonnegativeLaplaceKernel, hr] using
            (hc.tendsto (0 : NNReal)).sub_const (1 : ℂ)
        · simpa [nonnegativeLaplaceKernel, hr] using
            (tendsto_const_nhds : Tendsto (fun _ : NNReal => (0 : ℂ))
              (𝓝 0) (𝓝 0))
      have hreal := ENNReal.tendsto_ofReal (hzero.norm.pow 2)
      convert hreal using 1
      · ext t
        rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm,
          enorm_eq_nnnorm, ENNReal.coe_pow]
      · simp
  exact hlimit.congr' (Filter.Eventually.of_forall
    (fun t => (ofReal_norm_sq_spectralLaplace_sub_zero E_pvm x t).symm))

/-- Strong right-continuity at any nonnegative base time.  Algebra reduces it
to right-continuity at zero and contractivity is implicit in application of a
fixed continuous linear operator. -/
private theorem tendsto_spectralLaplace_right [CompleteSpace E]
    (E_pvm : PVM E) (x : E) (t₀ : NNReal) :
    Tendsto (fun h : NNReal =>
      spectralLaplace E_pvm ((t₀ : ℝ) + (h : ℝ))
        (add_nonneg t₀.coe_nonneg h.coe_nonneg) x)
      (𝓝 0) (𝓝 (spectralLaplace E_pvm (t₀ : ℝ) t₀.coe_nonneg x)) := by
  have hzero := tendsto_spectralLaplace_zero_right E_pvm x
  have hdiff : Tendsto (fun h : NNReal =>
      spectralLaplace E_pvm (h : ℝ) h.coe_nonneg x -
        spectralLaplace E_pvm 0 (le_refl 0) x) (𝓝 0) (𝓝 0) := by
    simpa using hzero.sub_const (spectralLaplace E_pvm 0 (le_refl 0) x)
  let T := spectralLaplace E_pvm (t₀ : ℝ) t₀.coe_nonneg
  have hmapped := T.continuous.continuousAt.tendsto.comp hdiff
  have hmapped' : Tendsto (T ∘ (fun h : NNReal =>
      spectralLaplace E_pvm (h : ℝ) h.coe_nonneg x -
        spectralLaplace E_pvm 0 (le_refl 0) x)) (𝓝 0) (𝓝 0) := by
    simpa using hmapped
  have hunit : T * spectralLaplace E_pvm 0 (le_refl 0) = T := by
    dsimp [T]
    simpa using spectralLaplace_mul E_pvm t₀.coe_nonneg (le_refl 0)
  have hright (y : E) : T (spectralLaplace E_pvm 0 (le_refl 0) y) = T y :=
    congrArg (fun U : E →L[ℂ] E => U y) hunit
  have hvec : Tendsto (fun h : NNReal =>
      spectralLaplace E_pvm ((t₀ : ℝ) + (h : ℝ))
        (add_nonneg t₀.coe_nonneg h.coe_nonneg) x - T x) (𝓝 0) (𝓝 0) := by
    apply hmapped'.congr'
    apply Filter.Eventually.of_forall
    intro h
    simp only [Function.comp_apply]
    symm
    calc
      spectralLaplace E_pvm ((t₀ : ℝ) + (h : ℝ))
          (add_nonneg t₀.coe_nonneg h.coe_nonneg) x - T x =
          (T * spectralLaplace E_pvm (h : ℝ) h.coe_nonneg) x - T x := by
        rw [spectralLaplace_mul E_pvm t₀.coe_nonneg h.coe_nonneg]
      _ = T (spectralLaplace E_pvm (h : ℝ) h.coe_nonneg x) - T x := rfl
      _ = T (spectralLaplace E_pvm (h : ℝ) h.coe_nonneg x -
          spectralLaplace E_pvm 0 (le_refl 0) x) := by
        rw [map_sub, hright]
  have hfinal := hvec.add_const (T x)
  simpa only [sub_add_cancel, zero_add, T] using hfinal


theorem solution [CompleteSpace E]
    (E_pvm : PVM E) (hsupport : ∀ y : E, E_pvm.scalarMeasure y (Iio 0) = 0) :
    (∀ (t : ℝ) (ht : 0 ≤ t), ‖spectralLaplace E_pvm t ht‖ ≤ 1) ∧
    (∀ (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t),
      spectralLaplace E_pvm s hs * spectralLaplace E_pvm t ht =
        spectralLaplace E_pvm (s + t) (add_nonneg hs ht)) ∧
    (∀ x : E, spectralLaplace E_pvm 0 (le_refl 0) x = x) ∧
    ∀ x : E, ∀ t₀ : NNReal,
      Tendsto (fun h : NNReal =>
        spectralLaplace E_pvm ((t₀ : ℝ) + (h : ℝ))
          (add_nonneg t₀.coe_nonneg h.coe_nonneg) x)
        (𝓝 0) (𝓝 (spectralLaplace E_pvm (t₀ : ℝ) t₀.coe_nonneg x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    exact norm_spectralLaplace_le_one E_pvm t ht
  · intro s t hs ht
    exact spectralLaplace_mul E_pvm hs ht
  · intro x
    exact spectralLaplace_zero_apply_of_support E_pvm x (hsupport x)
  · intro x t₀
    exact tendsto_spectralLaplace_right E_pvm x t₀
