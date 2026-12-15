-- Prove2me | solution 1 for SLQSolv.OpenNotClosed.eq_7_6
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:28:48.947573+00:00
-- url     : https://prove2.me/submissions/0f762226-41e1-4cda-9869-6a10a3f61449

import Mathlib
import Definitions.hex_23.hex_fc.Def_SLQSolv_OpenNotClosed_Examples

open MeasureTheory Set Filter Topology
open scoped NNReal Matrix

namespace SLQSolv.OpenNotClosed

set_option autoImplicit false
variable {Ω : Type*}

lemma pinv_apply_of_mem {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (L : V →ₗ[ℝ] V) (x : V) (hx : x ∈ (LinearMap.ker L)ᗮ) :
    HarmonicGames.Decomposition.pinv L (L x) = x := by
  unfold HarmonicGames.Decomposition.pinv
  have hmem : L x ∈ LinearMap.range (L ∘ₗ (LinearMap.ker L)ᗮ.subtype) :=
    ⟨⟨x, hx⟩, rfl⟩
  have h1 : (LinearMap.range (L ∘ₗ (LinearMap.ker L)ᗮ.subtype)).orthogonalProjectionOnto (L x) =
      ⟨L x, hmem⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := LinearMap.range (L ∘ₗ (LinearMap.ker L)ᗮ.subtype)) ⟨L x, hmem⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe]
  rw [h1]
  have h2 : (LinearEquiv.ofInjective _ (HarmonicGames.Decomposition.pinv_restrict_injective L)).symm
      ⟨L x, hmem⟩ = ⟨x, hx⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  simp [h2]


lemma mpinv_mulVec_ones (ε p : ℝ) (hε : 0 < ε) :
    mpinv !![ε + p, -p; -p, ε + p] *ᵥ ![1, 1] = ![1 / ε, 1 / ε] := by
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![ε + p, -p; -p, ε + p] with hM
  set L := Matrix.toEuclideanLin M with hL
  set v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1] with hv
  have hLx : L (ε⁻¹ • v) = v := by
    rw [map_smul, hL, Matrix.toEuclideanLin_apply, hv]
    ext i
    fin_cases i <;> simp [hM, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring
  have hmem : ε⁻¹ • v ∈ (LinearMap.ker L)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro z hz
    rw [LinearMap.mem_ker, hL, Matrix.toEuclideanLin_apply] at hz
    have h0 := congrFun (congrArg WithLp.ofLp hz) 0
    have h1 := congrFun (congrArg WithLp.ofLp hz) 1
    simp [hM, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    have : z 0 + z 1 = 0 := by
      have : ε * (z 0 + z 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hε.ne'
      · exact h
    simp [hv, inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
    right
    linarith
  have key := pinv_apply_of_mem L _ hmem
  rw [hLx] at key
  have : mpinv M *ᵥ ![1, 1] = WithLp.ofLp (Matrix.toEuclideanLin (mpinv M) v) := by
    rw [Matrix.ofLp_toEuclideanLin_apply]
  rw [this]
  unfold mpinv
  rw [LinearEquiv.apply_symm_apply, key]
  ext i
  fin_cases i <;> simp [hv] <;> field_simp


lemma sigmaR_ex (ε : ℝ) (P : ℝ≥0 → Matrix (Fin 1) (Fin 1) ℝ) (s : ℝ≥0) :
    sigmaR ((ex71 (Ω := Ω)).addR ε) P s = !![ε + P s 0 0, -(P s 0 0); -(P s 0 0), ε + P s 0 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaR, ex71, Data.addR, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;> ring

lemma gainK_ex (ε : ℝ) (P : ℝ≥0 → Matrix (Fin 1) (Fin 1) ℝ) (s : ℝ≥0) :
    gainK ((ex71 (Ω := Ω)).addR ε) P s = !![P s 0 0; P s 0 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gainK, ex71, Data.addR, Matrix.mul_apply, Matrix.transpose_apply]

lemma riccatiRhs_ex (ε : ℝ) (hε : 0 < ε) (P : ℝ≥0 → Matrix (Fin 1) (Fin 1) ℝ) (s : ℝ≥0) :
    riccatiRhs ((ex71 (Ω := Ω)).addR ε) P s = !![-((2 / ε) * P s 0 0 ^ 2)] := by
  have h := mpinv_mulVec_ones ε (P s 0 0) hε
  have hcol : mpinv !![ε + P s 0 0, -(P s 0 0); -(P s 0 0), ε + P s 0 0] * !![P s 0 0; P s 0 0]
      = !![P s 0 0 / ε; P s 0 0 / ε] := by
    ext i j
    fin_cases j
    have := congrFun h i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply] at this ⊢
    all_goals first | linear_combination (P s 0 0) * this
  rw [riccatiRhs, sigmaR_ex, gainK_ex, Matrix.mul_assoc _ (mpinv _), hcol]
  ext i j
  fin_cases i; fin_cases j
  simp [ex71, Data.addR, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  field_simp
  ring


lemma ex71_T : (ex71 (Ω := Ω)).T = 1 := rfl

lemma coe_toNNReal_of_mem {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : ((s.toNNReal : ℝ≥0) : ℝ) = s :=
  Real.coe_toNNReal _ hs.1

lemma q_hasDeriv (ε : ℝ) (hε : 0 < ε) (s : ℝ) (hs : s ≤ 1) :
    HasDerivAt (fun s : ℝ => ε / (ε + 2 - 2 * s)) ((2 / ε) * (ε / (ε + 2 - 2 * s)) ^ 2) s := by
  have hne : ε + 2 - 2 * s ≠ 0 := by linarith
  have h1 : HasDerivAt (fun s : ℝ => ε + 2 - 2 * s) (-2) s := by
    simpa using ((hasDerivAt_id s).const_mul 2).const_sub (ε + 2)
  have := (hasDerivAt_const s ε).div h1 hne
  have e : (2 / ε) * (ε / (ε + 2 - 2 * s)) ^ 2
      = (0 * (ε + 2 - 2 * s) - ε * -2) / (ε + 2 - 2 * s) ^ 2 := by
    field_simp; ring
  rw [e]
  exact this

lemma ric_sol (ε : ℝ) (hε : 0 < ε) :
    IsRiccatiSol ((ex71 (Ω := Ω)).addR ε)
      (fun s : ℝ≥0 => !![ε / (ε + 2 - 2 * (s : ℝ))]) := by
  have hT : ((ex71 (Ω := Ω)).addR ε).T = 1 := rfl
  have hG : ((ex71 (Ω := Ω)).addR ε).G = 1 := rfl
  have hrhs : ∀ s : ℝ, riccatiRhs ((ex71 (Ω := Ω)).addR ε)
      (fun s : ℝ≥0 => !![ε / (ε + 2 - 2 * (s : ℝ))]) s.toNNReal 0 0
      = -((2 / ε) * (ε / (ε + 2 - 2 * ((s.toNNReal : ℝ≥0) : ℝ))) ^ 2) := by
    intro s
    rw [riccatiRhs_ex ε hε]
    simp
  have hcont : ContinuousOn (fun s : ℝ => -((2 / ε) * (ε / (ε + 2 - 2 * ((s.toNNReal : ℝ≥0) : ℝ))) ^ 2))
      (Icc (0:ℝ) 1) := by
    have : ContinuousOn (fun s : ℝ => -((2 / ε) * (ε / (ε + 2 - 2 * s)) ^ 2)) (Icc (0:ℝ) 1) := by
      apply ContinuousOn.neg
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.pow
      apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro s hs; have := hs.2; linarith
    refine this.congr fun s hs => ?_
    simp only [coe_toNNReal_of_mem hs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hT]
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    fin_cases i; fin_cases j
    show ContinuousOn (fun s : ℝ≥0 => ε / (ε + 2 - 2 * (s : ℝ))) _
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro s hs
    have : (s : ℝ) ≤ 1 := by exact_mod_cast hs.2
    linarith
  · intro s _ _
    ext i j
    fin_cases i; fin_cases j; simp
  · intro i j
    rw [hT]
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp only [hrhs, NNReal.coe_one]
    exact hcont.integrableOn_Icc (μ := volume)
  · intro t ht0 ht1 i j
    rw [hT] at ht1
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have htr : (t : ℝ) ≤ 1 := by exact_mod_cast ht1
    have ht0r : (0 : ℝ) ≤ t := t.coe_nonneg
    simp only [hrhs, hG, hT, NNReal.coe_one, Matrix.one_apply_eq]
    have hint : ∫ s in Icc (t : ℝ) 1, -((2 / ε) * (ε / (ε + 2 - 2 * ((s.toNNReal : ℝ≥0) : ℝ))) ^ 2)
        = ∫ s in Icc (t : ℝ) 1, -((2 / ε) * (ε / (ε + 2 - 2 * s)) ^ 2) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro s hs
      simp only [coe_toNNReal_of_mem ⟨ht0r.trans hs.1, hs.2⟩]
    rw [hint, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le htr]
    have hd : ∀ s ∈ Set.uIcc (t : ℝ) 1,
        HasDerivAt (fun s : ℝ => -(ε / (ε + 2 - 2 * s))) (-((2 / ε) * (ε / (ε + 2 - 2 * s)) ^ 2)) s := by
      intro s hs
      rw [Set.uIcc_of_le htr] at hs
      exact (q_hasDeriv ε hε s hs.2).neg
    have hci : IntervalIntegrable (fun s : ℝ => -((2 / ε) * (ε / (ε + 2 - 2 * s)) ^ 2)) volume (t : ℝ) 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le htr]
      apply ContinuousOn.neg
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.pow
      apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro s hs; have := hs.2; linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci]
    have : ε + 2 - 2 * (1 : ℝ) = ε := by ring
    simp only [this, div_self hε.ne']
    simp


lemma strongly_reg (ε : ℝ) (hε : 0 < ε) :
    IsStronglyRegular ((ex71 (Ω := Ω)).addR ε)
      (fun s : ℝ≥0 => !![ε / (ε + 2 - 2 * (s : ℝ))]) := by
  refine ⟨ric_sol ε hε, ε, hε, ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun s hs => ?_
  have hT : ((ex71 (Ω := Ω)).addR ε).T = 1 := rfl
  rw [hT, NNReal.coe_one] at hs
  have hs' := coe_toNNReal_of_mem hs
  have hp : 0 < ε / (ε + 2 - 2 * s) := by
    have := hs.2; apply div_pos hε; linarith
  have hM : sigmaR ((ex71 (Ω := Ω)).addR ε) (fun s : ℝ≥0 => !![ε / (ε + 2 - 2 * (s : ℝ))]) s.toNNReal
      - ε • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      = !![ε / (ε + 2 - 2 * s), -(ε / (ε + 2 - 2 * s)); -(ε / (ε + 2 - 2 * s)), ε / (ε + 2 - 2 * s)] := by
    rw [sigmaR_ex]
    simp only [hs', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hM]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have : 0 ≤ ε / (ε + 2 - 2 * s) * (x 0 - x 1) ^ 2 := by positivity
    nlinarith [this]


lemma ric_unique (ε : ℝ) (hε : 0 < ε) (P : ℝ≥0 → Matrix (Fin 1) (Fin 1) ℝ)
    (hP : IsRiccatiSol ((ex71 (Ω := Ω)).addR ε) P) (s : ℝ≥0) (hs : s ≤ 1) :
    P s = !![ε / (ε + 2 - 2 * (s : ℝ))] := by
  have hT : ((ex71 (Ω := Ω)).addR ε).T = 1 := rfl
  have hG : ((ex71 (Ω := Ω)).addR ε).G = 1 := rfl
  have hPc : ContinuousOn P (Icc (0:ℝ≥0) 1) := by
    have := hP.cont; rwa [hT] at this
  set ψ : ℝ → ℝ := fun r => P (max 0 (min r 1)).toNNReal 0 0 with hψ
  have hc : ∀ r ∈ Icc (0:ℝ) 1, max 0 (min r 1) = r := fun r hr => by
    rw [min_eq_left hr.2, max_eq_right hr.1]
  have hψc : Continuous ψ := by
    have hf : Continuous (fun r : ℝ => (max 0 (min r 1)).toNNReal) := by fun_prop
    have hmaps : ∀ r : ℝ, (max 0 (min r 1)).toNNReal ∈ Icc (0:ℝ≥0) 1 := by
      intro r
      refine ⟨bot_le, ?_⟩
      rw [Real.toNNReal_le_iff_le_coe]
      simp
    have := hPc.comp_continuous hf hmaps
    exact (continuous_apply 0).comp ((continuous_apply 0).comp this)
  set g : ℝ → ℝ := fun r => ψ r ^ 2 with hg
  have hgc : Continuous g := hψc.pow 2
  set Ψ : ℝ → ℝ := fun u => 1 - (2 / ε) * ((∫ x in (0:ℝ)..1, g x) - ∫ x in (0:ℝ)..u, g x) with hΨ
  have hψΨ : ∀ t ∈ Icc (0:ℝ) 1, ψ t = Ψ t := by
    intro t ht
    have h0 : (0:ℝ≥0) ≤ t.toNNReal := bot_le
    have h1 : t.toNNReal ≤ 1 := by rw [Real.toNNReal_le_iff_le_coe]; simpa using ht.2
    have := hP.eq t.toNNReal h0 (by rw [hT]; exact h1) 0 0
    rw [hT, hG] at this
    have hψt : ψ t = P t.toNNReal 0 0 := by simp only [hψ, hc t ht]
    rw [hψt, this]
    simp only [NNReal.coe_one, Matrix.one_apply_eq]
    have hint : ∫ r in Icc ((t.toNNReal : ℝ≥0) : ℝ) 1, riccatiRhs ((ex71 (Ω := Ω)).addR ε) P r.toNNReal 0 0
        = ∫ r in Icc t 1, -((2 / ε) * g r) := by
      rw [Real.coe_toNNReal _ ht.1]
      apply setIntegral_congr_fun measurableSet_Icc
      intro r hr
      have hr' : r ∈ Icc (0:ℝ) 1 := ⟨ht.1.trans hr.1, hr.2⟩
      simp only [riccatiRhs_ex ε hε, hg, hψ, hc r hr']
      simp
    rw [hint, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.2,
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_interval_sub_left (a := 0) (b := 1) (c := t) (hgc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _)]
    simp only [hΨ]
    ring
  have hΨd : ∀ t : ℝ, HasDerivAt Ψ ((2 / ε) * g t) t := by
    intro t
    have := (hgc.integral_hasStrictDerivAt 0 t).hasDerivAt
    have := ((this.const_sub (∫ x in (0:ℝ)..1, g x)).const_mul (2 / ε)).const_sub 1
    exact this.congr_deriv (by ring)
  have hΨc : ContinuousOn Ψ (Icc 0 1) := fun t _ => (hΨd t).continuousAt.continuousWithinAt
  set q : ℝ → ℝ := fun s => ε / (ε + 2 - 2 * s) with hq
  have hqc : ContinuousOn q (Icc 0 1) := fun t ht =>
    (q_hasDeriv ε hε t ht.2).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hΨc
  obtain ⟨C', hC'⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hqc
  set M : ℝ := max C C' with hM
  have hlip : ∀ t ∈ Ioc (0:ℝ) 1, LipschitzOnWith (Real.toNNReal ((2 / ε) * 2 * M))
      (fun x : ℝ => (2 / ε) * x ^ 2) (Metric.closedBall (0:ℝ) M) := by
    intro t _
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simp only [Metric.mem_closedBall, dist_zero_right, Real.dist_eq, Real.norm_eq_abs] at hx hy ⊢
    rw [Real.coe_toNNReal _ (by have : 0 ≤ M := (abs_nonneg x).trans hx; positivity)]
    have : (2 / ε) * x ^ 2 - (2 / ε) * y ^ 2 = (2 / ε) * ((x + y) * (x - y)) := by ring
    rw [this, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 / ε)]
    have hxy : |x + y| ≤ 2 * M := (abs_add_le _ _).trans (by linarith)
    have := abs_nonneg (x - y)
    calc 2 / ε * (|x + y| * |x - y|) ≤ 2 / ε * ((2 * M) * |x - y|) := by gcongr
      _ = _ := by ring
  have heq := ODE_solution_unique_of_mem_Icc_left (v := fun _ x => (2 / ε) * x ^ 2)
    (s := fun _ => Metric.closedBall (0:ℝ) M) (a := 0) (b := 1) (f := Ψ) (g := q) hlip hΨc
    (fun t ht => by
      have := (hΨd t).hasDerivWithinAt (s := Iic t)
      rw [hg] at this
      simp only [← hψΨ t ⟨ht.1.le, ht.2⟩] at this
      simpa [hψΨ t ⟨ht.1.le, ht.2⟩] using this)
    (fun t ht => by
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact (hC t ⟨ht.1.le, ht.2⟩).trans (le_max_left _ _))
    hqc (fun t ht => (q_hasDeriv ε hε t ht.2).hasDerivWithinAt)
    (fun t ht => by
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact (hC' t ⟨ht.1.le, ht.2⟩).trans (le_max_right _ _))
    (by
      simp only [hΨ, hq]
      have : ε + 2 - 2 * (1:ℝ) = ε := by ring
      simp [this, div_self hε.ne'])
  have hs0 : ((s : ℝ)) ∈ Icc (0:ℝ) 1 := ⟨s.coe_nonneg, by exact_mod_cast hs⟩
  have h1 := heq hs0
  have h2 : P s 0 0 = ψ s := by
    simp only [hψ, hc _ hs0, Real.toNNReal_coe]
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [h2, hψΨ _ hs0]
  simpa [hq] using h1

end SLQSolv.OpenNotClosed

open SLQSolv.OpenNotClosed

theorem solution {Ω : Type*} (ε : ℝ) (hε : 0 < ε) :
    let Pε : ℝ≥0 → Matrix (Fin 1) (Fin 1) ℝ := fun s => !![ε / (ε + 2 - 2 * (s : ℝ))]
    (∀ (P : ℝ≥0 → Matrix (Fin 1) (Fin 1) ℝ) (s : ℝ≥0),
      riccatiRhs ((ex71 (Ω := Ω)).addR ε) P s = !![-((2 / ε) * P s 0 0 ^ 2)]) ∧
    IsStronglyRegular ((ex71 (Ω := Ω)).addR ε) Pε ∧
    ∀ P, IsRiccatiSol ((ex71 (Ω := Ω)).addR ε) P → ∀ s, s ≤ 1 → P s = Pε s := by
  intro Pε
  exact ⟨fun P s => riccatiRhs_ex ε hε P s, strongly_reg ε hε, fun P hP s hs => ric_unique ε hε P hP s hs⟩
