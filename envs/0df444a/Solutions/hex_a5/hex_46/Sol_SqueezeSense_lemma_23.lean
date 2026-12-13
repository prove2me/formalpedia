-- Prove2me | solution 1 for SqueezeSense.lemma_23
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T19:34:39.616709+00:00
-- url     : https://prove2.me/submissions/13a5b169-14c9-4a46-a132-ef10753f6adf

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol

namespace SqueezeSense
open MeasureTheory ProbabilityTheory

end SqueezeSense

-- StepMean
section
namespace SqueezeSense
open MeasureTheory Set
namespace StepMean

/-- Length of the part of the sensing window in a given unit cell. -/
private noncomputable def width (a b : ℝ) (j : ℕ) :=
  max 0 (min b ((j:ℝ) + 1) - max a (j:ℝ))

private theorem width_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (j : ℕ) :
    width a c j = width a b j + width b c j := by
  unfold width
  grind

private theorem interval_step {a b : ℝ} {k N : ℕ} (hk : k = 0 ∨ (k:ℝ) ≤ a)
    (hab : a ≤ b) (hN : b ≤ ((k+N:ℕ) : ℝ)) (m : ℕ → ℝ) :
    (∫ x in a..b, stepSig m x) = ∑ i : Fin N, m (k+i.val) * width a b (k+i.val) := by
  let F (i : Fin N) := (Ico ((k+i.val:ℕ):ℝ) (((k+i.val:ℕ):ℝ)+1)).indicator
    (fun _ : ℝ => m (k+i.val))
  have h : EqOn (stepSig m) (fun x => ∑ i, F i x) (Ico a b) := by
    intro x hx
    change stepSig m x = ∑ i, F i x
    by_cases hx0 : 0 ≤ x
    · have h1 : k ≤ ⌊x⌋₊ := by
        rcases hk with rfl|hk
        · exact Nat.zero_le _
        · exact Nat.le_floor (hk.trans hx.1)
      have h2 : ⌊x⌋₊ < k + N := (Nat.floor_lt hx0).mpr (hx.2.trans_le hN)
      let i : Fin N := ⟨⌊x⌋₊ - k, by omega⟩
      have hi : ⌊x⌋₊ = k + i.val := by dsimp [i]; omega
      rw [stepSig, if_pos hx0, Finset.sum_eq_single i]
      · rw [hi]
        symm
        apply indicator_of_mem
        exact (Nat.floor_eq_iff hx0).mp hi
      · intro j _ hji
        apply indicator_of_notMem
        intro h
        exact hji (Fin.ext (Nat.add_left_cancel (((Nat.floor_eq_iff hx0).mpr h).symm.trans hi)))
      · simp
    · rw [stepSig, if_neg hx0]
      symm
      refine Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun h => hx0 ?_) _
      exact (Nat.cast_nonneg _).trans h.1
  have hint (i : Fin N) (_ : i ∈ Finset.univ) :
      Integrable (F i) (volume.restrict (Ico a b)) :=
    (integrableOn_const (C := m (k+i.val)) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).indicator measurableSet_Ico
  rw [intervalIntegral.integral_of_le hab, ← integral_Ico_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Ico h, integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp [F]
  rw [setIntegral_indicator measurableSet_Ico, Ico_inter_Ico, setIntegral_const,
    Real.volume_real_Ico, smul_eq_mul, mul_comm, width, max_comm 0]

private theorem norm_rot (θ : ℝ) (x : E2) :
    ‖Matrix.toLpLin 2 2 (rot θ) x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Matrix.toLpLin_apply]
  congr 1
  simp [rot, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs]
  linear_combination (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * Real.sin_sq_add_cos_sq θ

private theorem shift_norm {x : ℝ} (hx : 0 ≤ x) :
    ‖x • vec2 1 0‖ = x := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hx]
  simp [vec2, EuclideanSpace.norm_eq, Fin.sum_univ_two]

private theorem shift_expand (x : ℝ) :
    WithLp.toLp 2 ![x, (0:ℝ)] = x • vec2 1 0 := by
  ext i
  fin_cases i <;> simp [vec2]

private def Rep (k N : ℕ) (a b : ℝ) (μ : (ℕ → ℝ) → Fin 2 → ℝ) : Prop :=
  ∃ (u : E2) (w : Fin N → E2), (∀ i, ‖w i‖ ≤ width a b (k+i.val)) ∧
    ∀ m : ℕ → ℝ, WithLp.toLp 2 (μ m) = u + ∑ i, m (k+i.val) • w i

private theorem drift {k N : ℕ} {a b c : ℝ} (hk : k = 0 ∨ (k:ℝ) ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hN : c ≤ ((k+N:ℕ) : ℝ))
    {μ : (ℕ → ℝ) → Fin 2 → ℝ} (hμ : Rep k N a b μ) :
    Rep k N a c (fun m => μ m + ![∫ x in b..c, stepSig m x, 0]) := by
  obtain ⟨u, w, hw, hm⟩ := hμ
  refine ⟨u, fun i => w i + width b c (k+i.val) • vec2 1 0, ?_, ?_⟩
  · intro i
    rw [width_add hab hbc]
    refine (norm_add_le _ _).trans (add_le_add (hw i) (le_of_eq (shift_norm ?_)))
    exact le_max_left _ _
  · intro m
    rw [WithLp.toLp_add, hm, shift_expand, interval_step (hk.imp_right fun h => h.trans hab) hbc hN,
      Finset.sum_smul, add_assoc, ← Finset.sum_add_distrib]
    simp only [mul_smul, smul_add]

private theorem control {k N : ℕ} {a b : ℝ} {μ : (ℕ → ℝ) → Fin 2 → ℝ}
    (hμ : Rep k N a b μ) (c : Ctrl) :
    Rep k N a b (fun m => (rot c.angle).mulVec (μ m) + c.disp) := by
  obtain ⟨u, w, hw, hm⟩ := hμ
  let L := Matrix.toLpLin 2 2 (rot c.angle)
  refine ⟨L u + WithLp.toLp 2 c.disp, fun i => L (w i), ?_, ?_⟩
  · intro i
    exact (norm_rot c.angle _).le.trans (hw i)
  · intro m
    rw [WithLp.toLp_add]
    change L (WithLp.toLp 2 (μ m)) + _ = _
    rw [hm, map_add, map_sum, add_right_comm]
    simp only [map_smul]

private theorem run {k N : ℕ} {t d : ℝ} (hk : k = 0 ∨ (k:ℝ) ≤ t)
    (hN : t+d ≤ ((k+N:ℕ) : ℝ)) (cs : List Ctrl) (p : ℝ)
    (μ : (ℕ → ℝ) → Fin 2 → ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (hp : 0 ≤ p) (hpd : p ≤ d)
    (hc : ∀ c ∈ cs, p ≤ c.time ∧ c.time ≤ d)
    (hs : cs.Pairwise (fun c c' => c.time ≤ c'.time))
    (hμ : Rep k N t (t+p) μ) :
    Rep k N t (t+d) (fun m =>
      let r := GaussExp.evolveAux (stepSig m) t cs p (μ m) R
      r.2.1 + ![∫ x in (t + r.1)..(t + d), stepSig m x, 0]) := by
  induction cs generalizing p μ R with
  | nil =>
    simp only [GaussExp.evolveAux]
    exact drift hk (le_add_of_nonneg_right hp) (add_le_add_right hpd t) hN hμ
  | cons c cs ih =>
    obtain ⟨hpc,hcd⟩ := hc c List.mem_cons_self
    obtain ⟨hcs,hs'⟩ := List.pairwise_cons.mp hs
    have hμ' := control (drift hk (le_add_of_nonneg_right hp) (add_le_add_right hpc t)
      ((add_le_add_right hcd t).trans hN) hμ) c
    simp only [GaussExp.evolveAux]
    exact ih c.time _ (rot c.angle * R) (hp.trans hpc) hcd
      (fun c' hc' => ⟨hcs c' hc', (hc c' (List.mem_cons_of_mem c hc')).2⟩) hs' hμ'

end StepMean
open StepMean

/-- The response to the step signal is affine in the cells of any enclosing
integer window. Only time spent inside a cell contributes to its coefficient,
even in the presence of intermediate rotations and displacements. -/
theorem step_outMean_shift {e : GaussExp} {z : ℝ} (he : e.ValidSq z) (t : ℝ) (k N : ℕ)
    (hk : k = 0 ∨ (k:ℝ) ≤ t) (hN : t + e.dur ≤ ((k+N:ℕ) : ℝ)) :
    ∃ (μ : E2) (w : Fin N → E2),
      (∀ i, ‖w i‖ ≤ max 0 (min (t + e.dur) (((k+i.val:ℕ):ℝ)+1) - max t ((k+i.val:ℕ):ℝ))) ∧
      ∀ m : ℕ → ℝ, WithLp.toLp 2 (e.outMean t (stepSig m)) =
        μ + ∑ i, m (k+i.val) • w i := by
  apply run hk hN e.ctrls 0 (fun _ => e.mean0) 1 le_rfl he.1.le he.2.2.2.2.1 he.2.2.2.2.2.1
  refine ⟨WithLp.toLp 2 e.mean0, fun _ => 0, fun i => ?_, ?_⟩
  · rw [norm_zero]
    exact le_max_left _ _
  · simp

theorem step_outMean {e : GaussExp} {z : ℝ} (he : e.ValidSq z) (t : ℝ) (N : ℕ)
    (hN : t + e.dur ≤ N) :
    ∃ (μ : E2) (w : Fin N → E2),
      (∀ i, ‖w i‖ ≤ max 0 (min (t + e.dur) ((i.val:ℝ)+1) - max t (i.val:ℝ))) ∧
      ∀ m : ℕ → ℝ, WithLp.toLp 2 (e.outMean t (stepSig m)) = μ + ∑ i, m i.val • w i := by
  simpa only [zero_add] using step_outMean_shift he t 0 N (.inl rfl) (by simpa using hN)

end SqueezeSense
end

-- StepCov
section
namespace SqueezeSense

namespace StepCov

private theorem orthogonal (θ : ℝ) : rot θ * (rot θ).transpose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq θ]

private theorem congruence {A R : Matrix (Fin 2) (Fin 2) ℝ} {a : ℝ}
    (hR : R * R.transpose = 1) (h : (A - a • 1).PosSemidef) :
    (R * A * R.transpose - a • 1).PosSemidef := by
  have h' := h.mul_mul_conjTranspose_same R
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, mul_sub, sub_mul, Matrix.mul_smul,
    mul_one, Matrix.smul_mul, hR] at h'

private theorem shifted {ν θ w a : ℝ} (hν : 0 ≤ ν)
    (h1 : a ≤ w⁻¹ ^ 2) (h2 : a ≤ w ^ 2) :
    (covOf ν θ w - a • 1).PosSemidef := by
  unfold covOf
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  apply congruence (orthogonal θ)
  have hd : (2 * ν + 1) • !![w⁻¹ ^ 2, 0; 0, w ^ 2] - a • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![(2 * ν + 1) * w⁻¹ ^ 2 - a, (2 * ν + 1) * w ^ 2 - a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  rw [hd, Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> simp [-inv_pow] <;>
    nlinarith [mul_nonneg hν (sq_nonneg w), mul_nonneg hν (sq_nonneg w⁻¹)]

private theorem rotation (cs : List Ctrl) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (hR : R * R.transpose = 1) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, Q * Q.transpose = 1 ∧
      ∀ f t prev μ, (GaussExp.evolveAux f t cs prev μ R).2.2 = Q := by
  induction cs generalizing R with
  | nil => exact ⟨R, hR, fun _ _ _ _ => rfl⟩
  | cons c cs ih =>
    have h : rot c.angle * R * (rot c.angle * R).transpose = 1 := by
      rw [Matrix.transpose_mul, ← mul_assoc, mul_assoc (rot c.angle) R, hR,
        mul_one, orthogonal]
    obtain ⟨Q,hQ,h⟩ := ih _ h
    exact ⟨Q,hQ,fun f t prev μ => by rw [GaussExp.evolveAux, h]⟩

end StepCov

theorem covOf_psd {ν θ w : ℝ} (hν : 0 ≤ ν) (hw : 1 ≤ w) :
    (covOf ν θ w).PosSemidef := by
  have hw' : 0 < w := zero_lt_one.trans_le hw
  simpa using StepCov.shifted (θ := θ) hν (sq_pos_of_pos (inv_pos.mpr hw')).le (sq_nonneg w)

theorem step_cov {z : ℝ} (hz : 1 ≤ z) (e : GaussExp) (he : e.ValidSq z) :
    ∃ V : Matrix (Fin 2) (Fin 2) ℝ, (∀ t f, e.outCov t f = V) ∧
      (V - (1 / z ^ 2 : ℝ) • 1).PosSemidef := by
  obtain ⟨R,hR,h⟩ := StepCov.rotation e.ctrls 1 (by simp)
  refine ⟨R * covOf e.nu e.theta e.sq * R.transpose, ?_, ?_⟩
  · intro t f
    simp only [GaussExp.outCov, h]
  · apply StepCov.congruence hR
    apply StepCov.shifted he.2.1
    · rw [inv_pow, ← one_div]
      have hs := he.2.2.1
      exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith [he.2.2.2.1])
    · exact (div_le_self (by norm_num) (by nlinarith : 1 ≤ z ^ 2)).trans
        (by nlinarith [he.2.2.1])

end SqueezeSense
end

-- AddKernel
section
namespace SqueezeSense
open MeasureTheory ProbabilityTheory

private theorem add_noise_meas (ν : Measure E2) [IsProbabilityMeasure ν] :
    Measurable (fun x : E2 => ν.map (fun y => x + y)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp_rw [fun x : E2 => Measure.map_apply (μ := ν) (by fun_prop : Measurable (fun y : E2 => x + y)) hs]
  exact measurable_measure_prodMk_left (ν := ν)
    (show MeasurableSet ((fun p : E2 × E2 => p.1 + p.2) ⁻¹' s) from
      (by fun_prop : Measurable (fun p : E2 × E2 => p.1 + p.2)) hs)

private theorem add_noise_kernel (ν : Measure E2) [IsProbabilityMeasure ν] :
    ∃ κ : Kernel E2 E2, IsMarkovKernel κ ∧ ∀ μ : Measure E2, μ.bind κ = μ.conv ν := by
  let κ : Kernel E2 E2 := ⟨_, add_noise_meas ν⟩
  refine ⟨κ, ⟨fun x => Measure.isProbabilityMeasure_map (by fun_prop :
    Measurable (fun y : E2 => x + y)).aemeasurable⟩, ?_⟩
  intro μ
  ext s hs
  rw [Measure.bind_apply hs κ.measurable.aemeasurable, Measure.conv,
    Measure.map_apply (by fun_prop) hs, Measure.prod_apply (by measurability)]
  refine lintegral_congr fun x => ?_
  exact Measure.map_apply (by fun_prop : Measurable (fun y : E2 => x + y)) hs

/-- A shifted multivariate Gaussian with larger covariance can be simulated
by adding independent Gaussian noise. The kernel works for every input mean. -/
theorem add_gaussian_kernel (d : E2) (V W : Matrix (Fin 2) (Fin 2) ℝ)
    (hV : V.PosSemidef) (hWV : (W - V).PosSemidef) :
    ∃ κ : Kernel E2 E2, IsMarkovKernel κ ∧ ∀ u : E2,
      (multivariateGaussian u V).bind κ = multivariateGaussian (d + u) W := by
  have hW := hWV.add hV
  rw [sub_add_cancel] at hW
  obtain ⟨κ, hκ, h⟩ := add_noise_kernel (multivariateGaussian d (W-V))
  refine ⟨κ, hκ, fun u => ?_⟩
  rw [h]
  apply Measure.ext_of_charFun
  funext x
  rw [charFun_conv, charFun_multivariateGaussian hV, charFun_multivariateGaussian hWV,
    charFun_multivariateGaussian hW, ← Complex.exp_add, inner_add_right, Matrix.sub_mulVec,
    dotProduct_sub, Complex.ofReal_add, Complex.ofReal_sub]
  congr 1
  ring

end SqueezeSense
end

-- HomKernel
section
open MeasureTheory ProbabilityTheory
namespace SqueezeSense

private theorem hom_gaussian_proj (m : E2) (W : Matrix (Fin 2) (Fin 2) ℝ)
    (hW : ((1/2:ℝ) • W).PosSemidef) (r : Fin 2 → ℝ) :
    (multivariateGaussian m ((1/2:ℝ) • W)).map (innerSL ℝ (WithLp.toLp 2 r : E2)) =
      gaussianReal (r ⬝ᵥ m.ofLp) (Real.toNNReal (r ⬝ᵥ W.mulVec r / 2)) := by
  let x := (WithLp.toLp 2 r : E2)
  have hv := covarianceBilin_self
    (μ := multivariateGaussian m ((1/2:ℝ) • W)) IsGaussian.memLp_two_id x
  rw [covarianceBilin_multivariateGaussian hW] at hv
  rw [IsGaussian.map_eq_gaussianReal, ContinuousLinearMap.integral_comp_id_comm
    IsGaussian.integrable_id, integral_id_multivariateGaussian]
  congr 1
  · rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  · apply congrArg Real.toNNReal
    change Var[fun z => inner ℝ x z; multivariateGaussian m ((1/2:ℝ) • W)] = _
    rw [← hv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    change (1/2:ℝ) * (r ⬝ᵥ W.mulVec r) = _
    ring

theorem hom_gaussian_kernel (d : E2) (V W : Matrix (Fin 2) (Fin 2) ℝ)
    (hV : V.PosSemidef) (hWV : ((1/2:ℝ) • W - V).PosSemidef) (θ : ℝ) :
    ∃ κ : Kernel E2 E2, IsMarkovKernel κ ∧ ∀ u : E2,
      (multivariateGaussian u V).bind κ =
        (gaussianReal ((![Real.cos θ, Real.sin θ]) ⬝ᵥ (d+u).ofLp)
          (Real.toNNReal ((![Real.cos θ, Real.sin θ]) ⬝ᵥ
            (W.mulVec ![Real.cos θ, Real.sin θ]) / 2))).map (fun x => vec2 x 0) := by
  obtain ⟨κ, hκ, hbind⟩ := add_gaussian_kernel d V ((1/2:ℝ) • W) hV hWV
  have hW : ((1/2:ℝ) • W).PosSemidef := by
    simpa only [sub_add_cancel] using hWV.add hV
  let r := ![Real.cos θ, Real.sin θ]
  let L := innerSL ℝ (WithLp.toLp 2 r : E2)
  let f := fun x : ℝ => vec2 x 0
  have hf : Measurable f := by
    unfold f vec2
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp
      (f := fun x : ℝ => ![x, 0])
    apply measurable_pi_lambda
    intro i
    fin_cases i <;> simp
    fun_prop
  have hm := hf.comp L.measurable
  refine ⟨κ.map (f ∘ L), Kernel.IsMarkovKernel.map _ hm, fun u => ?_⟩
  rw [← Measure.map_comp _ κ hm, hbind, ← Measure.map_map hf L.measurable]
  exact congrArg (Measure.map f) (hom_gaussian_proj (d+u) W hW r)

end SqueezeSense
end

-- Direct23
section
namespace SqueezeSense
open MeasureTheory ProbabilityTheory

private theorem weighted_sum_vec2 {N : ℕ} (w : Fin N → E2) (m : Fin N → ℝ) :
    (∑ i, m i • w i) = vec2 (∑ i, w i 0 * m i) (∑ i, w i 1 * m i) := by
  ext j
  change (EuclideanSpace.proj j : E2 →L[ℝ] ℝ) (∑ i, m i • w i) = _
  rw [map_sum]
  fin_cases j <;> simp [vec2, EuclideanSpace.proj, PiLp.proj_apply, mul_comm]

private theorem unit_coeff {a b j : ℝ} {w : E2}
    (hw : ‖w‖ ≤ max 0 (min b (j+1) - max a j)) :
    w 0 ^ 2 + w 1 ^ 2 ≤ 1 := by
  have h1 : ‖w‖ ≤ 1 := hw.trans (max_le zero_le_one (by
    linarith [min_le_right b (j + 1), le_max_right a j]))
  have h2 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs] using h2

/-- A single, signal-independent postprocessing kernel implements either
measurement given an isotropic observation of the signal-dependent mean. -/
theorem outcome_kernel {z : ℝ} (hz : 1 ≤ z) (e : GaussExp) (he : e.ValidSq z) (t : ℝ)
    (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1 / (2*z^2)) (d : E2) (u : (ℕ → ℝ) → E2)
    (hm : ∀ m, WithLp.toLp 2 (e.outMean t (stepSig m)) = d + u m) :
    ∃ κ : Kernel E2 E2, IsMarkovKernel κ ∧ ∀ m : ℕ → ℝ,
      (multivariateGaussian (u m) (v • (1 : Matrix (Fin 2) (Fin 2) ℝ))).bind κ =
        e.outcome t (stepSig m) := by
  obtain ⟨W,hW,hmin⟩ := step_cov hz e he
  let V := v • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hV : V.PosSemidef := Matrix.PosSemidef.one.smul hv
  have hWV : ((1/2:ℝ) • W - V).PosSemidef := by
    have h := (hmin.smul (show (0:ℝ) ≤ 1/2 by norm_num)).add
      ((Matrix.PosSemidef.one (n := Fin 2) (R := ℝ)).smul (sub_nonneg.mpr hv'))
    rw [smul_sub, smul_smul, show (1/2:ℝ) * (1/z^2) = 1/(2*z^2) by ring,
      sub_smul, sub_add_sub_cancel] at h
    exact h
  cases hc : e.meas with
  | seeded ν θ w =>
    have hparam := he.2.2.2.2.2.2
    rw [hc] at hparam
    have hseed : ((1/2:ℝ) • (W + covOf ν θ w) - V).PosSemidef := by
      rw [smul_add, ← sub_add_eq_add_sub]
      exact hWV.add ((covOf_psd hparam.1 hparam.2).smul (by norm_num))
    obtain ⟨κ, hκ, hbind⟩ := add_gaussian_kernel d V _ hV hseed
    refine ⟨κ, hκ, fun m => ?_⟩
    simp only [GaussExp.outcome, hc, hW, hm]
    exact hbind (u m)
  | homodyne θ =>
    obtain ⟨κ, hκ, hbind⟩ := hom_gaussian_kernel d V W hV hWV θ
    refine ⟨κ, hκ, fun m => ?_⟩
    have hm' : e.outMean t (stepSig m) = (d + u m).ofLp :=
      congrArg WithLp.ofLp (hm m)
    simp only [GaussExp.outcome, hc, hW, hm']
    exact hbind (u m)

/-- Simulation of an integer-duration Gaussian experiment by one
two-dimensional noisy linear measurement. -/
theorem direct23 (z : ℝ) (hz : 1 ≤ z) (tin L : ℕ) (e : GaussExp) (he : e.ValidSq z)
    (hdur : e.dur = L) :
    ∃ (a b : Fin L → ℝ) (κ : ProbabilityTheory.Kernel E2 E2), ProbabilityTheory.IsMarkovKernel κ ∧
      (∀ j, a j ^ 2 + b j ^ 2 ≤ 1) ∧
      ∀ m : ℕ → ℝ,
        (multivariateGaussian (vec2 (∑ j, a j * m (tin + j)) (∑ j, b j * m (tin + j)))
            ((1 / (2 * z ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).bind κ =
          e.outcome tin (stepSig m) := by
  obtain ⟨d,w,hw,hm⟩ := step_outMean_shift he tin tin L (.inr le_rfl)
    (by simp [hdur])
  obtain ⟨κ,hκ,hbind⟩ := outcome_kernel hz e he tin
    (1 / (2*z^2)) (by positivity) le_rfl d (fun m => ∑ i, m (tin + i.val) • w i) hm
  refine ⟨fun j => w j 0, fun j => w j 1, κ, hκ, fun j => unit_coeff (hw j), fun m => ?_⟩
  rw [← weighted_sum_vec2 w (fun j => m (tin + j.val))]
  exact hbind m

end SqueezeSense
end


open MeasureTheory ProbabilityTheory SqueezeSense

theorem solution (z : ℝ) (hz : 1 ≤ z) (tin L : ℕ) (e : GaussExp) (he : e.ValidSq z)
    (hdur : e.dur = L) :
    ∃ (a b : Fin L → ℝ) (κ : ProbabilityTheory.Kernel E2 E2), ProbabilityTheory.IsMarkovKernel κ ∧
      (∀ j, a j ^ 2 + b j ^ 2 ≤ 1) ∧
      ∀ m : ℕ → ℝ,
        (multivariateGaussian (vec2 (∑ j, a j * m (tin + j)) (∑ j, b j * m (tin + j)))
            ((1 / (2 * z ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).bind κ =
          e.outcome tin (stepSig m) := by
  exact (direct23) z hz tin L e he hdur
