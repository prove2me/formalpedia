-- Prove2me | solution 1 for AdaptiveRefresh.Main.laplacian_error
-- status  : ACCEPTED   (disprove)
-- author  : @bhiaibogf
-- created : 2026-12-12T09:02:29.082563+00:00
-- url     : https://prove2.me/submissions/48da237e-995f-4a7d-b6ad-c813572cda4d

import Definitions.hex_d2.hex_d6.Def_AdaptiveRefresh_Main_RefreshProcess

set_option autoImplicit false

open AdaptiveRefresh.Main MeasureTheory

private theorem tapeLaw_eq_zero : tapeLaw = 0 := by
  have hInterval : (Set.Icc (0 : ℝ) 1).Infinite :=
    Set.Icc_infinite (by norm_num)
  have hUniform : ProbabilityTheory.uniformOn (Set.Icc (0 : ℝ) 1) = 0 :=
    ProbabilityTheory.uniformOn_eq_zero.mpr (Or.inl hInterval)
  rw [tapeLaw, Measure.infinitePi, dif_neg]
  intro h
  have hMass := (h 0).measure_univ
  simp [hUniform] at hMass

private def parallelGraph (m : ℕ) : Graph :=
  (List.range m).map fun i => ⟨i, 0, 1, 1⟩

private theorem parallelGraph_length (m : ℕ) : (parallelGraph m).length = m := by
  simp [parallelGraph]

private theorem parallelGraph_valid (m : ℕ) : ValidGraph 2 (parallelGraph m) := by
  constructor
  · simpa [parallelGraph, List.map_map, Function.comp_def] using (List.nodup_range (n := m))
  · intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    norm_num

private theorem parallelGraph_unweighted (m : ℕ) : ∀ e ∈ parallelGraph m, e.weight = 1 := by
  intro e he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  rfl

private theorem parallelGraph_pairWeights (m : ℕ) (a b : Fin 2) :
    pairWeights 2 (parallelGraph m) a b = if a = b then 0 else (m : ℝ) := by
  fin_cases a <;> fin_cases b <;>
    simp [pairWeights, parallelGraph, List.map_map, Function.comp_def, List.sum_replicate]

private theorem parallelGraph_connected {m : ℕ} (hm : 0 < m) (a b : Fin 2) :
    Relation.ReflTransGen (fun u v => 0 < pairWeights 2 (parallelGraph m) u v) a b := by
  by_cases hab : a = b
  · subst b
    exact Relation.ReflTransGen.refl
  · apply Relation.ReflTransGen.single
    rw [parallelGraph_pairWeights, if_neg hab]
    exact_mod_cast hm

private theorem parallelGraph_degree (m : ℕ) (a : Fin 2) :
    degree 2 (parallelGraph m) a = (m : ℝ) := by
  fin_cases a <;>
    simp [degree, SpectralSparsify.Sampling.wDegree, Fin.sum_univ_two, parallelGraph_pairWeights]

private theorem parallelGraph_maxDegree (m : ℕ) :
    initialMaxDegree 2 (parallelGraph m) = (m : ℝ) := by
  simp [initialMaxDegree, List.ofFn_succ, parallelGraph_degree]

private theorem samplingRate_counterexample :
    0 < samplingRate (1 / 4) ((2 ^ 32 : ℕ) : ℝ) (2 ^ 32) ∧
    samplingRate (1 / 4) ((2 ^ 32 : ℕ) : ℝ) (2 ^ 32) < 1 := by
  set x : ℝ := ((2 ^ 32 : ℕ) : ℝ) with hx_def
  have hx : 1 < x := by norm_num [x]
  have hxpos : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hlog_le : Real.log x ≤ 32 := by
    calc
      Real.log x = 32 * Real.log 2 := by
        rw [hx_def, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        norm_num
      _ ≤ 32 := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
  have hsq : Real.log x ^ 2 ≤ 32 ^ 2 := pow_le_pow_left₀ hlog.le hlog_le _
  have hsmall : 160000 * Real.log x ^ 2 < x :=
    calc
      160000 * Real.log x ^ 2 ≤ 160000 * 32 ^ 2 := by gcongr
      _ < x := by norm_num [x]
  have hraw : (10 ^ 4 : ℝ) * x⁻¹ * (1 / 4 : ℝ)⁻¹ ^ 2 * Real.log x ^ 2 =
      (160000 * Real.log x ^ 2) / x := by
    norm_num [div_eq_mul_inv]
    ring
  change 0 < min 1 ((10 ^ 4 : ℝ) * x⁻¹ * (1 / 4 : ℝ)⁻¹ ^ 2 * Real.log x ^ 2) ∧
    min 1 ((10 ^ 4 : ℝ) * x⁻¹ * (1 / 4 : ℝ)⁻¹ ^ 2 * Real.log x ^ 2) < 1
  rw [hraw, min_eq_right ((div_lt_one hxpos).mpr hsmall).le]
  exact ⟨by positivity, (div_lt_one hxpos).mpr hsmall⟩

private theorem samplingContext_counterexample :
    SamplingContext 2 (parallelGraph (2 ^ 32)) (1 / 4) := by
  refine ⟨parallelGraph_valid _, parallelGraph_unweighted _, by norm_num,
    parallelGraph_connected (by norm_num), by norm_num, by norm_num, ?_, ?_⟩
  · rw [parallelGraph_maxDegree]
    positivity
  · rw [parallelGraph_maxDegree, parallelGraph_length]
    exact samplingRate_counterexample

theorem solution : ¬ (∀ (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (_hctx : SamplingContext n G η) (S : Strategy) (_hS : Measurable S),
    ENNReal.ofReal (1 - (G.length : ℝ)⁻¹ ^ 9) ≤ tapeLaw {ω |
      (refreshRun n G η t false S ω (8 * G.length ^ 2)).stopped = true ∧
      ∀ i : ℕ, Completed η (initialMaxDegree n G) false (refreshRun n G η t false S ω i) →
        opNorm (laplacian n (refreshRun n G η t false S ω i).H -
          laplacian n (refreshRun n G η t false S ω i).live) ≤ η * initialMaxDegree n G}) := by
  intro h
  have hbound := h 2 (parallelGraph (2 ^ 32)) (1 / 4) 0 samplingContext_counterexample
    (fun _ => ([], [])) measurable_const
  rw [tapeLaw_eq_zero, Measure.coe_zero, Pi.zero_apply, parallelGraph_length, nonpos_iff_eq_zero,
    ENNReal.ofReal_eq_zero] at hbound
  norm_num at hbound
