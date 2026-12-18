-- Prove2me | solution 1 for QVolKLS.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:53:13.920741+00:00
-- url     : https://prove2.me/submissions/6b6d90cb-a079-4ccf-a0b4-17d008a4c84b

import Definitions.hex_a0.hex_de.Def_QVolKLS_logAffineZ
import Definitions.hex_80.hex_6c.Def_KLSModular_FunctionalInequalities_Probability_LogConcave
import Definitions.hex_d5.hex_73.Def_KLSModular_FunctionalInequalities_KLS_LogConcave_Borel
import Theorems.hex_ca.hex_e5.Thm_FunctionalInequalities_KLS_BorelLogConcave_exists_integrable_exp_norm_readable

set_option autoImplicit false

open QVolKLS
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace LemmaTwoOne

variable {D : ℕ}

/-- Linear functionals have finite moments of every order under a log-concave law. -/
lemma integrable_abs_inner_pow (μ : ProbabilityMeasure (Euc D))
    (hμ : FunctionalInequalities.KLS.LogConcave μ) (u : Euc D) (p : ℕ) :
    Integrable (fun x : Euc D => |⟪u, x⟫| ^ p) (μ : Measure (Euc D)) := by
  have hB := (FunctionalInequalities.KLS.LogConcave.borel_iff μ).1 hμ
  obtain ⟨t, ht, hint⟩ :=
    FunctionalInequalities.KLS.BorelLogConcave.exists_integrable_exp_norm_readable hB
  have hp := FunctionalInequalities.Probability.integrable_norm_pow_of_integrable_exp_norm ht hint p
  refine (hp.const_mul (‖u‖ ^ p)).mono' ?_ ?_
  · exact ((continuous_abs.comp (continuous_const.inner continuous_id)).pow p).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_pow, abs_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u x) p

lemma memLp_inner (μ : ProbabilityMeasure (Euc D))
    (hμ : FunctionalInequalities.KLS.LogConcave μ) (u : Euc D) (p : ℕ) (hp : p ≠ 0) :
    MemLp (fun x : Euc D => ⟪u, x⟫) p (μ : Measure (Euc D)) := by
  have hm : AEStronglyMeasurable (fun x : Euc D => ⟪u, x⟫) (μ : Measure (Euc D)) :=
    (continuous_const.inner continuous_id).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hm (by exact_mod_cast hp) (ENNReal.natCast_ne_top p)]
  refine (integrable_abs_inner_pow μ hμ u p).congr (Filter.Eventually.of_forall fun x => ?_)
  simp [Real.norm_eq_abs]

/-- Borell's lemma for a slab: if `|⟨u,x⟩ - m| > a` has mass at most `1/10`, then
`|⟨u,x⟩ - m| > t a` has mass at most `(3/10) e^{-t log 3}` for every `t > 1`. -/
lemma slab_tail (μ : ProbabilityMeasure (Euc D))
    (hB : FunctionalInequalities.KLS.BorelLogConcave μ) (u : Euc D) (m a : ℝ) (_ha : 0 < a)
    (h01 : (μ : Measure (Euc D)) {x | a < |⟪u, x⟫ - m|} ≤ ENNReal.ofReal (1 / 10))
    (t : ℝ) (ht : 1 < t) :
    (μ : Measure (Euc D)) {x | t * a < |⟪u, x⟫ - m|} ≤
      ENNReal.ofReal (3 / 10 * Real.exp (-(t * Real.log 3))) := by
  set l : ℝ := 2 / (t + 1) with hl_def
  have ht1 : 0 < t + 1 := by linarith
  have hl0 : 0 < l := by positivity
  have hl1 : l < 1 := by rw [hl_def, div_lt_one ht1]; linarith
  have hl_eq : l * (t + 1) = 2 := by rw [hl_def]; field_simp
  set B₀ : Set (Euc D) := {x | t * a < |⟪u, x⟫ - m|} with hB₀_def
  set B₁ : Set (Euc D) := {x | |⟪u, x⟫ - m| ≤ a} with hB₁_def
  have hcont : Continuous fun x : Euc D => |⟪u, x⟫ - m| :=
    continuous_abs.comp ((continuous_const.inner continuous_id).sub continuous_const)
  have hB₀m : MeasurableSet B₀ := (isOpen_lt continuous_const hcont).measurableSet
  have hB₁m : MeasurableSet B₁ := (isClosed_le hcont continuous_const).measurableSet
  have key := hB B₀ B₁ hB₀m hB₁m l hl0 hl1
  have hsub : {z | ∃ x ∈ B₀, ∃ y ∈ B₁, z = l • x + (1 - l) • y} ⊆
      {x : Euc D | a < |⟪u, x⟫ - m|} := by
    rintro z ⟨x, hx, y, hy, rfl⟩
    have hx' : t * a < |⟪u, x⟫ - m| := hx
    have hy' : |⟪u, y⟫ - m| ≤ a := hy
    show a < |⟪u, l • x + (1 - l) • y⟫ - m|
    have hlin : ⟪u, l • x + (1 - l) • y⟫ - m = l * (⟪u, x⟫ - m) + (1 - l) * (⟪u, y⟫ - m) := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
    rw [hlin]
    have h1 : l * (t * a) < l * |⟪u, x⟫ - m| := mul_lt_mul_of_pos_left hx' hl0
    have h2 : (1 - l) * |⟪u, y⟫ - m| ≤ (1 - l) * a := mul_le_mul_of_nonneg_left hy' (by linarith)
    have h3 : |l * (⟪u, x⟫ - m)| - |(1 - l) * (⟪u, y⟫ - m)| ≤
        |l * (⟪u, x⟫ - m) + (1 - l) * (⟪u, y⟫ - m)| := by
      have := abs_sub_abs_le_abs_sub (l * (⟪u, x⟫ - m)) (-((1 - l) * (⟪u, y⟫ - m)))
      simpa [abs_neg, sub_neg_eq_add] using this
    rw [abs_mul, abs_mul, abs_of_pos hl0, abs_of_pos (by linarith : (0:ℝ) < 1 - l)] at h3
    have h4 : l * (t * a) - (1 - l) * a = a := by linear_combination a * hl_eq
    linarith
  have hinner : FunctionalInequalities.KLS.innerMeasure (μ : Measure (Euc D))
      {z | ∃ x ∈ B₀, ∃ y ∈ B₁, z = l • x + (1 - l) • y} ≤ ENNReal.ofReal (1 / 10) :=
    ((FunctionalInequalities.KLS.innerMeasure_mono _ hsub).trans
      (FunctionalInequalities.KLS.innerMeasure_le _ _)).trans h01
  have hB₁ge : ENNReal.ofReal (9 / 10) ≤ (μ : Measure (Euc D)) B₁ := by
    have hc : B₁ᶜ = {x : Euc D | a < |⟪u, x⟫ - m|} := by
      ext x; simp [hB₁_def, not_le]
    have := prob_compl_eq_one_sub (μ := (μ : Measure (Euc D))) hB₁m
    rw [hc] at this
    have h1 : (μ : Measure (Euc D)) B₁ = 1 - (μ : Measure (Euc D)) {x | a < |⟪u, x⟫ - m|} := by
      have h2 := prob_compl_eq_one_sub (μ := (μ : Measure (Euc D))) hB₁m
      rw [hc] at h2
      rw [h2, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
    rw [h1]
    calc ENNReal.ofReal (9 / 10) = 1 - ENNReal.ofReal (1 / 10) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
      _ ≤ 1 - (μ : Measure (Euc D)) {x | a < |⟪u, x⟫ - m|} := tsub_le_tsub_left h01 1
  have h9 : ENNReal.ofReal (9 / 10) ^ (1 - l) ≤ (μ : Measure (Euc D)) B₁ ^ (1 - l) :=
    ENNReal.rpow_le_rpow hB₁ge (by linarith)
  have hmain : (μ : Measure (Euc D)) B₀ ^ l * ENNReal.ofReal (9 / 10) ^ (1 - l) ≤
      ENNReal.ofReal (1 / 10) :=
    (mul_le_mul' le_rfl h9).trans (key.trans hinner)
  have h9pos : ENNReal.ofReal (9 / 10) ^ (1 - l) ≠ 0 := by
    apply (ENNReal.rpow_pos (by simp) ENNReal.ofReal_ne_top).ne'
  have h9top : ENNReal.ofReal (9 / 10) ^ (1 - l) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
  have hpow : (μ : Measure (Euc D)) B₀ ^ l ≤
      ENNReal.ofReal (1 / 10) / ENNReal.ofReal (9 / 10) ^ (1 - l) :=
    (ENNReal.le_div_iff_mul_le (Or.inl h9pos) (Or.inl h9top)).mpr hmain
  have hreal : ENNReal.ofReal (1 / 10) / ENNReal.ofReal (9 / 10) ^ (1 - l) =
      ENNReal.ofReal ((1 / 10) / (9 / 10 : ℝ) ^ (1 - l)) := by
    rw [ENNReal.ofReal_rpow_of_pos (by norm_num), ← ENNReal.ofReal_div_of_pos (by positivity)]
  rw [hreal] at hpow
  have hroot : (μ : Measure (Euc D)) B₀ ≤
      ENNReal.ofReal (((1 / 10) / (9 / 10 : ℝ) ^ (1 - l)) ^ (1 / l)) := by
    calc (μ : Measure (Euc D)) B₀ = ((μ : Measure (Euc D)) B₀ ^ l) ^ (1 / l) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hl0.ne', ENNReal.rpow_one]
      _ ≤ ENNReal.ofReal ((1 / 10) / (9 / 10 : ℝ) ^ (1 - l)) ^ (1 / l) :=
          ENNReal.rpow_le_rpow hpow (by positivity)
      _ = _ := by rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
  refine hroot.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  -- real algebra: ((1/10)/(9/10)^(1-l))^(1/l) = (3/10) e^{-t log 3}
  have hpos : (0:ℝ) < (1 / 10) / (9 / 10 : ℝ) ^ (1 - l) := by positivity
  rw [Real.rpow_def_of_pos hpos]
  rw [show (3 / 10 : ℝ) = Real.exp (Real.log (3 / 10)) by rw [Real.exp_log (by norm_num)],
    ← Real.exp_add]
  congr 1
  rw [Real.log_div (by norm_num : (1/10:ℝ) ≠ 0) (by positivity : (0:ℝ) < (9/10:ℝ)^(1-l)).ne',
    Real.log_rpow (by norm_num)]
  have h1l : 1 / l = (t + 1) / 2 := by rw [hl_def, one_div_div]
  have h1ml : 1 - l = (t - 1) / (t + 1) := by rw [hl_def]; field_simp; ring
  rw [h1l, h1ml]
  have hl10 : Real.log (1 / 10) = - Real.log 10 := by rw [one_div, Real.log_inv]
  have hl910 : Real.log (9 / 10) = 2 * Real.log 3 - Real.log 10 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    rw [show (9:ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hl310 : Real.log (3 / 10) = Real.log 3 - Real.log 10 := Real.log_div (by norm_num) (by norm_num)
  rw [hl10, hl910, hl310]
  field_simp
  ring


lemma log_three_gt_one : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

/-- The Gamma-type integral `∫_{(0,∞)} (3/10) s^3 e^{-r s} ds = (9/5)/r^4`. -/
lemma lintegral_cube_exp (r : ℝ) (hr : 0 < r) :
    ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal (3 / 10 * (s ^ (3:ℝ) * Real.exp (-(r * s)))) =
      ENNReal.ofReal (9 / 5 / r ^ 4) := by
  have hint : MeasureTheory.IntegrableOn (fun s : ℝ => s ^ (3:ℝ) * Real.exp (-(r * s)))
      (Set.Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 3) (p := 1) (b := r)
      (by norm_num) (by norm_num) hr
    refine this.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [Real.rpow_one, neg_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_const_mul]
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 4) (r := r) (by norm_num) hr
    rw [show (4:ℝ) - 1 = 3 by norm_num] at h
    rw [h, show (4:ℝ) = ((3:ℕ):ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    rw [show (((3:ℕ):ℝ) + 1) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    norm_num [Nat.factorial]
    field_simp
    ring
  · exact hint.const_mul _
  · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall ?_)
    intro x hx
    have : 0 ≤ x ^ (3:ℝ) := Real.rpow_nonneg (le_of_lt hx) _
    positivity

/-- Fourth central moment of a linear functional under a log-concave law:
`E(Y - EY)^4 ≤ 760 Var(Y)^2`. -/
lemma fourth_moment_le (μ : ProbabilityMeasure (Euc D))
    (hμ : FunctionalInequalities.KLS.LogConcave μ) (u : Euc D) :
    ∫ x, (⟪u, x⟫ - ∫ y, ⟪u, y⟫ ∂(μ : Measure (Euc D))) ^ 4 ∂(μ : Measure (Euc D)) ≤
      760 * (variance (fun x : Euc D => ⟪u, x⟫) (μ : Measure (Euc D))) ^ 2 := by
  set μ' : Measure (Euc D) := (μ : Measure (Euc D)) with hμ'
  set Y : Euc D → ℝ := fun x => ⟪u, x⟫ with hY
  set m : ℝ := ∫ y, Y y ∂μ' with hm
  set V : ℝ := variance Y μ' with hV
  have hYc : Continuous Y := continuous_const.inner continuous_id
  have hYL2 : MemLp Y 2 μ' := memLp_inner μ hμ u 2 (by norm_num)
  rcases (variance_nonneg Y μ').eq_or_lt with hV0 | hVpos
  · -- zero variance: `Y = m` almost surely
    have hae := ae_eq_integral_of_variance_eq_zero hYL2 hV0.symm
    have hz : ∫ x, (Y x - m) ^ 4 ∂μ' = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hae] with x hx
      simp only [Pi.zero_apply]
      rw [hx]; simp [hm]
    show ∫ x, (Y x - m) ^ 4 ∂μ' ≤ 760 * V ^ 2
    rw [hz]; positivity
  · have hVpos' : 0 < V := hVpos
    have hVne : V ≠ 0 := hVpos'.ne'
    set a : ℝ := Real.sqrt (10 * V) with ha_def
    have ha : 0 < a := Real.sqrt_pos.2 (by linarith)
    have ha2 : a ^ 2 = 10 * V := Real.sq_sqrt (by linarith)
    have cheb : ∀ c : ℝ, 0 < c → μ' {x | c ≤ |Y x - m|} ≤ ENNReal.ofReal (V / c ^ 2) :=
      fun c hc => meas_ge_le_variance_div_sq hYL2 hc
    have h01 : μ' {x | a < |Y x - m|} ≤ ENNReal.ofReal (1 / 10) := by
      calc μ' {x | a < |Y x - m|} ≤ μ' {x | a ≤ |Y x - m|} :=
            measure_mono (Set.ofPred_subset_ofPred.2 fun x hx => le_of_lt hx)
        _ ≤ ENNReal.ofReal (V / a ^ 2) := cheb a ha
        _ = ENNReal.ofReal (1 / 10) := by
            rw [ha2]; congr 1; field_simp
    have hB := (FunctionalInequalities.KLS.LogConcave.borel_iff μ).1 hμ
    set r : ℝ := Real.log 3 / a with hr_def
    have hr : 0 < r := div_pos (lt_trans one_pos log_three_gt_one) ha
    have tail : ∀ s : ℝ, a < s → μ' {x | s < |Y x - m|} ≤
        ENNReal.ofReal (3 / 10 * Real.exp (-(r * s))) := by
      intro s hs
      have h := slab_tail μ hB u m a ha h01 (s / a) (by rw [lt_div_iff₀ ha]; linarith)
      rw [div_mul_cancel₀ s ha.ne'] at h
      refine h.trans (le_of_eq ?_)
      congr 3
      rw [hr_def]; field_simp
    -- layer cake
    have hfm : AEMeasurable (fun x => |Y x - m|) μ' :=
      (continuous_abs.comp (hYc.sub continuous_const)).measurable.aemeasurable
    have hlc := lintegral_rpow_eq_lintegral_meas_lt_mul μ' (f := fun x => |Y x - m|)
      (Filter.Eventually.of_forall fun x => abs_nonneg _) hfm (p := 4) (by norm_num)
    have hsplit : Set.Ioi (0:ℝ) = Set.Ioc 0 a ∪ Set.Ioi a := (Set.Ioc_union_Ioi_eq_Ioi ha.le).symm
    have hA : ∫⁻ s in Set.Ioc 0 a, μ' {x | s < |Y x - m|} * ENNReal.ofReal (s ^ ((4:ℝ) - 1)) ≤
        ENNReal.ofReal (V * a) * ENNReal.ofReal a := by
      calc ∫⁻ s in Set.Ioc 0 a, μ' {x | s < |Y x - m|} * ENNReal.ofReal (s ^ ((4:ℝ) - 1))
          ≤ ∫⁻ _ in Set.Ioc 0 a, ENNReal.ofReal (V * a) := by
            refine setLIntegral_mono measurable_const (fun s hs => ?_)
            have hs0 : 0 < s := hs.1
            calc μ' {x | s < |Y x - m|} * ENNReal.ofReal (s ^ ((4:ℝ) - 1))
                ≤ ENNReal.ofReal (V / s ^ 2) * ENNReal.ofReal (s ^ ((4:ℝ) - 1)) := by
                  refine mul_le_mul' ?_ le_rfl
                  exact (measure_mono (Set.ofPred_subset_ofPred.2 fun x hx => le_of_lt hx)).trans
                    (cheb s hs0)
              _ = ENNReal.ofReal (V * s) := by
                  rw [← ENNReal.ofReal_mul (by positivity)]
                  congr 1
                  rw [show (4:ℝ) - 1 = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
                  field_simp
              _ ≤ ENNReal.ofReal (V * a) :=
                  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hs.2 hVpos.le)
        _ = ENNReal.ofReal (V * a) * ENNReal.ofReal a := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    have hBt : ∫⁻ s in Set.Ioi a, μ' {x | s < |Y x - m|} * ENNReal.ofReal (s ^ ((4:ℝ) - 1)) ≤
        ENNReal.ofReal (9 / 5 / r ^ 4) := by
      calc ∫⁻ s in Set.Ioi a, μ' {x | s < |Y x - m|} * ENNReal.ofReal (s ^ ((4:ℝ) - 1))
          ≤ ∫⁻ s in Set.Ioi a, ENNReal.ofReal (3 / 10 * (s ^ (3:ℝ) * Real.exp (-(r * s)))) := by
            refine setLIntegral_mono (by fun_prop) (fun s hs => ?_)
            have hs0 : 0 < s := lt_trans ha hs
            calc μ' {x | s < |Y x - m|} * ENNReal.ofReal (s ^ ((4:ℝ) - 1))
                ≤ ENNReal.ofReal (3 / 10 * Real.exp (-(r * s))) * ENNReal.ofReal (s ^ ((4:ℝ) - 1)) :=
                  mul_le_mul' (tail s hs) le_rfl
              _ = ENNReal.ofReal (3 / 10 * (s ^ (3:ℝ) * Real.exp (-(r * s)))) := by
                  rw [← ENNReal.ofReal_mul (by positivity)]
                  congr 1
                  rw [show (4:ℝ) - 1 = 3 by norm_num]; ring
        _ ≤ ∫⁻ s in Set.Ioi 0, ENNReal.ofReal (3 / 10 * (s ^ (3:ℝ) * Real.exp (-(r * s)))) :=
            lintegral_mono_set (Set.Ioi_subset_Ioi ha.le)
        _ = ENNReal.ofReal (9 / 5 / r ^ 4) := lintegral_cube_exp r hr
    have hlint : ∫⁻ x, ENNReal.ofReal (|Y x - m| ^ (4:ℝ)) ∂μ' ≤ ENNReal.ofReal (760 * V ^ 2) := by
      rw [hlc, hsplit, lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
      have hr4 : 9 / 5 / r ^ 4 ≤ 9 / 5 * a ^ 4 := by
        rw [hr_def, div_pow, div_div_eq_mul_div]
        rw [div_le_iff₀ (by positivity)]
        have h3 : 1 ≤ Real.log 3 ^ 4 := one_le_pow₀ log_three_gt_one.le
        have : 0 ≤ 9 / 5 * a ^ 4 := by positivity
        nlinarith
      calc ENNReal.ofReal 4 * ((∫⁻ s in Set.Ioc 0 a, μ' {x | s < |Y x - m|} *
              ENNReal.ofReal (s ^ ((4:ℝ) - 1))) +
            ∫⁻ s in Set.Ioi a, μ' {x | s < |Y x - m|} * ENNReal.ofReal (s ^ ((4:ℝ) - 1)))
          ≤ ENNReal.ofReal 4 * (ENNReal.ofReal (V * a) * ENNReal.ofReal a +
              ENNReal.ofReal (9 / 5 / r ^ 4)) := by gcongr
        _ = ENNReal.ofReal (4 * (V * a * a + 9 / 5 / r ^ 4)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
              (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
        _ ≤ ENNReal.ofReal (760 * V ^ 2) := by
            apply ENNReal.ofReal_le_ofReal
            have haa : a * a = 10 * V := by rw [← ha2]; ring
            have ha4 : a ^ 4 = 100 * V ^ 2 := by
              rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha2]; ring
            rw [mul_assoc V a a, haa]
            nlinarith
    have hfour : ∀ x, (Y x - m) ^ 4 = |Y x - m| ^ (4:ℝ) := by
      intro x
      rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast, pow_abs,
        abs_of_nonneg (by positivity)]
    show ∫ x, (Y x - m) ^ 4 ∂μ' ≤ 760 * V ^ 2
    have hmeas : AEStronglyMeasurable (fun x => (Y x - m) ^ 4) μ' := by
      exact ((hYc.sub continuous_const).pow 4).aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => (by positivity : (0:ℝ) ≤ (Y x - m) ^ 4)) hmeas]
    simp_rw [hfour]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint


/-- One direction of the covariance comparison: if `μ` is log-concave, `ν ≪ μ` and
`∫ (dν/dμ)² dμ ≤ B`, then `B ≥ 1` and `Var_ν ⟨u,X⟩ ≤ 16 B Var_μ ⟨u,X⟩`. -/
lemma var_le (μ ν : ProbabilityMeasure (Euc D)) (B : ℝ)
    (hμ : FunctionalInequalities.KLS.LogConcave μ)
    (hνμ : (ν : Measure (Euc D)) ≪ (μ : Measure (Euc D)))
    (h1 : ∫⁻ x, ((ν : Measure (Euc D)).rnDeriv (μ : Measure (Euc D)) x) ^ 2 ∂(μ : Measure (Euc D))
      ≤ ENNReal.ofReal B) (u : Euc D) :
    1 ≤ B ∧ dirVariance (ν : Measure (Euc D)) u ≤ 16 * B * dirVariance (μ : Measure (Euc D)) u := by
  set μ' : Measure (Euc D) := (μ : Measure (Euc D)) with hμ'
  set ν' : Measure (Euc D) := (ν : Measure (Euc D)) with hν'
  set Y : Euc D → ℝ := fun x => ⟪u, x⟫ with hY
  set m : ℝ := ∫ y, Y y ∂μ' with hm
  set V : ℝ := variance Y μ' with hV
  set f : Euc D → ℝ := fun x => (ν'.rnDeriv μ' x).toReal with hf_def
  have hYc : Continuous Y := continuous_const.inner continuous_id
  have hf_meas : Measurable f := (Measure.measurable_rnDeriv ν' μ').ennreal_toReal
  have hf_int : Integrable f μ' := Measure.integrable_toReal_rnDeriv
  have hf_int1 : ∫ x, f x ∂μ' = 1 := by
    rw [Measure.integral_toReal_rnDeriv hνμ]; simp
  have hf_lt_top : ∀ᵐ x ∂μ', ν'.rnDeriv μ' x < ⊤ := Measure.rnDeriv_lt_top ν' μ'
  have hf2_lint : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ' ≤ ENNReal.ofReal B := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) h1
    filter_upwards [hf_lt_top] with x hx
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
  have hf2_int : Integrable (fun x => f x ^ 2) μ' := by
    refine ⟨(hf_meas.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg _)]
    exact hf2_lint.trans_lt ENNReal.ofReal_lt_top
  -- `∫ (f - 1)² = ∫ f² - 1`
  have hfm1_int : Integrable (fun x => (f x - 1) ^ 2) μ' := by
    have h := (hf2_int.sub (hf_int.const_mul 2)).add (integrable_const (1:ℝ))
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hfm1_eq : ∫ x, (f x - 1) ^ 2 ∂μ' = ∫ x, f x ^ 2 ∂μ' - 1 := by
    have h : (fun x => (f x - 1) ^ 2) = fun x => (f x ^ 2 - 2 * f x) + 1 := by
      ext x; ring
    have hA : Integrable (fun x => f x ^ 2 - 2 * f x) μ' := hf2_int.sub (hf_int.const_mul 2)
    have hB2 : Integrable (fun x => 2 * f x) μ' := hf_int.const_mul 2
    have hC : Integrable (fun _ : Euc D => (1:ℝ)) μ' := integrable_const 1
    rw [h, integral_add hA hC, integral_sub hf2_int hB2, integral_const_mul, hf_int1]
    simp
    ring
  have hfm1_nonneg : 0 ≤ ∫ x, (f x - 1) ^ 2 ∂μ' := integral_nonneg fun x => sq_nonneg _
  have hf2_ge : 1 ≤ ∫ x, f x ^ 2 ∂μ' := by linarith
  have hf2_le : ∫ x, f x ^ 2 ∂μ' ≤ B := by
    have h := ofReal_integral_eq_lintegral_ofReal hf2_int
      (Filter.Eventually.of_forall fun x => sq_nonneg (f x))
    have h2 : ENNReal.ofReal (∫ x, f x ^ 2 ∂μ') ≤ ENNReal.ofReal B := h ▸ hf2_lint
    rcases ENNReal.ofReal_le_ofReal_iff'.1 h2 with h3 | h3
    · exact h3
    · linarith
  have hB1 : 1 ≤ B := le_trans hf2_ge hf2_le
  refine ⟨hB1, ?_⟩
  have hYL2 : MemLp Y 2 μ' := memLp_inner μ hμ u 2 (by norm_num)
  -- `Var_ν(Y) ≤ ∫ f (Y - m)² dμ`
  have hstep1 : variance Y ν' ≤ ∫ x, f x * (Y x - m) ^ 2 ∂μ' := by
    have hYm : AEStronglyMeasurable Y ν' := hYc.aestronglyMeasurable
    have hYm' : AEStronglyMeasurable (fun x => Y x - m) ν' :=
      (hYc.sub continuous_const).aestronglyMeasurable
    rw [← variance_sub_const hYm m]
    refine (variance_le_expectation_sq hYm').trans (le_of_eq ?_)
    have : ν'.HaveLebesgueDecomposition μ' := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
    have hchg : ∫ x, f x * (Y x - m) ^ 2 ∂μ' = ∫ x, (Y x - m) ^ 2 ∂ν' :=
      integral_toReal_rnDeriv_mul hνμ
    rw [hchg]
    rfl
  show variance Y ν' ≤ 16 * B * V
  rcases (variance_nonneg Y μ').eq_or_lt with hV0 | hVpos
  · have hae := ae_eq_integral_of_variance_eq_zero hYL2 hV0.symm
    have hz : ∫ x, f x * (Y x - m) ^ 2 ∂μ' = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hae] with x hx
      simp only [Pi.zero_apply]
      rw [hx]; simp [hm]
    have hV0' : V = 0 := hV0.symm
    rw [hV0', mul_zero]
    linarith
  · have hVpos' : 0 < V := hVpos
    have hz2_int : Integrable (fun x => (Y x - m) ^ 2) μ' := (hYL2.sub (memLp_const m)).integrable_sq
    have hYL4 : MemLp Y 4 μ' := memLp_inner μ hμ u 4 (by norm_num)
    have hz4_int : Integrable (fun x => (Y x - m) ^ 4) μ' := by
      have h := (hYL4.sub (memLp_const m)).integrable_norm_pow (by norm_num : (4:ℕ) ≠ 0)
      refine h.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.sub_apply, Real.norm_eq_abs]
      rw [pow_abs, abs_of_nonneg (by positivity)]
    have hz2_eq : ∫ x, (Y x - m) ^ 2 ∂μ' = V := by
      rw [hV, variance_eq_integral hYc.aemeasurable]
    have hz4_le : ∫ x, (Y x - m) ^ 4 ∂μ' ≤ 760 * V ^ 2 := fourth_moment_le μ hμ u
    have hpt : ∀ x, f x * (Y x - m) ^ 2 ≤
        (Y x - m) ^ 2 + 16 * V * (f x - 1) ^ 2 + (Y x - m) ^ 4 / (64 * V) := by
      intro x
      have key : (Y x - m) ^ 2 + 16 * V * (f x - 1) ^ 2 + (Y x - m) ^ 4 / (64 * V) -
          f x * (Y x - m) ^ 2 = (32 * V * (f x - 1) - (Y x - m) ^ 2) ^ 2 / (64 * V) := by
        field_simp
        ring
      have : 0 ≤ (32 * V * (f x - 1) - (Y x - m) ^ 2) ^ 2 / (64 * V) := by positivity
      linarith
    have hrhs_int : Integrable (fun x => (Y x - m) ^ 2 + 16 * V * (f x - 1) ^ 2 +
        (Y x - m) ^ 4 / (64 * V)) μ' :=
      (hz2_int.add (hfm1_int.const_mul _)).add (hz4_int.div_const _)
    have hstep2 : ∫ x, f x * (Y x - m) ^ 2 ∂μ' ≤
        ∫ x, ((Y x - m) ^ 2 + 16 * V * (f x - 1) ^ 2 + (Y x - m) ^ 4 / (64 * V)) ∂μ' :=
      integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun x => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
        hrhs_int (Filter.Eventually.of_forall hpt)
    have hstep3 : ∫ x, ((Y x - m) ^ 2 + 16 * V * (f x - 1) ^ 2 + (Y x - m) ^ 4 / (64 * V)) ∂μ' =
        V + 16 * V * (∫ x, f x ^ 2 ∂μ' - 1) + (∫ x, (Y x - m) ^ 4 ∂μ') / (64 * V) := by
      have hI1 : Integrable (fun x => 16 * V * (f x - 1) ^ 2) μ' := hfm1_int.const_mul _
      have hI2 : Integrable (fun x => (Y x - m) ^ 2 + 16 * V * (f x - 1) ^ 2) μ' := hz2_int.add hI1
      have hI3 : Integrable (fun x => (Y x - m) ^ 4 / (64 * V)) μ' := hz4_int.div_const _
      rw [integral_add hI2 hI3, integral_add hz2_int hI1, integral_const_mul, integral_div, hz2_eq,
        hfm1_eq]
    have hfin : V + 16 * V * (∫ x, f x ^ 2 ∂μ' - 1) + (∫ x, (Y x - m) ^ 4 ∂μ') / (64 * V) ≤
        16 * B * V := by
      have h4 : (∫ x, (Y x - m) ^ 4 ∂μ') / (64 * V) ≤ 760 * V ^ 2 / (64 * V) :=
        div_le_div_of_nonneg_right hz4_le (by positivity)
      have h5 : 760 * V ^ 2 / (64 * V) = 95 / 8 * V := by field_simp; ring
      have h6 : 16 * V * (∫ x, f x ^ 2 ∂μ' - 1) ≤ 16 * V * (B - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    linarith

end LemmaTwoOne

theorem solution {D : ℕ} (μ ν : ProbabilityMeasure (Euc D)) (B : ℝ)
    (hμ : FunctionalInequalities.KLS.LogConcave μ) (hν : FunctionalInequalities.KLS.LogConcave ν)
    (_hμvol : (μ : Measure (Euc D)) ≪ volume) (_hνvol : (ν : Measure (Euc D)) ≪ volume)
    (hνμ : (ν : Measure (Euc D)) ≪ (μ : Measure (Euc D)))
    (hμν : (μ : Measure (Euc D)) ≪ (ν : Measure (Euc D)))
    (h1 : ∫⁻ x, ((ν : Measure (Euc D)).rnDeriv (μ : Measure (Euc D)) x) ^ 2 ∂(μ : Measure (Euc D))
      ≤ ENNReal.ofReal B)
    (h2 : ∫⁻ x, ((μ : Measure (Euc D)).rnDeriv (ν : Measure (Euc D)) x) ^ 2 ∂(ν : Measure (Euc D))
      ≤ ENNReal.ofReal B) :
    ∀ u : Euc D,
      (16 * B)⁻¹ * dirVariance (μ : Measure (Euc D)) u ≤ dirVariance (ν : Measure (Euc D)) u ∧
      dirVariance (ν : Measure (Euc D)) u ≤ 16 * B * dirVariance (μ : Measure (Euc D)) u := by
  intro u
  obtain ⟨hB1, hup⟩ := LemmaTwoOne.var_le μ ν B hμ hνμ h1 u
  obtain ⟨_, hdown⟩ := LemmaTwoOne.var_le ν μ B hν hμν h2 u
  refine ⟨?_, hup⟩
  have hBpos : 0 < 16 * B := by linarith
  rw [inv_mul_le_iff₀ hBpos]
  exact hdown
