-- Prove2me | solution 1 for GPhNGIDiffusion.EMError.stein_solution_hoelder
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:48:11.833662+00:00
-- url     : https://prove2.me/submissions/2c64a09b-3fb3-4ba5-b280-9aac6a62e142

import Mathlib
import Definitions.hex_0a.hex_d4.Def_GPhNGIDiffusion_EMError_Model
import Definitions.hex_9c.hex_cb.Def_GPhNGIDiffusion_EMError_Diffusion
import Theorems.hex_48.hex_69.Thm_GPhNGIDiffusion_OccupationCLT_solution_adapted
import Theorems.hex_b7.hex_09.Thm_EthierKurtz_exists_isStandardBrownian
import Theorems.hex_49.hex_93.Thm_GPhNGIDiffusion_EMError_additiveSDE_flow_exists
import Theorems.hex_be.hex_30.Thm_GPhNGIDiffusion_EMError_stein_exp_decay
import Theorems.hex_33.hex_28.Thm_GPhNGIDiffusion_EMError_transition_markov
import Theorems.hex_63.hex_4f.Thm_GPhNGIDiffusion_EMError_lemma_A_1_moments
import Theorems.hex_ee.hex_94.Thm_GPhNGIDiffusion_EMError_lyapunov_A4_A7_corrected
import Definitions.hex_8b.hex_fa.Def_GPhNGIDiffusion_EMError_Distances

-- ===== Solutions/Erg/A_Drift.lean =====

open GPhNGIDiffusion.EMError MeasureTheory Set Matrix
open scoped NNReal RealInnerProductSpace

namespace ErgX

variable {d : ℕ}

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def mvC (A : Matrix (Fin d) (Fin d) ℝ) : E d →L[ℝ] E d :=
  Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A

lemma mv_eq (A : Matrix (Fin d) (Fin d) ℝ) (x : E d) : mv A x = mvC A x := rfl

lemma norm_mv_le (A : Matrix (Fin d) (Fin d) ℝ) (x : E d) : ‖mv A x‖ ≤ ‖mvC A‖ * ‖x‖ := by
  rw [mv_eq]; exact (mvC A).le_opNorm x

noncomputable def oneE (d : ℕ) : E d := WithLp.toLp 2 (fun _ => 1)

lemma abs_sum_le (v : E d) : |∑ i, v i| ≤ ‖oneE d‖ * ‖v‖ := by
  have : ⟪oneE d, v⟫ = ∑ i, v i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp [oneE, dotProduct]
  rw [← this]; exact abs_real_inner_le_norm _ _

lemma drift_sub (M : Model d) (y z : E d) :
    M.drift y - M.drift z = -mv M.R (y - z) + (max 0 (∑ i, y i) - max 0 (∑ i, z i)) •
      WithLp.toLp 2 ((M.R - M.α • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ M.p) := by
  ext i
  simp only [Model.drift, mv, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
    WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

lemma drift_lip (M : Model d) : ∃ L : ℝ, 0 ≤ L ∧ ∀ y z : E d,
    ‖M.drift y - M.drift z‖ ≤ L * ‖y - z‖ := by
  set W : E d := WithLp.toLp 2 ((M.R - M.α • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ M.p)
  refine ⟨‖mvC M.R‖ + ‖oneE d‖ * ‖W‖, by positivity, fun y z => ?_⟩
  rw [drift_sub]
  have h1 : |max 0 (∑ i, y i) - max 0 (∑ i, z i)| ≤ ‖oneE d‖ * ‖y - z‖ := by
    refine (show |max 0 (∑ i, y i) - max 0 (∑ i, z i)| ≤ |∑ i, y i - ∑ i, z i| by
      rw [max_comm 0 (∑ i, y i), max_comm 0 (∑ i, z i)]
      exact abs_max_sub_max_le_abs _ _ _).trans ?_
    have : ∑ i, y i - ∑ i, z i = ∑ i, (y - z) i := by
      rw [← Finset.sum_sub_distrib]; rfl
    rw [this]; exact abs_sum_le _
  calc ‖-mv M.R (y - z) + (max 0 (∑ i, y i) - max 0 (∑ i, z i)) • W‖
      ≤ ‖mv M.R (y - z)‖ + |max 0 (∑ i, y i) - max 0 (∑ i, z i)| * ‖W‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, norm_smul, Real.norm_eq_abs]
    _ ≤ ‖mvC M.R‖ * ‖y - z‖ + ‖oneE d‖ * ‖y - z‖ * ‖W‖ := by
        gcongr
        · exact norm_mv_le _ _
    _ = (‖mvC M.R‖ + ‖oneE d‖ * ‖W‖) * ‖y - z‖ := by ring


lemma drift_lipW (M : Model d) : ∃ K : ℝ≥0, LipschitzWith K M.drift := by
  obtain ⟨L, hL, h⟩ := drift_lip M
  refine ⟨L.toNNReal, LipschitzWith.of_dist_le_mul fun y z => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL]; exact h y z

lemma sigma_unit (M : Model d) : IsUnit M.σ.det := by
  obtain ⟨c, hc, h⟩ := M.hell
  rw [isUnit_iff_ne_zero]
  intro h0
  have h0' : (M.σᵀ).det = 0 := by rw [Matrix.det_transpose]; exact h0
  obtain ⟨ξ, hξ, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0'
  have := h ξ
  rw [← Matrix.mulVec_mulVec, hker, Matrix.mulVec_zero, dotProduct_zero] at this
  have hpos : 0 < ξ ⬝ᵥ ξ := by
    have hne : ξ ⬝ᵥ ξ ≠ 0 := fun h' => hξ (dotProduct_self_eq_zero.1 h')
    have hnn : 0 ≤ ξ ⬝ᵥ ξ := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  nlinarith

end ErgX

-- ===== Solutions/A3/A_Det.lean =====

open MeasureTheory Set

namespace A3

/-- Integral form of Grönwall's inequality. -/
lemma gronwall_int (y A : ℝ → ℝ) (hy : Continuous y) (hA : Continuous A) (L : ℝ) (hL : 0 ≤ L)
    (s : ℝ) (hs : 0 ≤ s) (hA0 : ∀ t ∈ Icc 0 s, 0 ≤ A t)
    (h : ∀ t ∈ Icc 0 s, y t ≤ A t + L * ∫ u in (0 : ℝ)..t, y u) :
    ∫ u in (0 : ℝ)..s, y u ≤ Real.exp (L * s) * ∫ u in (0 : ℝ)..s, A u := by
  set F : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, y u with hFdef
  set G : ℝ → ℝ := fun t => Real.exp (-(L * t)) * F t with hGdef
  have hF : ∀ t, HasDerivAt F (y t) t := fun t => (hy.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun t => (hF t).continuousAt
  have hG : ∀ t, HasDerivAt G (Real.exp (-(L * t)) * (y t - L * F t)) t := by
    intro t
    have h1 : HasDerivAt (fun t => Real.exp (-(L * t))) (Real.exp (-(L * t)) * (-L)) t := by
      have h0 := ((hasDerivAt_id' t).const_mul L).neg
      rw [mul_one] at h0
      exact h0.exp
    exact (h1.mul (hF t)).congr_deriv (by ring)
  have hGcont : Continuous fun t => Real.exp (-(L * t)) * (y t - L * F t) := by fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (fun t _ => hG t) (hGcont.intervalIntegrable _ _)
  have hG0 : G 0 = 0 := by simp [hGdef, hFdef]
  have hmono : ∫ t in (0 : ℝ)..s, Real.exp (-(L * t)) * (y t - L * F t)
      ≤ ∫ t in (0 : ℝ)..s, A t := by
    apply intervalIntegral.integral_mono_on hs (hGcont.intervalIntegrable _ _)
      (hA.intervalIntegrable _ _)
    intro t ht
    have h1 := h t ht
    have he : Real.exp (-(L * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    have hepos := Real.exp_pos (-(L * t))
    have hA' := hA0 t ht
    calc Real.exp (-(L * t)) * (y t - L * F t) ≤ Real.exp (-(L * t)) * A t :=
          mul_le_mul_of_nonneg_left (by simp only [hFdef]; linarith) hepos.le
      _ ≤ A t := by nlinarith
  rw [hint, hG0, sub_zero] at hmono
  have hFs : F s = Real.exp (L * s) * G s := by
    simp only [hGdef]; rw [← mul_assoc, ← Real.exp_add]; simp
  change F s ≤ _
  rw [hFs]
  exact mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le

/-- Jensen's inequality for time integrals. -/
lemma pow_integral_le (A : ℝ → ℝ) (hA : Continuous A) (s : ℝ) (hs : 0 ≤ s)
    (hA0 : ∀ t ∈ Icc 0 s, 0 ≤ A t) (n : ℕ) :
    (∫ u in (0 : ℝ)..s, A u) ^ (n + 1) ≤ s ^ n * ∫ u in (0 : ℝ)..s, A u ^ (n + 1) := by
  rcases hs.eq_or_lt with h0 | hpos
  · subst h0; simp
  have hJ := (convexOn_pow (n + 1)).map_set_average_le (μ := volume) (t := Ioc 0 s) (f := A)
    ((continuous_pow (n + 1)).continuousOn) isClosed_Ici (by simp [hpos]) (by simp)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hA0 t ⟨ht.1.le, ht.2⟩)
    ((hA.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    (((hA.pow (n + 1)).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
  simp only [setAverage_eq, smul_eq_mul,
    Real.volume_real_Ioc, sub_zero, max_eq_left hpos.le] at hJ
  rw [← intervalIntegral.integral_of_le hs, ← intervalIntegral.integral_of_le hs] at hJ
  set I := ∫ u in (0 : ℝ)..s, A u
  set J := ∫ u in (0 : ℝ)..s, A u ^ (n + 1)
  rw [mul_pow, inv_pow] at hJ
  have hsn : 0 < s ^ (n + 1) := by positivity
  have := mul_le_mul_of_nonneg_left hJ hsn.le
  rw [← mul_assoc, mul_inv_cancel₀ hsn.ne', one_mul] at this
  calc I ^ (n + 1) ≤ s ^ (n + 1) * (s⁻¹ * J) := this
    _ = s ^ n * J := by field_simp; ring

end A3

-- ===== Solutions/Markov/A_Freeze.lean =====

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MarkovX

/-- Freezing lemma: if `ξ` is `mF`-measurable, `mF ⊥ mG`, and `f` is `Borel ⊗ mG`-measurable, then
`E f(ξ, ·) = ∫ (E f(y, ·)) law(ξ)(dy)`. -/
lemma freeze {Ω E : Type*} (mF mG : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    [mE : MeasurableSpace E] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (hF : mF ≤ mΩ) (hG : mG ≤ mΩ) (hind : Indep mF mG Pr)
    (ξ : Ω → E) (hξ : Measurable[mF] ξ) (f : E × Ω → ℝ≥0∞)
    (hf : @Measurable (E × Ω) ℝ≥0∞ (@Prod.instMeasurableSpace E Ω mE mG) _ f) :
    ∫⁻ ω, f (ξ ω, ω) ∂Pr = ∫⁻ y, ∫⁻ ω, f (y, ω) ∂Pr ∂(Pr.map ξ) := by
  have hξm : Measurable ξ := hξ.mono hF le_rfl
  have hid : @Measurable Ω Ω mΩ mG id := fun s hs => hG s hs
  let PG : @Measure Ω mG := @Measure.map Ω Ω mΩ mG id Pr
  have hPG : ∀ s, MeasurableSet[mG] s → PG s = Pr s := by
    intro s hs
    show (@Measure.map Ω Ω mΩ mG id Pr) s = Pr s
    rw [Measure.map_apply (μ := Pr) hid hs]; rfl
  have : @IsProbabilityMeasure Ω mG PG := ⟨by rw [hPG _ MeasurableSet.univ]; exact measure_univ⟩
  have hI : @IndepFun Ω E Ω mΩ mE mG ξ id Pr := by
    refine (IndepFun_iff_Indep (mβ := mE) (mγ := mG) ξ id Pr).2 ?_
    have h1 : MeasurableSpace.comap ξ mE ≤ mF := hξ.comap_le
    have h2 : MeasurableSpace.comap (id : Ω → Ω) mG = mG := MeasurableSpace.comap_id
    rw [h2]
    exact indep_of_indep_of_le_left hind h1
  have hmap := (@indepFun_iff_map_prod_eq_prod_map_map Ω E Ω mΩ Pr ξ id mE mG _
    hξm.aemeasurable (@Measurable.aemeasurable Ω Ω mΩ mG id Pr hid)).1 hI
  have hpair : @Measurable Ω (E × Ω) mΩ (@Prod.instMeasurableSpace E Ω mE mG)
      (fun ω => (ξ ω, id ω)) := hξm.prodMk hid
  calc ∫⁻ ω, f (ξ ω, ω) ∂Pr
      = @lintegral (E × Ω) (@Prod.instMeasurableSpace E Ω mE mG)
          (@Measure.map Ω (E × Ω) mΩ (@Prod.instMeasurableSpace E Ω mE mG)
            (fun ω => (ξ ω, id ω)) Pr) f := by
        rw [@lintegral_map Ω (E × Ω) mΩ (@Prod.instMeasurableSpace E Ω mE mG) Pr f _ hf hpair]
        rfl
    _ = @lintegral (E × Ω) (@Prod.instMeasurableSpace E Ω mE mG)
          (@Measure.prod E Ω mE mG (Pr.map ξ) PG) f := by rw [hmap]
    _ = ∫⁻ y, @lintegral Ω mG PG (fun ω => f (y, ω)) ∂(Pr.map ξ) :=
        @lintegral_prod E Ω mE mG (Pr.map ξ) PG _ f hf.aemeasurable
    _ = ∫⁻ y, ∫⁻ ω, f (y, ω) ∂Pr ∂(Pr.map ξ) := by
        congr 1; funext y
        have hfy : @Measurable Ω ℝ≥0∞ mG _ (fun ω => f (y, ω)) :=
          hf.comp (@measurable_prodMk_left E Ω mE mG y)
        show @lintegral Ω mG (@Measure.map Ω Ω mΩ mG id Pr) (fun ω => f (y, ω)) = _
        rw [@lintegral_map Ω Ω mΩ mG Pr _ id hfy hid]
        rfl

end MarkovX

-- ===== Solutions/Markov/B_Flow.lean =====

open MeasureTheory Set
open scoped NNReal

namespace MarkovX

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma flow_lip (b : E → E) (K : ℝ≥0) (hb : LipschitzWith K b) (c : ℝ≥0 → E)
    (X Y : ℝ≥0 → E) (hX : Continuous X) (hY : Continuous Y) (x y : E)
    (hXe : ∀ t : ℝ≥0, X t = x + (∫ s in (0 : ℝ)..(t : ℝ), b (X s.toNNReal)) + c t)
    (hYe : ∀ t : ℝ≥0, Y t = y + (∫ s in (0 : ℝ)..(t : ℝ), b (Y s.toNNReal)) + c t)
    (t : ℝ≥0) :
    ‖X t - Y t‖ ≤ ‖x - y‖ * (1 + K * t * Real.exp (K * t)) := by
  have hbc : Continuous b := hb.continuous
  have hXr : Continuous fun r : ℝ => X r.toNNReal := hX.comp continuous_real_toNNReal
  have hYr : Continuous fun r : ℝ => Y r.toNNReal := hY.comp continuous_real_toNNReal
  set u : ℝ → ℝ := fun r => ‖X r.toNNReal - Y r.toNNReal‖ with hu
  have huc : Continuous u := (hXr.sub hYr).norm
  have hbound : ∀ r : ℝ, 0 ≤ r → u r ≤ ‖x - y‖ + (K : ℝ) * ∫ s in (0 : ℝ)..r, u s := by
    intro r hr
    have e : X r.toNNReal - Y r.toNNReal = (x - y) + ∫ s in (0 : ℝ)..r,
        (b (X s.toNNReal) - b (Y s.toNNReal)) := by
      have hi := intervalIntegral.integral_sub (μ := volume) (a := 0) (b := r)
        (f := fun s => b (X s.toNNReal)) (g := fun s => b (Y s.toNNReal))
        ((hbc.comp hXr).intervalIntegrable 0 r) ((hbc.comp hYr).intervalIntegrable 0 r)
      rw [hXe, hYe, hi]
      simp only [Real.coe_toNNReal _ hr]
      abel
    simp only [hu]
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    refine (intervalIntegral.norm_integral_le_integral_norm hr).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hr
      (((hbc.comp hXr).sub (hbc.comp hYr)).norm.intervalIntegrable 0 r)
      ((continuous_const.mul huc).intervalIntegrable 0 r) fun s _ => ?_
    exact hb.norm_sub_le _ _
  have hK : (0 : ℝ) ≤ K := K.2
  have ht : (0 : ℝ) ≤ t := t.2
  have hg := A3.gronwall_int u (fun _ => ‖x - y‖) huc continuous_const K hK t ht
    (fun _ _ => norm_nonneg _) (fun r hr => hbound r hr.1)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hg
  have h1 := hbound t ht
  have h2 := mul_le_mul_of_nonneg_left hg hK
  have hu_t : u t = ‖X t - Y t‖ := by simp [hu]
  rw [← hu_t]
  have hxy := norm_nonneg (x - y)
  nlinarith [Real.exp_pos (K * t)]

lemma flow_unique (b : E → E) (K : ℝ≥0) (hb : LipschitzWith K b) (c : ℝ≥0 → E)
    (X Y : ℝ≥0 → E) (hX : Continuous X) (hY : Continuous Y) (x : E)
    (hXe : ∀ t : ℝ≥0, X t = x + (∫ s in (0 : ℝ)..(t : ℝ), b (X s.toNNReal)) + c t)
    (hYe : ∀ t : ℝ≥0, Y t = x + (∫ s in (0 : ℝ)..(t : ℝ), b (Y s.toNNReal)) + c t) :
    X = Y := by
  funext t
  have := flow_lip b K hb c X Y hX hY x x hXe hYe t
  rw [sub_self, norm_zero, zero_mul] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

end MarkovX

-- ===== Solutions/Markov/C_Shift.lean =====

open MeasureTheory Set
open scoped NNReal

namespace MarkovX
open GPhNGIDiffusion.EMError

variable {d : ℕ}

lemma mv_sub' (A : Matrix (Fin d) (Fin d) ℝ) (u v : EthierKurtz.SDEState d) :
    mv A (u - v) = mv A u - mv A v := by
  unfold mv
  rw [WithLp.ofLp_sub, Matrix.mulVec_sub, WithLp.toLp_sub]

lemma shift_eq {Ω : Type*} (b : EthierKurtz.SDEState d → EthierKurtz.SDEState d)
    (hbc : Continuous b) (σ : Matrix (Fin d) (Fin d) ℝ)
    (B X : ℝ≥0 → Ω → EthierKurtz.SDEState d) (x : EthierKurtz.SDEState d)
    (hX : SolvesAdditiveSDE b σ B X x) (s : ℝ≥0) (ω : Ω) (u : ℝ≥0) :
    X (s + u) ω = X s ω + (∫ r in (0 : ℝ)..(u : ℝ), b (X (s + r.toNNReal) ω)) +
      mv σ (B (s + u) ω - B s ω) := by
  have hXr : Continuous fun r : ℝ => b (X r.toNNReal ω) :=
    hbc.comp ((hX.1 ω).comp continuous_real_toNNReal)
  rw [hX.2 ω (s + u), hX.2 ω s, mv_sub']
  have h1 : ∫ r in (0 : ℝ)..(u : ℝ), b (X (s + r.toNNReal) ω) =
      ∫ r in (0 : ℝ)..(u : ℝ), b (X ((s : ℝ) + r).toNNReal ω) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    have hu0 : (0 : ℝ) ≤ u := u.2
    have hr0 : 0 ≤ r := by
      rcases Set.mem_uIcc.1 hr with h | h
      · exact h.1
      · linarith [h.1, h.2]
    have e : s + r.toNNReal = ((s : ℝ) + r).toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_add, Real.coe_toNNReal _ hr0]
      exact (Real.coe_toNNReal _ (add_nonneg s.2 hr0)).symm
    rw [e]
  have h2 : ∫ r in (0 : ℝ)..(u : ℝ), b (X ((s : ℝ) + r).toNNReal ω) =
      ∫ r in (s : ℝ)..((s : ℝ) + u), b (X r.toNNReal ω) := by
    rw [intervalIntegral.integral_comp_add_left (fun r => b (X r.toNNReal ω)), add_zero]
  have h3 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := 0) (b := (s : ℝ))
    (c := (s : ℝ) + u) (hXr.intervalIntegrable _ _) (hXr.intervalIntegrable _ _)
  rw [h1, h2, NNReal.coe_add, ← h3]
  abel

end MarkovX

-- ===== Solutions/L22/A_Hold.lean =====

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace L22H
open GPhNGIDiffusion.EMError ErgX

variable {d : ℕ}

/-- a coupling: one Brownian motion driving the solutions from all starting points -/
lemma coupling (M : Model d)
    (P : ℝ≥0 → EthierKurtz.SDEState d → Measure (EthierKurtz.SDEState d))
    (hP : IsTransitionFunction M.drift M.σ P) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Pr : Measure Ω) (_ : IsProbabilityMeasure Pr)
      (B : ℝ≥0 → Ω → EthierKurtz.SDEState d)
      (X : EthierKurtz.SDEState d → ℝ≥0 → Ω → EthierKurtz.SDEState d),
      EthierKurtz.IsStandardBrownian Pr B ∧ (∀ x, SolvesAdditiveSDE M.drift M.σ B (X x) x) ∧
      (∀ x t, P t x = Pr.map (X x t)) ∧ (∀ x t, Measurable (X x t)) ∧
      (∀ x, Measurable (fun p : ℝ≥0 × Ω => X x p.1 p.2)) := by
  obtain ⟨Ω, mΩ, Pr, hPr, B, hB⟩ := EthierKurtz.exists_isStandardBrownian d
  obtain ⟨K, hK⟩ := drift_lipW M
  obtain ⟨X, hX⟩ := GPhNGIDiffusion.EMError.additiveSDE_flow_exists M.drift K hK M.σ B hB.2.1
  have hsol : GPhNGIDiffusion.OccupationCLT.IsSolution M.drift M.σ B X :=
    fun x ω => ⟨(hX x).1 ω, fun t => (hX x).2 ω t⟩
  have had := fun x => GPhNGIDiffusion.OccupationCLT.solution_adapted M.drift K hK M.σ B hB.1 X hsol x
  exact ⟨Ω, mΩ, Pr, hPr, B, X, hB, hX, fun x t => (hP Ω Pr B (X x) x hB (hX x) t).symm,
    fun x t => (had x).2.1 t, fun x => (had x).2.2⟩

/-- moments of the transition function with the natural polynomial weight -/
lemma momP (M : Model d)
    (P : ℝ≥0 → EthierKurtz.SDEState d → Measure (EthierKurtz.SDEState d))
    (hP : IsTransitionFunction M.drift M.σ P)
    (μ : Measure (EthierKurtz.SDEState d)) (hμ : IsInvariantMeasure P μ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x t, ∫⁻ y, ENNReal.ofReal (‖y‖ ^ k) ∂(P t x) ≤
      ENNReal.ofReal (C * (1 + ‖x‖) ^ k) := by
  obtain ⟨Qm, κ, c2, c₁, c₁', -, -, -, -, -, -, hV⟩ := lyapunov_A4_A7_corrected M
  set V := lyapunovA4 M Qm κ c2
  obtain ⟨cv, hcv, -, hmomV, -, -⟩ := lemma_A_1_moments M P hP μ hμ V c₁ c₁' hV (k + 1) (by omega)
  obtain ⟨hC2, hV0, ⟨a, A, Bc, ha, hA, hBc, hab⟩, -, hc₁, -, -⟩ := hV
  obtain ⟨K, hK⟩ := drift_lipW M
  obtain ⟨hprob, -, -⟩ := transition_markov M.drift K hK M.σ P hP
  have hVm : Measurable V := hC2.continuous.measurable
  set ℓ := k + 1
  -- constant
  set D := (A + Bc) ^ ℓ + cv / c₁ with hD
  have hD0 : 0 < D := by positivity
  refine ⟨1 + D / a ^ ℓ, by positivity, fun x t => ?_⟩
  haveI := hprob t x
  set w := 1 + ‖x‖ with hw
  have hw1 : 1 ≤ w := by linarith [norm_nonneg x]
  have hw0 : 0 < w := by linarith
  -- pointwise: ‖y‖^k ≤ w^k (1 + (‖y‖/w)^(2ℓ)) ≤ w^k + V^ℓ / (a^ℓ w^(2ℓ-k))
  have hpt : ∀ y, ‖y‖ ^ k ≤ w ^ k + w ^ k * (V y ^ ℓ / (a ^ ℓ * w ^ (2 * ℓ))) := by
    intro y
    have hy0 := norm_nonneg y
    set u := ‖y‖ / w with hu
    have hu0 : 0 ≤ u := div_nonneg hy0 hw0.le
    have hyu : ‖y‖ = w * u := by rw [hu]; field_simp
    have h1 : u ^ k ≤ 1 + u ^ (2 * ℓ) := by
      rcases le_total u 1 with h | h
      · have := pow_le_one₀ hu0 h (n := k); linarith [pow_nonneg hu0 (2 * ℓ)]
      · have := pow_le_pow_right₀ h (show k ≤ 2 * ℓ by omega); linarith
    have h2 : u ^ (2 * ℓ) ≤ V y ^ ℓ / (a ^ ℓ * w ^ (2 * ℓ)) := by
      rw [le_div_iff₀ (by positivity)]
      have : (a * ‖y‖ ^ 2) ^ ℓ ≤ V y ^ ℓ := pow_le_pow_left₀ (by positivity) (hab y).1 ℓ
      calc u ^ (2 * ℓ) * (a ^ ℓ * w ^ (2 * ℓ)) = (a * ‖y‖ ^ 2) ^ ℓ := by
            rw [hyu, pow_mul, pow_mul, mul_pow, mul_pow, mul_pow]; ring
        _ ≤ V y ^ ℓ := this
    calc ‖y‖ ^ k = w ^ k * u ^ k := by rw [hyu, mul_pow]
      _ ≤ w ^ k * (1 + V y ^ ℓ / (a ^ ℓ * w ^ (2 * ℓ))) :=
          mul_le_mul_of_nonneg_left (h1.trans (by linarith)) (by positivity)
      _ = _ := by ring
  have hVx : V x ^ ℓ ≤ (A + Bc) ^ ℓ * w ^ (2 * ℓ) := by
    rw [pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ (hV0 x) ?_ ℓ
    have := (hab x).2
    nlinarith [norm_nonneg x, sq_nonneg ‖x‖]
  have hmom := hmomV x t
  have he1 : Real.exp (-c₁ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [t.2])
  have he0 := Real.exp_pos (-c₁ * t)
  have hbound : Real.exp (-c₁ * t) * V x ^ ℓ + cv * (1 - Real.exp (-c₁ * t)) / c₁ ≤
      D * w ^ (2 * ℓ) := by
    have h1 : Real.exp (-c₁ * t) * V x ^ ℓ ≤ (A + Bc) ^ ℓ * w ^ (2 * ℓ) :=
      (mul_le_of_le_one_left (pow_nonneg (hV0 x) _) he1).trans hVx
    have h2 : cv * (1 - Real.exp (-c₁ * t)) / c₁ ≤ cv / c₁ * w ^ (2 * ℓ) := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hc₁.le
      have : 1 ≤ w ^ (2 * ℓ) := one_le_pow₀ hw1
      nlinarith
    rw [hD]; nlinarith
  calc ∫⁻ y, ENNReal.ofReal (‖y‖ ^ k) ∂(P t x)
      ≤ ∫⁻ y, (ENNReal.ofReal (w ^ k) + ENNReal.ofReal (w ^ k / (a ^ ℓ * w ^ (2 * ℓ))) *
          ENNReal.ofReal (V y ^ ℓ)) ∂(P t x) := by
        refine lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by have := hV0 y; positivity)]
        refine ENNReal.ofReal_le_ofReal ((hpt y).trans (le_of_eq ?_))
        field_simp
    _ = ENNReal.ofReal (w ^ k) + ENNReal.ofReal (w ^ k / (a ^ ℓ * w ^ (2 * ℓ))) *
          ∫⁻ y, ENNReal.ofReal (V y ^ ℓ) ∂(P t x) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (w ^ k) + ENNReal.ofReal (w ^ k / (a ^ ℓ * w ^ (2 * ℓ))) *
          ENNReal.ofReal (D * w ^ (2 * ℓ)) := by
        gcongr
        exact hmom.trans (ENNReal.ofReal_le_ofReal hbound)
    _ = ENNReal.ofReal ((1 + D / a ^ ℓ) * w ^ k) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1; field_simp


lemma lip_cont {h : EthierKurtz.SDEState d → ℝ} (hh : IsLip1 h) : Continuous h := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]; simpa using hh x y

lemma int_lip (M : Model d)
    (P : ℝ≥0 → EthierKurtz.SDEState d → Measure (EthierKurtz.SDEState d))
    (hP : IsTransitionFunction M.drift M.σ P)
    (μ : Measure (EthierKurtz.SDEState d)) (hμ : IsInvariantMeasure P μ)
    (h : EthierKurtz.SDEState d → ℝ) (hh : IsLip1 h) (x : EthierKurtz.SDEState d) (t : ℝ≥0) :
    Integrable h (P t x) := by
  obtain ⟨C, -, hC⟩ := momP M P hP μ hμ 1
  obtain ⟨K, hK⟩ := drift_lipW M
  obtain ⟨hprob, -, -⟩ := transition_markov M.drift K hK M.σ P hP
  haveI := hprob t x
  refine ⟨(lip_cont hh).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  calc ∫⁻ y, ENNReal.ofReal ‖h y‖ ∂(P t x) ≤ ∫⁻ y, (ENNReal.ofReal |h 0| + ENNReal.ofReal (‖y‖ ^ 1))
        ∂(P t x) := lintegral_mono fun y => by
          rw [← ENNReal.ofReal_add (abs_nonneg _) (by positivity), Real.norm_eq_abs, pow_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have := hh y 0; simp only [sub_zero] at this
          have := abs_sub_abs_le_abs_sub (h y) (h 0); linarith
    _ = ENNReal.ofReal |h 0| + ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 1) ∂(P t x) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top,
        lt_of_le_of_lt (hC x t) ENNReal.ofReal_lt_top⟩

lemma one_add_le_exp2 (a : ℝ) (ha : 0 ≤ a) : 1 + a * Real.exp a ≤ Real.exp (2 * a) := by
  have h1 : a ≤ Real.exp a - 1 := by linarith [Real.add_one_le_exp a]
  have h2 : Real.exp (2 * a) = Real.exp a * Real.exp a := by rw [← Real.exp_add]; ring_nf
  have h3 : 1 ≤ Real.exp a := Real.one_le_exp ha
  nlinarith

/-- Lipschitz dependence on the initial point (synchronous coupling) -/
lemma Pt_lip (M : Model d)
    (P : ℝ≥0 → EthierKurtz.SDEState d → Measure (EthierKurtz.SDEState d))
    (hP : IsTransitionFunction M.drift M.σ P)
    (μ : Measure (EthierKurtz.SDEState d)) (hμ : IsInvariantMeasure P μ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ h : EthierKurtz.SDEState d → ℝ, IsLip1 h → ∀ x z t,
      |∫ y, h y ∂(P t x) - ∫ y, h y ∂(P t z)| ≤ Real.exp (L * t) * ‖x - z‖ := by
  obtain ⟨K, hK⟩ := drift_lipW M
  obtain ⟨Ω, mΩ, Pr, hPr, B, X, hB, hX, hlaw, hXm, -⟩ := coupling M P hP
  refine ⟨2 * K, by positivity, fun h hh x z t => ?_⟩
  have hi : ∀ y, Integrable (fun ω => h (X y t ω)) Pr := by
    intro y
    have := int_lip M P hP μ hμ h hh y t
    rw [hlaw] at this
    exact this.comp_measurable (hXm y t)
  rw [hlaw, hlaw, integral_map (hXm x t).aemeasurable (lip_cont hh).aestronglyMeasurable,
    integral_map (hXm z t).aemeasurable (lip_cont hh).aestronglyMeasurable, ← integral_sub (hi x) (hi z)]
  refine (abs_integral_le_integral_abs).trans ?_
  have hb : ∀ ω, |h (X x t ω) - h (X z t ω)| ≤ Real.exp (2 * K * t) * ‖x - z‖ := by
    intro ω
    refine (hh _ _).trans ?_
    have := MarkovX.flow_lip M.drift K hK (fun u => mv M.σ (B u ω)) (fun u => X x u ω)
      (fun u => X z u ω) ((hX x).1 ω) ((hX z).1 ω) x z (fun u => (hX x).2 ω u)
      (fun u => (hX z).2 ω u) t
    refine this.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have := one_add_le_exp2 (K * t) (by positivity)
    rw [show 2 * (K : ℝ) * t = 2 * (K * t) by ring]; exact this
  calc ∫ ω, |h (X x t ω) - h (X z t ω)| ∂Pr ≤ ∫ ω, Real.exp (2 * K * t) * ‖x - z‖ ∂Pr :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _)
          (ae_of_all _ hb)
    _ = _ := by simp

/-- measurability in time of `t ↦ P_t h(x)` -/
lemma Pt_meas (M : Model d)
    (P : ℝ≥0 → EthierKurtz.SDEState d → Measure (EthierKurtz.SDEState d))
    (hP : IsTransitionFunction M.drift M.σ P)
    (h : EthierKurtz.SDEState d → ℝ) (hh : IsLip1 h) (x : EthierKurtz.SDEState d) :
    StronglyMeasurable (fun t : ℝ => ∫ y, h y ∂(P t.toNNReal x)) := by
  obtain ⟨Ω, mΩ, Pr, hPr, B, X, hB, hX, hlaw, hXm, hXj⟩ := coupling M P hP
  have e : (fun t : ℝ => ∫ y, h y ∂(P t.toNNReal x)) =
      fun t : ℝ => ∫ ω, h (X x t.toNNReal ω) ∂Pr := by
    funext t
    rw [hlaw, integral_map (hXm x _).aemeasurable (lip_cont hh).aestronglyMeasurable]
  rw [e]
  have hj : Measurable (fun p : ℝ × Ω => h (X x p.1.toNNReal p.2)) :=
    (lip_cont hh).measurable.comp ((hXj x).comp (measurable_real_toNNReal.prodMap measurable_id))
  exact hj.stronglyMeasurable.integral_prod_right'

lemma min_le_rpow (a b β : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (x : ℝ)
    (hxa : x ≤ a) (hxb : x ≤ b) : x ≤ a ^ β * b ^ (1 - β) := by
  rcases le_total a b with h | h
  · calc x ≤ a := hxa
      _ = a ^ β * a ^ (1 - β) := by
          rw [← Real.rpow_add' ha (by linarith : β + (1 - β) ≠ 0)]; simp
      _ ≤ a ^ β * b ^ (1 - β) := by
          gcongr
  · calc x ≤ b := hxb
      _ = b ^ β * b ^ (1 - β) := by
          rw [← Real.rpow_add' hb (by linarith : β + (1 - β) ≠ 0)]; simp
      _ ≤ a ^ β * b ^ (1 - β) := by
          gcongr


lemma rpow_le_one_add (A p : ℝ) (hA : 0 ≤ A) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : A ^ p ≤ 1 + A := by
  rcases le_total A 1 with h | h
  · linarith [Real.rpow_le_one hA h hp0]
  · have := Real.rpow_le_rpow_of_exponent_le h hp1
    rw [Real.rpow_one] at this; linarith

/-- **Stage A.** The Stein solution has linear growth and is Hölder continuous with a linearly
growing Hölder constant, uniformly over `h ∈ Lip(1)`. -/
theorem stein_hoelder (M : Model d)
    (P : ℝ≥0 → EthierKurtz.SDEState d → Measure (EthierKurtz.SDEState d))
    (hP : IsTransitionFunction M.drift M.σ P)
    (μ : Measure (EthierKurtz.SDEState d)) (hμ : IsInvariantMeasure P μ) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ β ≤ 1 ∧ ∀ h : EthierKurtz.SDEState d → ℝ, IsLip1 h →
      (∀ x, |steinSolution P μ h x| ≤ C * (1 + ‖x‖)) ∧
      ∀ x z, |steinSolution P μ h x - steinSolution P μ h z| ≤
        C * (1 + ‖x‖ + ‖z‖) * ‖x - z‖ ^ β := by
  obtain ⟨C₀, c, hC₀, hc, hK1⟩ := GPhNGIDiffusion.EMError.stein_exp_decay M P hP μ hμ
  obtain ⟨L, hL, hLip⟩ := Pt_lip M P hP μ hμ
  set β := c / (2 * (L + c)) with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 := by
    rw [hβ, div_le_one (by positivity)]; linarith
  have hexp : L * β - c * (1 - β) = -(c / 2) := by
    rw [hβ]; field_simp; ring
  refine ⟨(2 / c) * (1 + 2 * C₀) + C₀ / c, β, by positivity, hβ0, hβ1, fun h hh => ?_⟩
  set g : EthierKurtz.SDEState d → ℝ → ℝ :=
    fun x t => (∫ y, h y ∂(P t.toNNReal x)) - ∫ y, h y ∂μ with hg
  have hgb : ∀ x, ∀ t ∈ Ioi (0 : ℝ), ‖g x t‖ ≤ C₀ * (1 + ‖x‖) * Real.exp (-c * t) := by
    intro x t ht
    have := hK1 h hh x t.toNNReal
    rwa [Real.coe_toNNReal _ (le_of_lt ht)] at this
  have hexpint : IntegrableOn (fun t : ℝ => Real.exp (-c * t)) (Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 hc
  have hgi : ∀ x, IntegrableOn (g x) (Ioi 0) := by
    intro x
    refine Integrable.mono' (hexpint.const_mul (C₀ * (1 + ‖x‖)))
      ((Pt_meas M P hP h hh x).sub stronglyMeasurable_const).aestronglyMeasurable ?_
    exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => (hgb x t ht).trans (le_of_eq (by ring))
  have hint1 : ∫ t in Ioi (0 : ℝ), Real.exp (-c * t) = 1 / c := by
    rw [integral_exp_mul_Ioi (by linarith) 0]; first | (simp; done) | (simp; field_simp; done) | (field_simp; done) | (simp; ring)
  have hfeq : ∀ x, steinSolution P μ h x = -∫ t in Ioi (0 : ℝ), g x t := fun x => rfl
  constructor
  · intro x
    rw [hfeq, abs_neg]
    calc |∫ t in Ioi (0 : ℝ), g x t| ≤ ∫ t in Ioi (0 : ℝ), C₀ * (1 + ‖x‖) * Real.exp (-c * t) :=
          norm_integral_le_of_norm_le (hexpint.const_mul _)
            ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => hgb x t ht)
      _ = C₀ * (1 + ‖x‖) / c := by rw [integral_const_mul, hint1]; ring
      _ ≤ ((2 / c) * (1 + 2 * C₀) + C₀ / c) * (1 + ‖x‖) := by
          rw [add_mul, mul_div_right_comm]
          have : 0 ≤ (2 / c) * (1 + 2 * C₀) * (1 + ‖x‖) := by positivity
          linarith
  · intro x z
    set ρ := ‖x - z‖
    set A := C₀ * (2 + ‖x‖ + ‖z‖) with hA
    have hA0 : 0 ≤ A := by positivity
    have hpt : ∀ t ∈ Ioi (0 : ℝ), ‖g x t - g z t‖ ≤
        ρ ^ β * A ^ (1 - β) * Real.exp (-(c / 2) * t) := by
      intro t ht
      have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
      have h1 : ‖g x t - g z t‖ ≤ Real.exp (L * t) * ρ := by
        have := hLip h hh x z t.toNNReal
        rw [Real.coe_toNNReal _ ht0] at this
        rw [Real.norm_eq_abs, hg]; simp only; rwa [sub_sub_sub_cancel_right]
      have h2 : ‖g x t - g z t‖ ≤ A * Real.exp (-c * t) := by
        refine (norm_sub_le _ _).trans ?_
        have := hgb x t ht; have := hgb z t ht
        rw [hA]; nlinarith [Real.exp_pos (-c * t)]
      refine (min_le_rpow _ _ β (by positivity) (by positivity) hβ0.le hβ1 _ h1 h2).trans
        (le_of_eq ?_)
      rw [Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _),
        Real.mul_rpow hA0 (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul]
      have : Real.exp (L * t * β) * Real.exp (-c * t * (1 - β)) = Real.exp (-(c / 2) * t) := by
        rw [← Real.exp_add]; congr 1
        have := congrArg (· * t) hexp; linarith
      rw [← this]; ring
    have hbint : IntegrableOn (fun t : ℝ => ρ ^ β * A ^ (1 - β) * Real.exp (-(c / 2) * t)) (Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < c / 2)).const_mul _
    have hint2 : ∫ t in Ioi (0 : ℝ), Real.exp (-(c / 2) * t) = 2 / c := by
      rw [integral_exp_mul_Ioi (by linarith) 0]; first | (simp; done) | (simp; field_simp; done) | (field_simp; done) | (simp; ring)
    rw [hfeq, hfeq, neg_sub_neg, ← integral_sub (hgi z) (hgi x), ← abs_neg, ← integral_neg]
    have e : (fun t => -(g z t - g x t)) = fun t => g x t - g z t := by funext t; ring
    rw [e]
    calc |∫ t in Ioi (0 : ℝ), (g x t - g z t)|
        ≤ ∫ t in Ioi (0 : ℝ), ρ ^ β * A ^ (1 - β) * Real.exp (-(c / 2) * t) :=
          norm_integral_le_of_norm_le hbint ((ae_restrict_mem measurableSet_Ioi).mono hpt)
      _ = ρ ^ β * A ^ (1 - β) * (2 / c) := by rw [integral_const_mul, hint2]
      _ ≤ ρ ^ β * (1 + A) * (2 / c) := by
          gcongr
          exact rpow_le_one_add A _ hA0 (by linarith) (by linarith)
      _ ≤ ((2 / c) * (1 + 2 * C₀) + C₀ / c) * (1 + ‖x‖ + ‖z‖) * ρ ^ β := by
          have hρ := Real.rpow_nonneg (norm_nonneg (x - z)) β
          have h3 : (1 + A) * (2 / c) ≤ (2 / c) * (1 + 2 * C₀) * (1 + ‖x‖ + ‖z‖) := by
            rw [hA]
            have : 0 ≤ 2 / c := by positivity
            have hn := add_nonneg (norm_nonneg x) (norm_nonneg z)
            nlinarith [mul_nonneg this hn, mul_nonneg (mul_nonneg this hC₀.le) hn]
          have h4 : 0 ≤ C₀ / c * (1 + ‖x‖ + ‖z‖) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left h3 hρ, mul_nonneg h4 hρ]

end L22H

-- ===== tools/hold_tail.lean =====

open GPhNGIDiffusion.EMError in
theorem solution {d : ℕ} (M : Model d)
    (P : ℝ≥0 → EthierKurtz.SDEState d → Measure (EthierKurtz.SDEState d))
    (hP : IsTransitionFunction M.drift M.σ P)
    (μ : Measure (EthierKurtz.SDEState d)) (hμ : IsInvariantMeasure P μ) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ β ≤ 1 ∧ ∀ h : EthierKurtz.SDEState d → ℝ, IsLip1 h →
      (∀ x, |steinSolution P μ h x| ≤ C * (1 + ‖x‖)) ∧
      ∀ x z, |steinSolution P μ h x - steinSolution P μ h z| ≤
        C * (1 + ‖x‖ + ‖z‖) * ‖x - z‖ ^ β :=
  L22H.stein_hoelder M P hP μ hμ
