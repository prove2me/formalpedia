-- Prove2me | solution 1 for GMCPBandit.Regret.whole_estimate_mse
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:14:53.189002+00:00
-- url     : https://prove2.me/submissions/b9f16a73-b6a4-4d12-bc7e-cc7f6a71bd55

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm
import Theorems.hex_16.hex_c1.Thm_GMCPBandit_Regret_measurable_armHistory
import Theorems.hex_ec.hex_06.Thm_GMCPBandit_Regret_measurable_deriv_param
import Theorems.hex_85.hex_21.Thm_GMCPBandit_Regret_estOn_excess_loss
import Theorems.hex_b9.hex_8c.Thm_GMCPBandit_Regret_whole_estimate_on_good_path
import Theorems.hex_d9.hex_2b.Thm_GMCPBandit_Regret_whole_sample_curvature_event_uniform
import Theorems.hex_9f.hex_79.Thm_GMCPBandit_Regret_inaccurate_round_count
import Theorems.hex_c0.hex_50.Thm_GMCPBandit_Regret_explore_count_upper
import Theorems.hex_cd.hex_b3.Thm_GMCPBandit_Regret_covariate_count_lower
import Theorems.hex_ca.hex_0e.Thm_GMCPBandit_Regret_whole_sample_score_bound
import Theorems.hex_b1.hex_27.Thm_GMCPBandit_Regret_second_moment_of_subgaussian_tail

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

universe u

private lemma ms_randomSet_congr1 {K : ℕ} (t0 : ℝ) (v v' : ℕ → ℝ) (u u' : ℕ → Fin K) (k : Fin K) (t : ℕ)
    (h : ∀ s, 1 ≤ s → s ≤ t → v s = v' s ∧ u s = u' s) :
    randomSet t0 v u k t = randomSet t0 v' u' k t := by
  classical
  unfold randomSet explore
  refine Finset.filter_congr fun s hs => ?_
  have := h s (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2
  rw [this.1, this.2]

private lemma ms_wholeSet_congr1 {K : ℕ} (p p' : ℕ → Fin K) (k : Fin K) (t : ℕ)
    (h : ∀ s, 1 ≤ s → s ≤ t → p s = p' s) : wholeSet p k t = wholeSet p' k t := by
  classical
  unfold wholeSet
  refine Finset.filter_congr fun s hs => ?_
  rw [h s (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2]

private lemma ms_estOn_congr {d : ℕ} (sel : WLSelector d) (lam a : ℝ) (S : Finset ℕ)
    (x x' : ℕ → Fin d → ℝ) (y y' : ℕ → ℝ) (h : ∀ s ∈ S, x s = x' s ∧ y s = y' s) :
    estOn sel lam a S x y = estOn sel lam a S x' y' := by
  unfold estOn
  split_ifs with hS
  · rfl
  · have : (fun i => (x (S.orderEmbOfFin rfl i), y (S.orderEmbOfFin rfl i))) =
        (fun i => (x' (S.orderEmbOfFin rfl i), y' (S.orderEmbOfFin rfl i))) := by
      funext i
      have hm := S.orderEmbOfFin_mem rfl i
      rw [(h _ hm).1, (h _ hm).2]
    rw [this]

private lemma ms_mem_randomSet {K : ℕ} (t0 : ℝ) (v : ℕ → ℝ) (u : ℕ → Fin K) (k : Fin K) (t : ℕ) :
    ∀ s ∈ randomSet t0 v u k t, 1 ≤ s ∧ s ≤ t := by
  classical
  intro s hs; unfold randomSet at hs; exact Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1

private lemma ms_mem_wholeSet {K : ℕ} (p : ℕ → Fin K) (k : Fin K) (t : ℕ) :
    ∀ s ∈ wholeSet p k t, 1 ≤ s ∧ s ≤ t := by
  classical
  intro s hs; unfold wholeSet at hs; exact Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1

private lemma ms_banditStep_congr1 {d K : ℕ} (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (sel : WLSelector d)
    (tb : ArgmaxRule K) (θ : AlgParams) (t : ℕ) (ht : 1 ≤ t) (x x' : ℕ → Fin d → ℝ)
    (y y' : ℕ → ℝ) (v v' : ℕ → ℝ) (u u' : ℕ → Fin K) (p p' : ℕ → Fin K)
    (hx : ∀ s, 1 ≤ s → s ≤ t → x s = x' s) (hy : ∀ s, 1 ≤ s → s + 1 ≤ t → y s = y' s)
    (hv : ∀ s, 1 ≤ s → s ≤ t → v s = v' s) (hu : ∀ s, 1 ≤ s → s ≤ t → u s = u' s)
    (hp : ∀ s, 1 ≤ s → s + 1 ≤ t → p s = p' s) :
    banditStep ν g sel tb θ t x y v u p = banditStep ν g sel tb θ t x' y' v' u' p' := by
  have hR : ∀ k, randomSet θ.t0 v u k (t - 1) = randomSet θ.t0 v' u' k (t - 1) := fun k =>
    ms_randomSet_congr1 _ _ _ _ _ k _ (fun s h1 hs => ⟨hv s h1 (by omega), hu s h1 (by omega)⟩)
  have hW : ∀ k, wholeSet p k (t - 1) = wholeSet p' k (t - 1) := fun k =>
    ms_wholeSet_congr1 _ _ k _ (fun s h1 hs => hp s h1 (by omega))
  have hβr : ∀ k, estOn sel (lam1 θ.lam10 d (t - 1)) θ.a (randomSet θ.t0 v u k (t - 1)) x y =
      estOn sel (lam1 θ.lam10 d (t - 1)) θ.a (randomSet θ.t0 v' u' k (t - 1)) x' y' := by
    intro k
    rw [hR k]
    refine ms_estOn_congr _ _ _ _ _ _ _ _ (fun s hs => ?_)
    have h1 := ms_mem_randomSet _ _ _ _ _ s hs
    exact ⟨hx s h1.1 (by omega), hy s h1.1 (by omega)⟩
  have hβw : ∀ k, estOn sel (lam2 θ.lam20 d (t - 1)) θ.a (wholeSet p k (t - 1)) x y =
      estOn sel (lam2 θ.lam20 d (t - 1)) θ.a (wholeSet p' k (t - 1)) x' y' := by
    intro k
    rw [hW k]
    refine ms_estOn_congr _ _ _ _ _ _ _ _ (fun s hs => ?_)
    have h1 := ms_mem_wholeSet _ _ _ s hs
    exact ⟨hx s h1.1 (by omega), hy s h1.1 (by omega)⟩
  unfold banditStep explore
  simp only [hβr, hβw, hv t ht le_rfl, hu t ht le_rfl, hx t ht le_rfl]

private lemma ms_arm_causal1 {d K : ℕ} [NeZero K] (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (sel : WLSelector d)
    (tb : ArgmaxRule K) (θ : AlgParams) (x x' : ℕ → Fin d → ℝ) (r r' : ℕ → Fin K → ℝ)
    (v v' : ℕ → ℝ) (u u' : ℕ → Fin K) (t : ℕ)
    (hx : ∀ s, 1 ≤ s → s ≤ t → x s = x' s) (hr : ∀ s, 1 ≤ s → s + 1 ≤ t → r s = r' s)
    (hv : ∀ s, 1 ≤ s → s ≤ t → v s = v' s) (hu : ∀ s, 1 ≤ s → s ≤ t → u s = u' s) :
    armHistory ν g sel tb θ x r v u t = armHistory ν g sel tb θ x' r' v' u' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih (fun s h1 hs => hx s h1 (by omega)) (fun s h1 hs => hr s h1 (by omega))
      (fun s h1 hs => hv s h1 (by omega)) (fun s h1 hs => hu s h1 (by omega))
    rw [armHistory.eq_2, armHistory.eq_2, ih']
    congr 1
    refine ms_banditStep_congr1 ν g sel tb θ (t + 1) (by omega) x x' _ _ v v' u u' _ _ hx ?_ hv hu
      (fun _ _ _ => rfl)
    intro s h1 hs
    rw [hr s h1 hs]


private lemma ms_arm_eq {Ω : Type*} {d K : ℕ} [NeZero K] (ν : Measure ℝ) (g : ℝ → ℝ → ℝ)
    (sel : WLSelector d) (tb : ArgmaxRule K) (θ : AlgParams)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (ω : Ω) (s : ℕ) :
    arm ν g sel tb θ X R V A ω s =
      armHistory ν g sel tb θ (fun n => if 1 ≤ n then X n ω else 0)
        (fun n => if 1 ≤ n then R n ω else 0) (fun n => if 1 ≤ n then V n ω else 0)
        (fun n => if 1 ≤ n then A n ω else 0) s s := by
  unfold arm
  refine congrFun (ms_arm_causal1 ν g sel tb θ _ _ _ _ _ _ _ _ s ?_ ?_ ?_ ?_) s <;>
  · intro n h1 _; simp [h1]

private lemma ms_measurable_arm {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} [NeZero K]
    (P : Measure Ω) (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ)
    (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (Rmax b : ℝ) (hglm : IsGLMFamily ν g Rmax)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A)
    (sel : WLSelector d) (hsel : IsWLSelector g Rmax b sel) (tb : ArgmaxRule K)
    (htb : IsArgmaxRule tb) (θ : AlgParams) (s : ℕ) :
    Measurable (fun ω => arm ν g sel tb θ X R V A ω s) := by
  simp_rw [ms_arm_eq]
  have hq : Measurable (fun ω : Ω => ((fun n => if 1 ≤ n then X n ω else 0),
      (fun n => if 1 ≤ n then R n ω else 0), (fun n => if 1 ≤ n then V n ω else 0),
      (fun n => if 1 ≤ n then A n ω else 0))) := by
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)) <;>
    · refine measurable_pi_lambda _ fun n => ?_
      by_cases hn : 1 ≤ n
      · simp only [hn, if_true]
        first
        | exact hprim.measurable_X n hn
        | exact hprim.measurable_R n hn
        | exact hprim.coins.measurable_V n hn
        | exact hprim.coins.measurable_A n hn
      · simp only [hn, if_false]; exact measurable_const
  exact (measurable_pi_apply s).comp
    ((measurable_armHistory ν g Rmax b hglm sel hsel tb htb θ s).comp hq)

private lemma ms_measurable_wsum {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} [NeZero K]
    (P : Measure Ω) (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ)
    (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (Rmax b : ℝ) (hglm : IsGLMFamily ν g Rmax)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A)
    (sel : WLSelector d) (hsel : IsWLSelector g Rmax b sel) (tb : ArgmaxRule K)
    (htb : IsArgmaxRule tb) (θ : AlgParams) (k : Fin K) (t : ℕ)
    (F : ℕ → Ω → ℝ) (hF : ∀ s, 1 ≤ s → Measurable (F s)) :
    Measurable (fun ω => ∑ s ∈ wholeSet (arm ν g sel tb θ X R V A ω) k t, F s ω) := by
  classical
  have h : ∀ ω, ∑ s ∈ wholeSet (arm ν g sel tb θ X R V A ω) k t, F s ω =
      ∑ s ∈ Finset.Icc 1 t, if arm ν g sel tb θ X R V A ω s = k then F s ω else 0 := by
    intro ω
    unfold wholeSet
    rw [Finset.sum_filter]
  simp_rw [h]
  refine Finset.measurable_sum _ fun s hs => ?_
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  refine Measurable.ite ?_ (hF s hs1) measurable_const
  exact (ms_measurable_arm P 𝒳 PX ν g β Rmax b hglm X R V A hprim sel hsel tb htb θ s)
    (measurableSet_singleton k)

private lemma ms_l1_sub_le {d : ℕ} (u v : Fin d → ℝ) : l1 (u - v) ≤ l1 u + l1 v := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by simpa using abs_sub (u j) (v j)

private lemma ms_betaWhole_l1 {Ω : Type*} {d K : ℕ} [NeZero K] (ν : Measure ℝ) (g : ℝ → ℝ → ℝ)
    (Rmax b : ℝ) (hb : 0 ≤ b) (sel : WLSelector d) (hsel : IsWLSelector g Rmax b sel)
    (tb : ArgmaxRule K) (θ : AlgParams) (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ)
    (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K) (ω : Ω)
    (hrew : ∀ s, 1 ≤ s → ∀ k, |R s ω k| ≤ Rmax) (k : Fin K) (t : ℕ)
    (hlam : 0 ≤ lam2 θ.lam20 d t) (ha : 0 < θ.a) :
    l1 (betaWhole ν g sel tb θ X R V A k t ω) ≤ b := by
  classical
  unfold betaWhole
  set W := wholeSet (arm ν g sel tb θ X R V A ω) k t
  rcases W.eq_empty_or_nonempty with hW | hW
  · unfold estOn; rw [if_pos hW]; simp [l1, hb]
  · refine (estOn_excess_loss g Rmax b sel hsel _ θ.a hlam ha W hW (fun s => X s ω)
      (fun s => R s ω k) (fun s hs => ?_) 0 (by simp [l1, hb])).1
    have h1 := (ms_mem_wholeSet _ k t s hs).1
    exact abs_le.mp (hrew s h1 k)

private lemma ms_exp_decay (α t : ℝ) (hα : 0 < α) (ht : 1 ≤ t) :
    Real.exp (-(α * t)) ≤ 2 / (α * (t + 1)) := by
  have h1 : α * t + 1 ≤ Real.exp (α * t) := Real.add_one_le_exp _
  have hpos : 0 < α * t := by positivity
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  nlinarith

private lemma ms_poly_exp_decay (A q α t : ℝ) (hq : 0 ≤ q) (hα : 0 < α) (ht : 1 ≤ t) :
    Real.exp (A + q * Real.log t - α * t) ≤
      4 * Real.exp (A + (q + 1) * (Real.log (2 * (q + 1) / α) - 1)) / α / (t + 1) := by
  have hq1 : 0 < q + 1 := by linarith
  have hlogt : 0 ≤ Real.log t := Real.log_nonneg ht
  have hy : 0 < α * t / (2 * (q + 1)) := by positivity
  have hlog : Real.log t ≤ α * t / (2 * (q + 1)) - 1 + Real.log (2 * (q + 1) / α) := by
    have h := Real.log_le_sub_one_of_pos hy
    have heq : Real.log t = Real.log (α * t / (2 * (q + 1))) + Real.log (2 * (q + 1) / α) := by
      rw [← Real.log_mul hy.ne' (by positivity)]
      congr 1; field_simp
    linarith
  have hq2 : (q + 1) * Real.log t ≤ α * t / 2 + (q + 1) * (Real.log (2 * (q + 1) / α) - 1) := by
    have := mul_le_mul_of_nonneg_left hlog hq1.le
    have e : (q + 1) * (α * t / (2 * (q + 1))) = α * t / 2 := by field_simp
    nlinarith
  set Q := (q + 1) * (Real.log (2 * (q + 1) / α) - 1)
  have hstep : A + q * Real.log t - α * t ≤ (A + Q) + (-((α / 2) * t)) := by nlinarith
  calc Real.exp (A + q * Real.log t - α * t) ≤ Real.exp ((A + Q) + (-((α / 2) * t))) :=
        Real.exp_le_exp.mpr hstep
    _ = Real.exp (A + Q) * Real.exp (-((α / 2) * t)) := Real.exp_add _ _
    _ ≤ Real.exp (A + Q) * (2 / ((α / 2) * (t + 1))) :=
        mul_le_mul_of_nonneg_left (ms_exp_decay (α / 2) t (by positivity) ht) (Real.exp_pos _).le
    _ = 4 * Real.exp (A + Q) / α / (t + 1) := by field_simp; ring

private lemma ms_lam2_small (C4 lamStar : ℝ) (hC4 : 0 < C4) (hls : 0 < lamStar) (d : ℕ) (hd : 1 ≤ d) :
    ∃ T2 : ℝ, 0 ≤ T2 ∧ ∀ t : ℕ, T2 < (t : ℝ) + 1 → lam2 C4 d t ≤ lamStar := by
  set r := (lamStar / C4) ^ 2 with hr
  have hr0 : 0 < r := by positivity
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg hd'
  refine ⟨16 / r ^ 2 + 2 * Real.log d / r, by positivity, fun t ht => ?_⟩
  set u : ℝ := (t : ℝ) + 1 with hu
  have hu1 : 1 ≤ u := by simp [hu]
  have hu0 : 0 < u := by linarith
  have hsq : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
  have hsqsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0.le
  have hlogu : Real.log u ≤ 2 * Real.sqrt u := by
    have h := Real.log_le_sub_one_of_pos hsq
    have : Real.log u = 2 * Real.log (Real.sqrt u) := by
      rw [← Real.log_rpow hsq]; congr 1
      rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, sq, hsqsq]
    linarith
  have h1 : 16 / r ^ 2 < u := by
    have : 0 ≤ 2 * Real.log d / r := by positivity
    linarith
  have h2 : 2 * Real.log d / r < u := by
    have : 0 ≤ 16 / r ^ 2 := by positivity
    linarith
  have hA : 2 / Real.sqrt u ≤ r / 2 := by
    rw [div_le_div_iff₀ hsq (by norm_num)]
    have h16 : 16 < u * r ^ 2 := by rwa [div_lt_iff₀ (by positivity)] at h1
    by_contra hcon
    push Not at hcon
    have : Real.sqrt u * r < 4 := by linarith
    have h3 : (Real.sqrt u * r) ^ 2 < 16 := by
      have : 0 ≤ Real.sqrt u * r := by positivity
      nlinarith
    rw [mul_pow, sq, hsqsq] at h3
    linarith
  have hB : Real.log d / u ≤ r / 2 := by
    rw [div_le_iff₀ hu0]
    rw [div_lt_iff₀ hr0] at h2
    linarith
  have hfrac : (Real.log u + Real.log d) / u ≤ r := by
    have e1 : Real.log u / u ≤ 2 / Real.sqrt u := by
      rw [div_le_div_iff₀ hu0 hsq]
      calc Real.log u * Real.sqrt u ≤ 2 * Real.sqrt u * Real.sqrt u :=
            mul_le_mul_of_nonneg_right hlogu hsq.le
        _ = 2 * u := by rw [mul_assoc, hsqsq]
    rw [add_div]; linarith
  unfold lam2
  rw [← hu]
  calc C4 * Real.sqrt ((Real.log u + Real.log d) / u) ≤ C4 * Real.sqrt r :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfrac) hC4.le
    _ = lamStar := by
        rw [hr, Real.sqrt_sq (by positivity)]; field_simp

private lemma ms_sfinite {ν : Measure ℝ} {g : ℝ → ℝ → ℝ} {Rmax : ℝ} (hglm : IsGLMFamily ν g Rmax) :
    SFinite ν := by
  set f : ℝ → ENNReal := fun r => ENNReal.ofReal (g r 0) with hf
  have hfm : Measurable f :=
    ENNReal.measurable_ofReal.comp (hglm.measurable_g.comp (measurable_id.prodMk measurable_const))
  have hae : ∀ᵐ r ∂ν, r ∈ Set.Icc (-Rmax) Rmax := mem_ae_iff.mpr hglm.concentrated
  have hne0 : ∀ᵐ r ∂ν, f r ≠ 0 := hae.mono fun r hr => by
    simp only [hf, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hglm.pos r hr 0
  have hneT : ∀ᵐ r ∂ν, f r ≠ ⊤ := Filter.Eventually.of_forall fun r => ENNReal.ofReal_ne_top
  have hfin : IsFiniteMeasure (ν.withDensity f) :=
    isFiniteMeasure_withDensity_ofReal (hglm.integrable 0).2
  have hsig : SigmaFinite ((ν.withDensity f).withDensity (fun r => (f r)⁻¹)) := by
    refine SigmaFinite.withDensity_of_ne_top ?_
    have : ∀ᵐ r ∂(ν.withDensity f), f r ≠ 0 := (withDensity_absolutelyContinuous ν f).ae_le hne0
    exact this.mono fun r hr => ENNReal.inv_ne_top.mpr hr
  rw [withDensity_inv_same hfm hne0 hneT] at hsig
  infer_instance

private lemma ms_measurable_meanFn {ν : Measure ℝ} {g : ℝ → ℝ → ℝ} {Rmax : ℝ}
    (hglm : IsGLMFamily ν g Rmax) : Measurable (meanFn ν g) := by
  have := ms_sfinite hglm
  have hm : Measurable (Function.uncurry fun (η r : ℝ) => r * g r η) :=
    measurable_snd.mul (hglm.measurable_g.comp measurable_swap)
  exact (hm.stronglyMeasurable.integral_prod_right (ν := ν)).measurable

private lemma ms_measurableSet_optRegion {d K : ℕ} {𝒳 : Set (Fin d → ℝ)} {ν : Measure ℝ}
    {g : ℝ → ℝ → ℝ} {Rmax : ℝ} (hglm : IsGLMFamily ν g Rmax) (h𝒳 : MeasurableSet 𝒳)
    (β : Fin K → Fin d → ℝ) (h : ℝ) (k : Fin K) : MeasurableSet (optRegion 𝒳 ν g β h k) := by
  have hmf := ms_measurable_meanFn hglm
  have hj : ∀ j : Fin K, Measurable (fun x : Fin d → ℝ => meanFn ν g (x ⬝ᵥ β j)) := fun j =>
    hmf.comp (continuous_id.dotProduct continuous_const).measurable
  have hmax : Measurable (fun x => maxOther ν g β x k) := by
    unfold maxOther
    exact Measurable.iSup fun j => hj j.1
  exact h𝒳.inter (measurableSet_lt (hmax.add_const h) (hj k))

private lemma ms_harmonic (T : ℕ) : ∑ s ∈ Finset.Icc 1 T, (1 / (s : ℝ)) ≤ 1 + Real.log T := by
  have h := harmonic_le_one_add_log T
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  simpa [one_div] using h

private lemma ms_msum (t0 : ℝ) (ht0 : 0 ≤ t0) (T : ℕ) :
    ∑ s ∈ Finset.Icc 1 T, min 1 (t0 / s) ≤ t0 * (1 + Real.log T) := by
  calc ∑ s ∈ Finset.Icc 1 T, min 1 (t0 / s) ≤ ∑ s ∈ Finset.Icc 1 T, t0 * (1 / (s : ℝ)) :=
        Finset.sum_le_sum fun s _ => (min_le_right _ _).trans (by rw [mul_one_div])
    _ = t0 * ∑ s ∈ Finset.Icc 1 T, (1 / (s : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ t0 * (1 + Real.log T) := mul_le_mul_of_nonneg_left (ms_harmonic T) ht0

private lemma ms_B3_aux (Q ε t : ℝ) (hQ : 0 ≤ Q) (hε : 0 < ε) (ht : 1 ≤ t) :
    Q / (ε * t / 2) ≤ 4 * Q / ε / (t + 1) := by
  have ht0 : 0 < t := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e : 4 * Q / ε * (ε * t / 2) = 2 * Q * t := by field_simp; ring
  rw [e]
  nlinarith

private lemma ms_toP {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (S : Set Ω)
    (r r' : ℝ) (h : P.real S ≤ r) (hr : r ≤ r') : P S ≤ ENNReal.ofReal r' := by
  have h0 : 0 ≤ r' := (measureReal_nonneg.trans h).trans hr
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) h0).mpr (h.trans hr)


end GMCPBandit.Regret

open GMCPBandit.Regret

universe u

set_option maxHeartbeats 4000000 in
theorem solution {d K : ℕ} [NeZero K] (hd : 1 ≤ d) (hK : 2 ≤ K)
    (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) [IsFiniteMeasure PX] (hPX : PX 𝒳ᶜ = 0)
    (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ)
    (xmax s Rmax βmin b h pstar κ σ σ2 σ3 : ℝ) (Ko Ks : Finset (Fin K))
    (hglm : IsGLMFamily ν g Rmax) (hA1 : A1 𝒳 β xmax s Rmax βmin b)
    (hA3 : A3 𝒳 PX ν g β Ko Ks h pstar) (hA4 : A4 𝒳 PX ν g β Ko h s b κ)
    (hA5 : A5 g Rmax b xmax σ σ2 σ3) :
    ∃ C0min C5max : ℝ, 0 < C5max ∧ ∀ C0 : ℝ, max 20 C0min ≤ C0 →
    ∀ C5 : ℝ, 0 < C5 → C5 ≤ C5max →
    ∀ a : ℝ, 2304 * s / (κ * pstar) ≤ a →
    ∃ C4 CW : ℝ, 0 < C4 ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K),
      IsPrimitives P 𝒳 PX ν g β Rmax X R V A →
    ∀ sel : WLSelector d, IsWLSelector g Rmax b sel →
    ∀ tb : ArgmaxRule K, IsArgmaxRule tb →
    ∀ k ∈ Ko, ∀ t : ℕ,
      ∫⁻ ω, ENNReal.ofReal (l1 (betaWhole ν g sel tb ⟨2 * C0 * K, h, C5, C4, a⟩ X R V A k t ω -
        β k) ^ 2) ∂P ≤ ENNReal.ofReal (CW / ((t : ℝ) + 1)) := by
  classical
  obtain ⟨hxmax, hs, hRmax, hβmin0, hb, hdom, -, hβm, hl1⟩ := id hA1
  obtain ⟨hh, hp, -, -, -, hpU⟩ := id hA3
  obtain ⟨hκ, hA4'⟩ := id hA4
  have hσ : 0 < σ := hA5.1
  have hσ2 : 0 < σ2 := hA5.2.1
  have hF : ∀ r ∈ Set.Icc (-Rmax) Rmax, Differentiable ℝ (fun η => negLogDens g r η) ∧
      ∀ η : ℝ, |η| ≤ b * xmax → |deriv (fun η => negLogDens g r η) η| ≤ σ :=
    fun r hr => ⟨(hA5.2.2.2 r hr).1.differentiable (by simp),
      fun η hη => ((hA5.2.2.2 r hr).2.2 η hη).1⟩
  obtain ⟨C0min, C5max, hC5max, hinacc⟩ := inaccurate_round_count.{u} hK 𝒳 PX hPX ν g β xmax b Rmax σ
    hglm hxmax.le hb hdom hl1 hF (h / 4) (by positivity)
  refine ⟨C0min, C5max, hC5max, fun C0 hC0 C5 hC5 hC5' a ha => ?_⟩
  have hC0' : (20 : ℝ) ≤ C0 := (le_max_left _ _).trans hC0
  -- constants
  set κ' := pstar * κ / s with hκ'
  have hκ'0 : 0 < κ' := by positivity
  set M2 := σ2 * xmax ^ 2 with hM2def
  have hM2 : 0 < M2 := by positivity
  set δc := min (κ' / 68) M2 with hδc
  have hδc0 : 0 < δc := lt_min (by positivity) hM2
  have hδcM : δc ≤ M2 := min_le_right _ _
  have hδc68 : δc ≤ κ' / 68 := min_le_left _ _
  set ε := min (κ' / (64 * M2)) (pstar / 4) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hεp : ε ≤ pstar / 4 := min_le_right _ _
  have hε64 : ε ≤ κ' / (64 * M2) := min_le_left _ _
  set κ1 := κ' - 17 * δc with hκ1
  set c := (κ1 - 16 * σ2 * xmax ^ 2 * ε) / 2 with hc
  have hcκ : κ' / 4 ≤ c := by
    have h1 : 16 * σ2 * xmax ^ 2 * ε ≤ κ' / 4 := by
      have h2 := mul_le_mul_of_nonneg_left hε64 (by positivity : (0:ℝ) ≤ 16 * M2)
      have e : 16 * M2 * (κ' / (64 * M2)) = κ' / 4 := by field_simp; ring
      calc 16 * σ2 * xmax ^ 2 * ε = 16 * M2 * ε := by rw [hM2def]; ring
        _ ≤ 16 * M2 * (κ' / (64 * M2)) := h2
        _ = κ' / 4 := e
    rw [hc, hκ1]; linarith
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hcκ
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hca : 15 ≤ c * a := by
    have h1 : κ' / 4 * (2304 * s / (κ * pstar)) = 576 := by rw [hκ']; field_simp; ring
    have h2 : κ' / 4 * (2304 * s / (κ * pstar)) ≤ c * a :=
      mul_le_mul hcκ ha (by positivity) hc0.le
    linarith
  set C4 : ℝ := 32 * d * σ * xmax / pstar with hC4
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hC40 : 0 < C4 := by positivity
  set t0 : ℝ := 2 * C0 * K with ht0
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have ht00 : 0 ≤ t0 := by positivity
  -- the net size, uniform in k
  have hN := fun j : Fin K => whole_sample_curvature_event_uniform.{u} 𝒳 PX ν g β xmax s Rmax βmin b h
    σ σ2 σ3 hglm hA1 hA5 (supp (β j)) κ' δc hδc0 hδcM
  choose Nf hNf using hN
  set Nsum : ℝ := ∑ j, (Nf j : ℝ) with hNsum
  have hNsum0 : 0 ≤ Nsum := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  -- small λ₂
  set lamStar := βmin / (5 / c + a) with hlamStar
  have hls0 : 0 < lamStar := by positivity
  obtain ⟨T2, hT20, hT2⟩ := ms_lam2_small C4 lamStar hC40 hls0 d hd
  set α1 := δc ^ 2 / (16 * M2 ^ 2) with hα1
  have hα10 : 0 < α1 := by positivity
  set D2 := 4 * Real.exp (2 * t0 + (2 * t0 + 1) * (Real.log (2 * (2 * t0 + 1) / (ε / 2)) - 1)) /
    (ε / 2) with hD2
  set Cbad := 4 * Nsum / α1 + D2 + 4 * (Real.exp 2 * t0 ^ 2 + 4 * K) / ε + 20 / pstar + 2 * d
    with hCbad
  set Cgood := 2048 * (d : ℝ) ^ 2 * (σ * xmax) ^ 2 / (c ^ 2 * pstar ^ 2) with hCgood
  have hCbad0 : 0 ≤ Cbad := by positivity
  have hCgood0 : 0 ≤ Cgood := by positivity
  refine ⟨C4, 4 * b ^ 2 * Cbad + Cgood + 4 * b ^ 2 * (T2 + 1), hC40, ?_⟩
  intro Ω _ P _ X R V A hprim sel hsel tb htb k hk t
  set θ : AlgParams := ⟨2 * C0 * K, h, C5, C4, a⟩ with hθ
  set E : Ω → ℝ := fun ω => l1 (betaWhole ν g sel tb θ X R V A k t ω - β k) with hEdef
  have hrew := hprim.reward_bounded
  have hlam0' : 0 ≤ lam2 θ.lam20 d t := by
    show 0 ≤ lam2 C4 d t
    unfold lam2; positivity
  have hEle : ∀ ω, E ω ≤ 2 * b := by
    intro ω
    have h1 := ms_betaWhole_l1 ν g Rmax b hb.le sel hsel tb θ X R V A ω (fun s hs k => hrew s hs ω k) k t hlam0' ha0
    have h2 := ms_l1_sub_le (betaWhole ν g sel tb θ X R V A k t ω) (β k)
    have h3 := hl1 k
    simp only [hEdef]; linarith
  have hE0 : ∀ ω, 0 ≤ E ω := fun ω => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hE2 : ∀ ω, E ω ^ 2 ≤ 4 * b ^ 2 := by
    intro ω
    calc E ω ^ 2 ≤ (2 * b) ^ 2 := pow_le_pow_left₀ (hE0 ω) (hEle ω) 2
      _ = 4 * b ^ 2 := by ring
  have htr0 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  by_cases hsmall : (t : ℝ) + 1 ≤ T2 ∨ t = 0
  · calc ∫⁻ ω, ENNReal.ofReal (E ω ^ 2) ∂P ≤ ∫⁻ _, ENNReal.ofReal (4 * b ^ 2) ∂P :=
          lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hE2 ω)
      _ = ENNReal.ofReal (4 * b ^ 2) := by simp
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [le_div_iff₀ htr0]
          have hT : (t : ℝ) + 1 ≤ T2 + 1 := by
            rcases hsmall with h1 | h1
            · linarith
            · subst h1; simp; linarith
          have : 4 * b ^ 2 * ((t : ℝ) + 1) ≤ 4 * b ^ 2 * (T2 + 1) :=
            mul_le_mul_of_nonneg_left hT (by positivity)
          have : 0 ≤ 4 * b ^ 2 * Cbad + Cgood := by positivity
          linarith
  push Not at hsmall
  obtain ⟨hT2t, htne⟩ := hsmall
  have ht : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr htne
  have htr : (1 : ℝ) ≤ t := by exact_mod_cast ht
  set lam := lam2 C4 d t with hlamdef
  have hlam_le : lam ≤ lamStar := hT2 t hT2t
  have hlam0 : 0 < lam := by
    have hl1 : 0 < Real.log ((t : ℝ) + 1) := Real.log_pos (by linarith)
    have hl2 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd'
    have : 0 < (Real.log ((t : ℝ) + 1) + Real.log d) / ((t : ℝ) + 1) := by positivity
    rw [hlamdef]; unfold lam2
    exact mul_pos hC40 (Real.sqrt_pos.mpr this)
  have hβmin_t : 5 * lam / c + a * lam ≤ βmin := by
    have h1 : (5 / c + a) * lam ≤ (5 / c + a) * lamStar :=
      mul_le_mul_of_nonneg_left hlam_le (by positivity)
    have h2 : (5 / c + a) * lamStar = βmin := by
      rw [hlamStar]; field_simp
    calc 5 * lam / c + a * lam = (5 / c + a) * lam := by ring
      _ ≤ βmin := h1.trans h2.le
  set U := optRegion 𝒳 ν g β h k with hUdef
  have hUm : MeasurableSet U := ms_measurableSet_optRegion hglm hprim.measurableSet_domain β h k
  have hRE : ∀ ξ : Fin d → ℝ, l1 ξ ≤ b → ∀ u : Fin d → ℝ,
      l1 (restrictTo (supp (β k))ᶜ u) ≤ 3 * l1 (restrictTo (supp (β k)) u) →
      κ' * l1 (restrictTo (supp (β k)) u) ^ 2 ≤
        (PX U).toReal * (u ⬝ᵥ (condHessian 𝒳 PX ν g β h k ξ).mulVec u) := by
    intro ξ hξ u hu
    have h1 := hA4' k hk ξ hξ u hu
    have hpX : pstar ≤ (PX U).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp (hpU k hk)
    have h0 : 0 ≤ κ / s * l1 (restrictTo (supp (β k)) u) ^ 2 := by positivity
    have h2 : 0 ≤ u ⬝ᵥ (condHessian 𝒳 PX ν g β h k ξ).mulVec u := h0.trans h1
    calc κ' * l1 (restrictTo (supp (β k)) u) ^ 2 =
          pstar * (κ / s * l1 (restrictTo (supp (β k)) u) ^ 2) := by rw [hκ']; ring
      _ ≤ pstar * (u ⬝ᵥ (condHessian 𝒳 PX ν g β h k ξ).mulVec u) :=
          mul_le_mul_of_nonneg_left h1 hp.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hpX h2
  -- the bad events
  have hP1 := hNf k Ω P X R V A hprim k hUm hRE t ht
  have hP2 := explore_count_upper P V A hprim.coins t0 ht00 t _ (ms_msum t0 ht00 t) (ε * t / 2)
  have hP3 := hinacc C0 hC0 C5 hC5 hC5' Ω P X R V A hprim sel hsel a ha0 t (ε * t / 2)
    (by positivity)
  have hP4 := covariate_count_lower P 𝒳 PX ν g β Rmax X R V A hprim U hUm pstar (hpU k hk) t
  set τmax := lam * (pstar * t / 4) / 4 with hτmax
  have hτmax0 : 0 ≤ τmax / d := by positivity
  have hP5 := fun i : Fin d => whole_sample_score_bound 𝒳 PX ν g β xmax s Rmax βmin b σ σ2 σ3 hglm
    hA1 hA5 P X R V A hprim sel hsel tb htb θ k i t (τmax / d) hτmax0
  -- numerical bounds
  have hB1 : (Nf k : ℝ) * (2 * Real.exp (-((t : ℝ) * δc ^ 2 / (16 * (σ2 * xmax ^ 2) ^ 2)))) ≤
      4 * Nsum / α1 / ((t : ℝ) + 1) := by
    have e : -((t : ℝ) * δc ^ 2 / (16 * (σ2 * xmax ^ 2) ^ 2)) = -(α1 * t) := by
      rw [hα1, hM2def]; ring
    have hNk : (Nf k : ℝ) ≤ Nsum :=
      Finset.single_le_sum (fun j _ => Nat.cast_nonneg (Nf j)) (Finset.mem_univ k)
    have hdec := ms_exp_decay α1 t hα10 htr
    rw [e]
    calc (Nf k : ℝ) * (2 * Real.exp (-(α1 * t))) ≤ Nsum * (2 * (2 / (α1 * ((t : ℝ) + 1)))) :=
          mul_le_mul hNk (by linarith) (by positivity) hNsum0
      _ = 4 * Nsum / α1 / ((t : ℝ) + 1) := by field_simp; ring
  have hB2 : Real.exp (2 * (t0 * (1 + Real.log t)) - ε * t / 2) ≤ D2 / ((t : ℝ) + 1) := by
    have h := ms_poly_exp_decay (2 * t0) (2 * t0) (ε / 2) t (by positivity) (by positivity) htr
    have e : 2 * (t0 * (1 + Real.log t)) - ε * t / 2 = 2 * t0 + 2 * t0 * Real.log t - ε / 2 * t := by
      ring
    rw [e]; exact h
  have hB3 : (Real.exp 2 * (2 * C0 * K) ^ 2 + 4 * K) / (ε * t / 2) ≤
      4 * (Real.exp 2 * t0 ^ 2 + 4 * K) / ε / ((t : ℝ) + 1) := by
    have hQ : 0 ≤ Real.exp 2 * t0 ^ 2 + 4 * K := by positivity
    rw [← ht0]
    exact ms_B3_aux _ ε t hQ hε0 htr
  have hB4 : Real.exp (-(pstar * t / 10)) ≤ 20 / pstar / ((t : ℝ) + 1) := by
    have h := ms_exp_decay (pstar / 10) t (by positivity) htr
    have e : -(pstar * t / 10) = -(pstar / 10 * t) := by ring
    rw [e]; refine h.trans (le_of_eq ?_); field_simp; ring
  have hB5 : 2 * Real.exp (-(τmax / d) ^ 2 / (2 * t * (σ * xmax) ^ 2)) ≤ 2 / ((t : ℝ) + 1) := by
    set L := Real.log ((t : ℝ) + 1) with hL
    have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
    have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd'
    have hlam2 : C4 ^ 2 * (L / ((t : ℝ) + 1)) ≤ lam ^ 2 := by
      rw [hlamdef]; unfold lam2
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact div_le_div_of_nonneg_right (by linarith) htr0.le
    have hW : 0 < pstar ^ 2 * t / (512 * (d : ℝ) ^ 2 * (σ * xmax) ^ 2) := by positivity
    have hy : -(τmax / d) ^ 2 / (2 * t * (σ * xmax) ^ 2) =
        -(lam ^ 2 * (pstar ^ 2 * t / (512 * (d : ℝ) ^ 2 * (σ * xmax) ^ 2))) := by
      rw [hτmax]; field_simp; ring
    have hC4W : C4 ^ 2 * (pstar ^ 2 * t / (512 * (d : ℝ) ^ 2 * (σ * xmax) ^ 2)) = 2 * t := by
      rw [hC4]; field_simp; ring
    have hkey : L ≤ lam ^ 2 * (pstar ^ 2 * t / (512 * (d : ℝ) ^ 2 * (σ * xmax) ^ 2)) := by
      have h1 := mul_le_mul_of_nonneg_right hlam2 hW.le
      have h2 : C4 ^ 2 * (L / ((t : ℝ) + 1)) *
          (pstar ^ 2 * t / (512 * (d : ℝ) ^ 2 * (σ * xmax) ^ 2)) = 2 * t * L / ((t : ℝ) + 1) := by
        rw [mul_comm (C4 ^ 2) _, mul_assoc, hC4W]; field_simp
      have h3 : L ≤ 2 * t * L / ((t : ℝ) + 1) := by
        rw [le_div_iff₀ htr0]
        calc L * ((t : ℝ) + 1) ≤ L * (2 * t) :=
              mul_le_mul_of_nonneg_left (by linarith only [htr]) hL0
          _ = 2 * t * L := by ring
      linarith
    rw [hy]
    have h4 : Real.exp (-(lam ^ 2 * (pstar ^ 2 * t / (512 * (d : ℝ) ^ 2 * (σ * xmax) ^ 2)))) ≤
        Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
    have h5 : Real.exp (-L) = ((t : ℝ) + 1)⁻¹ := by rw [Real.exp_neg, hL, Real.exp_log htr0]
    rw [h5] at h4
    calc 2 * Real.exp _ ≤ 2 * ((t : ℝ) + 1)⁻¹ := by linarith
      _ = 2 / ((t : ℝ) + 1) := by rw [div_eq_mul_inv]
  -- probabilities of the bad events
  obtain ⟨S1, hS1, hQ1⟩ := (⟨_, rfl, ms_toP P _ _ _ hP1 hB1⟩ : ∃ S1 : Set Ω, S1 = _ ∧ P S1 ≤ _)
  obtain ⟨S2, hS2, hQ2⟩ := (⟨_, rfl, ms_toP P _ _ _ hP2 hB2⟩ : ∃ S2 : Set Ω, S2 = _ ∧ P S2 ≤ _)
  obtain ⟨S3, hS3, hQ3⟩ := (⟨_, rfl, ms_toP P _ _ _ hP3 hB3⟩ : ∃ S3 : Set Ω, S3 = _ ∧ P S3 ≤ _)
  obtain ⟨S4, hS4, hQ4⟩ := (⟨_, rfl, ms_toP P _ _ _ hP4 hB4⟩ : ∃ S4 : Set Ω, S4 = _ ∧ P S4 ≤ _)
  set Z : Fin d → Ω → ℝ := fun i ω => |∑ s ∈ wholeSet (arm ν g sel tb θ X R V A ω) k t,
      deriv (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ β k) * X s ω i| with hZ
  have hQ5 : ∀ i, P {ω | τmax / d ≤ Z i ω} ≤ ENNReal.ofReal (2 / ((t : ℝ) + 1)) :=
    fun i => (hP5 i).trans (ENNReal.ofReal_le_ofReal hB5)
  set Bset := S1 ∪ S2 ∪ S3 ∪ S4 ∪ ⋃ i, {ω | τmax / d ≤ Z i ω} with hBset
  have hQB : P Bset ≤ ENNReal.ofReal (Cbad / ((t : ℝ) + 1)) := by
    have hU5 : P (⋃ i, {ω | τmax / d ≤ Z i ω}) ≤ ENNReal.ofReal ((d : ℝ) * (2 / ((t : ℝ) + 1))) := by
      refine (measure_iUnion_fintype_le P _).trans ?_
      refine (Finset.sum_le_sum fun i _ => hQ5 i).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    calc P Bset ≤ P S1 + P S2 + P S3 + P S4 + P (⋃ i, {ω | τmax / d ≤ Z i ω}) := by
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          exact measure_union_le _ _
      _ ≤ ENNReal.ofReal (4 * Nsum / α1 / ((t : ℝ) + 1)) + ENNReal.ofReal (D2 / ((t : ℝ) + 1)) +
          ENNReal.ofReal (4 * (Real.exp 2 * t0 ^ 2 + 4 * K) / ε / ((t : ℝ) + 1)) +
          ENNReal.ofReal (20 / pstar / ((t : ℝ) + 1)) +
          ENNReal.ofReal ((d : ℝ) * (2 / ((t : ℝ) + 1))) := by gcongr
      _ = ENNReal.ofReal (Cbad / ((t : ℝ) + 1)) := by
          have hD20 : 0 ≤ D2 := by positivity
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          rw [hCbad]; field_simp
  -- measurability of the scores
  set I := Set.Icc (-Rmax) Rmax with hI
  set Φ : ℝ → ℝ → ℝ := fun r η => if r ∈ I then negLogDens g r η else 0 with hΦ
  have hΦm : Measurable (Function.uncurry Φ) := by
    have hm : Measurable (fun p : ℝ × ℝ => negLogDens g p.1 p.2) := by
      unfold negLogDens
      exact (Real.measurable_log.comp hglm.measurable_g).neg
    exact Measurable.ite (measurableSet_Icc.preimage measurable_fst) hm measurable_const
  have hΦd : ∀ r, Differentiable ℝ (Φ r) := by
    intro r
    by_cases hr : r ∈ I
    · simpa [hΦ, hr] using (hA5.2.2.2 r hr).1.differentiable (by simp)
    · simp [hΦ, hr]
  have hD := measurable_deriv_param Φ hΦm hΦd
  have hYm : ∀ i : Fin d, Measurable (fun ω => ∑ s ∈ wholeSet (arm ν g sel tb θ X R V A ω) k t,
      deriv (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ β k) * X s ω i) := by
    intro i
    refine ms_measurable_wsum P 𝒳 PX ν g β Rmax b hglm X R V A hprim sel hsel tb htb θ k t _ ?_
    intro s hs
    have heq : (fun ω => deriv (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ β k) * X s ω i) =
        fun ω => deriv (Φ (R s ω k)) (X s ω ⬝ᵥ β k) * X s ω i := by
      funext ω
      have hr : R s ω k ∈ I := abs_le.mp (hrew s hs ω k)
      have : Φ (R s ω k) = fun η => negLogDens g (R s ω k) η := by
        funext η; simp only [hΦ, hr, if_true]
      rw [this]
    rw [heq]
    have h1 : Measurable (fun ω => (R s ω k, X s ω ⬝ᵥ β k)) :=
      ((measurable_pi_apply k).comp (hprim.measurable_R s hs)).prodMk
        ((continuous_id.dotProduct continuous_const).measurable.comp (hprim.measurable_X s hs))
    exact (hD.comp h1).mul ((measurable_pi_apply i).comp (hprim.measurable_X s hs))
  have hV0 : 0 < (t : ℝ) * (σ * xmax) ^ 2 := by positivity
  have hsm : ∀ i : Fin d, ∫⁻ ω, ENNReal.ofReal (Z i ω ^ 2) ∂P ≤
      ENNReal.ofReal (4 * ((t : ℝ) * (σ * xmax) ^ 2)) := by
    intro i
    have h := second_moment_of_subgaussian_tail P _ (hYm i) _ hV0 (fun τ hτ => by
      have := whole_sample_score_bound 𝒳 PX ν g β xmax s Rmax βmin b σ σ2 σ3 hglm hA1 hA5 P X R V A
        hprim sel hsel tb htb θ k i t τ hτ
      rwa [show (2 : ℝ) * t * (σ * xmax) ^ 2 = 2 * (t * (σ * xmax) ^ 2) by ring] at this)
    simpa only [hZ, sq_abs] using h
  -- pointwise majorant
  set Kc : ℝ := (16 / (c * pstar * t)) ^ 2 * d with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  have hpt : ∀ ω, ENNReal.ofReal (E ω ^ 2) ≤
      (toMeasurable P Bset).indicator (fun _ => ENNReal.ofReal (4 * b ^ 2)) ω +
        ∑ i, ENNReal.ofReal (Kc * Z i ω ^ 2) := by
    intro ω
    by_cases hω : ω ∈ Bset
    · rw [Set.indicator_of_mem (subset_toMeasurable P Bset hω)]
      exact (ENNReal.ofReal_le_ofReal (hE2 ω)).trans le_self_add
    · refine le_add_left ?_
      simp only [hBset, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hω
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hω
      rw [hS1, Set.mem_ofPred_eq, not_not] at h1
      rw [hS2, Set.mem_ofPred_eq, not_le] at h2
      rw [hS3, Set.mem_ofPred_eq, not_le] at h3
      rw [hS4, Set.mem_ofPred_eq, not_le] at h4
      simp only [Set.mem_ofPred_eq, not_le] at h5
      set τ := ∑ i, Z i ω with hτdef
      have hτ0 : 0 ≤ τ := Finset.sum_nonneg fun i _ => abs_nonneg _
      have hscore : ∀ i, |∑ s ∈ wholeSet (arm ν g sel tb θ X R V A ω) k t,
          deriv (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ β k) * X s ω i| ≤ τ := fun i =>
        Finset.single_le_sum (f := fun i => Z i ω) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
      have hτle : τ ≤ lam2 θ.lam20 d t * (pstar * t / 4) / 4 := by
        have : τ ≤ ∑ _i : Fin d, τmax / d := Finset.sum_le_sum fun i _ => (h5 i).le
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
        rw [mul_div_cancel₀ _ (by positivity)] at this
        exact this
      have hc2 : 2 * c = κ1 - 16 * σ2 * xmax ^ 2 * ε := by rw [hc]; ring
      have hgood := whole_estimate_on_good_path 𝒳 ν g β xmax s Rmax βmin b σ σ2 σ3 hA1 hA5 sel hsel
        tb htb θ X R V A ω (fun s hs => hprim.mem_domain s hs ω) (fun s hs => hrew s hs ω) k t ht
        κ1 ε pstar τ c h1 h2.le h3.le h4 hp hεp hscore hτ0 hτle hc2 hc0 hlam0 hca hβmin_t
      have hEle' : E ω ≤ 16 * τ / (c * pstar * t) := hgood
      have hcs : τ ^ 2 ≤ d * ∑ i, Z i ω ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => Z i ω)
        simpa [Finset.card_univ, Fintype.card_fin] using this
      have hsq : E ω ^ 2 ≤ ∑ i, Kc * Z i ω ^ 2 := by
        rw [← Finset.mul_sum]
        calc E ω ^ 2 ≤ (16 * τ / (c * pstar * t)) ^ 2 := pow_le_pow_left₀ (hE0 ω) hEle' 2
          _ = (16 / (c * pstar * t)) ^ 2 * τ ^ 2 := by ring
          _ ≤ (16 / (c * pstar * t)) ^ 2 * (d * ∑ i, Z i ω ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
          _ = Kc * ∑ i, Z i ω ^ 2 := by rw [hKc]; ring
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
      exact ENNReal.ofReal_le_ofReal hsq
  -- integrate
  have hZm : ∀ i : Fin d, Measurable (fun ω => ENNReal.ofReal (Kc * Z i ω ^ 2)) := fun i =>
    ENNReal.measurable_ofReal.comp (measurable_const.mul ((hYm i).abs.pow_const 2))
  have hint : ∀ i : Fin d, ∫⁻ ω, ENNReal.ofReal (Kc * Z i ω ^ 2) ∂P ≤
      ENNReal.ofReal (Kc * (4 * ((t : ℝ) * (σ * xmax) ^ 2))) := by
    intro i
    have hm2 : Measurable (fun ω => ENNReal.ofReal (Z i ω ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((hYm i).abs.pow_const 2)
    calc ∫⁻ ω, ENNReal.ofReal (Kc * Z i ω ^ 2) ∂P
        = ∫⁻ ω, ENNReal.ofReal Kc * ENNReal.ofReal (Z i ω ^ 2) ∂P := by
          congr 1; funext ω; rw [ENNReal.ofReal_mul hKc0]
      _ = ENNReal.ofReal Kc * ∫⁻ ω, ENNReal.ofReal (Z i ω ^ 2) ∂P := lintegral_const_mul _ hm2
      _ ≤ ENNReal.ofReal Kc * ENNReal.ofReal (4 * ((t : ℝ) * (σ * xmax) ^ 2)) := by
          gcongr; exact hsm i
      _ = _ := (ENNReal.ofReal_mul hKc0).symm
  have hfinal : 4 * b ^ 2 * (Cbad / ((t : ℝ) + 1)) +
      d * (Kc * (4 * ((t : ℝ) * (σ * xmax) ^ 2))) ≤
      (4 * b ^ 2 * Cbad + Cgood + 4 * b ^ 2 * (T2 + 1)) / ((t : ℝ) + 1) := by
    have hg : (d : ℝ) * (Kc * (4 * ((t : ℝ) * (σ * xmax) ^ 2))) ≤ Cgood / ((t : ℝ) + 1) := by
      have e : (d : ℝ) * (Kc * (4 * ((t : ℝ) * (σ * xmax) ^ 2))) =
          1024 * (d : ℝ) ^ 2 * (σ * xmax) ^ 2 / (c ^ 2 * pstar ^ 2) / t := by
        rw [hKc]; field_simp; ring
      rw [e, hCgood, div_le_div_iff₀ (by positivity) htr0]
      have hX : 0 ≤ 1024 * (d : ℝ) ^ 2 * (σ * xmax) ^ 2 / (c ^ 2 * pstar ^ 2) := by positivity
      have : 2048 * (d : ℝ) ^ 2 * (σ * xmax) ^ 2 / (c ^ 2 * pstar ^ 2) =
          2 * (1024 * (d : ℝ) ^ 2 * (σ * xmax) ^ 2 / (c ^ 2 * pstar ^ 2)) := by ring
      rw [this]
      have h5 := mul_le_mul_of_nonneg_left (show (t : ℝ) + 1 ≤ 2 * t by linarith only [htr]) hX
      linarith only [h5]
    have hT : 0 ≤ 4 * b ^ 2 * (T2 + 1) / ((t : ℝ) + 1) := by positivity
    have e2 : (4 * b ^ 2 * Cbad + Cgood + 4 * b ^ 2 * (T2 + 1)) / ((t : ℝ) + 1) =
        4 * b ^ 2 * (Cbad / ((t : ℝ) + 1)) + Cgood / ((t : ℝ) + 1) +
          4 * b ^ 2 * (T2 + 1) / ((t : ℝ) + 1) := by ring
    rw [e2]; linarith
  calc ∫⁻ ω, ENNReal.ofReal (E ω ^ 2) ∂P
      ≤ ∫⁻ ω, ((toMeasurable P Bset).indicator (fun _ => ENNReal.ofReal (4 * b ^ 2)) ω +
        ∑ i, ENNReal.ofReal (Kc * Z i ω ^ 2)) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal (4 * b ^ 2) * P Bset + ∑ i, ∫⁻ ω, ENNReal.ofReal (Kc * Z i ω ^ 2) ∂P := by
        rw [lintegral_add_left (measurable_const.indicator (measurableSet_toMeasurable _ _)),
          lintegral_indicator_const (measurableSet_toMeasurable _ _), measure_toMeasurable,
          lintegral_finsetSum _ (fun i _ => hZm i)]
    _ ≤ ENNReal.ofReal (4 * b ^ 2) * ENNReal.ofReal (Cbad / ((t : ℝ) + 1)) +
        ∑ _i : Fin d, ENNReal.ofReal (Kc * (4 * ((t : ℝ) * (σ * xmax) ^ 2))) := by
        gcongr with i
        exact hint i
    _ = ENNReal.ofReal (4 * b ^ 2 * (Cbad / ((t : ℝ) + 1)) +
        d * (Kc * (4 * ((t : ℝ) * (σ * xmax) ^ 2)))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hfinal

