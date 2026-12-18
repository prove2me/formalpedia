-- Prove2me | solution 2 for AnonPricingLarge.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:47:47.407662+00:00
-- url     : https://prove2.me/submissions/8f5f457f-9df1-4a91-8f0f-0236cd4fa017

import Theorems.hex_0b.hex_03.Thm_AnonPricingLarge_finite_order_statistic_bounds
import Theorems.hex_97.hex_16.Thm_AnonPricingLarge_corollary_2
import Theorems.hex_49.hex_db.Thm_AnonPricingLarge_net_revenue_bound
import Theorems.hex_f3.hex_14.Thm_AnonPricingLarge_mean_demand
import Definitions.hex_91.hex_8a.Def_AnonPricingLarge_rho
import Definitions.hex_4e.hex_fb.Def_AnonPricingLarge_earStar
import Definitions.hex_58.hex_a0.Def_AnonPricingLarge_betaStar

open AnonPricingLarge MeasureTheory Set Filter Topology
open scoped BigOperators
noncomputable section

open scoped ENNReal
open QuerySampleRev QuerySampleRev.Supplement
private def mass (x : ℝ) (t : ℕ) := Real.exp (-x) * x ^ t / t.factorial

private lemma mass_step (x : ℝ) (t : ℕ) :
    (t + 1 : ℝ) * mass x (t+1) = x * mass x t := by
  simp [mass, Nat.factorial_succ, pow_succ]
  field_simp

private lemma mass_deriv_zero (x : ℝ) : HasDerivAt (fun z => mass z 0) (-mass x 0) x := by
  simpa [mass] using ((hasDerivAt_id x).neg.exp)

private lemma deriv_succ (x : ℝ) (t : ℕ) :
    HasDerivAt (fun z => mass z (t+1)) (mass x t - mass x (t+1)) x := by
  have hd := (((hasDerivAt_id x).neg.exp).mul (hasDerivAt_pow (t+1) x)).div_const ((t+1).factorial : ℝ)
  convert hd using 1 <;> first | rfl | (simp [mass, Nat.factorial_succ, pow_succ] <;> field_simp <;> ring)

private lemma dsum (x a : ℝ) (j : ℕ) :
    HasDerivAt (fun z => ∑ t ∈ Finset.range (j+1), (a-t) * mass z t)
      (-(∑ t ∈ Finset.range j, mass x t) - (a-j) * mass x j) x := by
  induction j with
  | zero => simpa using (mass_deriv_zero x).const_mul a
  | succ j ih =>
    simp only [Finset.sum_range_succ (n := j+1)]
    convert ih.add ((deriv_succ x j).const_mul (a-((j+1:ℕ):ℝ))) using 1 <;> first | rfl | (simp [Finset.sum_range_succ, Nat.cast_succ] <;> ring)

private lemma repr_mean (k : ℕ) (x : ℝ) : poissonMinMean k x =
    k - ∑ t ∈ Finset.range k, ((k:ℝ)-t) * mass x t := by
  simp [poissonMinMean, mass, mul_div_assoc, mul_assoc]

private lemma strict_mean (k : ℕ) (hk : 1 ≤ k) :
    StrictMonoOn (poissonMinMean k) (Set.Ioi 0) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hd (x : ℝ) : HasDerivAt (poissonMinMean (j+1))
      ((∑ t ∈ Finset.range j, mass x t) + mass x j) x := by
    simp_rw [funext (repr_mean (j+1))]
    convert (dsum x ((j+1:ℕ):ℝ) j).const_sub ((j+1:ℕ):ℝ) using 1 <;> first | rfl | (simp [Nat.cast_succ] <;> ring)
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
  intro x hx
  have hx' : 0 < x := interior_subset hx
  rw [(hd x).deriv]
  unfold mass
  positivity


private lemma mean_deriv (k : ℕ) (hk : 1 ≤ k) (x : ℝ) : HasDerivAt (poissonMinMean k)
    (∑ t ∈ Finset.range k, mass x t) x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp_rw [funext (repr_mean (j+1))]
  convert (dsum x ((j+1:ℕ):ℝ) j).const_sub ((j+1:ℕ):ℝ) using 1 <;> first | rfl | (simp [Nat.cast_succ,Finset.sum_range_succ] <;> ring)

private lemma mean_zero (k : ℕ) (hk : 1 ≤ k) : poissonMinMean k 0 = 0 := by
  rw [repr_mean]
  have he : ∑ t ∈ Finset.range k, ((k:ℝ)-t)*mass 0 t = ((k:ℝ)-((0:ℕ):ℝ))*mass 0 0 := by
    apply Finset.sum_eq_single (f:=fun t : ℕ => ((k:ℝ)-t)*mass 0 t) 0
    · intro t ht h; simp [mass,zero_pow h]
    · simp [show 0 < k by omega]
  rw [he]; simp [mass]

private lemma mean_lim (k : ℕ) : Tendsto (poissonMinMean k) atTop (𝓝 (k:ℝ)) := by
  simp_rw [funext (repr_mean k)]
  have h (t : ℕ) : Tendsto (fun x : ℝ => ((k:ℝ)-t)*mass x t) atTop (𝓝 0) := by
    simpa [mass,mul_comm, mul_left_comm] using (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero t).div_const (t.factorial:ℝ)).const_mul ((k:ℝ)-t))
  simpa using (tendsto_const_nhds (x:=(k:ℝ))).sub (tendsto_finsetSum _ (fun t _ => h t))

private lemma mean_pos_lt (k : ℕ) (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) :
    0 < poissonMinMean k s ∧ poissonMinMean k s < k := by
  have hc : StrictMonoOn (poissonMinMean k) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) (fun x _ => (mean_deriv k hk x).continuousAt.continuousWithinAt)
    intro x hx
    rw [(mean_deriv k hk x).deriv]
    have hx' : 0 ≤ x := interior_subset hx
    apply Finset.sum_pos' (fun i _ => by unfold mass; positivity)
    exact ⟨0,Finset.mem_range.mpr (by omega),by simp [mass, Real.exp_pos]⟩
  refine ⟨by simpa [mean_zero k hk] using hc (show (0:ℝ) ∈ Ici 0 by simp) hs.le hs,?_⟩
  apply lt_of_lt_of_le (hc hs.le (show s+1 ∈ Ici 0 by simp; linarith) (lt_add_one s))
  apply ge_of_tendsto (mean_lim k)
  filter_upwards [eventually_ge_atTop (s+1)] with x hx
  exact hc.monotoneOn (by change 0 ≤ s+1; linarith) (by change 0 ≤ x; linarith) hx

private lemma lam_value (k : ℕ) (hk : 1 ≤ k) {x s : ℝ} (hs : 0 < s)
    (he : poissonMinMean k s = 1/x) : lamStar k x = s := by
  have hh : {z : ℝ | 0 < z ∧ poissonMinMean k z = 1/x} = {s} := by
    ext z
    exact ⟨fun hz => (strict_mean k hk).injOn hz.1 hs (hz.2.trans he.symm), fun hz => by
      obtain rfl : z = s := hz; exact ⟨hs,he⟩⟩
  rw [lamStar,hh,csInf_singleton]

private lemma lam_spec (k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx : 1/(k:ℝ) < x) :
    0 < lamStar k x ∧ poissonMinMean k (lamStar k x) = 1/x := by
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hx' : 0 < x := lt_trans (by positivity) hx
  have hki : 1/x < k := by rwa [div_lt_iff₀ hx',mul_comm,← div_lt_iff₀ hk']
  obtain ⟨b,hb,hpos⟩ := ((mean_lim k).eventually_const_lt hki |>.and (eventually_gt_atTop 0)).exists
  obtain ⟨s,hs,he⟩ := intermediate_value_Ioo hpos.le (fun z _ => (mean_deriv k hk z).continuousAt.continuousWithinAt)
    (show 1/x ∈ Ioo (poissonMinMean k 0) (poissonMinMean k b) from ⟨by rw [mean_zero k hk]; positivity,hb⟩)
  rw [lam_value k hk hs.1 he]
  exact ⟨hs.1,he⟩

private lemma lam_anti (k : ℕ) (hk : 1 ≤ k) : AntitoneOn (lamStar k) (Ioi (1/(k:ℝ))) := by
  intro x hx y hy h
  obtain ⟨hx₀,hx₁⟩ := lam_spec k hk hx
  obtain ⟨hy₀,hy₁⟩ := lam_spec k hk hy
  apply (strict_mean k hk).le_iff_le hy₀ hx₀ |>.mp
  rw [hy₁,hx₁]
  exact one_div_le_one_div_of_le (lt_of_le_of_lt (by positivity) hx) h

private lemma lam_cont (k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx : 1/(k:ℝ) < x) : ContinuousAt (lamStar k) x := by
  apply continuousAt_of_monotoneOn_of_image_mem_nhds (β:=ℝᵒᵈ) (lam_anti k hk) (Ioi_mem_nhds hx)
  have h := (lam_spec k hk hx).1
  apply Filter.mem_of_superset (Ioi_mem_nhds h)
  intro s hs
  obtain ⟨hpos,hlt⟩ := mean_pos_lt k hk hs
  exact ⟨1/poissonMinMean k s,one_div_lt_one_div_of_lt hpos hlt,lam_value k hk hs (by simp)⟩

private lemma partial_deriv (j : ℕ) (x : ℝ) : HasDerivAt
    (fun z => ∑ t ∈ Finset.range (j+1), mass z t) (-mass x j) x := by
  induction j with
  | zero => simpa using mass_deriv_zero x
  | succ j ih =>
    simp only [Finset.sum_range_succ (n:=j+1)]
    convert ih.add (deriv_succ x j) using 1 <;> first | rfl | ring

private lemma mean_concave (k : ℕ) (hk : 1 ≤ k) : ConcaveOn ℝ (Ici 0) (poissonMinMean k) := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici _)
    (fun z _ => (mean_deriv k hk z).continuousAt.continuousWithinAt)
    (fun z _ => (mean_deriv k hk z).differentiableAt.differentiableWithinAt)
  simp_rw [funext (fun z => (mean_deriv k hk z).deriv)]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [interior_Ici]
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _) (fun z _ => (partial_deriv j z).continuousAt.continuousWithinAt)
    (fun z _ => (partial_deriv j z).differentiableAt.differentiableWithinAt)
  intro z hz
  rw [(partial_deriv j z).deriv]
  have hz' : 0 < z := interior_subset hz
  apply neg_nonpos.mpr; unfold mass; positivity

private lemma R_anti (k : ℕ) (hk : 1 ≤ k) : AntitoneOn (RStar k) (Ioi (1/(k:ℝ))) := by
  intro x hx y hy hxy
  obtain ⟨hx₀,hx₁⟩ := lam_spec k hk hx
  obtain ⟨hy₀,hy₁⟩ := lam_spec k hk hy
  have h := (mean_concave k hk).antitoneOn_slope_gt (show (0:ℝ) ∈ Ici 0 by simp)
    (show lamStar k y ∈ {s ∈ Ici 0 | 0 < s} from ⟨hy₀.le,hy₀⟩) ⟨hx₀.le,hx₀⟩ (lam_anti k hk hx hy hxy)
  simp only [slope_def_field,mean_zero k hk,sub_zero,hx₁,hy₁] at h
  have hp : 0 < x := lt_of_le_of_lt (by positivity) hx
  have hp' : 0 < y := hp.trans_le hxy
  rw [div_div,div_div,one_div_le_one_div (by positivity) (by positivity)] at h
  exact h

private lemma beta_props (k : ℕ) (hk : 1 ≤ k) :
    1/(k:ℝ) < betaStar k ∧ lamStar k (betaStar k) = k := by
  have hk₀ : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨hpos,hlt⟩ := mean_pos_lt k hk hk₀
  have he := lam_value k hk hk₀ (x:=1/poissonMinMean k k) (by simp)
  have hh : {x : ℝ | 1 / (k:ℝ) < x ∧ DStar k x = Real.exp (-(k:ℝ))} = {1/poissonMinMean k k} := by
    ext x; constructor
    · rintro ⟨hx,hd⟩
      have h := (lam_spec k hk hx).2
      rw [show lamStar k x = k from neg_injective (Real.exp_injective hd)] at h
      simp [h]
    · rintro (rfl : x = _)
      exact ⟨one_div_lt_one_div_of_lt hpos hlt,by rw [DStar,he]⟩
  rw [betaStar,hh,csInf_singleton]
  exact ⟨one_div_lt_one_div_of_lt hpos hlt,he⟩

private lemma kernel_int {a : ℝ} (ha : 0 < a) (c : ℝ) :
    IntegrableOn (fun z : ℝ => c/z^2) (Ioi a) ∧ (∫ z : ℝ in Ioi a, c/z^2) = c/a := by
  have h1 := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ha
  have h2 := integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ha
  have hfun : (fun z : ℝ => c / z^2) = (fun z : ℝ => c * z ^ (-2:ℝ)) := by
    funext z; rw [show (-2:ℝ) = ((-2:ℤ):ℝ) by norm_num,Real.rpow_intCast]; simp [div_eq_mul_inv]
  rw [hfun,integral_const_mul,h2]
  refine ⟨h1.const_mul c,?_⟩
  norm_num [div_eq_mul_inv,Real.rpow_neg_one]

private lemma tail_bound {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 1/(k:ℝ) < a) :
    IntegrableOn (fun z : ℝ => lamStar k z / z) (Ioi a) ∧
    (∫ z in Ioi a, lamStar k z / z) ≤ RStar k a / a := by
  have ha₀ : 0 < a := lt_of_le_of_lt (by positivity) ha
  have hbound (z : ℝ) (hz : a < z) : lamStar k z / z ≤ RStar k a / z^2 := by
    have hz₀ := ha₀.trans hz
    apply (div_le_div_iff₀ hz₀ (sq_pos_of_pos hz₀)).2
    have h := mul_le_mul_of_nonneg_right (R_anti k hk ha (ha.trans hz) hz.le) hz₀.le
    unfold RStar at h ⊢; linarith only [h]
  have hnorm : ∀ᵐ z ∂volume.restrict (Ioi a), ‖lamStar k z / z‖ ≤ RStar k a / z^2 := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (lam_spec k hk (ha.trans hz)).1.le (ha₀.trans hz).le)]
    exact hbound z hz
  have hfun : ContinuousOn (fun z : ℝ => lamStar k z / z) (Ioi a) := fun z hz =>
    ((lam_cont k hk (ha.trans hz)).div continuousAt_id (ha₀.trans hz).ne').continuousWithinAt
  have hi := (kernel_int ha₀ (RStar k a)).1.mono' (hfun.aestronglyMeasurable measurableSet_Ioi) hnorm
  refine ⟨hi,?_⟩
  rw [← (kernel_int ha₀ (RStar k a)).2]
  apply setIntegral_mono_on hi (kernel_int ha₀ _).1 measurableSet_Ioi hbound

private lemma budget (k : ℕ) (hk : 1 ≤ k) {a b : ℝ} (ha : 1/(k:ℝ) < a) (hab : a ≤ b) :
    RStar k a ≤ b * QStar k a + RStar k b := by
  have ha₀ : 0 < a := lt_of_le_of_lt (by positivity) ha
  have hb₀ := ha₀.trans_le hab
  have hb := ha.trans_le hab
  have hi := (tail_bound hk ha).1
  have hc := (kernel_int ha₀ (RStar k a)).1
  have hle : (∫ z in a..b, lamStar k z/z) ≤ ∫ z in a..b, RStar k a/z^2 := by
    rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
    apply setIntegral_mono_on (hi.mono_set Ioc_subset_Ioi_self) (hc.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
    intro z hz
    have hz₀ := ha₀.trans hz.1
    apply (div_le_div_iff₀ hz₀ (sq_pos_of_pos hz₀)).2
    have h := mul_le_mul_of_nonneg_right (R_anti k hk ha (ha.trans hz.1) hz.1.le) hz₀.le
    unfold RStar at h ⊢; linarith only [h]
  rw [← intervalIntegral.integral_Ioi_sub_Ioi hi hab, ← intervalIntegral.integral_Ioi_sub_Ioi hc hab,
    (kernel_int ha₀ _).2,(kernel_int hb₀ _).2] at hle
  have ht := (tail_bound hk hb).2
  have he : RStar k a / a = lamStar k a := by rw [RStar]; field_simp
  rw [he] at hle
  unfold QStar
  have h : RStar k a / b ≤ lamStar k a - (∫ z in Ioi a, lamStar k z / z) + RStar k b / b := by linarith
  have hh := (div_le_iff₀ hb₀).mp h
  field_simp at hh ⊢
  linarith

private lemma resample {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) (i : Fin n) :
    MeasurePreserving (fun z : ℝ × (Fin n → ℝ) => Function.update z.2 i z.1)
      ((F i : Measure ℝ).prod (profileLaw F)) (profileLaw F) := by
  classical
  haveI : IsProbabilityMeasure (profileLaw F) := by unfold profileLaw; infer_instance
  have hm : Measurable (fun z : ℝ × (Fin n → ℝ) => Function.update z.2 i z.1) :=
    measurable_update'.comp measurable_swap
  refine ⟨hm,(Measure.pi_eq (fun S hS => ?_)).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.pi (Set.to_countable _) (fun j _ => hS j))]
  have he : (fun z : ℝ × (Fin n → ℝ) => Function.update z.2 i z.1) ⁻¹' pi univ S =
      (S i) ×ˢ (pi univ (Function.update S i univ)) := by
    ext z
    simp only [mem_preimage,mem_univ_pi,mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i,?_⟩
      intro j
      by_cases hj : j = i
      · subst j; simp
      · simpa [Function.update_of_ne hj] using h j
    · rintro ⟨ht,h⟩ j
      by_cases hj : j = i
      · subst j; simpa using ht
      · simpa [Function.update_of_ne hj] using h j
  rw [he,Measure.prod_prod,profileLaw,Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self,measure_univ,one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma resample_integral {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) (i : Fin n) (g : (Fin n → ℝ) → ℝ)
    (hg : Integrable g (profileLaw F)) :
    Integrable (fun t => ∫ v, g (Function.update v i t) ∂profileLaw F) (F i : Measure ℝ) ∧
    (∫ t, ∫ v, g (Function.update v i t) ∂profileLaw F ∂(F i : Measure ℝ)) =
      ∫ v, g v ∂profileLaw F := by
  haveI : IsProbabilityMeasure (profileLaw F) := by unfold profileLaw; infer_instance
  have hm := resample F i
  have hi := hm.integrable_comp_of_integrable hg
  refine ⟨hi.integral_prod_left,?_⟩
  refine (integral_prod _ hi).symm.trans ?_
  conv_rhs => rw [← hm.map_eq]
  exact (integral_map hm.measurable.aemeasurable (hm.map_eq.symm ▸ hg.aestronglyMeasurable)).symm

private lemma interim_cost {n : ℕ} (k : ℕ) (F : Fin n → ProbabilityMeasure ℝ) (M : Mechanism n)
    (hf : IsFeasibleBIC k F M) (i : Fin n) (a B : ℝ) (ha₀ : 0 ≤ a) (hB : 0 ≤ B)
    (hv : IsValueLaw (F i : Measure ℝ)) (hb : ∀ t, 0 ≤ t → (t-a)*(F i : Measure ℝ).real (Ici t) ≤ B) :
    (∫ v, M.pay v i ∂profileLaw F) ≤ a*(∫ v, M.alloc v i ∂profileLaw F)+B := by
  classical
  haveI : IsProbabilityMeasure (profileLaw F) := by unfold profileLaw; infer_instance
  obtain ⟨hmA,hmP,ha,hfeas,hip,hip',hic,hir⟩ := hf
  let X (t : ℝ) := ∫ v, M.alloc (Function.update v i t) i ∂profileLaw F
  let P (t : ℝ) := ∫ v, M.pay (Function.update v i t) i ∂profileLaw F
  have hMeas := (measurable_pi_apply i).comp hmA
  have hai : Integrable (fun v => M.alloc v i) (profileLaw F) := Integrable.of_bound hMeas.aestronglyMeasurable 1
    (.of_forall fun v => by rw [Real.norm_eq_abs,abs_of_nonneg (ha _ _).1]; exact (ha _ _).2)
  have hxi (t : ℝ) : Integrable (fun v => M.alloc (Function.update v i t) i) (profileLaw F) :=
    Integrable.of_bound (hMeas.comp measurable_update_left).aestronglyMeasurable 1
      (.of_forall fun v => by rw [Real.norm_eq_abs,abs_of_nonneg (ha _ _).1]; exact (ha _ _).2)
  have hX (t : ℝ) : 0 ≤ X t ∧ X t ≤ 1 := by
    refine ⟨integral_nonneg (fun _ => (ha _ _).1),?_⟩
    simpa using integral_mono (hxi t) (integrable_const (μ:=profileLaw F) (1:ℝ)) (fun v => (ha _ _).2)
  have hu (t v : ℝ) : interimUtility F M i t v = t*X v - P v := by
    rw [interimUtility,integral_sub ((hxi v).const_mul _) (hip i v),integral_const_mul]
  have hIC (t v : ℝ) (ht : 0 ≤ t) (hv : 0 ≤ v) : t*X v-P v ≤ t*X t-P t := by
    simpa only [hu] using hic i t v ht hv
  have hIR : P 0 ≤ 0 := by simpa [hu] using hir i 0 le_rfl
  obtain ⟨hipr,heqr⟩ := resample_integral F i _ (hip' i)
  obtain ⟨hixa,heqa⟩ := resample_integral F i _ hai
  have hp := net_revenue_bound (F i : Measure ℝ) hv X P a B ha₀ hB hixa hipr (fun t _ => hX t) hIC hIR hb
  have hpos : Integrable (fun t => max 0 (P t-a*X t)) (F i : Measure ℝ) :=
    (integrable_zero _ _ _).sup (hipr.sub (hixa.const_mul a))
  have h := integral_mono (hipr.sub (hixa.const_mul a)) hpos (fun _ => le_max_right _ _)
  change (∫ t, P t-a*X t ∂(F i : Measure ℝ)) ≤ _ at h
  rw [integral_sub hipr (hixa.const_mul a),integral_const_mul] at h
  rw [← heqr,← heqa]
  linarith only [h,hp]

private lemma market_dual {n : ℕ} (k : ℕ) (F : Fin n → ProbabilityMeasure ℝ) (hv : ∀ i, IsValueLaw (F i : Measure ℝ))
    (a : ℝ) (ha : 0 ≤ a) (B : Fin n → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hb : ∀ i t, 0 ≤ t → (t-a)*(F i : Measure ℝ).real (Ici t) ≤ B i) :
    OPT k F ≤ ENNReal.ofReal (a*k+∑ i, B i) := by
  classical
  haveI : IsProbabilityMeasure (profileLaw F) := by unfold profileLaw; infer_instance
  apply iSup_le; intro M; apply iSup_le; intro hf
  apply ENNReal.ofReal_le_ofReal
  let A (i : Fin n) := ∫ v, M.alloc v i ∂profileLaw F
  let P (i : Fin n) := ∫ v, M.pay v i ∂profileLaw F
  have hint i : Integrable (fun v => M.alloc v i) (profileLaw F) :=
    Integrable.of_bound ((measurable_pi_apply i).comp hf.1).aestronglyMeasurable 1
      (.of_forall fun v => by rw [Real.norm_eq_abs,abs_of_nonneg (hf.2.2.1 _ _).1]; exact (hf.2.2.1 _ _).2)
  have hpos i : 0 ≤ A i := integral_nonneg (fun v => (hf.2.2.1 _ _).1)
  have hcap : ∑ i, A i ≤ k := by
    dsimp [A]
    rw [← integral_finsetSum _ (fun i _ => hint i)]
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (integrable_finsetSum _ (fun i _ => hint i)) (integrable_const (μ:=profileLaw F) (k:ℝ)) hf.2.2.2.1
  rw [integral_finsetSum _ (fun i _ => hf.2.2.2.2.2.1 i)]
  apply (Finset.sum_le_sum (fun i _ => interim_cost k F M hf i a (B i) ha (hB i) (hv i) (hb i))).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hcap ha) _
private lemma individual_bound {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) (k : ℕ) (hk : 1 ≤ k) (i : Fin n) :
    rStar (F i : Measure ℝ) ≤ AP k F := by
  apply iSup_le; intro p; apply iSup_le; intro hp
  apply le_trans _ (le_iSup_of_le p (le_iSup_of_le hp le_rfl) : apRevenue k F p ≤ AP k F)
  unfold revenue saleProb apRevenue
  let B := (Function.eval i : (Fin n → ℝ) → ℝ) ⁻¹' Ici p
  have hm : MeasurableSet B := measurableSet_Ici.preimage (measurable_pi_apply i)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = (profileLaw F) B := (measurePreserving_eval (fun j => (F j : Measure ℝ)) i).measure_preimage measurableSet_Ici.nullMeasurableSet |>.symm
    _ = ∫⁻ v, B.indicator (fun _ => (1:ℝ≥0∞)) v ∂profileLaw F := by rw [lintegral_indicator hm]; simp
    _ ≤ _ := by
      apply lintegral_mono; intro v
      by_cases h : v ∈ B
      · rw [Set.indicator_of_mem h]
        change (1:ℝ≥0∞) ≤ ↑(min k (Finset.univ.filter (fun j => p ≤ v j)).card)
        exact_mod_cast (le_min hk (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩))
      · rw [Set.indicator_of_notMem h]; exact zero_le


private def qt (μ : Measure ℝ) (t : ℝ) := μ.real (Ici t)

private lemma qt_anti (μ : Measure ℝ) [IsProbabilityMeasure μ] : Antitone (qt μ) := by
  intro x y h; exact measureReal_mono (Ici_subset_Ici.mpr h)

private lemma qr_comparison (μ : Measure ℝ) [IsProbabilityMeasure μ] (hq : IsQuasiRegular μ)
    {p t δ : ℝ} (hp : 0 < p) (hpt : p ≤ t) (hd : qt μ p ≤ δ) :
    t*qt μ t*(1-δ) ≤ p*qt μ p := by
  have ht := hp.trans_le hpt
  have hq₀ (z : ℝ) : 0 ≤ qt μ z := measureReal_nonneg
  have hqp := qt_anti μ hpt
  by_cases hz : qt μ t = 0
  · rw [hz,mul_zero,zero_mul]; exact mul_nonneg hp.le (hq₀ p)
  have htq := lt_of_le_of_ne (hq₀ t) (Ne.symm hz)
  have hpq := htq.trans_le hqp
  have hE := hq (show p ∈ Ioi 0 from hp) (show t ∈ Ioi 0 from ht) hpt
  have hn (z : ℝ) (hx : 0 < qt μ z) : saleProb μ z ≠ 0 := fun e => by
    change 0 < (saleProb μ z).toReal at hx; simp [e] at hx
  simp only [qregRatio,if_neg (hn p hpq),if_neg (hn t htq),EReal.coe_le_coe_iff] at hE
  change ((qt μ p)⁻¹-1)/p ≤ ((qt μ t)⁻¹-1)/t at hE
  field_simp [hp,ht,hpq,htq] at hE
  nlinarith only [hE,mul_nonneg (mul_nonneg ht.le htq.le) (sub_nonneg.mpr hd),
    mul_nonneg (mul_nonneg hp.le hpq.le) htq.le]

private lemma normalized_demand {n k : ℕ} (hk : 1 ≤ k) (F : Fin n → ProbabilityMeasure ℝ)
    {A : ℝ} (hA : 0 < A) (he : AP k F = ENNReal.ofReal A) {x : ℝ} (hx : 1/(k:ℝ) < x) :
    ∑ i, qt (F i : Measure ℝ) (A*x) ≤ lamStar k x := by
  have hx₀ : 0 < x := lt_of_le_of_lt (by positivity) hx
  have h := mean_demand k (A*x) (mul_pos hA hx₀).le F
  rw [he,ENNReal.ofReal_le_ofReal_iff hA.le] at h
  obtain ⟨hl,heq⟩ := lam_spec k hk hx
  by_contra! hn
  have hh := strict_mean k hk hl (hl.trans hn) hn
  rw [heq] at hh
  have hprod := (div_lt_iff₀ hx₀).mp hh
  change A*x*poissonMinMean k (∑ i, qt (F i : Measure ℝ) (A*x)) ≤ A at h
  nlinarith only [h,mul_lt_mul_of_pos_left hprod hA]

private lemma revenue_real {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ} (hp : 0 ≤ p) :
    ENNReal.ofReal (p*qt μ p) ≤ rStar μ := by
  apply le_trans _ (le_iSup_of_le p (le_iSup_of_le hp le_rfl) : revenue μ p ≤ rStar μ)
  rw [ENNReal.ofReal_mul hp,revenue]
  exact mul_le_mul_of_nonneg_left (by simp [qt,Measure.real,saleProb]) (by positivity)

private def coarse (k : ℕ) := 2*(k:ℝ)+4*lamStar k 2

private lemma two_domain {k : ℕ} (hk : 1 ≤ k) : 1/(k:ℝ) < 2 := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [div_lt_iff₀ (by linarith)]; linarith

private lemma coarse_bound {n k : ℕ} (hk : 1 ≤ k) (F : Fin n → ProbabilityMeasure ℝ)
    (hv : ∀ i, IsValueLaw (F i : Measure ℝ)) (hq : ∀ i, IsQuasiRegular (F i : Measure ℝ))
    {A : ℝ} (hA : 0 < A) (he : AP k F = ENNReal.ofReal A) : OPT k F ≤ ENNReal.ofReal (A*coarse k) := by
  let B i := 4*A*qt (F i : Measure ℝ) (A*2)
  have hB i : 0 ≤ B i := mul_nonneg (by positivity) measureReal_nonneg
  have hcap := market_dual k F hv (A*2) (by positivity) B hB
  apply le_trans (hcap ?_) (ENNReal.ofReal_le_ofReal ?_)
  · intro i t ht
    by_cases hl : A*2 ≤ t
    · have hh := (revenue_real (μ:=(F i : Measure ℝ)) (show 0 ≤ A*2 by positivity)).trans (individual_bound F k hk i)
      rw [he,ENNReal.ofReal_le_ofReal_iff hA.le] at hh
      have hd : qt (F i : Measure ℝ) (A*2) ≤ 1/2 := by nlinarith only [hh,hA]
      have hc := qr_comparison _ (hq i) (show 0 < A*2 by positivity) hl hd
      change (t-A*2)*qt (F i : Measure ℝ) t ≤ 4*A*qt (F i : Measure ℝ) (A*2)
      apply le_trans (mul_le_mul_of_nonneg_right (sub_le_self t (by positivity : 0 ≤ A*2)) (show 0 ≤ qt (F i : Measure ℝ) t from measureReal_nonneg))
      linarith only [hc]
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) measureReal_nonneg).trans (hB i)
  · dsimp [B,coarse]; rw [← Finset.mul_sum]
    nlinarith only [mul_le_mul_of_nonneg_left (normalized_demand hk F hA he (two_domain hk)) (show 0 ≤ 4*A by positivity)]

theorem solution :
    (∀ (n : ℕ) (F : Fin n → ProbabilityMeasure ℝ) (j : ℕ) (δ p : ℝ),
      1 ≤ j → 0 ≤ δ → δ ≤ 1 / (4 * (j : ℝ)) → 0 < p →
      (∀ i, 1 - δ ≤ ((F i : Measure ℝ) (Set.Iic p)).toReal) →
      (1 - δ * j) * approxOrderStat F j p ≤ orderStatCDF F j p ∧
        orderStatCDF F j p ≤ (1 + 2 * δ * j) * approxOrderStat F j p) ∧
    (∀ (k j : ℕ) (p : ℝ) (N : ℕ → ℕ) (F : (m : ℕ) → Fin (N m) → ProbabilityMeasure ℝ) (ε : ℕ → ℝ),
      1 ≤ k → 1 ≤ j → j ≤ k → 1 / (k : ℝ) ≤ p →
      (∀ m, 0 < ε m ∧ ε m ≤ 1) → Tendsto ε atTop (𝓝 0) →
      (∀ m i, IsValueLaw (F m i : Measure ℝ)) →
      (∀ m i, QuerySampleRev.Supplement.IsQuasiRegular (F m i : Measure ℝ)) →
      (∀ m, AP k (F m) = 1) → (∀ m, OPT k (F m) < ⊤) →
      (∀ m, IsEpsLarge k (ε m) (F m)) →
      Tendsto (fun m => orderStatCDF (F m) j p - approxOrderStat (F m) j p) atTop (𝓝 0)) := by
  refine ⟨fun n F j δ p hj hδ hs _ hF => finite_order_statistic_bounds n F j δ p hj hδ hs hF, ?_⟩
  intro k j p N F ε hk hj hjk hp hε hlim hval hqr hAP hfin hlarge
  by_cases hsingle : j = 1
  · subst j
    have h (m : ℕ) : approxOrderStat (F m) 1 p = orderStatCDF (F m) 1 p := by
      by_cases hz : orderStatCDF (F m) 1 p = 0 <;> simp [approxOrderStat,hz]
    simpa [h] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  let L := coarse k
  have hL : 0 < L := by have := (lam_spec k hk (two_domain hk)).1; dsimp [L,coarse]; positivity
  let δ (m : ℕ) := ε m * k * L
  have hδ (m : ℕ) : 0 ≤ δ m := by dsimp [δ]; positivity [(hε m).1]
  have hδlim : Tendsto δ atTop (𝓝 0) := by simpa [δ] using (hlim.mul_const (k:ℝ)).mul_const L
  have hsmall := hδlim.eventually_lt_const (by positivity : (0:ℝ) < 1/(4*(j:ℝ)))
  have tail (m : ℕ) (i : Fin (N m)) : 1 - δ m ≤ ((F m i : Measure ℝ) (Iic p)).toReal := by
    have hopt : OPT k (F m) ≤ ENNReal.ofReal L := by
      simpa [L] using coarse_bound hk (F m) (hval m) (hqr m) (A:=1) zero_lt_one (by simp [hAP])
    exact corollary_2 k hk _ L (hε m).1 (hε m).2 _ _ (hval m) (hqr m) (hlarge m) (hAP m) hopt p hp i
  apply squeeze_zero_norm' _ (by simpa using (hδlim.mul_const (4*(j:ℝ))))
  filter_upwards [hsmall] with m hm
  obtain ⟨hl,hu⟩ := finite_order_statistic_bounds _ _ _ _ _ hj (hδ m) hm.le (tail m)
  have hunit : orderStatCDF (F m) j p ≤ 1 := by
    unfold orderStatCDF
    change (Measure.pi _).real _ ≤ 1
    apply le_trans (measureReal_mono (subset_univ _))
    simp
  have hprod : δ m * (j:ℝ) ≤ 1/4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*(j:ℝ))).mp hm.le
    linarith
  have hn : 0 ≤ approxOrderStat (F m) j p := by
    unfold approxOrderStat
    split_ifs with hz
    · rfl
    have hD : 0 < orderStatCDF (F m) 1 p := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)
    have hD1 : orderStatCDF (F m) 1 p ≤ 1 := by
      change (Measure.pi _).real _ ≤ 1
      apply le_trans (measureReal_mono (subset_univ _)); simp
    have : 0 ≤ -Real.log (orderStatCDF (F m) 1 p) := neg_nonneg.mpr (Real.log_nonpos hD.le hD1)
    positivity
  have htwo : approxOrderStat (F m) j p ≤ 2 := by nlinarith [mul_nonneg hn (sub_nonneg.mpr hprod)]
  rw [Real.norm_eq_abs,abs_le]
  have hdj : 0 ≤ δ m * (j:ℝ) := mul_nonneg (hδ m) (by positivity)
  constructor <;> nlinarith [mul_nonneg hdj (sub_nonneg.mpr htwo)]
