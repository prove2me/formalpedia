-- Prove2me | solution 1 for AnonPricingLarge.single_unit_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:46:14.470256+00:00
-- url     : https://prove2.me/submissions/bc5dce9f-81a9-4be8-9817-265a0a73cd54

import Theorems.hex_26.hex_8b.Thm_AnonPricingLarge_single_portfolio
import Theorems.hex_72.hex_1c.Thm_AnonPricingLarge_single_unit_series
import Theorems.hex_32.hex_82.Thm_AnonPricingLarge_single_unit_revenue_enclosure
import Definitions.hex_4e.hex_fb.Def_AnonPricingLarge_earStar
import Definitions.hex_58.hex_a0.Def_AnonPricingLarge_betaStar

open AnonPricingLarge MeasureTheory Set Filter Topology
open scoped BigOperators
noncomputable section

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


private abbrev R := RStar 1
private abbrev Q := QStar 1
private def H (x : ℝ) := 1-Real.exp (-x)
private def K (x : ℝ) := x * ∫ z in Ioi x, lamStar 1 z/z

private lemma R_range {x : ℝ} (hx : 1 < x) : 1 ≤ R x ∧ R x ≤ 1+1/(x-1) := by
  have hx₀ : 0 < x := by linarith
  have hp : 0 < 1-1/x := by rw [sub_pos,div_lt_one hx₀]; exact hx
  unfold R; rw [(single_unit_series x hx).2.1]
  have h₁ := Real.log_le_sub_one_of_pos hp
  have h₂ := Real.one_sub_inv_le_log_of_pos hp
  constructor
  · have h := mul_le_mul_of_nonneg_left h₁ hx₀.le
    have he : x*(1-1/x-1) = -1 := by field_simp; ring
    rw [he] at h; linarith
  · have h := mul_le_mul_of_nonneg_left h₂ hx₀.le
    have he : x*(1-(1-1/x)⁻¹) = -(1+1/(x-1)) := by field_simp [hx₀.ne',(sub_pos.mpr hx).ne']; ring
    rw [he] at h; linarith

private lemma R_strict {x y : ℝ} (hx : 1 < x) (hy : x < y) : R y < R x := by
  have hx₀ : 0 < x := by linarith
  have hy₀ := hx₀.trans hy
  have h₁ := (single_unit_series y (hx.trans hy)).2.2.1
  have h₂ := (single_unit_series x hx).2.2.1
  unfold R; rw [← h₁.tsum_eq,← h₂.tsum_eq]
  apply h₁.summable.tsum_lt_tsum (i:=1) _ _ h₂.summable
  · intro i; simp only [zpow_neg,zpow_natCast]; gcongr
  · norm_num; gcongr

private lemma density_eq (z : ℝ) (hz : 0 < z) : lamStar 1 z/z = R z/z^2 := by
  unfold R RStar; field_simp

private lemma K_range {x : ℝ} (hx : 1 < x) : 1 ≤ K x ∧ K x ≤ R x := by
  have hx₀ : 0 < x := by linarith
  have hh : 1/((1:ℕ):ℝ) < x := by simpa
  have hi := (tail_bound (k:=1) (by norm_num) hh).1
  constructor
  · have h := setIntegral_mono_on (kernel_int hx₀ 1).1 hi measurableSet_Ioi (fun z (hz : x < z) => by
      rw [density_eq z (hx₀.trans hz)]
      exact div_le_div_of_nonneg_right (R_range (hx.trans hz)).1 (sq_nonneg _))
    rw [(kernel_int hx₀ 1).2] at h
    calc
      1 = x*(1/x) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h hx₀.le
  · have h := (tail_bound (k:=1) (by norm_num) hh).2
    simpa [K,mul_comm] using (le_div_iff₀ hx₀).mp h

private lemma Q_eq {x : ℝ} (hx : 1 < x) : Q x = (R x-K x)/x := by
  unfold Q QStar R RStar K; field_simp [show x ≠ 0 by linarith]

private lemma Q_range {x : ℝ} (hx : 1 < x) : 0 ≤ Q x ∧ Q x ≤ 1/((x-1)*x) := by
  obtain ⟨hK,hr⟩ := K_range hx
  rw [Q_eq hx]; have hx₀ : 0 < x := by linarith
  exact ⟨div_nonneg (sub_nonneg.mpr hr) hx₀.le,by rw [← div_div]; gcongr; linarith [(R_range hx).2]⟩

private lemma Q_step {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    Q x-Q y ≤ (R x-R y)/x ∧ (y-x)*Q y ≤ K x-K y ∧ K x-K y ≤ (y-x)*Q x := by
  have hx₀ : 0 < x := by linarith
  have hy₀ := hx₀.trans_le hxy
  have h' : 1/((1:ℕ):ℝ) < x := by simpa
  have hi := (tail_bound (k:=1) (by norm_num) h').1
  have hmono := R_anti 1 (by norm_num)
  have bound :
      (∫ z in x..y, R y/z^2) ≤ (∫ z in x..y, lamStar 1 z/z) ∧
      (∫ z in x..y, lamStar 1 z/z) ≤ (∫ z in x..y, R x/z^2) := by
    simp only [intervalIntegral.integral_of_le hxy]
    constructor
    · apply setIntegral_mono_on ((kernel_int hx₀ _).1.mono_set Ioc_subset_Ioi_self) (hi.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
      intro z hz; rw [density_eq _ (hx₀.trans hz.1)]; apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact hmono (h'.trans hz.1) (h'.trans_le hxy) hz.2
    · apply setIntegral_mono_on (hi.mono_set Ioc_subset_Ioi_self) ((kernel_int hx₀ _).1.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
      intro z hz; rw [density_eq _ (hx₀.trans hz.1)]; apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact hmono h' (h'.trans hz.1) hz.1.le
  obtain ⟨hl,hu⟩ := bound
  rw [← intervalIntegral.integral_Ioi_sub_Ioi (kernel_int hx₀ _).1 hxy,(kernel_int hx₀ _).2,(kernel_int hy₀ _).2,
      ← intervalIntegral.integral_Ioi_sub_Ioi hi hxy] at hl
  rw [← intervalIntegral.integral_Ioi_sub_Ioi (kernel_int hx₀ _).1 hxy,(kernel_int hx₀ _).2,(kernel_int hy₀ _).2,
      ← intervalIntegral.integral_Ioi_sub_Ioi hi hxy] at hu
  have hxq := Q_eq hx
  have hyq := Q_eq (hx.trans_le hxy)
  unfold K at *
  rw [eq_div_iff hx₀.ne'] at hxq; rw [eq_div_iff hy₀.ne'] at hyq
  field_simp [hx₀.ne',hy₀.ne'] at hl hu
  refine ⟨(le_div_iff₀ hx₀).mpr ?_,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ hy₀).mp
    nlinarith only [hl,congrArg (fun a : ℝ => a*y) hxq,congrArg (fun a : ℝ => a*x) hyq] 
  · apply (mul_le_mul_iff_left₀ hy₀).mp
    nlinarith only [hl,congrArg (fun a : ℝ => (y-x)*a) hyq]
  · apply (mul_le_mul_iff_left₀ hx₀).mp
    nlinarith only [hu,congrArg (fun a : ℝ => (y-x)*a) hxq]

private lemma Q_anti : AntitoneOn Q (Ioi 1) := by
  intro x hx y hy hxy
  obtain rfl | h := hxy.eq_or_lt
  · rfl
  have hh := (Q_step hx h.le).2
  exact (mul_le_mul_iff_right₀ (sub_pos.mpr h)).mp (hh.1.trans hh.2)

private lemma H_mono : Monotone H := fun _ _ h => sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg h)) _
private lemma H_range {t : ℝ} (ht : 0 ≤ t) : 0 ≤ H t ∧ H t ≤ 1 := by
  refine ⟨sub_nonneg.mpr ?_,sub_le_self _ (Real.exp_pos _).le⟩
  simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr ht)
private lemma H_diff {u v : ℝ} (hv : 0 ≤ v) (huv : v ≤ u) : H u-H v ≤ u-v := by
  have h := Real.add_one_le_exp (v-u)
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv)
  have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (-v)).le
  rw [← Real.exp_add] at h'; rw [show -v+(v-u) = -u by ring] at h'
  unfold H; nlinarith only [h',mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr huv)]

private lemma H_le {t : ℝ} (ht : 0 ≤ t) : H t ≤ t := by simpa [H] using H_diff (v:=0) le_rfl ht

private lemma Qint : IntegrableOn (fun z => H (Q z)) (Ioi 1) := by
  have hm : AntitoneOn (fun z => H (Q z)) (Ioi 1) := fun x hx y hy h => H_mono (Q_anti hx hy h)
  have meas : AEStronglyMeasurable (fun z => H (Q z)) (volume.restrict (Ioi 1)) := by
    apply AEMeasurable.aestronglyMeasurable
    apply (aemeasurable_restrict_iff_comap_subtype measurableSet_Ioi).mpr
    exact (show Antitone (fun z : Ioi (1:ℝ) => H (Q z)) from fun i j h => hm i.2 j.2 h).measurable.aemeasurable
  have hi : IntervalIntegrable (fun z => H (Q z)) volume 1 2 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    haveI : IsFiniteMeasure (volume.restrict (Ioc (1:ℝ) 2)) := by infer_instance
    apply Integrable.of_bound (meas.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) 1
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (H_range (Q_range hz.1).1).1]
    exact (H_range (Q_range hz.1).1).2
  have hb : IntegrableOn (fun z => H (Q z)) (Ioi 2) := by
    apply (kernel_int (by norm_num : (0:ℝ)<2) 2).1.mono' (meas.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi (by norm_num : (1:ℝ)≤2)) le_rfl)) 
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with z hz
    have hh := Q_range (lt_trans (by norm_num : (1:ℝ)<2) hz)
    rw [Real.norm_eq_abs,abs_of_nonneg (H_range hh.1).1]
    apply (H_le hh.1).trans (hh.2.trans ?_)
    rw [div_le_div_iff₀ (by nlinarith [show 2 < z from hz]) (sq_pos_of_pos (by linarith [show 2 < z from hz]))]
    nlinarith [mul_nonneg (show 0 ≤ z-2 by linarith [show 2 < z from hz]) (show 0 ≤ z by linarith [show 2 < z from hz])]
  rw [← Ioc_union_Ioi_eq_Ioi (show (1:ℝ)≤2 by norm_num)]
  exact hi.1.union hb

private lemma telesc (f : ℕ → ℝ) (N : ℕ) : (∑ i ∈ Finset.range N, (f i-f (i+1))) = f 0-f N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ,ih]; ring

private lemma finite_lower {a h M T : ℝ} (ha : 1 < a) (hh : 0 < h) (hM : 0 < M)
    (N : ℕ) (hT : a+N*h < T) :
    let b := a+N*h
    ENNReal.ofReal (H M+(T-b)*H (1/T)+(∫ x in a..b, H (Q x))-h-(b-a)*Q b) ≤ rho 1 := by
  classical
  let z (j : ℕ) := a+j*h
  let b := z N
  have hz0 : z 0 = a := by simp [z]
  have hstep j : z (j+1) = z j+h := by simp [z,add_mul]; ring
  have hzmono : StrictMono z := strictMono_nat_of_lt_succ (fun j => by rw [hstep]; linarith)
  have hab : a ≤ b := hz0 ▸ hzmono.monotone (Nat.zero_le N)
  have hz j : 1 < z j := ha.trans_le (hz0 ▸ hzmono.monotone (Nat.zero_le j))
  have hb := ha.trans_le hab
  have hT₀ : 0 < T := by change b < T at hT; linarith
  let v : Fin (N+2) → ℝ := Fin.cons 1 (Fin.cons T (fun i : Fin N => z i))
  let w : Fin (N+2) → ℝ := Fin.cons M (Fin.cons 1 (fun i : Fin N => R (z i)-R (z (i+1))))
  have hv : ∀ i, 0 < v i := Fin.cases zero_lt_one (Fin.cases hT₀ (fun i => by exact lt_trans zero_lt_one (hz i)))
  have hw : ∀ i, 0 < w i := Fin.cases hM (Fin.cases zero_lt_one (fun i => sub_pos.mpr (R_strict (hz i) (hzmono (Nat.lt_succ_self _)))))
  have hra {x y : ℝ} (hx : 1 < x) (h : x ≤ y) : R y ≤ R x := by obtain rfl | h := h.eq_or_lt; rfl; exact (R_strict hx h).le
  have hr (p : ℝ) (hp : 1 < p) : (∑ i ∈ Finset.univ.filter (fun i => p ≤ v i), w i) ≤ R p := by
    rw [Finset.sum_filter,Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [w,v,Fin.cons_zero,Fin.cons_succ,if_neg hp.not_ge,zero_add]
    rw [Fin.sum_univ_eq_sum_range (fun j => if p ≤ z j then R (z j)-R (z (j+1)) else 0)]
    have hsum : (∑ j ∈ Finset.range N, if p ≤ z j then R (z j)-R (z (j+1)) else 0) ≤ R (max p a)-R (max p b) := by
      rw [← hz0,← telesc (fun j => R (max p (z j))) N]
      apply Finset.sum_le_sum; intro i _
      have h := hzmono.monotone (Nat.le_succ i)
      split_ifs with h'
      · simp [max_eq_right h',max_eq_right (h'.trans h)]
      · exact sub_nonneg.mpr (hra (hp.trans_le (le_max_left _ _)) (max_le_max_left _ h))
    have hh' := (R_range (hp.trans_le (le_max_left p b))).1
    have h' := hra hp (le_max_left p a)
    split <;> linarith
  let S (x : ℝ) := ∑ i ∈ Finset.univ.filter (fun i => x ≤ v i), w i/v i
  have S₀ (x : ℝ) : 0 ≤ S x := Finset.sum_nonneg (fun i _ => div_nonneg (hw i).le (hv i).le)
  have Sm : Antitone S := fun x y h => Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.trans (Finset.mem_filter.mp hi).2⟩) (fun i _ _ => div_nonneg (hw i).le (hv i).le)
  have hm : Antitone (fun x => H (S x)) := fun _ _ h => H_mono (Sm h)
  have hbase (x : ℝ) (hx : x ≤ 1) : M ≤ S x := by
    have h := Finset.single_le_sum (s:=Finset.univ.filter (fun i => x ≤ v i)) (f:=fun i => w i/v i) (fun i _ => div_nonneg (hw i).le (hv i).le)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (0 : Fin (N+2)),show x ≤ v 0 from hx⟩)
    simpa [S,w,v] using h
  have htop (x : ℝ) (hx : x ≤ T) : 1/T ≤ S x := by
    let i : Fin (N+2) := (0 : Fin (N+1)).succ
    have h := Finset.single_le_sum (s:=Finset.univ.filter (fun i => x ≤ v i)) (f:=fun i => w i/v i) (fun i _ => div_nonneg (hw i).le (hv i).le)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i,show x ≤ v i from hx⟩)
    simpa [S,w,v,i] using h
  have hmiddle (x : ℝ) (hx : a ≤ x) : Q (x+h)-Q b ≤ S x := by
    let y := x+h
    have hy : 1 < y := ha.trans_le (by dsimp [y]; linarith)
    have hdiff : Q (max y a)-Q (max y b) ≤ ∑ j ∈ Finset.range N,
        if x ≤ z j then (R (z j)-R (z (j+1)))/z j else 0 := by
      rw [← hz0,← telesc (fun j => Q (max y (z j))) N]
      apply Finset.sum_le_sum; intro j _
      have hj := hzmono.monotone (Nat.le_succ j)
      split_ifs with h'
      · by_cases hc : y ≤ z (j+1)
        · rw [max_eq_right hc]
          apply le_trans _ (Q_step (hz j) hj).1
          exact sub_le_sub_right (Q_anti (hz j) ((hz j).trans_le (le_max_right _ _)) (le_max_right _ _)) _
        · rw [max_eq_left (le_of_not_ge hc),max_eq_left (hj.trans (le_of_not_ge hc)),sub_self]
          exact div_nonneg (sub_nonneg.mpr (hra (hz j) hj)) (zero_lt_one.trans (hz j)).le
      · have hu : z (j+1) ≤ y := by rw [hstep]; dsimp [y]; linarith
        simp [max_eq_left hu,max_eq_left (hj.trans hu)]
    rw [max_eq_left (show a ≤ y by dsimp [y]; linarith)] at hdiff
    have hqb := Q_anti hb (hb.trans_le (le_max_right y b)) (le_max_right _ _)
    have h1 : Q (x+h)-Q b ≤ _ := (sub_le_sub_left hqb (Q y)).trans hdiff
    dsimp [S]; rw [Finset.sum_filter,Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [v,w,Fin.cons_zero,Fin.cons_succ]
    rw [Fin.sum_univ_eq_sum_range (fun j => if x ≤ z j then (R (z j)-R (z (j+1)))/z j else 0)]
    split <;> split <;> simp_all only [zero_add,div_one] <;> linarith [one_div_pos.mpr hT₀]
  let f := fun x => H (Q x)
  have hfi {c d : ℝ} (hc : 1 ≤ c) (hcd : c ≤ d) : IntervalIntegrable f volume c d := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]; exact Qint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hc))
  have Ibase : H M ≤ ∫ x in 0..1, H (S x) := by
    simpa using intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ)≤1) intervalIntegrable_const hm.intervalIntegrable (fun x hx => H_mono (hbase x hx.2))
  have Itop : (T-b)*H (1/T) ≤ ∫ x in b..T, H (S x) := by
    simpa [smul_eq_mul] using intervalIntegral.integral_mono_on (μ:=volume) hT.le intervalIntegrable_const hm.intervalIntegrable (fun x hx => H_mono (htop x hx.2))
  have IQ : (∫ x in a..b, f (x+h))- (b-a)*Q b ≤ ∫ x in a..b, H (S x) := by
    have hi' : IntervalIntegrable (fun x => f (x+h)) volume a b := by simpa using (hfi (c:=a+h) (d:=b+h) (by linarith) (by linarith)).comp_add_right h
    have hle := intervalIntegral.integral_mono_on (μ:=volume) hab (hi'.sub intervalIntegrable_const) hm.intervalIntegrable (g:=fun x => H (S x)) (f:=fun x => f (x+h)-Q b) (by
      intro x hx
      by_cases hs : Q (x+h) ≤ S x
      · exact (sub_le_self _ (Q_range hb).1).trans (H_mono hs)
      · linarith only [H_diff (S₀ x) (le_of_not_ge hs),hmiddle x hx.1])
    simpa [intervalIntegral.integral_sub hi' intervalIntegrable_const,smul_eq_mul] using hle
  have Ishift : (∫ x in a..b, f x)-h ≤ ∫ x in a..b, f (x+h) := by
    rw [intervalIntegral.integral_comp_add_right]
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hfi ha.le hab) (hfi hb.le (le_add_of_nonneg_right hh.le))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hfi ha.le (le_add_of_nonneg_right hh.le)) (hfi (by linarith : 1 ≤ a+h) (by linarith : a+h ≤ b+h))
    have h3 : (∫ x in a..a+h, f x) ≤ h := by
      simpa using intervalIntegral.integral_mono_on (μ:=volume) (le_add_of_nonneg_right hh.le) (hfi ha.le (le_add_of_nonneg_right hh.le)) intervalIntegrable_const (fun x hx => (H_range (Q_range (ha.trans_le hx.1)).1).2)
    have h4 : 0 ≤ ∫ x in b..b+h, f x := intervalIntegral.integral_nonneg (le_add_of_nonneg_right hh.le) (fun x hx => (H_range (Q_range (hb.trans_le hx.1)).1).1)
    linarith only [h1,h2,h3,h4]
  let L := H M+(T-b)*H (1/T)+(∫ x in a..b, f x)-h-(b-a)*Q b
  change ENNReal.ofReal L ≤ _
  by_cases hL : 0 < L
  · apply single_portfolio (by omega) w v hw hv hr L hL
    have hs : L ≤ ∫ x in 0..T, H (S x) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hm.intervalIntegrable (μ:=volume) (a:=0) (b:=1)) (hm.intervalIntegrable (μ:=volume) (a:=1) (b:=a))
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hm.intervalIntegrable (μ:=volume) (a:=0) (b:=a)) (hm.intervalIntegrable (μ:=volume) (a:=a) (b:=b))
      have h3 := intervalIntegral.integral_add_adjacent_intervals (hm.intervalIntegrable (μ:=volume) (a:=0) (b:=b)) (hm.intervalIntegrable (μ:=volume) (a:=b) (b:=T))
      have h4 : 0 ≤ ∫ x in 1..a, H (S x) := intervalIntegral.integral_nonneg ha.le (fun x _ => (H_range (S₀ x)).1)
      dsimp [L]; linarith only [Ibase,Ishift,IQ,Itop,h1,h2,h3,h4]
    apply (ENNReal.ofReal_le_ofReal hs).trans
    rw [intervalIntegral.integral_of_le hT₀.le,ofReal_integral_eq_lintegral_ofReal (hm.intervalIntegrable (μ:=volume) (a:=0) (b:=T)).1 (.of_forall (fun x => (H_range (S₀ x)).1))]
    exact lintegral_mono_set Ioc_subset_Ioi_self
  · simp [ENNReal.ofReal_of_nonpos (le_of_not_gt hL)]

theorem solution : ENNReal.ofReal V1 ≤ rho 1 := by
  have allδ (d : ℝ) (hd : 0 < d) (hd₁ : d < 1) : ENNReal.ofReal (V1-7*d) ≤ rho 1 := by
    let a := 1+d
    let N := ⌈1/d^2⌉₊
    let b := a+(N:ℝ)*d
    let T := (b+1)/d
    have ha : 1 < a := by dsimp [a]; linarith
    have hN : 1/d^2 ≤ (N:ℝ) := Nat.le_ceil _
    have hb : 1/d ≤ b-1 := by
      have h := mul_le_mul_of_nonneg_right hN hd.le
      have he : 1/d^2*d = 1/d := by field_simp
      rw [he] at h; dsimp [a,b]; linarith
    have hab : a ≤ b := by dsimp [b]; linarith [mul_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N) hd.le]
    have hb₂ : 2 ≤ b := by linarith [(one_le_div hd).mpr hd₁.le]
    have hb₀ : 0 < b := by linarith
    have hT : b < T := by dsimp [T]; rw [lt_div_iff₀ hd]; nlinarith [mul_nonneg hb₀.le (sub_nonneg.mpr hd₁.le)]
    have hT₀ := hb₀.trans hT
    have hx : 1/(b-1) ≤ d := by rw [div_le_iff₀ (by linarith)]; linarith only [(div_le_iff₀ hd).mp hb]
    have qerr : (b-a)*Q b ≤ d := by
      have hq := (Q_range (ha.trans_le hab)).2
      have h := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hab)
      apply h.trans (le_trans _ hx)
      apply (le_div_iff₀ (by linarith)).mpr
      field_simp [hb₀.ne',show b-1 ≠ 0 by linarith]
      linarith
    have err (t : ℝ) (ht : 0 < t) : t/(1+t) ≤ H t := by
      have hh := one_div_le_one_div_of_le (show 0 < t+1 by linarith) (Real.add_one_le_exp t)
      rw [H,Real.exp_neg,← one_div]
      have he : t/(1+t) = 1-1/(t+1) := by field_simp; ring
      linarith
    have h₀ : 1-d ≤ H (1/d) := by
      apply le_trans _ (err _ (by positivity))
      apply (le_div_iff₀ (by positivity)).mpr
      field_simp [hd.ne']; nlinarith [sq_nonneg d]
    have hinfty : 1-d ≤ (T-b)*H (1/T) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (err _ (by positivity)) (sub_nonneg.mpr hT.le))
      have he : 1/T/(1+1/T) = 1/(T+1) := by field_simp
      rw [he,← mul_div_assoc,mul_one,le_div_iff₀ (by linarith)]
      have hte : T*d = b+1 := by dsimp [T]; field_simp
      linarith
    have htail : (∫ x in Ioi b, H (Q x)) ≤ 2/b := by
      rw [← (kernel_int hb₀ 2).2]
      apply setIntegral_mono_on (Qint.mono_set (Ioi_subset_Ioi (by linarith))) (kernel_int hb₀ 2).1 measurableSet_Ioi
      intro x hx
      have hq := Q_range (lt_trans (by linarith : 1 < b) hx)
      apply (H_le hq.1).trans (hq.2.trans ?_)
      rw [div_le_div_iff₀ (by nlinarith [show b < x from hx]) (sq_pos_of_pos (hb₀.trans hx))]
      nlinarith [mul_nonneg (show 0 ≤ x-2 by linarith [show b<x from hx]) (hb₀.trans hx).le]
    have htail' : 2/b ≤ 2*d := by
      rw [div_le_iff₀ hb₀]; nlinarith [(div_le_iff₀ hd).mp hb]
    have hfirst : (∫ x in 1..a, H (Q x)) ≤ d := by
      rw [intervalIntegral.integral_of_le ha.le]
      calc
        _ ≤ ∫ (_ : ℝ) in Ioc 1 a, (1:ℝ) := setIntegral_mono_on (Qint.mono_set Ioc_subset_Ioi_self) (integrableOn_const (by simp)) measurableSet_Ioc (fun x hx => (H_range (Q_range hx.1).1).2)
        _ = _ := by simp [a,Real.volume_real_Ioc,hd.le]
    have h₁ := intervalIntegral.integral_Ioi_sub_Ioi Qint ha.le
    have h₂ := intervalIntegral.integral_Ioi_sub_Ioi (Qint.mono_set (Ioi_subset_Ioi ha.le)) hab
    apply le_trans _ (finite_lower ha hd (one_div_pos.mpr hd) N hT)
    apply ENNReal.ofReal_le_ofReal
    change V1-7*d ≤ H (1/d)+(T-b)*H (1/T)+(∫ x in a..b, H (Q x))-d-(b-a)*Q b
    change 2+(∫ x in Ioi 1, H (Q x))-7*d ≤ _
    linarith only [h₀,hinfty,hfirst,h₁,h₂,qerr,htail,htail']
  have hc : ContinuousAt (fun d : ℝ => ENNReal.ofReal (V1-7*d)) 0 := by
    apply ENNReal.continuous_ofReal.continuousAt.comp; fun_prop
  apply le_of_tendsto (by simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with d hd hd'
  exact allδ d hd hd'
