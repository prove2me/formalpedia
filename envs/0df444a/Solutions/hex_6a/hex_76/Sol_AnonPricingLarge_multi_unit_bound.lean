-- Prove2me | solution 1 for AnonPricingLarge.multi_unit_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:27:01.639388+00:00
-- url     : https://prove2.me/submissions/1dd5e122-b3aa-47d1-918c-4906354a811d

import Theorems.hex_a0.hex_4b.Thm_AnonPricingLarge_equation_13
import Theorems.hex_26.hex_4d.Thm_AnonPricingLarge_limiting_price_bound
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


private def J (k : ℕ) (a : ℝ) := ∫ x in Ioi a, lamStar k x/x

private lemma step {k : ℕ} (hk : 1 ≤ k) {a b L U : ℝ} (ha : 1/(k:ℝ) < a) (hab : a ≤ b)
    (hl : lamStar k a ≤ L) (hu : J k b ≤ U) : J k a ≤ (1-a/b)*L+U := by
  have ha₀ : 0 < a := lt_of_le_of_lt (by positivity) ha
  have hb₀ := ha₀.trans_le hab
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
  have he : RStar k a/a - RStar k a/b = (1-a/b)*lamStar k a := by unfold RStar; field_simp
  rw [he] at hle
  have hx : 0 ≤ 1-a/b := by rw [sub_nonneg,div_le_one hb₀]; exact hab
  dsimp [J] at hu ⊢; linarith only [hu,hle,mul_le_mul_of_nonneg_left hl hx]

private lemma last_bound {k : ℕ} (hk : 1 ≤ k) {a L : ℝ} (ha : 1/(k:ℝ) < a)
    (hl : lamStar k a ≤ L) : J k a ≤ L := by
  have ha₀ : 0 < a := lt_of_le_of_lt (by positivity) ha
  apply (tail_bound hk ha).2.trans
  rwa [RStar,mul_div_cancel_left₀ _ ha₀.ne']

private lemma inverse_bound {k : ℕ} (hk : 1 ≤ k) {a L : ℝ} (ha : 1/(k:ℝ) < a)
    (hL : 0 < L) (h : 1/a ≤ poissonMinMean k L) : lamStar k a ≤ L := by
  have hs := lam_spec k hk ha
  exact ((strict_mean k hk).le_iff_le hs.1 hL).mp (hs.2 ▸ h)

private lemma small2 : rho 2 ≤ ENNReal.ofReal 2.47 := by
  have h0 : lamStar 2 0.575 ≤ 2.96 := by
    apply inverse_bound (by norm_num) (by norm_num) (by norm_num)
    have he := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 2.96 by norm_num) 17
    norm_num [Finset.sum_range_succ,Nat.factorial] at he
    norm_num [poissonMinMean,Finset.sum_range_succ,Nat.factorial,Real.exp_neg]
    field_simp [Real.exp_pos]; linarith only [he]
  have h1 : lamStar 2 0.7 ≤ 1.94 := by
    apply inverse_bound (by norm_num) (by norm_num) (by norm_num)
    have he := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1.94 by norm_num) 17
    norm_num [Finset.sum_range_succ,Nat.factorial] at he
    norm_num [poissonMinMean,Finset.sum_range_succ,Nat.factorial,Real.exp_neg]
    field_simp [Real.exp_pos]; linarith only [he]
  have h2 : lamStar 2 1.2 ≤ 0.93 := by
    apply inverse_bound (by norm_num) (by norm_num) (by norm_num)
    have he := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 0.93 by norm_num) 17
    norm_num [Finset.sum_range_succ,Nat.factorial] at he
    norm_num [poissonMinMean,Finset.sum_range_succ,Nat.factorial,Real.exp_neg]
    field_simp [Real.exp_pos]; linarith only [he]
  have b2 := last_bound (by norm_num : 1 ≤ 2) (by norm_num) h2
  have b1 := step (by norm_num : 1 ≤ 2) (by norm_num) (by norm_num) h1 b2
  have b0 := step (by norm_num : 1 ≤ 2) (by norm_num) (by norm_num) h0 b1
  apply (limiting_price_bound 2 (by norm_num) (show 1/(2:ℝ) < 0.575 by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
  change _ + _*J 2 _ ≤ _
  norm_num at b0 ⊢; linarith only [b0]

private lemma small3 : rho 3 ≤ ENNReal.ofReal 2.47 := by
  have h0 : lamStar 3 0.38 ≤ 3.94 := by
    apply inverse_bound (by norm_num) (by norm_num) (by norm_num)
    have he := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 3.94 by norm_num) 17
    norm_num [Finset.sum_range_succ,Nat.factorial] at he
    norm_num [poissonMinMean,Finset.sum_range_succ,Nat.factorial,Real.exp_neg]
    field_simp [Real.exp_pos]; linarith only [he]
  have h1 : lamStar 3 0.57 ≤ 2 := by
    apply inverse_bound (by norm_num) (by norm_num) (by norm_num)
    have he := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 2 by norm_num) 17
    norm_num [Finset.sum_range_succ,Nat.factorial] at he
    norm_num [poissonMinMean,Finset.sum_range_succ,Nat.factorial,Real.exp_neg]
    field_simp [Real.exp_pos]; linarith only [he]
  have b1 := last_bound (by norm_num : 1 ≤ 3) (by norm_num) h1
  have b0 := step (by norm_num : 1 ≤ 3) (by norm_num) (by norm_num) h0 b1
  apply (limiting_price_bound 3 (by norm_num) (show 1/(3:ℝ) < 0.38 by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
  change _ + _*J 3 _ ≤ _
  norm_num at b0 ⊢; linarith only [b0]

private lemma small4 : rho 4 ≤ ENNReal.ofReal 2.47 := by
  have h0 : lamStar 4 0.275 ≤ 5.31 := by
    apply inverse_bound (by norm_num) (by norm_num) (by norm_num)
    have he := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 5.31 by norm_num) 17
    norm_num [Finset.sum_range_succ,Nat.factorial] at he
    norm_num [poissonMinMean,Finset.sum_range_succ,Nat.factorial,Real.exp_neg]
    field_simp [Real.exp_pos]; linarith only [he]
  have h1 : lamStar 4 0.375 ≤ 3 := by
    apply inverse_bound (by norm_num) (by norm_num) (by norm_num)
    have he := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 3 by norm_num) 17
    norm_num [Finset.sum_range_succ,Nat.factorial] at he
    norm_num [poissonMinMean,Finset.sum_range_succ,Nat.factorial,Real.exp_neg]
    field_simp [Real.exp_pos]; linarith only [he]
  have b1 := last_bound (by norm_num : 1 ≤ 4) (by norm_num) h1
  have b0 := step (by norm_num : 1 ≤ 4) (by norm_num) (by norm_num) h0 b1
  apply (limiting_price_bound 4 (by norm_num) (show 1/(4:ℝ) < 0.275 by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
  change _ + _*J 4 _ ≤ _
  norm_num at b0 ⊢; linarith only [b0]

theorem solution (k : ℕ) (hk : 2 ≤ k) : rho k ≤ ENNReal.ofReal 2.47 := by
  by_cases h : k < 5
  · interval_cases k <;> first | exact small2 | exact small3 | exact small4
  have hk' : (5:ℝ) ≤ k := by exact_mod_cast (le_of_not_gt h)
  obtain ⟨hb,_,hd,he⟩ := equation_13 k (by omega)
  apply hb.trans (ENNReal.ofReal_le_ofReal (hd.trans (he.trans ?_)))
  have hs : 5.45 ≤ Real.sqrt (2*Real.pi*k) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.pi_gt_three,mul_nonneg (sub_nonneg.mpr hk') Real.pi_pos.le]
  have hinv : 1 / Real.sqrt (2*Real.pi*k) ≤ 1 / 5.45 := one_div_le_one_div_of_le (by norm_num) hs
  rw [div_le_iff₀ (by linarith : 0 < 1 - 1 / Real.sqrt (2*Real.pi*k))]
  linarith
