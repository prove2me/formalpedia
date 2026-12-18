-- Prove2me | solution 1 for RamanujanNotebooks.entry_25_51
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T07:38:21.759312+00:00
-- url     : https://prove2.me/submissions/15a5209d-bda2-4793-a839-6bd07e365e3e

import Mathlib
import Definitions.hex_65.hex_4e.Def_RamanujanNotebooks_shared_eulerF

open RamanujanNotebooks

open Filter Set Topology

noncomputable section

private lemma poch_sum {p : ℂ} (hp : ‖p‖ < 1) (a : ℂ) :
    Summable fun n : ℕ ↦ ‖-(a * p ^ n)‖ := by
  simpa only [norm_neg, norm_mul, norm_pow] using
    (summable_geometric_of_lt_one (norm_nonneg _) hp).mul_left ‖a‖

private lemma poch_mul {p : ℂ} (hp : ‖p‖ < 1) (a : ℂ) :
    Multipliable fun n : ℕ ↦ 1 - a * p ^ n :=
  multipliable_one_add_of_summable (poch_sum hp a)

private lemma poch_ne {p a : ℂ} (hp : ‖p‖ < 1) (ha : ‖a‖ < 1) : qPochInf a p ≠ 0 := by
  refine tprod_one_add_ne_zero_of_summable ?_ (poch_sum hp a)
  intro n
  apply sub_ne_zero.mpr
  have h : ‖a * p ^ n‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hp.le)).trans_lt ha
  intro he
  simp [← he] at h

private lemma poch_head {p : ℂ} (hp : ‖p‖ < 1) (a : ℂ) :
    qPochInf a p = (1 - a) * qPochInf (a * p) p := by
  have ht : Multipliable fun n : ℕ ↦ 1 - a * p ^ (n + 1) := by
    simpa only [pow_succ', mul_assoc] using poch_mul hp (a * p)
  unfold qPochInf
  rw [tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - a * p ^ n) ht]
  simp only [pow_zero, mul_one, pow_succ', mul_assoc]

private lemma poch_diff {p : ℂ} (hp : ‖p‖ < 1) :
    Differentiable ℂ (fun a ↦ qPochInf a p) := by
  have h : HasProdLocallyUniformlyOn (fun (n : ℕ) (a : ℂ) ↦ 1 - a * p ^ n)
      (fun a ↦ qPochInf a p) univ := by
    apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
    intro K _ hK
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
    refine ((summable_geometric_of_lt_one (norm_nonneg _) hp).mul_left C).hasProdUniformlyOn_nat_one_add
      (f := fun n a ↦ -(a * p ^ n)) hK (.of_forall fun n a ha ↦ ?_) (fun _ ↦ by fun_prop)
    rw [norm_neg, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hC a ha) (by positivity)
  rw [← differentiableOn_univ]
  exact h.differentiableOn (.of_forall fun s ↦ by
    simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (𝕜 := ℂ) (u := s)
      (s := univ) (f := fun (n : ℕ) (a : ℂ) ↦ 1 - a * p ^ n) (fun _ _ ↦ by fun_prop)) isOpen_univ

-- Multiplicative theta, with the factor 1 - z removed in the tail.
private def thetaP (p z : ℂ) := qPochInf z p * qPochInf (p / z) p
private def thetaTail (p z : ℂ) := qPochInf (z * p) p * qPochInf (p / z) p

private lemma theta_factor {p : ℂ} (hp : ‖p‖ < 1) (z : ℂ) :
    thetaP p z = (1 - z) * thetaTail p z := by
  rw [thetaP, poch_head hp z, thetaTail, mul_assoc]

private lemma theta_flip {p z : ℂ} (hp0 : p ≠ 0) :
    thetaP p (p / z) = thetaP p z := by
  rw [thetaP, thetaP, div_div_cancel₀ hp0, mul_comm]

private lemma theta_inv {p z : ℂ} (hp : ‖p‖ < 1) (hz : z ≠ 0) :
    thetaP p z⁻¹ = -thetaP p z / z := by
  rw [theta_factor hp, theta_factor hp z, thetaTail, thetaTail, div_inv_eq_mul,
    mul_comm p z, mul_comm z⁻¹ p, ← div_eq_mul_inv]
  field_simp
  ring

private lemma theta_shift {p z : ℂ} (hp0 : p ≠ 0) (hp : ‖p‖ < 1) (hz : z ≠ 0) :
    thetaP p (p * z) = -thetaP p z / z := by
  rw [← div_inv_eq_mul, theta_flip hp0, theta_inv hp hz]

private lemma theta_diff {p z : ℂ} (hp : ‖p‖ < 1) (hz : z ≠ 0) :
    DifferentiableAt ℂ (thetaP p) z := by
  exact (poch_diff hp z).mul ((poch_diff hp (p / z)).comp z
    (show DifferentiableAt ℂ (fun w ↦ p / w) z by fun_prop))

private def band (p : ℂ) := {z : ℂ | ‖p‖ < ‖z‖ ∧ ‖p‖ * ‖z‖ < 1}

private lemma band_open (p : ℂ) : IsOpen (band p) :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt (continuous_const.mul continuous_norm) continuous_const)

private lemma band_ne {p z : ℂ} (hz : z ∈ band p) : z ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt hz.1)

private lemma tail_ne {p z : ℂ} (hp : ‖p‖ < 1) (hz : z ∈ band p) :
    thetaTail p z ≠ 0 := by
  refine mul_ne_zero (poch_ne hp ?_) (poch_ne hp ?_)
  · rw [norm_mul, mul_comm]; exact hz.2
  · rw [norm_div]; exact (div_lt_one (norm_pos_iff.mpr (band_ne hz))).mpr hz.1

private lemma tail_diff {p z : ℂ} (hp : ‖p‖ < 1) (hz : z ≠ 0) :
    DifferentiableAt ℂ (thetaTail p) z := by
  exact ((poch_diff hp (z * p)).comp z
    (show DifferentiableAt ℂ (fun w ↦ w * p) z by fun_prop)).mul
      ((poch_diff hp (p / z)).comp z (show DifferentiableAt ℂ (fun w ↦ p / w) z by fun_prop))

-- A fundamental closed annulus lies strictly inside the band. Scaling into it
-- turns a maximum on the compact set into a local maximum in the open band.
private lemma band_constant {p : ℂ} (hp0 : p ≠ 0) (hp : ‖p‖ < 1) {g : ℂ → ℂ}
    (hd : ∀ z ∈ band p, DifferentiableAt ℂ g z)
    (hs : ∀ z ∈ band p, p * z ∈ band p → ‖g (p * z)‖ = ‖g z‖) :
    ∃ c ∈ band p, ∀ᶠ z in 𝓝 c, g z = g c := by
  have hpos := norm_pos_iff.mpr hp0
  obtain ⟨t, ht, ht'⟩ := exists_between hp
  let K := {z : ℂ | t ≤ ‖z‖ ∧ ‖p‖ * ‖z‖ ≤ t}
  have hc : IsCompact K := by
    apply (isCompact_closedBall (0 : ℂ) (t / ‖p‖)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le (continuous_const.mul continuous_norm) continuous_const))
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hpos, mul_comm]
    exact hz.2
  have hK : K ⊆ band p := fun _ hz ↦ ⟨ht.trans_le hz.1, hz.2.trans_lt ht'⟩
  have h1 : (1 : ℂ) ∈ K := by simpa [K] using And.intro ht'.le ht.le
  obtain ⟨c, hck, hm⟩ := hc.exists_isMaxOn ⟨1, h1⟩ (f := fun z ↦ ‖g z‖)
    (fun z hz ↦ (hd z (hK hz)).continuousAt.norm.continuousWithinAt)
  have hmax : ∀ z ∈ band p, ‖g z‖ ≤ ‖g c‖ := by
    intro z hz
    by_cases h : t ≤ ‖z‖
    · by_cases h' : ‖p‖ * ‖z‖ ≤ t
      · exact hm (show z ∈ K from ⟨h, h'⟩)
      have hk : p * z ∈ K := by
        simp only [K, mem_ofPred_eq, norm_mul]
        exact ⟨(not_le.mp h').le, (mul_le_of_le_one_right hpos.le hz.2.le).trans ht.le⟩
      rw [← hs z hz (hK hk)]
      exact hm hk
    · have hk : z / p ∈ K := by
        simp only [K, mem_ofPred_eq, norm_div, mul_div_cancel₀ _ hpos.ne']
        exact ⟨ht'.le.trans ((one_lt_div hpos).mpr hz.1).le, (not_le.mp h).le⟩
      have he := hs (z / p) (hK hk) (by rwa [mul_div_cancel₀ _ hp0])
      rw [mul_div_cancel₀ _ hp0] at he
      rw [he]
      exact hm hk
  have hn := (band_open p).mem_nhds (hK hck)
  exact ⟨c, hK hck, Complex.eventually_eq_of_isLocalMax_norm
    (eventually_of_mem hn hd) (eventually_of_mem hn hmax)⟩

-- The quotient by θ(z)θ(-z) is holomorphic across ±1 and changes sign
-- under z ↦ pz. The maximum principle and analytic continuation force f = 0.
private lemma theta_unique {p : ℂ} (hp0 : p ≠ 0) (hp : ‖p‖ < 1) {f : ℂ → ℂ}
    (hf : ∀ z ≠ 0, DifferentiableAt ℂ f z) (h1 : f 1 = 0) (hm : f (-1) = 0)
    (hs : ∀ z ≠ 0, f (p * z) = f z / z ^ 2) (x : ℂ) (hx : x ≠ 0) : f x = 0 := by
  let d := fun z ↦ thetaP p z * thetaP p (-z)
  have dshift (z : ℂ) (hz : z ≠ 0) : d (p * z) = -(d z / z ^ 2) := by
    dsimp [d]
    rw [← mul_neg, theta_shift hp0 hp hz, theta_shift hp0 hp (neg_ne_zero.mpr hz)]
    ring
  let g := fun z ↦ -dslope (dslope f 1) (-1) z / (thetaTail p z * thetaTail p (-z))
  have hneg (z : ℂ) (hz : z ∈ band p) : -z ∈ band p := by simpa [band] using hz
  have hden (z : ℂ) (hz : z ∈ band p) : thetaTail p z * thetaTail p (-z) ≠ 0 :=
    mul_ne_zero (tail_ne hp hz) (tail_ne hp (hneg z hz))
  have fact (z : ℂ) (hz : z ∈ band p) : f z = g z * d z := by
    have h' : dslope f 1 (-1) = 0 := by
      rw [dslope_of_ne _ (by norm_num : (-1 : ℂ) ≠ 1)]
      simp [slope, hm, h1]
    have a := sub_smul_dslope_of_zero h1 z
    have b := sub_smul_dslope_of_zero h' z
    rw [smul_eq_mul] at a b
    have he : d z = -(z - 1) * (z - -1) * (thetaTail p z * thetaTail p (-z)) := by
      dsimp [d]
      rw [theta_factor hp, theta_factor hp (-z)]
      ring
    dsimp only [g]
    rw [he, mul_left_comm, div_mul_cancel₀ _ (hden z hz), ← a, ← b]
    ring
  have hg (z : ℂ) (hz : z ∈ band p) : DifferentiableAt ℂ g z := by
    have hu : DifferentiableOn ℂ f {0}ᶜ := fun w hw ↦ (hf w hw).differentiableWithinAt
    have hds := (Complex.differentiableOn_dslope
      (isOpen_compl_singleton.mem_nhds (show (-1 : ℂ) ∈ ({0}ᶜ : Set ℂ) by simp))).mpr
      ((Complex.differentiableOn_dslope (isOpen_compl_singleton.mem_nhds
        (show (1 : ℂ) ∈ ({0}ᶜ : Set ℂ) by simp))).mpr hu)
    have hz0 := band_ne hz
    exact (hds.differentiableAt (isOpen_compl_singleton.mem_nhds hz0)).neg.div
      ((tail_diff hp hz0).mul ((tail_diff hp (neg_ne_zero.mpr hz0)).comp z
        (show DifferentiableAt ℂ (fun w ↦ -w) z by fun_prop))) (hden z hz)
  have gshift (z : ℂ) (hz : z ∈ band p) (hz' : p * z ∈ band p) :
      ‖g (p * z)‖ = ‖g z‖ := by
    have hn : 1 < ‖z‖ := by
      have h := hz'.1
      rwa [norm_mul, lt_mul_iff_one_lt_right (norm_pos_iff.mpr hp0)] at h
    have hd : d z ≠ 0 := by
      dsimp [d]
      rw [theta_factor hp, theta_factor hp (-z)]
      refine mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ?_) (tail_ne hp hz))
        (mul_ne_zero (sub_ne_zero.mpr ?_) (tail_ne hp (hneg z hz)))
      · intro he; simp [← he] at hn
      · intro he; have he' := congrArg norm he; simp at he'; exact hn.ne he'
    have he : g (p * z) = -g z := by
      apply mul_right_cancel₀ (div_ne_zero hd (pow_ne_zero 2 (band_ne hz)))
      have h := hs z (band_ne hz)
      rw [fact _ hz', fact _ hz, dshift z (band_ne hz)] at h
      linear_combination -h
    rw [he, norm_neg]
  obtain ⟨c, hc, he⟩ := band_constant hp0 hp hg gshift
  have hu : DifferentiableOn ℂ f {0}ᶜ := fun w hw ↦ (hf w hw).differentiableWithinAt
  have hv : DifferentiableOn ℂ (fun z ↦ g c * d z) {0}ᶜ := by
    intro z hz
    have hd := (theta_diff hp hz).mul ((theta_diff hp (neg_ne_zero.mpr hz)).comp z
      (show DifferentiableAt ℂ (fun w ↦ -w) z by fun_prop))
    exact (hd.const_mul (g c)).differentiableWithinAt
  have hglobal : EqOn f (fun z ↦ g c * d z) {0}ᶜ := by
    apply (hu.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
      (hv.analyticOnNhd isOpen_compl_singleton)
      (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected
      (show c ∈ ({0}ᶜ : Set ℂ) from band_ne hc)
    filter_upwards [he, (band_open p).mem_nhds hc] with z hz hzb
    exact (fact z hzb).trans (by rw [hz])
  have a : f (p * x) = g c * d (p * x) := hglobal (mul_ne_zero hp0 hx)
  have b : f x = g c * d x := hglobal hx
  rw [hs x hx, dshift x hx, mul_neg, ← mul_div_assoc, ← b] at a
  field_simp at a
  linear_combination a / 2

private lemma theta_dup {p x : ℂ} (hp0 : p ≠ 0) (hp : ‖p‖ < 1) (hx : x ≠ 0) :
    thetaP p (-x) ^ 4 - thetaP p x ^ 4 = x * thetaP p (-(x ^ 2)) * thetaP p (-1) ^ 3 := by
  let f := fun z ↦ x * thetaP p (z * x) * thetaP p (z / x) * thetaP p (-1) ^ 2 -
    thetaP p (-x) ^ 2 * thetaP p z ^ 2 + thetaP p x ^ 2 * thetaP p (-z) ^ 2
  have hf (z : ℂ) (hz : z ≠ 0) : DifferentiableAt ℂ f z := by
    have ha : DifferentiableAt ℂ (fun w ↦ thetaP p (w * x)) z :=
      (theta_diff hp (mul_ne_zero hz hx)).comp z (g := thetaP p) (f := fun w ↦ w * x)
        (show DifferentiableAt ℂ (fun w ↦ w * x) z by fun_prop)
    have hb : DifferentiableAt ℂ (fun w ↦ thetaP p (w / x)) z :=
      (theta_diff hp (div_ne_zero hz hx)).comp z (g := thetaP p) (f := fun w ↦ w / x)
        (show DifferentiableAt ℂ (fun w ↦ w / x) z by fun_prop)
    have hc : DifferentiableAt ℂ (fun w ↦ thetaP p (-w)) z :=
      (theta_diff hp (neg_ne_zero.mpr hz)).comp z
        (show DifferentiableAt ℂ (fun w ↦ -w) z by fun_prop)
    have hd := theta_diff hp hz
    dsimp only [f]
    fun_prop
  have h0 : thetaP p 1 = 0 := by rw [theta_factor hp]; ring
  have h1 : f 1 = 0 := by
    dsimp only [f]
    rw [one_mul, one_div, theta_inv hp hx, h0]
    field_simp
    ring
  have hm : f (-1) = 0 := by
    dsimp only [f]
    rw [neg_mul, one_mul, neg_div, one_div, ← inv_neg, theta_inv hp (neg_ne_zero.mpr hx),
      neg_neg, h0]
    field_simp
    ring
  have hs (z : ℂ) (hz : z ≠ 0) : f (p * z) = f z / z ^ 2 := by
    dsimp only [f]
    rw [mul_assoc p z x, mul_div_assoc, ← mul_neg p z,
      theta_shift hp0 hp (mul_ne_zero hz hx), theta_shift hp0 hp (div_ne_zero hz hx),
      theta_shift hp0 hp hz, theta_shift hp0 hp (neg_ne_zero.mpr hz)]
    field_simp
  have h := theta_unique hp0 hp hf h1 hm hs (-x) (neg_ne_zero.mpr hx)
  dsimp only [f] at h
  rw [neg_mul, ← sq, neg_div, div_self hx, neg_neg] at h
  linear_combination -h

private def plusF (q : ℂ) := qPochInf (-q) q

private lemma plus_ne {q : ℂ} (hq : ‖q‖ < 1) : plusF q ≠ 0 :=
  poch_ne hq (by simpa using hq : ‖-q‖ < 1)

private lemma euler_sq {q : ℂ} (hq : ‖q‖ < 1) :
    eulerF (q ^ 2) = eulerF q * plusF q := by
  unfold eulerF plusF qPochInf
  rw [← (poch_mul hq q).tprod_mul (poch_mul hq (-q))]
  apply tprod_congr
  intro n
  rw [← pow_mul, mul_comm 2 n, pow_mul]
  ring

private lemma theta_minus_one {q : ℂ} (hq : ‖q‖ < 1) :
    thetaP q (-1) = 2 * plusF q ^ 2 := by
  rw [theta_factor hq, thetaTail, neg_one_mul, div_neg, div_one, plusF]
  ring

private lemma poch_three {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) :
    qPochInf a q = qPochInf a (q ^ 3) * qPochInf (a * q) (q ^ 3) *
      qPochInf (a * q ^ 2) (q ^ 3) := by
  have h3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  let e := (Nat.divModEquiv 3).symm
  let f := fun n : ℕ ↦ 1 - a * q ^ n
  have hm : Multipliable (fun c ↦ f (e c)) := e.multipliable_iff.mpr (poch_mul hq a)
  change (∏' n, f n) = _
  rw [← e.tprod_eq f, hm.tprod_prod' (fun _ ↦ (hasProd_fintype _).multipliable)]
  unfold qPochInf
  rw [← (poch_mul h3 a).tprod_mul (poch_mul h3 (a * q)),
    ← ((poch_mul h3 a).mul (poch_mul h3 (a * q))).tprod_mul (poch_mul h3 (a * q ^ 2))]
  apply tprod_congr
  intro n
  rw [tprod_fintype, Fin.prod_univ_three]
  simp [f, e, pow_add, ← pow_mul, mul_comm n 3]
  ring

-- The two signs of the third-division point at base q³.
private lemma theta_thirds {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (h3 : ‖q ^ 3‖ < 1) :
    thetaP (q ^ 3) q = eulerF q / eulerF (q ^ 3) ∧
    thetaP (q ^ 3) (-q) = plusF q / plusF (q ^ 3) := by
  have he : q ^ 3 / q = q ^ 2 := by field_simp
  constructor
  · rw [eq_div_iff (show eulerF (q ^ 3) ≠ 0 from poch_ne h3 h3)]
    unfold eulerF
    rw [thetaP, he, poch_three hq q, ← sq, show q * q ^ 2 = q ^ 3 by ring]
  · rw [eq_div_iff (plus_ne h3)]
    unfold plusF
    rw [thetaP, div_neg, he, poch_three hq (-q), neg_mul, ← sq, neg_mul,
      show q * q ^ 2 = q ^ 3 by ring]

-- Cubic roots of unity give the reciprocal quotients at base q.
private lemma theta_root {q w : ℂ} (hq : ‖q‖ < 1) (hw : IsPrimitiveRoot w 3)
    (a : ℂ) (ha : a ^ 2 = 1) :
    thetaP q (w * a) * qPochInf (a * q) q = (1 - w * a) * qPochInf (a * q ^ 3) (q ^ 3) := by
  have hw3 := hw.pow_eq_one
  have hw2 : 1 + w + w ^ 2 = 0 := by
    simpa [Finset.sum_range_succ] using hw.geom_sum_eq_zero (by decide)
  have hprod (t : ℂ) : (1 - w * t) * (1 - w ^ 2 * t) * (1 - t) = 1 - t ^ 3 := by
    linear_combination (t ^ 2 - t) * hw2 + (t ^ 2 - t ^ 3) * hw3
  have hw0 := hw.ne_zero (by decide)
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  have he : q / (w * a) = w ^ 2 * a * q := by
    rw [div_eq_iff (mul_ne_zero hw0 ha0)]
    linear_combination -q * a ^ 2 * hw3 - q * ha
  rw [theta_factor hq, thetaTail, he, mul_assoc]
  congr 1
  unfold qPochInf
  rw [← (poch_mul hq (w * a * q)).tprod_mul (poch_mul hq (w ^ 2 * a * q)),
    ← ((poch_mul hq (w * a * q)).mul (poch_mul hq (w ^ 2 * a * q))).tprod_mul
      (poch_mul hq (a * q))]
  apply tprod_congr
  intro n
  rw [← pow_mul, mul_comm 3 n, pow_mul]
  linear_combination hprod (a * q * q ^ n) - a * q ^ 3 * (q ^ n) ^ 3 * ha

private lemma root_relation {q u v : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (h3 : ‖q ^ 3‖ < 1)
    (hu : u ≠ 0) (hv : v ≠ 0) (huq : eulerF q = u * eulerF (q ^ 3))
    (hvq : plusF q = v * plusF (q ^ 3)) :
    9 * v ^ 4 - u ^ 4 = u ^ 4 * v ^ 3 * (2 * (v * plusF (q ^ 3)) ^ 2) ^ 3 := by
  obtain ⟨w, hw⟩ : ∃ w : ℂ, IsPrimitiveRoot w 3 :=
    ⟨_, Complex.isPrimitiveRoot_exp 3 (by decide)⟩
  have hw0 := hw.ne_zero (by decide)
  have hw2 : 1 + w + w ^ 2 = 0 := by
    simpa [Finset.sum_range_succ] using hw.geom_sum_eq_zero (by decide)
  have hw3 : (1 + w) ^ 3 = -1 := by linear_combination (w + 2) * hw2
  have hw4 : (1 + w) ^ 4 = -(1 + w) := by rw [pow_succ, hw3, neg_one_mul]
  have hw4' : (1 - w) ^ 4 = 9 * (1 + w) ^ 4 := by
    linear_combination (-8 * w ^ 2 - 32 * w - 8) * hw2
  have hw1 : 1 + w ≠ 0 := by intro h; simp [h] at hw3
  have ha : thetaP q w = (1 - w) / u := by
    rw [eq_div_iff hu]
    apply mul_right_cancel₀ (show eulerF (q ^ 3) ≠ 0 from poch_ne h3 h3)
    rw [mul_assoc, ← huq]
    simpa only [mul_one, one_mul, eulerF] using theta_root hq hw 1 (by norm_num)
  have hb : thetaP q (-w) = (1 + w) / v := by
    rw [eq_div_iff hv]
    apply mul_right_cancel₀ (plus_ne h3)
    rw [mul_assoc, ← hvq]
    simpa only [mul_neg_one, neg_one_mul, sub_neg_eq_add, plusF] using
      theta_root hq hw (-1) (by norm_num)
  have hc : w * thetaP q (-(w ^ 2)) = thetaP q (-w) := by
    have hi : w ^ 2 = w⁻¹ := by
      rw [← one_div, eq_div_iff hw0, ← pow_succ, hw.pow_eq_one]
    rw [hi, ← inv_neg, theta_inv hq (neg_ne_zero.mpr hw0)]
    field_simp
  have h := theta_dup hq0 hq hw0
  rw [hc, ha, hb, div_pow, div_pow, hw4', hw4, theta_minus_one hq, hvq] at h
  field_simp at h
  linear_combination h

end

theorem solution(r : ℝ) (P Q : ℂ) (hr0 : 0 < r) (hr1 : r < 1)
    (hP : P = eulerF ((r : ℂ) ^ 6) ^ 2 / ((r : ℂ) * eulerF ((r : ℂ) ^ 18) ^ 2))
    (hQ : Q = eulerF ((r : ℂ) ^ 12) ^ 2 / ((r : ℂ) ^ 2 * eulerF ((r : ℂ) ^ 36) ^ 2)) :
    P * Q + 9 / (P * Q) = (Q / P) ^ 3 + (P / Q) ^ 3 := by
  let q := (r : ℂ) ^ 6
  have hr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hq0 : q ≠ 0 := pow_ne_zero _ hr
  have hq : ‖q‖ < 1 := by
    rw [show q = (r : ℂ) ^ 6 from rfl, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact pow_lt_one₀ hr0.le hr1 (by decide)
  have h3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  let u := eulerF q / eulerF (q ^ 3)
  let v := plusF q / plusF (q ^ 3)
  have hu : u ≠ 0 := div_ne_zero (poch_ne hq hq) (poch_ne h3 h3)
  have hv : v ≠ 0 := div_ne_zero (plus_ne hq) (plus_ne h3)
  have h1 : v ^ 4 - u ^ 4 = q * v * (2 * plusF (q ^ 3) ^ 2) ^ 3 := by
    obtain ⟨ha, hb⟩ := theta_thirds hq0 hq h3
    have hc : thetaP (q ^ 3) (-(q ^ 2)) = thetaP (q ^ 3) (-q) := by
      rw [show -(q ^ 2) = q ^ 3 / -q by field_simp, theta_flip (pow_ne_zero 3 hq0)]
    have h := theta_dup (pow_ne_zero 3 hq0) h3 hq0
    rw [hc, hb, ha, theta_minus_one h3] at h
    exact h
  have h2 := root_relation hq0 hq h3 hu hv
    (div_mul_cancel₀ _ (show eulerF (q ^ 3) ≠ 0 from poch_ne h3 h3)).symm
    (div_mul_cancel₀ _ (plus_ne h3)).symm
  have pval : P = u ^ 2 / (r : ℂ) := by
    rw [hP, show (r : ℂ) ^ 18 = q ^ 3 by rw [← pow_mul]]
    dsimp only [u]
    rw [div_pow, div_div, mul_comm _ (r : ℂ)]
  have qval : Q = (u * v) ^ 2 / (r : ℂ) ^ 2 := by
    rw [hQ, show (r : ℂ) ^ 12 = q ^ 2 by rw [← pow_mul],
      show (r : ℂ) ^ 36 = (q ^ 3) ^ 2 by rw [← pow_mul, ← pow_mul],
      euler_sq hq, euler_sq h3]
    dsimp only [u, v]
    rw [div_mul_div_comm, div_pow, div_div, mul_comm _ ((r : ℂ) ^ 2)]
  rw [pval, qval]
  field_simp
  dsimp only [q] at h1
  linear_combination -u ^ 4 * v ^ 8 * h1 + (r : ℂ) ^ 6 * h2