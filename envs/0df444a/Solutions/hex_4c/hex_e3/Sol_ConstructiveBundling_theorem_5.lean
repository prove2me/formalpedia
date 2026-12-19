-- Prove2me | solution 1 for ConstructiveBundling.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:24:12.748786+00:00
-- url     : https://prove2.me/submissions/48965f4b-d578-4b0d-a371-05dbf0a50669

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_82.hex_fa.Def_ConstructiveBundling_Mechanism
import Definitions.hex_0e.hex_d0.Def_ConstructiveBundling_Tree
import Definitions.hex_db.hex_14.Def_ConstructiveBundling_Applications
import Definitions.hex_f3.hex_1d.Def_ConstructiveBundling_UpperEnvelope
import Definitions.hex_c8.hex_a1.Def_ConstructiveBundling_Dominance

open ConstructiveBundling

variable {n : ℕ} {L H : ℝ} {f : ℝ → ℝ} {v : Bundle n → ℝ → ℝ}

private lemma pm (b : Bundle n) : pointMass b ∈ stdSimplex ℝ (Bundle n) := by
  constructor
  · intro i
    simp only [pointMass]
    split <;> norm_num
  · simp [pointMass]

@[simp] private lemma pmV (b : Bundle n) (t : ℝ) :
    lotteryVirtualValue L H f v (pointMass b) t = virtualValue L H f v b t := by
  simp [lotteryVirtualValue, pointMass]

private lemma emptyZero {n : ℕ} {tlo thi : ℝ} {f : ℝ → ℝ} {v : Bundle n → ℝ → ℝ}
    (hv : IsValuation tlo thi v) {t : ℝ} (ht : t ∈ typeSpace tlo thi) :
    virtualValue tlo thi f v ∅ t = 0 := by
  have he : Set.EqOn (v ∅) (fun _ => (0 : ℝ)) (typeSpace tlo thi) := hv.1
  simp [virtualValue, hv.1 t ht, derivWithin_congr he (he ht)]

private lemma contV (hS : Standing L H f v) (b : Bundle n) :
    ContinuousOn (virtualValue L H f v b) (typeSpace L H) := by
  have hF : ContinuousOn (cdf L f) (typeSpace L H) := by
    apply (intervalIntegral.continuousOn_primitive
      (hS.1.2.1.integrableOn_Icc (μ := MeasureTheory.volume))).congr
    intro x hx
    exact intervalIntegral.integral_of_le hx.1
  exact (hS.2.1.2 b).continuousOn.sub (((continuousOn_const.sub hF).div hS.1.2.1
    (fun x hx => (hS.1.2.2.1 x hx).ne')).mul
    ((hS.2.1.2 b).continuousOn_derivWithin (uniqueDiffOn_Icc hS.1.1) le_rfl))

private lemma cdfStrict (hf : IsTypeDensity L H f) : StrictMonoOn (cdf L f) (typeSpace L H) := by
  intro x hx y hy hxy
  have hsub := Set.Icc_subset_Icc hx.1 hy.2
  have hi : ContinuousOn f (Set.Icc x y) := hf.2.1.mono hsub
  have hp := intervalIntegral.integral_pos hxy hi
    (fun t ht => (hf.2.2.1 t (hsub ⟨ht.1.le, ht.2⟩)).le)
    ⟨x, Set.left_mem_Icc.mpr hxy.le, hf.2.2.1 x hx⟩
  have hleft : ContinuousOn f (Set.Icc L x) := hf.2.1.mono (Set.Icc_subset_Icc le_rfl hx.2)
  unfold cdf
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hleft.intervalIntegrable_of_Icc hx.1) (hi.intervalIntegrable_of_Icc hxy.le)]
  exact lt_add_of_pos_right _ hp

private lemma tailPos (hf : IsTypeDensity L H f) {x : ℝ} (hx : x ∈ typeSpace L H) (h : x < H) :
    0 < (1 - cdf L f x) / f x := by
  have htop : cdf L f H = 1 := hf.2.2.2
  have hp := cdfStrict hf hx (Set.right_mem_Icc.mpr hf.1.le) h
  exact div_pos (sub_pos.mpr (hp.trans_eq htop)) (hf.2.2.1 x hx)

private lemma signMono : Monotone Real.sign := by
  intro x y h
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [Real.sign_of_neg hy]
    · norm_num
    · rw [Real.sign_of_pos hy]; norm_num
  · rcases h.eq_or_lt with rfl | hy
    · exact le_rfl
    · rw [Real.sign_of_pos hy]; norm_num
  · rw [Real.sign_of_pos hx, Real.sign_of_pos (hx.trans_le h)]

private lemma signLe {a b : ℝ} : Real.sign (a - b) ≤ 0 ↔ a ≤ b := by
  constructor
  · intro h
    by_contra! h'
    rw [Real.sign_of_pos (sub_pos.mpr h')] at h
    norm_num at h
  · intro h
    simpa using signMono (sub_nonpos.mpr h)

open MeasureTheory Filter Topology
open scoped NNReal

private lemma utilityAC (hS : Standing L H f v) {a : ℝ → Bundle n → ℝ} {p : ℝ → ℝ}
    (ha : IsMechanism L H a p) (hi : IsIC L H v a p) :
    AbsolutelyContinuousOnInterval (fun t => lotteryValue v (a t) t - p t) L H := by
  choose K hK using fun b => (hS.2.1.2 b).exists_lipschitzOnWith one_ne_zero
    (convex_Icc _ _) isCompact_Icc
  obtain ⟨b, _, hb⟩ := Finset.univ.exists_max_image K Finset.univ_nonempty
  let U := fun t => lotteryValue v (a t) t - p t
  have diff (x y : ℝ) (hx : x ∈ typeSpace L H) (hy : y ∈ typeSpace L H) :
      U x - U y ≤ (K b : ℝ) * dist x y := by
    calc
      U x - U y ≤ lotteryValue v (a x) x - lotteryValue v (a x) y := by
        dsimp only [U]
        linarith only [hi y hy x hx]
      _ ≤ ∑ j, a x j * ((K b : ℝ) * dist x y) := by
        unfold lotteryValue
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← mul_sub]
        apply mul_le_mul_of_nonneg_left _ ((ha.2.2 x hx).1 j)
        calc
          _ ≤ dist (v j x) (v j y) := by rw [Real.dist_eq]; exact le_abs_self _
          _ ≤ (K j : ℝ) * dist x y := lipschitzOnWith_iff_dist_le_mul.mp (hK j) x hx y hy
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hb j (Finset.mem_univ _)) dist_nonneg
      _ = _ := by rw [← Finset.sum_mul, (ha.2.2 x hx).2, one_mul]
  have hLip : LipschitzOnWith (K b) U (Set.uIcc L H) := by
    rw [Set.uIcc_of_le hS.1.1.le]
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, abs_le]
    have h := diff y x hy hx
    rw [dist_comm] at h
    exact ⟨by linarith, diff x y hx hy⟩
  exact hLip.absolutelyContinuousOnInterval

private lemma envelope (hS : Standing L H f v) {a : ℝ → Bundle n → ℝ} {p : ℝ → ℝ}
    (ha : IsMechanism L H a p) (hi : IsIC L H v a p) :
    ∃ g : ℝ → ℝ, IntervalIntegrable g volume L H ∧
      (∫ t in L..H, g t) = lotteryValue v (a L) L - p L ∧
      ∀ᵐ t, t ∈ Set.uIoc L H → p t * f t + g t = lotteryVirtualValue L H f v (a t) t * f t := by
  let U := fun t => lotteryValue v (a t) t - p t
  let P := fun t => (cdf L f t - 1) * U t
  have hU : AbsolutelyContinuousOnInterval U L H := utilityAC hS ha hi
  have hfi : IntervalIntegrable f volume L H := hS.1.2.1.intervalIntegrable_of_Icc hS.1.1.le
  have hF : AbsolutelyContinuousOnInterval (cdf L f) L H :=
    hfi.absolutelyContinuousOnInterval_intervalIntegral (c := L) (by simp)
  have hOne : AbsolutelyContinuousOnInterval (fun _ => (1 : ℝ)) L H :=
    (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hP : AbsolutelyContinuousOnInterval P L H := (hF.sub hOne).mul hU
  refine ⟨deriv P, hP.intervalIntegrable_deriv, ?_, ?_⟩
  · have htop : cdf L f H = 1 := hS.1.2.2.2
    have hlow : cdf L f L = 0 := intervalIntegral.integral_same
    rw [hP.integral_deriv_eq_sub]
    simp [P, htop, hlow, U]
  filter_upwards [hU.ae_differentiableAt, hfi.ae_hasDerivAt_integral,
    (show ∀ᵐ x : ℝ, x ≠ H by rw [ae_iff]; simp)] with t hu hf ht hmem
  have hm := Set.uIoc_subset_uIcc hmem
  specialize hu hm
  have hdF : HasDerivAt (cdf L f) (f t) t := hf hm L (by simp)
  rw [Set.uIoc_of_le hS.1.1.le] at hmem
  have htT : t ∈ typeSpace L H := ⟨hmem.1.le, hmem.2⟩
  have hT : typeSpace L H ∈ 𝓝 t := Icc_mem_nhds hmem.1 (lt_of_le_of_ne hmem.2 ht)
  let D := fun b => derivWithin (v b) (typeSpace L H) t
  have hval : HasDerivAt (fun s => lotteryValue v (a t) s) (∑ b, a t b * D b) t := by
    exact HasDerivAt.fun_sum (A := fun b s => a t b * v b s) (fun b _ =>
      (((hS.2.1.2 b).differentiableOn one_ne_zero t htT).hasDerivWithinAt.hasDerivAt hT).const_mul (a t b))
  have hmin : IsLocalMin (fun s => U s - (lotteryValue v (a t) s - p t)) t := by
    filter_upwards [hT] with s hs
    dsimp only [U]
    linarith only [hi s hs t htT]
  have he := (hu.hasDerivAt.sub (hval.sub_const (p t))).deriv
  have hd : deriv U t = ∑ b, a t b * D b := by
    have hz := hmin.deriv_eq_zero
    exact sub_eq_zero.mp (he.symm.trans hz)
  have hp : deriv P t = f t * U t + (cdf L f t - 1) * deriv U t :=
    ((hdF.sub_const 1).mul hu.hasDerivAt).deriv
  rw [hp, hd]
  have hx : lotteryVirtualValue L H f v (a t) t = lotteryValue v (a t) t -
      (1 - cdf L f t) / f t * ∑ b, a t b * D b := by
    unfold lotteryVirtualValue lotteryValue virtualValue D
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hx]
  dsimp only [U]
  have hne := (hS.1.2.2.1 t htT).ne'
  field_simp; ring

private lemma weightedBound {a g : Bundle n → ℝ} {x : ℝ}
    (ha : a ∈ stdSimplex ℝ (Bundle n)) (h : ∀ b, g b ≤ x) :
    (∑ b, a b * g b) ≤ x := by
  calc
    _ ≤ ∑ b, a b * x := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h b) (ha.1 b)
    _ = _ := by rw [← Finset.sum_mul, ha.2, one_mul]

private lemma payInt (hS : Standing L H f v) {a : ℝ → Bundle n → ℝ} {p : ℝ → ℝ}
    (ha : IsMechanism L H a p) (hi : IsIC L H v a p) :
    IntervalIntegrable (fun t => p t * f t) volume L H := by
  let U := fun t => lotteryValue v (a t) t - p t
  have hU : ContinuousOn U (typeSpace L H) := by
    simpa only [Set.uIcc_of_le hS.1.1.le] using (utilityAC hS ha hi).continuousOn
  let B := fun t => ∑ b, |v b t|
  have hB : ContinuousOn B (typeSpace L H) := continuousOn_finsetSum _ fun b _ => (hS.2.1.2 b).continuousOn.abs
  have hpay : IntegrableOn p (typeSpace L H) := by
    refine ((hB.add hU.abs).integrableOn_Icc (μ := volume)).mono'
      ha.2.1.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hval : |lotteryValue v (a t) t| ≤ B t := by
      unfold lotteryValue
      apply le_trans (Finset.abs_sum_le_sum_abs _ _)
      simp only [abs_mul, abs_of_nonneg ((ha.2.2 t ht).1 _)]
      exact weightedBound ((ha.2.2 t ht)) (g := fun b => |v b t|)
        (fun b => Finset.single_le_sum (f := fun b => |v b t|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b))
    rw [Real.norm_eq_abs]
    calc
      _ = |lotteryValue v (a t) t - U t| := by simp [U]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add_left hval _)
  have hi' : IntervalIntegrable p volume L H :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS.1.1.le).mpr hpay
  exact hi'.mul_continuousOn (by rw [Set.uIcc_of_le hS.1.1.le]; exact hS.1.2.1)

private def Regular (L H : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) : Prop :=
  ∀ b c, (∃ t ∈ typeSpace L H, IsVirtualMaximizer L H f v b t) →
    (∃ t ∈ typeSpace L H, IsVirtualMaximizer L H f v c t) →
    SingleCrossingOn (fun t => virtualValue L H f v b t - virtualValue L H f v c t) (typeSpace L H) ∧
      MonotonicOn (fun t => v b t - v c t) (typeSpace L H)

private lemma vvTop (hS : Standing L H f v) (b : Bundle n) : virtualValue L H f v b H = v b H := by
  have htop : cdf L f H = 1 := hS.1.2.2.2
  simp [virtualValue, htop]

private lemma increasing (hS : Standing L H f v) (hr : Regular L H f v)
    {x y : ℝ} (hx : x ∈ typeSpace L H) (hy : y ∈ typeSpace L H) (hxy : x ≤ y)
    {b c : Bundle n} (hb : IsVirtualMaximizer L H f v b x) (hc : IsVirtualMaximizer L H f v c y)
    (htie : IsVirtualMaximizer L H f v b y → v b H - v b L ≤ v c H - v c L) :
    MonotoneOn (fun t => v c t - v b t) (typeSpace L H) := by
  obtain ⟨hsc, hv⟩ := hr c b ⟨y, hy, hc⟩ ⟨x, hx, hb⟩
  rcases hv with h | h
  · exact h
  have hl : L ∈ typeSpace L H := Set.left_mem_Icc.mpr hS.1.1.le
  have hh : H ∈ typeSpace L H := Set.right_mem_Icc.mpr hS.1.1.le
  by_cases he : v b H - v b L ≤ v c H - v c L
  · intro s hs t ht _
    have h1 := h hl hs hs.1
    have h2 := h ht hh ht.2
    dsimp only at h1 h2 ⊢
    linarith
  have hp : virtualValue L H f v b y < virtualValue L H f v c y := by
    by_contra! hn
    exact he (htie fun d => (hc d).trans hn)
  have hp' : v b H < v c H := by
    have hsign := Real.sign_of_pos (sub_pos.mpr hp)
    rcases hsc with hsc | hsc
    · have hle := hsc hy hh hy.2
      dsimp only at hle
      rw [hsign, vvTop hS, vvTop hS] at hle
      by_contra! hn
      linarith [signLe.mpr hn]
    · have hle := hsc hx hy hxy
      dsimp only at hle
      rw [hsign] at hle
      linarith [signLe.mpr (hb c)]
  have hd : derivWithin (v c - v b) (typeSpace L H) x ≤ 0 := h.derivWithin_nonpos
  rw [derivWithin_sub ((hS.2.1.2 c).differentiableOn one_ne_zero x hx)
    ((hS.2.1.2 b).differentiableOn one_ne_zero x hx)] at hd
  have hxH : x < H := lt_of_le_of_ne hx.2 (by
    intro e
    have hx' := hb c
    rw [e, vvTop hS, vvTop hS] at hx'
    exact not_lt.mpr hx' hp')
  have hde := mul_nonpos_of_nonneg_of_nonpos (tailPos hS.1 hx hxH).le hd
  have hbx := hb c
  unfold virtualValue at hbx
  have hval := h hx hh hx.2
  dsimp only at hval
  exfalso
  linarith

private lemma selector (hS : Standing L H f v) (hr : Regular L H f v)
    {M : Finset (Bundle n)} (hm : IsOptimalMenuUE L H f v M) :
    ∃ r : ℝ → Bundle n, (∀ t ∈ typeSpace L H, r t ∈ M ∧ IsVirtualMaximizer L H f v (r t) t) ∧
      (∀ x ∈ typeSpace L H, ∀ y ∈ typeSpace L H, x ≤ y →
        MonotoneOn (fun s => v (r y) s - v (r x) s) (typeSpace L H)) ∧
      ∀ b, MeasurableSet {t | t ∈ typeSpace L H ∧ r t = b} := by
  classical
  let T := typeSpace L H
  let rank := fun b => v b H - v b L
  have ex (t : ℝ) : ∃ b, t ∈ T → b ∈ M ∧ IsVirtualMaximizer L H f v b t ∧
      ∀ c ∈ M, IsVirtualMaximizer L H f v c t → rank c ≤ rank b := by
    by_cases ht : t ∈ T
    · let W := M.filter (fun b => IsVirtualMaximizer L H f v b t)
      obtain ⟨d, hd, hmax⟩ := hm t ht
      obtain ⟨b, hb, hbest⟩ := W.exists_max_image rank ⟨d, Finset.mem_filter.mpr ⟨hd, hmax⟩⟩
      obtain ⟨hbM, hmax'⟩ := Finset.mem_filter.mp hb
      exact ⟨b, fun _ => ⟨hbM, hmax', fun c hc hcm => hbest c (Finset.mem_filter.mpr ⟨hc, hcm⟩)⟩⟩
    exact ⟨∅, fun h => (ht h).elim⟩
  choose r hr' using ex
  have hm' (x : ℝ) (hx : x ∈ T) (y : ℝ) (hy : y ∈ T) (hxy : x ≤ y) :
      MonotoneOn (fun s => v (r y) s - v (r x) s) T :=
    increasing hS hr hx hy hxy (hr' x hx).2.1 (hr' y hy).2.1 ((hr' y hy).2.2 _ (hr' x hx).1)
  refine ⟨r, fun t ht => ⟨(hr' t ht).1, (hr' t ht).2.1⟩, hm', ?_⟩
  intro b
  apply Set.OrdConnected.measurableSet
  constructor
  rintro x ⟨hx, ex⟩ y ⟨hy, ey⟩ t ht
  have ht' : t ∈ T := ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
  refine ⟨ht', ?_⟩
  have h1 := hm' x hx t ht' ht.1
  have h2 := hm' t ht' y hy ht.2
  rw [ex] at h1
  rw [ey] at h2
  have eq : Set.EqOn (v (r t) - v b) (fun _ => v (r t) t - v b t) T := by
    intro u hu
    change v (r t) u - v b u = v (r t) t - v b t
    rcases le_total u t with h | h
    · have hp := h1 hu ht' h
      have hq := h2 hu ht' h
      dsimp only at hp hq
      linarith
    · have hp := h1 ht' hu h
      have hq := h2 ht' hu h
      dsimp only at hp hq
      linarith
  have vf (s : ℝ) (hs : s ∈ T) : virtualValue L H f v (r t) s - virtualValue L H f v b s =
      v (r t) t - v b t := by
    have hd := derivWithin_congr eq (eq hs)
    rw [derivWithin_sub ((hS.2.1.2 _).differentiableOn one_ne_zero s hs)
      ((hS.2.1.2 _).differentiableOn one_ne_zero s hs)] at hd
    simp [sub_eq_zero] at hd
    have hu := eq hs
    unfold virtualValue
    rw [show derivWithin (v (r t)) (typeSpace L H) s = derivWithin (v b) (typeSpace L H) s from hd]
    simpa [sub_sub_sub_cancel_right] using hu
  have hb := (hr' x hx).2.1
  rw [ex] at hb
  by_contra hn
  obtain ⟨s, hs, he⟩ := hS.2.2.1 _ _ hn
  apply he
  linarith only [vf s hs, vf x hx, vf t ht', hb (r t), (hr' t ht').2.1 b]

private lemma implement (hS : Standing L H f v) (hr : Regular L H f v)
    {M : Finset (Bundle n)} (hm : IsOptimalMenuUE L H f v M) :
    ∃ (a : ℝ → Bundle n → ℝ) (p : ℝ → ℝ),
      IsMechanism L H a p ∧ IsIC L H v a p ∧ IsIR L H v a p ∧
      lotteryValue v (a L) L - p L = 0 ∧
      ∀ t ∈ typeSpace L H, ∃ b ∈ M, a t = pointMass b ∧ IsVirtualMaximizer L H f v b t := by
  classical
  obtain ⟨r, hr', hmono, hmeas⟩ := selector hS hr hm
  let T := typeSpace L H
  let E := fun b => {t | t ∈ T ∧ r t = b}
  let D := fun b => derivWithin (v b) T
  have hD (b : Bundle n) : ContinuousOn (D b) T :=
    (hS.2.1.2 b).continuousOn_derivWithin (uniqueDiffOn_Icc hS.1.1) le_rfl
  let G := fun t => D (r t) t
  have hint : IntegrableOn G T := by
    have hsum : IntegrableOn (fun t => ∑ b, (E b).indicator (D b) t) T :=
      integrable_finsetSum _ (fun b _ => ((hD b).integrableOn_Icc (μ := volume)).indicator (hmeas b))
    apply hsum.congr_fun _ measurableSet_Icc
    intro t ht
    simp [G, E, Set.indicator, ht, eq_comm]
  let U := fun t => ∫ s in L..t, G s
  have hU : ContinuousOn U T := (intervalIntegral.continuousOn_primitive hint).congr
    (fun t ht => intervalIntegral.integral_of_le ht.1)
  have hdiff (x y : ℝ) (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≤ y) :
      v (r x) y - v (r x) x ≤ U y - U x ∧ U y - U x ≤ v (r y) y - v (r y) x := by
    have sub := Set.Icc_subset_Icc hx.1 hy.2
    have hi : IntervalIntegrable G volume x y := (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr
      (hint.mono_set sub)
    have hl : IntervalIntegrable G volume L x := (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
      (hint.mono_set (Set.Icc_subset_Icc le_rfl hx.2))
    have hd (b : Bundle n) : IntervalIntegrable (D b) volume x y :=
      ((hD b).mono sub).intervalIntegrable_of_Icc hxy
    have hFTC (b : Bundle n) : (∫ t in x..y, D b t) = v b y - v b x := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
        ((hS.2.1.2 b).continuousOn.mono sub) _ (hd b)
      intro t ht
      exact ((hS.2.1.2 b).differentiableOn one_ne_zero t (sub (Set.Ioo_subset_Icc_self ht))).hasDerivWithinAt.hasDerivAt
        (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) sub)
    have hbound (s : ℝ) (hs : s ∈ T) (t : ℝ) (ht : t ∈ T) (hst : s ≤ t) (u : ℝ) (hu : u ∈ T) :
        D (r s) u ≤ D (r t) u := by
      have h : 0 ≤ derivWithin (v (r t) - v (r s)) T u :=
        (hmono s hs t ht hst).derivWithin_nonneg
      rw [derivWithin_sub ((hS.2.1.2 _).differentiableOn one_ne_zero u hu)
        ((hS.2.1.2 _).differentiableOn one_ne_zero u hu)] at h
      exact sub_nonneg.mp h
    have hInt : U y - U x = ∫ s in x..y, G s := by
      unfold U
      rw [← intervalIntegral.integral_add_adjacent_intervals hl hi]; ring
    rw [hInt, ← hFTC, ← hFTC]
    exact ⟨intervalIntegral.integral_mono_on hxy (hd _) hi fun t ht => hbound x hx t (sub ht) ht.1 t (sub ht),
      intervalIntegral.integral_mono_on hxy hi (hd _) fun t ht => hbound t (sub ht) y hy ht.2 t (sub ht)⟩
  let a := fun t b => (E b).indicator (fun _ => (1 : ℝ)) t
  let p := fun t => ∑ b, (E b).indicator (fun s => v b s - U s) t
  have ha (t : ℝ) (ht : t ∈ T) : a t = pointMass (r t) := by
    funext b
    simp [a, E, Set.indicator, ht, pointMass, eq_comm]
  have hp (t : ℝ) (ht : t ∈ T) : p t = v (r t) t - U t := by
    simp [p, E, Set.indicator, ht, eq_comm]
  have hmec : IsMechanism L H a p := by
    refine ⟨measurable_pi_lambda _ (fun b => measurable_const.indicator (hmeas b)), ?_,
      fun t ht => (ha t ht).symm ▸ pm (r t)⟩
    apply Finset.measurable_fun_sum
    intro b _
    have hcont := ((hS.2.1.2 b).continuousOn.sub hU).mono
      (show E b ⊆ T from fun _ h => h.1)
    rw [← Set.piecewise_eq_indicator]
    exact hcont.measurable_piecewise continuous_zero.continuousOn (hmeas b)
  have he (t : ℝ) (ht : t ∈ T) (s : ℝ) : lotteryValue v (a t) s = v (r t) s := by
    rw [ha t ht]
    simp [lotteryValue, pointMass]
  have hic : IsIC L H v a p := by
    intro t ht s hs
    rw [he s hs, he t ht, hp t ht, hp s hs]
    rcases le_total s t with h | h
    · linarith only [(hdiff s t hs ht h).1]
    · linarith only [(hdiff t s ht hs h).2]
  have hl : L ∈ T := Set.left_mem_Icc.mpr hS.1.1.le
  have hzero : U L = 0 := intervalIntegral.integral_same
  have hbot : r L = ∅ := by
    by_contra hn
    have h := (hr' L hl).2 ∅
    rw [emptyZero hS.2.1 hl] at h
    exact not_lt.mpr h (hS.2.2.2 _ hn)
  refine ⟨a, p, hmec, hic, ?_, ?_, fun t ht => ⟨r t, (hr' t ht).1, ha t ht, (hr' t ht).2⟩⟩
  · intro t ht
    have h := hic t ht L hl
    rw [he L hl, hp L hl, hbot, hS.2.1.1 t ht, hS.2.1.1 L hl, hzero] at h
    simpa using h
  · rw [he L hl, hp L hl, hzero]; ring

private lemma revenueBound (hS : Standing L H f v) {a : ℝ → Bundle n → ℝ} {p : ℝ → ℝ}
    (ha : IsMechanism L H a p) (hi : IsIC L H v a p) (hir : IsIR L H v a p)
    {B : ℝ → ℝ} (hc : ContinuousOn B (typeSpace L H))
    (hB : ∀ t ∈ typeSpace L H, lotteryVirtualValue L H f v (a t) t ≤ B t) :
    revenue L H f p ≤ ∫ t in L..H, B t * f t := by
  obtain ⟨g, hg, he, heq⟩ := envelope hS ha hi
  have hp := payInt hS ha hi
  have hle : (∫ t in L..H, p t * f t + g t) ≤ ∫ t in L..H, B t * f t := by
    refine intervalIntegral.integral_mono_ae_restrict hS.1.1.le (hp.add hg)
      ((hc.mul hS.1.2.1).intervalIntegrable_of_Icc hS.1.1.le) ?_
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [heq, (show ∀ᵐ t : ℝ, t ≠ L by rw [ae_iff]; simp)] with t ht hn hmem
    change p t * f t + g t ≤ B t * f t
    rw [ht (by rw [Set.uIoc_of_le hS.1.1.le]; exact ⟨lt_of_le_of_ne hmem.1 hn.symm, hmem.2⟩)]
    exact mul_le_mul_of_nonneg_right (hB t hmem) (hS.1.2.2.1 t hmem).le
  rw [intervalIntegral.integral_add hp hg, he] at hle
  exact (le_add_of_nonneg_right (hir L (Set.left_mem_Icc.mpr hS.1.1.le))).trans hle

private noncomputable def best (L H : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ)
    (M : Finset (Bundle n)) (hne : M.Nonempty) (t : ℝ) :=
  M.sup' hne fun b => virtualValue L H f v b t

private lemma bestCont (hS : Standing L H f v) (M : Finset (Bundle n)) (hne : M.Nonempty) :
    ContinuousOn (best L H f v M hne) (typeSpace L H) :=
  ContinuousOn.finset_sup'_apply hne (fun b _ => contV hS b)

private lemma achieve (hS : Standing L H f v) (hr : Regular L H f v)
    {M : Finset (Bundle n)} (hm : IsOptimalMenuUE L H f v M) :
    ∃ (a : ℝ → Bundle n → ℝ) (p : ℝ → ℝ), IsOptimalMechanism L H f v a p ∧
      (∀ t ∈ typeSpace L H, ∃ b ∈ M, a t = pointMass b) ∧
      revenue L H f p = ∫ t in L..H, best L H f v Finset.univ Finset.univ_nonempty t * f t := by
  obtain ⟨a, p, ha, hi, hir, hzero, hmax⟩ := implement hS hr hm
  let B := best L H f v Finset.univ Finset.univ_nonempty
  obtain ⟨g, hg, he, heq⟩ := envelope hS ha hi
  have hrev : revenue L H f p = ∫ t in L..H, B t * f t := by
    have h : (∫ t in L..H, p t * f t + g t) = ∫ t in L..H, B t * f t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [heq] with t ht hmem
      rw [ht hmem]
      have ht' := Set.uIoc_subset_uIcc hmem
      rw [Set.uIcc_of_le hS.1.1.le] at ht'
      obtain ⟨b, _, hb, htop⟩ := hmax t ht'
      rw [hb, pmV]
      have he' : virtualValue L H f v b t = B t := le_antisymm
        (Finset.le_sup' (fun i => virtualValue L H f v i t) (Finset.mem_univ b))
        ((Finset.sup'_le_iff _ _).mpr fun i _ => htop i)
      rw [he']
    rw [intervalIntegral.integral_add (payInt hS ha hi) hg, he, hzero, add_zero] at h
    exact h
  refine ⟨a, p, ⟨⟨ha, hi, hir⟩, ?_⟩, ?_, hrev⟩
  · intro a' p' ha' hi' hir'
    rw [hrev]
    apply revenueBound hS ha' hi' hir' (bestCont hS _ _)
    intro t ht
    exact weightedBound (ha'.2.2 t ht) (g := fun b => virtualValue L H f v b t)
      (fun b => Finset.le_sup' (fun i => virtualValue L H f v i t) (Finset.mem_univ b))
  · intro t ht
    obtain ⟨b, hb, h, _⟩ := hmax t ht
    exact ⟨b, hb, h⟩

private lemma menuIff (hS : Standing L H f v) (hr : Regular L H f v)
    (M : Finset (Bundle n)) : IsOptimalMenuMP L H f v M ↔ IsOptimalMenuUE L H f v M := by
  constructor
  · rintro ⟨a, p, ⟨⟨ha, hi, hir⟩, hopt⟩, hmenu⟩
    have hu : IsOptimalMenuUE L H f v Finset.univ := by
      intro t _
      obtain ⟨b, hb, hmax⟩ := Finset.univ.exists_max_image
        (fun b => virtualValue L H f v b t) Finset.univ_nonempty
      exact ⟨b, hb, fun i => hmax i (Finset.mem_univ _)⟩
    obtain ⟨a', p', ⟨⟨ha', hi', hir'⟩, _⟩, _, hrev⟩ := achieve hS hr hu
    have hle := hopt a' p' ha' hi' hir'
    rw [hrev] at hle
    obtain ⟨d, hd, _⟩ := hmenu L (Set.left_mem_Icc.mpr hS.1.1.le)
    have hne : M.Nonempty := ⟨d, hd⟩
    have hb := revenueBound hS ha hi hir (bestCont hS M hne) (fun t ht => by
      obtain ⟨b, hbm, he⟩ := hmenu t ht
      rw [he, pmV]
      exact Finset.le_sup' (fun i => virtualValue L H f v i t) hbm)
    intro t ht
    by_contra! hn
    apply not_lt.mpr (hle.trans hb)
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hS.1.1
      ((bestCont hS M hne).mul hS.1.2.1) ((bestCont hS _ _).mul hS.1.2.1) ?_ ?_
    · intro x hx
      apply mul_le_mul_of_nonneg_right _ (hS.1.2.2.1 x ⟨hx.1.le, hx.2⟩).le
      exact (Finset.sup'_le_iff _ _).mpr fun i _ =>
        Finset.le_sup' (fun j => virtualValue L H f v j x) (Finset.mem_univ i)
    · obtain ⟨b, hm, hmax⟩ := M.exists_max_image (fun i => virtualValue L H f v i t) hne
      have hnot := hn b hm
      unfold IsVirtualMaximizer at hnot
      push Not at hnot
      obtain ⟨i, hlt⟩ := hnot
      refine ⟨t, ht, mul_lt_mul_of_pos_right ?_ (hS.1.2.2.1 _ ht)⟩
      exact ((Finset.sup'_le_iff _ _).mpr hmax).trans_lt
        (hlt.trans_le (Finset.le_sup' (fun j => virtualValue L H f v j t) (Finset.mem_univ i)))
  · intro hm
    obtain ⟨a, p, hopt, ha, _⟩ := achieve hS hr hm
    exact ⟨a, p, hopt, ha⟩

private lemma minimalIff (hS : Standing L H f v) (hr : Regular L H f v)
    (M : Finset (Bundle n)) : IsMinimalOptimalMenuMP L H f v M ↔ IsMinimalOptimalMenuUE L H f v M := by
  simp only [IsMinimalOptimalMenuMP, IsMinimalOptimalMenuUE, menuIff hS hr]

private lemma univUE (L H : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) :
    IsOptimalMenuUE L H f v Finset.univ := by
  intro t _
  obtain ⟨b, hb, hs⟩ := Finset.univ.exists_max_image
    (fun i => virtualValue L H f v i t) Finset.univ_nonempty
  exact ⟨b, hb, fun i => hs i (Finset.mem_univ _)⟩

private lemma existsUE (L H : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) :
    ∃ M, IsMinimalOptimalMenuUE L H f v M := by
  classical
  let S := Finset.univ.filter fun M => IsOptimalMenuUE L H f v M
  have hne : S.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, univUE L H f v⟩⟩
  obtain ⟨M, hm, hmin⟩ := S.exists_min_image Finset.card hne
  exact ⟨M, (Finset.mem_filter.mp hm).2, fun N hN hn =>
    not_lt.mpr (hmin N (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)) (Finset.card_lt_card hN)⟩

private lemma strictIn {M : Finset (Bundle n)} (hm : IsOptimalMenuUE L H f v M)
    {b : Bundle n} (h : StrictBestResponse L H f v b) : b ∈ M := by
  obtain ⟨t, ht, he⟩ := h
  obtain ⟨c, hc, htop⟩ := hm t ht
  by_cases he' : c = b
  · rwa [← he']
  exact (not_lt.mpr (htop b) (he c he')).elim

private lemma emptyStrict (hS : Standing L H f v) : StrictBestResponse L H f v ∅ := by
  have hl : L ∈ typeSpace L H := Set.left_mem_Icc.mpr hS.1.1.le
  refine ⟨L, hl, fun b hb => ?_⟩
  rw [emptyZero hS.2.1 hl]
  exact hS.2.2.2 b hb

private lemma mixV (a d : Bundle n → ℝ) (p q t : ℝ) :
    lotteryVirtualValue L H f v (p • a + q • d) t =
      p * lotteryVirtualValue L H f v a t + q * lotteryVirtualValue L H f v d t := by
  simp [lotteryVirtualValue, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

private lemma addV (hS : Standing L H f v) (hadd : IsAdditive L H v)
    (b : Bundle n) {t : ℝ} (ht : t ∈ typeSpace L H) :
    virtualValue L H f v b t = ∑ j ∈ b, virtualValue L H f v {j} t := by
  have hd : HasDerivWithinAt (v b) (∑ j ∈ b, derivWithin (v {j}) (typeSpace L H) t)
      (typeSpace L H) t := by
    exact (HasDerivWithinAt.fun_sum (u := b) (A := fun j => v {j})
      (fun j _ => ((hS.2.1.2 {j}).differentiableOn one_ne_zero t ht).hasDerivWithinAt)).congr_of_mem
        (hadd b) ht
  unfold virtualValue
  rw [hd.derivWithin (uniqueDiffOn_Icc hS.1.1 t ht), hadd b t ht,
    Finset.sum_sub_distrib, Finset.mul_sum]

private lemma weightedOrder (hS : Standing L H f v) (hA : Assumption2 L H f v)
    (i j : Fin n) (hi : 0 < v {i} H) (hj : 0 < v {j} H)
    (hr : virtualValue L H f v {i} H / virtualValue L H f v {i} L <
          virtualValue L H f v {j} H / virtualValue L H f v {j} L)
    {t : ℝ} (ht : t ∈ typeSpace L H) (hn : 0 ≤ virtualValue L H f v {j} t) :
    0 < virtualValue L H f v {i} t := by
  let F := virtualValue L H f v
  have h1 : F {i} L < 0 := hS.2.2.2 _ (Finset.singleton_ne_empty i)
  have h2 : F {j} L < 0 := hS.2.2.2 _ (Finset.singleton_ne_empty j)
  have h3 : 0 < F {i} H := by unfold F; rwa [vvTop hS]
  have h4 : 0 < F {j} H := by unfold F; rwa [vvTop hS]
  have hc : F {j} H / F {i} H < -F {j} L / -F {i} L := by
    rw [div_lt_div_iff₀ h3 (neg_pos.mpr h1)]
    change F {i} H / F {i} L < F {j} H / F {j} L at hr
    rw [← neg_div_neg_eq (F {i} H) (F {i} L), ← neg_div_neg_eq (F {j} H) (F {j} L)] at hr
    have hh := (div_lt_div_iff₀ (neg_pos.mpr h1) (neg_pos.mpr h2)).mp hr
    linarith
  obtain ⟨p, hp, hp'⟩ := exists_between hc
  have hp0 := (div_pos h4 h3).trans hp
  have hs : 0 < p + 1 := by positivity
  have hsum : p / (p + 1) + 1 / (p + 1) = 1 := by field_simp
  have hsc := hA _ (convex_stdSimplex ℝ _ (pm {i}) (pm ∅) (by positivity) (by positivity) hsum)
    _ (convex_stdSimplex ℝ _ (pm ∅) (pm {j}) (by positivity) (by positivity) hsum)
  simp only [mixV, pmV] at hsc
  let G := fun s => p / (p + 1) * F {i} s + 1 / (p + 1) * F ∅ s -
    (p / (p + 1) * F ∅ s + 1 / (p + 1) * F {j} s)
  change SingleCrossingOn G _ at hsc
  have eq (s : ℝ) (hx : s ∈ typeSpace L H) : G s = (p * F {i} s - F {j} s) / (p + 1) := by
    unfold G F
    rw [emptyZero hS.2.1 hx]
    ring
  have hl : L ∈ typeSpace L H := Set.left_mem_Icc.mpr hS.1.1.le
  have hh : H ∈ typeSpace L H := Set.right_mem_Icc.mpr hS.1.1.le
  have hgl : 0 < G L := by
    rw [eq L hl]
    exact div_pos (by linarith [(lt_div_iff₀ (neg_pos.mpr h1)).mp hp']) hs
  have hgh : 0 < G H := by
    rw [eq H hh]
    exact div_pos (sub_pos.mpr ((div_lt_iff₀ h3).mp hp)) hs
  have ht' : 1 ≤ Real.sign (G t) := by
    rcases hsc with h | h
    · exact (Real.sign_of_pos hgl).ge.trans (h hl ht ht.1)
    · exact (Real.sign_of_pos hgh).ge.trans (h ht hh ht.2)
  change 0 ≤ F {j} t at hn
  change 0 < F {i} t
  by_contra! hnot
  have hgt : G t ≤ 0 := by
    rw [eq t ht]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
      ((mul_nonpos_of_nonneg_of_nonpos hp0.le hnot).trans hn)) hs.le
  have hle := signMono hgt
  rw [Real.sign_zero] at hle
  linarith

private lemma addMax (hS : Standing L H f v) (hadd : IsAdditive L H v) {t : ℝ}
    (ht : t ∈ typeSpace L H) {b : Bundle n}
    (hp : ∀ i ∈ b, 0 < virtualValue L H f v {i} t)
    (hn : ∀ i ∉ b, virtualValue L H f v {i} t ≤ 0) :
    IsVirtualMaximizer L H f v b t ∧
      ((∀ i ∉ b, virtualValue L H f v {i} t < 0) → StrictBestResponse L H f v b) := by
  let g := fun (c : Bundle n) i => if i ∈ c then virtualValue L H f v {i} t else 0
  have he (c : Bundle n) : virtualValue L H f v c t = ∑ i, g c i := by
    rw [addV hS hadd _ ht]
    simp [g, ← Finset.sum_filter]
  have hle (c : Bundle n) (i : Fin n) : g c i ≤ g b i := by
    unfold g
    split_ifs with h h' h'
    · exact le_rfl
    · exact hn _ h'
    · exact (hp _ h').le
    · exact le_rfl
  constructor
  · intro c
    rw [he, he]
    exact Finset.sum_le_sum fun i _ => hle c i
  · intro hneg
    refine ⟨t, ht, fun c hc => ?_⟩
    rw [he, he]
    apply Finset.sum_lt_sum (fun i _ => hle c i)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (show (fun i => i ∈ c) ≠ (fun i => i ∈ b) from by
      intro h
      exact hc (Finset.ext fun j => Iff.of_eq (congrFun h j)))
    refine ⟨i, Finset.mem_univ _, ?_⟩
    by_cases hc' : i ∈ c
    · have hb' : i ∉ b := fun h => hi (propext (iff_of_true hc' h))
      simpa only [g, if_pos hc', if_neg hb'] using hneg i hb'
    · have hb' : i ∈ b := Classical.byContradiction fun h => hi (propext (iff_of_false hc' h))
      simpa only [g, if_neg hc', if_pos hb'] using hp i hb'

theorem solution {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v) (hA1 : Assumption1 tlo thi f v) (hA2 : Assumption2 tlo thi f v)
    (hadd : IsAdditive tlo thi v) (hpos : ∀ j : Fin n, 0 < v {j} thi)
    (σ : Fin n ≃ Fin n)
    (hσ : StrictMono fun k : Fin n => virtualValue tlo thi f v {σ k} thi / virtualValue tlo thi f v {σ k} tlo) :
    (∃ M : Finset (Bundle n), IsMinimalOptimalMenuMP tlo thi f v M) ∧
      ∀ M : Finset (Bundle n), IsMinimalOptimalMenuMP tlo thi f v M →
        IsNestedMenu M ∧
          M = (Finset.range (n + 1)).image
            (fun k => Finset.univ.filter fun j : Fin n => ((σ.symm j : Fin n) : ℕ) < k) := by
  let P := fun k : ℕ => Finset.univ.filter fun j : Fin n => (σ.symm j).val < k
  let N := (Finset.range (n + 1)).image P
  let F := fun (i : Fin n) t => virtualValue tlo thi f v {σ i} t
  let T := typeSpace tlo thi
  have hin (k : ℕ) (i : Fin n) : σ i ∈ P k ↔ i.val < k := by simp [P]
  have order (i j : Fin n) (hij : i < j) (t : ℝ) (ht : t ∈ T) (h : 0 ≤ F j t) : 0 < F i t :=
    weightedOrder hS hA2 (σ i) (σ j) (hpos _) (hpos _) (hσ hij) ht h
  have hmax (k : ℕ) (t : ℝ) (ht : t ∈ T) (hp : ∀ i : Fin n, i.val < k → 0 < F i t)
      (hn : ∀ i : Fin n, k ≤ i.val → F i t ≤ 0) : IsVirtualMaximizer tlo thi f v (P k) t := by
    apply (addMax hS hadd ht (b := P k) ?_ ?_).1
    · intro j hj
      obtain ⟨i, rfl⟩ := σ.surjective j
      exact hp i ((hin _ _).mp hj)
    · intro j hj
      obtain ⟨i, rfl⟩ := σ.surjective j
      exact hn i (le_of_not_gt (mt (hin _ _).mpr hj))
  have hcov : IsOptimalMenuUE tlo thi f v N := by
    intro t ht
    let S := Finset.univ.filter fun i : Fin n => F i t ≤ 0
    by_cases h : S.Nonempty
    · let i := S.min' h
      have hi := (Finset.mem_filter.mp (S.min'_mem h)).2
      refine ⟨P i.val, Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (by omega), rfl⟩,
        hmax _ _ ht ?_ ?_⟩
      · intro j hj
        by_contra! hn
        have hle : i ≤ j := S.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
        exact not_lt.mpr hle hj
      · intro j hj
        rcases (show i ≤ j from hj).eq_or_lt with rfl | hlt
        · exact hi
        exact le_of_not_gt fun hn => not_lt.mpr hi (order i j hlt t ht hn.le)
    refine ⟨P n, Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩,
      hmax _ _ ht ?_ (fun i hi => (not_lt.mpr hi i.isLt).elim)⟩
    intro i _
    exact lt_of_not_ge fun hi => h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hforce : ∀ b ∈ N, StrictBestResponse tlo thi f v b := by
    intro b hb
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb
    have hkn := Finset.mem_range.mp hk
    by_cases hk0 : k = 0
    · simpa [P, hk0] using emptyStrict hS
    obtain ⟨t, ht, hp, hn⟩ : ∃ t ∈ T, (∀ i : Fin n, i.val < k → 0 < F i t) ∧
        (∀ i : Fin n, k ≤ i.val → F i t < 0) := by
      by_cases he : k = n
      · refine ⟨thi, Set.right_mem_Icc.mpr hS.1.1.le, fun i _ => ?_, fun i hi => by omega⟩
        unfold F; rw [vvTop hS]; exact hpos _
      let i : Fin n := ⟨k - 1, by omega⟩
      let j : Fin n := ⟨k, by omega⟩
      have hij : i < j := by show k - 1 < k; omega
      have hc : ContinuousOn (fun t => F i t + F j t) T := (contV hS _).add (contV hS _)
      have hl : F i tlo + F j tlo ≤ 0 := add_nonpos (hS.2.2.2 _ (Finset.singleton_ne_empty _)).le
        (hS.2.2.2 _ (Finset.singleton_ne_empty _)).le
      have hh : 0 ≤ F i thi + F j thi := by
        unfold F; rw [vvTop hS, vvTop hS]; exact (add_pos (hpos _) (hpos _)).le
      obtain ⟨t, ht, heq⟩ := intermediate_value_Icc hS.1.1.le hc (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hl, hh⟩)
      change F i t + F j t = 0 at heq
      have hneg : F j t < 0 := by
        by_contra! hn
        linarith [order i j hij t ht hn]
      have hpos' : 0 < F i t := by linarith
      refine ⟨t, ht, ?_, ?_⟩
      · intro l h
        rcases (show l ≤ i from by show l.val ≤ k-1; omega).eq_or_lt with h | h
        · rwa [h]
        exact order l i h t ht hpos'.le
      · intro l h
        rcases (show j ≤ l from h).eq_or_lt with h | h
        · rwa [← h]
        exact lt_of_not_ge fun hn => not_lt.mpr hneg.le (order j l h t ht hn)
    have hpos'' : ∀ j ∈ P k, 0 < virtualValue tlo thi f v {j} t := by
      intro j hj
      obtain ⟨i, rfl⟩ := σ.surjective j
      exact hp i ((hin _ _).mp hj)
    have hn' : ∀ j ∉ P k, virtualValue tlo thi f v {j} t < 0 := by
      intro j hj
      obtain ⟨i, rfl⟩ := σ.surjective j
      exact hn i (le_of_not_gt (mt (hin _ _).mpr hj))
    exact (addMax hS hadd ht hpos'' (fun j hj => (hn' j hj).le)).2 hn'
  have hsub {M : Finset (Bundle n)} (hu : IsOptimalMenuUE tlo thi f v M) : N ⊆ M :=
    fun b hb => strictIn hu (hforce b hb)
  have hmin : IsMinimalOptimalMenuUE tlo thi f v N := ⟨hcov, fun M hm hu => hm.2 (hsub hu)⟩
  have hr : Regular tlo thi f v := fun b c _ _ => hA1 b c
  refine ⟨⟨N, (minimalIff hS hr _).mpr hmin⟩, ?_⟩
  intro M hm
  have hu := (minimalIff hS hr _).mp hm
  have he : M = N := Finset.Subset.antisymm (by
    by_contra hn
    exact hu.2 N ⟨hsub hu.1, hn⟩ hcov) (hsub hu.1)
  refine ⟨?_, he⟩
  rw [he]
  intro b hb c hc _
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
  have hP : Monotone P := fun _ _ h _ hb => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.trans_le h⟩
  exact (le_total i j).imp (fun h => hP h) (fun h => hP h)
