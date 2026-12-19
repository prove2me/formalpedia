-- Prove2me | solution 1 for PersuasionStopping.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:18:50.025161+00:00
-- url     : https://prove2.me/submissions/83756c5d-64f8-4864-b782-c8950a902256

import Mathlib
import Definitions.hex_f6.hex_37.Def_PersuasionStopping_CentralBank

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

open PersuasionStopping

open PersuasionStopping.CentralBank

noncomputable section

variable {d : ℝ → ℝ} {r ε A B T : ℝ}

private lemma dcont (hd : IsRegularDensity d) : Continuous (densExt d) := by
  exact hd.1.comp_continuous (f := fun m : ℝ => max 0 (min m 1)) (by fun_prop)
    (fun _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩)

private lemma dpos (hd : IsRegularDensity d) (x : ℝ) : 0 < densExt d x :=
  hd.2.1 _ ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private lemma deq (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : densExt d x = d x := by
  simp only [densExt, min_eq_left hx.2, max_eq_right hx.1]

private lemma cderiv {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) : HasDerivAt (cdfOf g) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

private lemma smooth (hd : IsRegularDensity d) : ContDiff ℝ 1 (cdfOf (densExt d)) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (cderiv (dcont hd) x).differentiableAt, ?_⟩
  rw [show deriv (cdfOf (densExt d)) = densExt d by funext x; exact (cderiv (dcont hd) x).deriv]
  exact dcont hd

private lemma chart (hd : IsRegularDensity d) (A : ℝ) :
    ∃ g : ℝ → ℝ, g (cdfOf (densExt d) A) = A ∧ ContDiffAt ℝ 1 g (cdfOf (densExt d) A) ∧
    ∀ᶠ u in 𝓝 (cdfOf (densExt d) A), cdfOf (densExt d) (g u) = u ∧
      HasDerivAt g (densExt d (g u))⁻¹ u := by
  let F := cdfOf (densExt d)
  have cf : ContDiffAt ℝ 1 F A := (smooth hd).contDiffAt
  have hf : HasDerivAt F (densExt d A) A := cderiv (dcont hd) A
  have df := hf.hasFDerivAt_equiv (dpos hd A).ne'
  let e := cf.toOpenPartialHomeomorph F df one_ne_zero
  have he : A ∈ e.source := cf.mem_toOpenPartialHomeomorph_source df one_ne_zero
  have ht : F A ∈ e.target := e.map_source he
  refine ⟨e.symm, e.left_inv he, e.contDiffAt_symm_deriv (dpos hd _).ne' ht
    (cderiv (dcont hd) _) (smooth hd).contDiffAt, ?_⟩
  filter_upwards [e.open_target.mem_nhds ht] with u hu
  exact ⟨e.right_inv hu, e.hasDerivAt_symm hu (dpos hd _).ne' (cderiv (dcont hd) _)⟩

private lemma local_flow (hd : IsRegularDensity d) (r T : ℝ) (ha : A < 0.5) (B : ℝ) :
    ∃ a b : ℝ → ℝ, a T = A ∧ b T = B ∧ ∀ᶠ t in 𝓝 T,
      HasDerivAt a (x8 d r (a t) (b t)) t ∧ HasDerivAt b (y8 r (a t) (b t)) t := by
  obtain ⟨g, hgo, cg, hg⟩ := chart hd A
  let F := cdfOf (densExt d)
  let z := (F A, B)
  let v := fun p : ℝ × ℝ => ((p.1 + 1 - F p.2) / (0.5 - g p.1) * r * p.2, y8 r (g p.1) p.2)
  have hne : 0.5 - g z.1 ≠ 0 := by
    change 0.5 - g (cdfOf (densExt d) A) ≠ 0
    rw [hgo]
    exact (sub_pos.mpr ha).ne'
  have cv : ContDiffAt ℝ 1 v z := by
    have cg' : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => g p.1) z := cg.comp z contDiffAt_fst
    have cf : ContDiff ℝ 1 F := smooth hd
    unfold v y8
    fun_prop (disch := exact hne)
  obtain ⟨u, hu, δ, hδ, hu'⟩ := cv.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ T
  have hdu : ∀ᶠ t in 𝓝 T, HasDerivAt u (v (u t)) t :=
    mem_of_superset (Ioo_mem_nhds (sub_lt_self T hδ) (lt_add_of_pos_right T hδ)) (fun t => hu' t)
  have hu₁ : Tendsto (fun t => (u t).1) (𝓝 T) (𝓝 (F A)) := by
    have hc := hdu.self_of_nhds.continuousAt.fst
    rw [ContinuousAt, hu] at hc
    exact hc
  refine ⟨fun t => g (u t).1, fun t => (u t).2, by dsimp; rw [hu]; exact hgo,
    by dsimp; rw [hu], ?_⟩
  filter_upwards [hdu, hu₁.eventually hg] with t ht hgt
  have h₁ : HasDerivAt (fun s => (u s).1) (v (u t)).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t ht
  have h₂ : HasDerivAt (fun s => (u s).2) (v (u t)).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t ht
  refine ⟨?_, h₂⟩
  have hval : x8 d r (g (u t).1) (u t).2 = (densExt d (g (u t).1))⁻¹ * (v (u t)).1 := by
    simp only [x8, v, F, hgt.1, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hval]
  exact hgt.2.comp t h₁

private def stitch (T : ℝ) (f g : ℝ → ℝ) (t : ℝ) := if t < T then f t else g t

private lemma stitch_left {f g : ℝ → ℝ} {t x : ℝ} (ht : t < T)
    (hf : HasDerivWithinAt f x (Ici 0) t) : HasDerivWithinAt (stitch T f g) x (Ici 0) t := by
  refine hf.congr_of_eventuallyEq ?_ (if_pos ht)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with y hy using if_pos hy

private lemma stitch_right {f g v : ℝ → ℝ} {t x : ℝ} (hT : 0 < T) (ht : T ≤ t)
    (hf : ∀ s ∈ Ico 0 T, HasDerivWithinAt f (v s) (Ici 0) s)
    (hl : Tendsto f (𝓝[<] T) (𝓝 (g T))) (hv : Tendsto v (𝓝[<] T) (𝓝 (deriv g T)))
    (hg : HasDerivAt g x t) : HasDerivAt (stitch T f g) x t := by
  rcases ht.eq_or_lt with rfl | ht
  · have hd : ∀ s ∈ Ioo 0 T, HasDerivAt (stitch T f g) (v s) s :=
      fun s hs => (stitch_left hs.2 (hf s ⟨hs.1.le, hs.2⟩)).hasDerivAt (Ici_mem_nhds hs.1)
    have hc : ContinuousWithinAt (stitch T f g) (Ioo 0 T) T := by
      unfold ContinuousWithinAt
      rw [show stitch T f g T = g T from if_neg (lt_irrefl _)]
      apply (hl.mono_left (nhdsWithin_mono _ Ioo_subset_Iio_self)).congr'
      filter_upwards [self_mem_nhdsWithin] with y hy using (if_pos hy.2).symm
    have hlim : Tendsto (fun y => deriv (stitch T f g) y) (𝓝[<] T) (𝓝 x) := by
      rw [hg.deriv] at hv
      apply hv.congr'
      filter_upwards [Ioo_mem_nhdsLT hT] with y hy using (hd y hy).deriv.symm
    have hl' := hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) hc (Ioo_mem_nhdsLT hT) hlim
    have hr' : HasDerivWithinAt (stitch T f g) x (Ici T) T :=
      hg.hasDerivWithinAt.congr_of_mem (fun y hy => if_neg (not_lt.mpr hy)) (mem_Ici.mpr le_rfl)
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt] at hl' hr'
    have hu := hl'.union hr'
    rw [Iic_union_Ici, hasFDerivWithinAt_univ] at hu
    exact hu
  · apply hg.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with y hy using if_neg (not_lt.mpr (le_of_lt hy))

private lemma boundary {a b : ℝ → ℝ} (hd : IsRegularDensity d)
    (hsol : IsMaxSol8 d r ε a b T)
    (ha : Tendsto a (𝓝[<] T) (𝓝 A)) (hb : Tendsto b (𝓝[<] T) (𝓝 B))
    (hA : -ε < A) (hB : B < 1 + ε) (hB' : 0.5 < B) : 0.5 ≤ A := by
  by_contra! hA'
  obtain ⟨c, e, hc, he, hder⟩ := local_flow hd r T hA' B
  subst A B
  have h0 := hder.self_of_nhds
  have hp : ∀ᶠ t in 𝓝 T, (-ε < c t ∧ c t < 0.5 ∧ 0.5 < e t ∧ e t < 1 + ε) ∧
      HasDerivAt c (x8 d r (c t) (e t)) t ∧ HasDerivAt e (y8 r (c t) (e t)) t := by
    filter_upwards [hder, h0.1.continuousAt (Ioo_mem_nhds hA hA'),
      h0.2.continuousAt (Ioo_mem_nhds hB' hB)] with t ht hct het
    exact ⟨⟨hct.1, hct.2, het.1, het.2⟩, ht⟩
  obtain ⟨T', hT', hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp (mem_nhdsWithin_of_mem_nhds hp)
  have hx : Tendsto (fun t => x8 d r (a t) (b t)) (𝓝[<] T) (𝓝 (deriv c T)) := by
    rw [h0.1.deriv]
    have cf := (smooth hd).continuous
    have hn := (mul_pos (dpos hd (c T)) (sub_pos.mpr hA')).ne'
    exact ((((cf.continuousAt.tendsto.comp ha).add_const 1 |>.sub
      (cf.continuousAt.tendsto.comp hb)).div
      (((dcont hd).continuousAt.tendsto.comp ha).mul (ha.const_sub 0.5)) hn).mul_const r).mul hb
  have hy : Tendsto (fun t => y8 r (a t) (b t)) (𝓝[<] T) (𝓝 (deriv e T)) := by
    rw [h0.2.deriv]
    exact ((((hb.sub ha).div (ha.const_sub 0.5) (sub_pos.mpr hA').ne').neg).mul_const r).mul hb
  obtain ⟨hT, ⟨ha0, hb0, h⟩, hmax⟩ := hsol
  apply hmax T' hT' (stitch T a c) (stitch T b e) (fun _ ht => ⟨if_pos ht.2, if_pos ht.2⟩)
  refine ⟨by simp [stitch, hT, ha0], by simp [stitch, hT, hb0], ?_⟩
  intro t ht
  by_cases hlt : t < T
  · obtain ⟨hv, hu, hw⟩ := h t ⟨ht.1, hlt⟩
    rw [show stitch T a c t = a t from if_pos hlt, show stitch T b e t = b t from if_pos hlt]
    exact ⟨hv, stitch_left hlt hu, stitch_left hlt hw⟩
  · have ht' := not_lt.mp hlt
    obtain ⟨hv, hu, hw⟩ := hsub (show t ∈ Ico T T' from ⟨ht', ht.2⟩)
    rw [show stitch T a c t = c t from if_neg hlt, show stitch T b e t = e t from if_neg hlt]
    exact ⟨hv, (stitch_right hT ht' (fun s hs => (h s hs).2.1) ha hx hu).hasDerivWithinAt,
      (stitch_right hT ht' (fun s hs => (h s hs).2.2) hb hy hw).hasDerivWithinAt⟩

private def moment (d : ℝ → ℝ) (a b : ℝ) :=
  b * cdfOf (densExt d) a - cdfOf (fun x => x * densExt d x) a

private lemma moment_prior (hd : IsRegularDensity d) (m : ℝ) :
    (∫ x in Iio (0.5 : ℝ), (m - x) ∂(priorOf d)) = moment d 0.5 m := by
  have he : (fun x => ENNReal.ofReal (d x)) =ᵐ[volume.restrict (Icc 0 1)]
      fun x => ENNReal.ofReal (densExt d x) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [deq x hx]
  have hi : Iio (0.5 : ℝ) ∩ Icc 0 1 = Ico 0 0.5 := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor
    · exact fun h => ⟨h.2.1, h.1⟩
    · exact fun h => ⟨h.2, h.1, h.2.le.trans (by norm_num)⟩
  have hc := dcont hd
  unfold priorOf
  rw [withDensity_congr_ae he,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (hc.measurable.ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, hi, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 0.5 by norm_num)]
  unfold moment cdfOf
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (f := fun x => m * densExt d x) (g := fun x => x * densExt d x)
      ((continuous_const.mul hc).intervalIntegrable _ _) ((continuous_id.mul hc).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [ENNReal.toReal_ofReal (dpos hd x).le, smul_eq_mul]
  ring

private lemma moment_pos_side (hd : IsRegularDensity d) (hB : 0.5 < B) :
    StrictMonoOn (fun a => moment d a B) (Iio 0.5) := by
  have h (x : ℝ) : HasDerivAt (fun a => moment d a B) ((B - x) * densExt d x) x := by
    rw [sub_mul]
    exact ((cderiv (dcont hd) x).const_mul B).sub
      (cderiv (continuous_id.mul (dcont hd)) x)
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Iio _) (fun x _ => (h x).continuousAt.continuousWithinAt)
    (fun x _ => (h x).hasDerivWithinAt) ?_
  intro x hx
  have hlt : x ∈ Iio (0.5 : ℝ) := interior_subset hx
  exact mul_pos (sub_pos.mpr (lt_trans hlt hB)) (dpos hd x)

private lemma moment_deriv (hd : IsRegularDensity d) {a b : ℝ → ℝ} {t : ℝ} (ha : a t < 0.5)
    (hu : HasDerivWithinAt a (x8 d r (a t) (b t)) (Ici 0) t)
    (hv : HasDerivWithinAt b (y8 r (a t) (b t)) (Ici 0) t) :
    HasDerivWithinAt (fun s => moment d (a s) (b s))
      (y8 r (a t) (b t) * (cdfOf (densExt d) (b t) - 1)) (Ici 0) t := by
  have h₁ := (cderiv (dcont hd) (a t)).comp_hasDerivWithinAt t hu
  have h₂ := (cderiv (continuous_id.mul (dcont hd)) (a t)).comp_hasDerivWithinAt t hu
  refine ((hv.mul h₁).sub h₂).congr_deriv ?_
  have hn := (dpos hd (a t)).ne'
  have hn' := (sub_pos.mpr ha).ne'
  simp only [Pi.mul_apply, id_eq, Function.comp_apply, x8, y8]
  field_simp
  ring

private lemma increasing {f v : ℝ → ℝ}
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (v t) (Ici 0) t)
    (hp : ∀ t ∈ Ico 0 T, 0 ≤ v t) : MonotoneOn f (Ico 0 T) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico _ _)
    (fun t ht => (hd t ht).continuousWithinAt.mono Ico_subset_Ici_self)
    (fun t ht => (hd t (interior_subset ht)).mono (interior_subset.trans Ico_subset_Ici_self))
    (fun t ht => hp t (interior_subset ht))

private lemma decreasing {f v : ℝ → ℝ}
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (v t) (Ici 0) t)
    (hp : ∀ t ∈ Ico 0 T, v t ≤ 0) : AntitoneOn f (Ico 0 T) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico _ _)
    (fun t ht => (hd t ht).continuousWithinAt.mono Ico_subset_Ici_self)
    (fun t ht => (hd t (interior_subset ht)).mono (interior_subset.trans Ico_subset_Ici_self))
    (fun t ht => hp t (interior_subset ht))

private lemma estimates (hd : IsRegularDensity d) {a b : ℝ → ℝ} (hr : 0 < r)
    (hs : IsSol8 d r ε a b T) (hT : 0 < T) :
    MonotoneOn a (Ico 0 T) ∧ ∀ t ∈ Ico 0 T, b t ≤ 1 ∧ moment d (a t) (b t) + b t ≤ 1 := by
  obtain ⟨ha, hb, h⟩ := hs
  have hz : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  let F := cdfOf (densExt d)
  have hm : Monotone F := monotone_of_hasDerivAt_nonneg (cderiv (dcont hd)) (fun x => (dpos hd x).le)
  have h0 : F 0 = 0 := by simp [F, cdfOf]
  have h1 : F 1 = 1 := by
    refine Eq.trans (intervalIntegral.integral_congr ?_) hd.2.2
    rw [uIcc_of_le zero_le_one]
    exact fun x hx => deq x hx
  let y := fun t => y8 r (a t) (b t)
  have hy : ∀ t ∈ Ico 0 T, y t ≤ 0 := by
    intro t ht
    obtain ⟨_, ha', hb', _⟩ := (h t ht).1
    have hp : 0 < b t := by linarith
    unfold y y8
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (div_nonneg (sub_nonneg.mpr (ha'.trans hb').le) (sub_nonneg.mpr ha'.le))) hr.le) hp.le
  have hdec : AntitoneOn b (Ico 0 T) := decreasing (fun t ht => (h t ht).2.2) hy
  have hub : ∀ t ∈ Ico 0 T, b t ≤ 1 := fun t ht => (hdec hz ht ht.1).trans_eq hb
  have hF : ∀ t ∈ Ico 0 T, F (b t) ≤ 1 := fun t ht => (hm (hub t ht)).trans_eq h1
  let m := fun t => moment d (a t) (b t)
  have hdz : ∀ t ∈ Ico 0 T, HasDerivWithinAt m (y t * (F (b t) - 1)) (Ici 0) t :=
    fun t ht => moment_deriv hd (h t ht).1.2.1 (h t ht).2.1 (h t ht).2.2
  have hm0 : m 0 = 0 := by simp [m, moment, ha, cdfOf]
  have hinc : MonotoneOn m (Ico 0 T) := increasing hdz (fun t ht =>
    mul_nonneg_of_nonpos_of_nonpos (hy t ht) (sub_nonpos.mpr (hF t ht)))
  have han : ∀ t ∈ Ico 0 T, 0 ≤ a t := by
    intro t ht
    by_contra! hn
    have hlt := moment_pos_side hd (h t ht).1.2.2.1 (h t ht).1.2.1 (by norm_num) hn
    have hnn : 0 ≤ moment d (a t) (b t) := hm0.symm.trans_le (hinc hz ht ht.1)
    simp [moment, cdfOf] at hlt hnn
    linarith
  constructor
  · refine increasing (fun t ht => (h t ht).2.1) ?_
    intro t ht
    have h₁ : 0 ≤ F (a t) := h0.symm.trans_le (hm (han t ht))
    have h₂ : 0 ≤ F (a t) + 1 - F (b t) := by linarith [hF t ht]
    have h₃ : 0 ≤ b t := le_trans (by norm_num) (h t ht).1.2.2.1.le
    exact mul_nonneg (mul_nonneg (div_nonneg h₂ (mul_nonneg (dpos hd _).le
      (sub_nonneg.mpr (h t ht).1.2.1.le))) hr.le) h₃
  · have hu : AntitoneOn (fun t => m t + b t) (Ico 0 T) := by
      refine decreasing (fun t ht => (hdz t ht).add (h t ht).2.2) ?_
      intro t ht
      have hp : 0 ≤ F (b t) := h0.symm.trans_le (hm (le_trans (by norm_num) (h t ht).1.2.2.1.le))
      change y t * (F (b t) - 1) + y t ≤ 0
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (hy t ht) hp]
    intro t ht
    exact ⟨hub t ht, (hu hz ht ht.1).trans_eq (by simp [hm0, hb])⟩

theorem solution (r ε : ℝ) (dens : ℝ → ℝ) (hr : 0 < r) (hε : 0 < ε)
    (hdens : CentralBank.IsRegularDensity dens) (a b : ℝ → ℝ) (T0 : ℝ)
    (hsol : CentralBank.IsMaxSol8 dens r ε a b T0) (mstar : ℝ)
    (hm : Tendsto b (𝓝[<] T0) (𝓝 mstar)) :
    (∀ m0 : ℝ, 0.5 ≤ m0 → mstar ≤ m0 →
      ∃ T ∈ Ioc 0 T0, Tendsto b (𝓝[<] T) (𝓝 mstar) ∧
        ∃ L : ℝ, L ≤ 0.5 ∧ Tendsto a (𝓝[<] T) (𝓝 L)) ∧
    (∀ m0 : ℝ, 0.5 ≤ m0 → mstar ≤ m0 → m0 ≤ 1 →
      (∃ T ∈ Ico 0 T0, b T = m0 ∧ a T ≤ 0.5) ∨ m0 = mstar) ∧
    (∀ m0 : ℝ, 0.5 ≤ m0 → m0 < mstar →
      ∃ T ∈ Ioc 0 T0, Tendsto a (𝓝[<] T) (𝓝 0.5) ∧
        ∃ L : ℝ, m0 < L ∧ Tendsto b (𝓝[<] T) (𝓝 L)) ∧
    ∀ m0 : ℝ, 0.5 < m0 → m0 ≤ 1 →
      1 - m0 < ∫ θ in Iio (0.5 : ℝ), (m0 - θ) ∂(CentralBank.priorOf dens) →
        ∃ T ∈ Ico 0 T0, b T = m0 := by
  have hT := hsol.1
  have hs := hsol.2.1
  obtain ⟨hinc, hup⟩ := estimates hdens hr hs hT
  have hmax (x : ℝ) (hx : x ∈ Iio T0) : max 0 x ∈ Ico 0 T0 :=
    ⟨le_max_left _ _, max_lt hT hx⟩
  let f := fun t => a (max 0 t)
  have hmono : MonotoneOn f (Iio T0) :=
    fun x hx y hy hxy => hinc (hmax x hx) (hmax y hy) (max_le_max_left _ hxy)
  have hbd : BddAbove (f '' Iio T0) := by
    refine ⟨0.5, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hs.2.2 _ (hmax x hx)).1.2.1.le
  let L := sSup (f '' Iio T0)
  have ha : Tendsto a (𝓝[<] T0) (𝓝 L) := by
    apply (hmono.tendsto_nhdsLT hbd).congr'
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    simp [f, max_eq_right ht.1.le]
  have hev : ∀ᶠ t in 𝓝[<] T0, t ∈ Ico 0 T0 := Ico_mem_nhdsLT hT
  have hL : L ≤ 0.5 := le_of_tendsto ha (hev.mono fun t ht => (hs.2.2 t ht).1.2.1.le)
  have hL0 : 0 ≤ L := by
    apply ge_of_tendsto ha
    filter_upwards [hev] with t ht
    exact hs.1.symm.trans_le (hinc ⟨le_rfl, hT⟩ ht ht.1)
  have hB : mstar ≤ 1 := le_of_tendsto hm (hev.mono fun t ht => (hup t ht).1)
  have hboundary (h : 0.5 < mstar) : L = 0.5 :=
    hL.antisymm (boundary hdens hsol ha hm (by linarith) (by linarith) h)
  have hit (m : ℝ) (hl : mstar < m) (hu : m ≤ 1) : ∃ t ∈ Ico 0 T0, b t = m := by
    obtain ⟨s, hs', hbs⟩ := (hev.and (hm.eventually (gt_mem_nhds hl))).exists
    have hc : ContinuousOn b (Icc 0 s) := by
      intro t ht
      exact (hs.2.2 t ⟨ht.1, ht.2.trans_lt hs'.2⟩).2.2.continuousWithinAt.mono Icc_subset_Ici_self
    obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc' hs'.1 hc
      (show m ∈ Icc (b s) (b 0) from ⟨le_of_lt hbs, hu.trans_eq hs.2.1.symm⟩)
    exact ⟨t, ⟨ht.1, ht.2.trans_lt hs'.2⟩, ht'⟩
  refine ⟨fun _ _ _ => ⟨T0, ⟨hT, le_rfl⟩, hm, L, hL, ha⟩, ?_, ?_, ?_⟩
  · intro m _ hl hu
    rcases hl.eq_or_lt with h | h
    · exact Or.inr h.symm
    obtain ⟨t, ht, ht'⟩ := hit m h hu
    exact Or.inl ⟨t, ht, ht', (hs.2.2 t ht).1.2.1.le⟩
  · intro m hl hu
    exact ⟨T0, ⟨hT, le_rfl⟩, hboundary (hl.trans_lt hu) ▸ ha, mstar, hu, hm⟩
  · intro m hl hu hprior
    refine hit m ?_ hu
    by_contra! h
    have ha' : Tendsto a (𝓝[<] T0) (𝓝 0.5) := hboundary (hl.trans_le h) ▸ ha
    have hc := dcont hdens
    have hlim : Tendsto (fun t => moment dens (a t) (b t) + b t)
        (𝓝[<] T0) (𝓝 (moment dens 0.5 mstar + mstar)) :=
      ((hm.mul ((cderiv hc _).continuousAt.tendsto.comp ha')).sub
        ((cderiv (continuous_id.mul hc) _).continuousAt.tendsto.comp ha')).add hm
    have he : moment dens 0.5 mstar + mstar ≤ 1 :=
      le_of_tendsto hlim (hev.mono fun t ht => (hup t ht).2)
    rw [moment_prior hdens] at hprior
    have hn : 0 ≤ cdfOf (densExt dens) 0.5 := by
      exact intervalIntegral.integral_nonneg (by norm_num) (fun x _ => (dpos hdens x).le)
    unfold moment at he hprior
    linarith [mul_le_mul_of_nonneg_right h hn]

end
