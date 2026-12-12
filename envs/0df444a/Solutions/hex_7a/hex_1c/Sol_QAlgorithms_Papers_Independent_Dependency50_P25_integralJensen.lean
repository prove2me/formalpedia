-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Dependency50.P25.integralJensen
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T04:00:40.943146+00:00
-- url     : https://prove2.me/submissions/762c30b8-cdba-47f2-ae83-d0bc45779e36

import Definitions.hex_e4.hex_71.Def_QAlgorithms_Papers_Independent_Dependency50_P25

noncomputable section

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal Topology

namespace IntegralJensenProof

open QAlgorithms.Papers.Independent.Dependency50.P25

private theorem convex_epigraph {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Set E} {f : E → EReal} (hf : extendedConvexOn A f) :
    Convex ℝ {p : E × ℝ | p.1 ∈ A ∧ f p.1 ≤ (p.2 : EReal)} := by
  intro x hx y hy a b ha hb hab
  change x.1 ∈ A ∧ f x.1 ≤ (x.2 : EReal) at hx
  change y.1 ∈ A ∧ f y.1 ≤ (y.2 : EReal) at hy
  refine ⟨hf.1 hx.1 hy.1 ha hb hab, ?_⟩
  change f (a • x.1 + b • y.1) ≤ ((a * x.2 + b * y.2 : ℝ) : EReal)
  push_cast
  exact (hf.2 _ hx.1 _ hy.1 _ _ ha hb hab).trans (add_le_add
    (mul_le_mul_of_nonneg_left hx.2 (EReal.coe_nonneg.2 ha))
    (mul_le_mul_of_nonneg_left hy.2 (EReal.coe_nonneg.2 hb)))

private theorem closed_epigraph {E : Type*} [TopologicalSpace E] {A : Set E} {f : E → EReal}
    (hA : IsClosed A) (hf : LowerSemicontinuous (fun x : A => f x)) :
    IsClosed {p : E × ℝ | p.1 ∈ A ∧ f p.1 ≤ (p.2 : EReal)} := by
  have h := (lowerSemicontinuousOn_iff_isClosed_epigraph hA).1
    (lowerSemicontinuous_restrict_iff.1 hf)
  exact h.preimage (continuous_id.prodMap continuous_coe_real_ereal)

/-- A bottom value propagates along open segments. Otherwise separation gives a lower bound. -/
private theorem lower_bound_or_bot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} {f : E → EReal} (hA : IsClosed A) (hB : Bornology.IsBounded A)
    (hf : extendedConvexOn A f) (hl : LowerSemicontinuous (fun x : A => f x)) :
    (∀ x ∈ A, f x = ⊥) ∨ ∃ m : ℝ, m ≤ 0 ∧ ∀ x ∈ A, (m : EReal) ≤ f x := by
  classical
  let S : Set (E × ℝ) := {p | p.1 ∈ A ∧ f p.1 ≤ (p.2 : EReal)}
  have hS : IsClosed S := closed_epigraph hA hl
  by_cases hb : ∃ x ∈ A, f x = ⊥
  · obtain ⟨y, hy, hyf⟩ := hb
    left
    intro x hx
    by_contra h
    obtain ⟨r, _, hr⟩ := EReal.exists_rat_btwn_of_lt (bot_lt_iff_ne_bot.2 h)
    apply hr.not_ge
    suffices (x, (r : ℝ)) ∈ S by exact this.2
    have hseg : openSegment ℝ x y ⊆ (fun z : E => (z, (r : ℝ))) ⁻¹' S := by
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      have H := hf.2 _ hx _ hy a b ha.le hb.le hab
      rw [hyf, EReal.coe_mul_bot_of_pos hb, EReal.add_bot] at H
      exact ⟨hf.1 hx hy ha.le hb.le hab, H.trans bot_le⟩
    exact (closure_minimal hseg (hS.preimage (continuous_id.prodMk continuous_const)))
      (segment_subset_closure_openSegment (left_mem_segment ℝ x y))
  · right
    by_cases he : ∃ x ∈ A, f x < ⊤
    · obtain ⟨x, hx, hxt⟩ := he
      have hxb : f x ≠ ⊥ := fun h => hb ⟨x, hx, h⟩
      obtain ⟨c, hc⟩ : ∃ c : ℝ, (c : EReal) = f x := ⟨(f x).toReal,
        EReal.coe_toReal hxt.ne hxb⟩
      have hnot : (x, c - 1) ∉ S := by
        change ¬ (x ∈ A ∧ f x ≤ ((c - 1 : ℝ) : EReal))
        rw [← hc, EReal.coe_le_coe_iff]
        exact fun h => by linarith [h.2]
      obtain ⟨L, u, hxu, hLu⟩ := geometric_hahn_banach_point_closed
        (convex_epigraph hf) hS hnot
      have hsplit (y : E) (r : ℝ) : L (y, r) = L (y, 0) + r * L (0, 1) := by
        have hp : (y, r) = (y, 0) + r • (0, (1 : ℝ)) := by ext <;> simp
        calc
          L (y, r) = L ((y, 0) + r • (0, (1 : ℝ))) := congrArg L hp
          _ = _ := by rw [map_add, map_smul]; rfl
      have hpos : 0 < L (0, 1) := by
        have hxc : (x, c) ∈ S := ⟨hx, hc.ge⟩
        have H := hxu.trans (hLu _ hxc)
        simp only [hsplit x (c - 1), hsplit x c] at H
        linarith
      obtain ⟨R, hR⟩ := hB.exists_norm_le
      refine ⟨min 0 ((u - ‖L‖ * R) / L (0, 1)), min_le_left .., ?_⟩
      intro y hy
      by_cases hyt : f y = ⊤
      · rw [hyt]; exact le_top
      have hyb : f y ≠ ⊥ := fun h => hb ⟨y, hy, h⟩
      rw [← EReal.coe_toReal hyt hyb, EReal.coe_le_coe_iff]
      refine (min_le_right ..).trans ((div_le_iff₀ hpos).2 ?_)
      have hmem : (y, (f y).toReal) ∈ S := ⟨hy, (EReal.coe_toReal hyt hyb).ge⟩
      have hlu := hLu _ hmem
      rw [hsplit] at hlu
      have hL : L (y, 0) ≤ ‖L‖ * R := calc
        _ ≤ ‖L (y, 0)‖ := le_abs_self _
        _ ≤ ‖L‖ * ‖(y, (0 : ℝ))‖ := L.le_opNorm _
        _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa using hR y hy) (norm_nonneg _)
      linarith
    · exact ⟨0, le_rfl, fun x hx => (not_lt_top_iff.1 fun h => he ⟨x, hx, h⟩) ▸ le_top⟩

private theorem pos_neg_shift (m : ℝ) (hm : m ≤ 0) {x : EReal} (hx : (m : EReal) ≤ x) :
    (x - (m : EReal)).toENNReal + (-x).toENNReal = ENNReal.ofReal (-m) + x.toENNReal := by
  induction x with
  | bot => simp at hx
  | top => simp
  | coe r =>
    have hr : m ≤ r := by exact_mod_cast hx
    simp only [← EReal.coe_sub, ← EReal.coe_neg, EReal.real_coe_toENNReal]
    by_cases h : 0 ≤ r
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h), add_zero, ← ENNReal.ofReal_add (by linarith) h]
      congr 1
      ring
    · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge h), add_zero,
        ← ENNReal.ofReal_add (sub_nonneg.2 hr) (by linarith)]
      congr 1
      ring

/-- Subtracting a finite lower bound gives a nonnegative integrand, even at top. -/
private theorem shifted_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → EReal}
    (hf : Measurable f) (m : ℝ) (hm : m ≤ 0) (hl : ∀ x, (m : EReal) ≤ f x) :
    extendedIntegral μ f = (m : EReal) + ((∫⁻ x, (f x - (m : EReal)).toENNReal ∂μ) : EReal) := by
  let P := ∫⁻ x, (f x).toENNReal ∂μ
  let N := ∫⁻ x, (-f x).toENNReal ∂μ
  let G := ∫⁻ x, (f x - (m : EReal)).toENNReal ∂μ
  have hG : Measurable (fun x => (f x - (m : EReal)).toENNReal) :=
    EReal.continuous_toENNReal.measurable.comp (by exact hf.add measurable_const)
  have hNle : N ≤ ENNReal.ofReal (-m) := calc
    _ ≤ ∫⁻ _ : X, ENNReal.ofReal (-m) ∂μ := lintegral_mono fun x => by
      simpa only [EReal.real_coe_toENNReal, ← EReal.coe_neg] using
        EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (hl x))
    _ = _ := by simp
  have hNfin : N ≠ ∞ := (hNle.trans_lt ENNReal.ofReal_lt_top).ne
  have hsum : G + N = ENNReal.ofReal (-m) + P := calc
    _ = ∫⁻ x, (f x - (m : EReal)).toENNReal + (-f x).toENNReal ∂μ := (lintegral_add_left hG _).symm
    _ = ∫⁻ x, ENNReal.ofReal (-m) + (f x).toENNReal ∂μ := by
      congr 1
      ext x
      exact pos_neg_shift m hm (hl x)
    _ = _ := by simp [lintegral_add_left measurable_const, P]
  change (P : EReal) - (N : EReal) = (m : EReal) + (G : EReal)
  by_cases hPt : P = ∞
  · have hGt : G = ∞ := by simpa [hPt, ENNReal.add_eq_top, hNfin] using hsum
    simp [hPt, hGt, ← EReal.coe_ennreal_toReal hNfin, sub_eq_add_neg]
  · have hGt : G ≠ ∞ := by
      intro ht
      exact (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hPt⟩) (hsum.symm.trans (by simp [ht]))
    have H := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add hGt hNfin, ENNReal.toReal_add ENNReal.ofReal_ne_top hPt,
      ENNReal.toReal_ofReal (by linarith)] at H
    rw [← EReal.coe_ennreal_toReal hPt, ← EReal.coe_ennreal_toReal hNfin,
      ← EReal.coe_ennreal_toReal hGt, ← EReal.coe_sub, ← EReal.coe_add]
    exact congrArg Real.toEReal (by linarith)

private theorem jensen_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : Set E} {f : E → EReal} (hA : IsClosed A)
    (hB : Bornology.IsBounded A) (hf : extendedConvexOn A f)
    (hl : LowerSemicontinuous (fun x : A => f x))
    [MeasurableSpace A] [OpensMeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (hi : Integrable (Subtype.val : A → E) μ) :
    f (banachBarycenter μ) ≤ extendedIntegral μ (fun x : A => f x) := by
  have hb : banachBarycenter μ ∈ A :=
    hf.1.integral_mem hA (Eventually.of_forall Subtype.property) hi
  rcases lower_bound_or_bot hA hB hf hl with hall | ⟨m, hm, hbound⟩
  · rw [hall _ hb]; exact bot_le
  rw [shifted_integral μ hl.measurable m hm (fun x : A => hbound x x.2)]
  let g : A → ℝ≥0∞ := fun x => (f x - (m : EReal)).toENNReal
  let I := ∫⁻ x, g x ∂μ
  change f (banachBarycenter μ) ≤ (m : EReal) + (I : EReal)
  by_cases hI : I = ∞
  · simp [hI]
  have hg : Measurable g := EReal.continuous_toENNReal.measurable.comp
    (by exact hl.measurable.add measurable_const)
  have hgi : Integrable (fun x => (g x).toReal) μ := integrable_toReal_of_lintegral_ne_top hg.aemeasurable hI
  have hci : Integrable (fun x => m + (g x).toReal) μ := (integrable_const m).add hgi
  have hgfin := ae_lt_top hg hI
  have hmem : ∀ᵐ x : A ∂μ, ((x : E), m + (g x).toReal) ∈
      {p : E × ℝ | p.1 ∈ A ∧ f p.1 ≤ (p.2 : EReal)} := by
    filter_upwards [hgfin] with x hx
    have hh : 0 ≤ f x - (m : EReal) :=
      (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot m)) (.inl (EReal.coe_ne_top m))).2
        (by simpa using hbound x x.2)
    refine ⟨x.2, le_of_eq ?_⟩
    rw [EReal.coe_add, EReal.coe_ennreal_toReal hx.ne]
    change f x = (m : EReal) + (((f x - (m : EReal)).toENNReal) : EReal)
    rw [EReal.coe_toENNReal hh, add_comm, EReal.sub_add_cancel]
  have H := (convex_epigraph hf).integral_mem (closed_epigraph hA hl) hmem (hi.prodMk hci)
  rw [integral_pair hi hci] at H
  have HI : ∫ x, (g x).toReal ∂μ = I.toReal := integral_toReal hg.aemeasurable hgfin
  have hle := H.2
  change f (banachBarycenter μ) ≤ ((∫ x, m + (g x).toReal ∂μ : ℝ) : EReal) at hle
  rw [integral_add (integrable_const m) hgi, integral_const, probReal_univ, one_smul, HI,
    EReal.coe_add, EReal.coe_ennreal_toReal hI] at hle
  exact hle

/-- Finite partitions from closed balls give simple barycenters with the same integral. -/
private theorem approximate_barycenter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SeparableSpace E] {A : Set E} (hA : IsClosed A) (hc : Convex ℝ A)
    [MeasurableSpace A] [OpensMeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (hi : Integrable (Subtype.val : A → E) μ) :
    ∃ b : ℕ → SimpleFunc A A,
      (∀ n, (∫ x, (b n x : E) ∂μ) = banachBarycenter μ) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => b n x) atTop (𝓝 x) := by
  classical
  let d : ℕ → E := denseSeq E
  let r : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  let x₀ : A := ⟨banachBarycenter μ, hc.integral_mem hA (Eventually.of_forall Subtype.property) hi⟩
  let ι (n : ℕ) := (Fin n × Fin n) → Bool
  let q (n : ℕ) (x : A) : ι n := fun i => decide ((x : E) ∈ Metric.closedBall (d i.1) (r i.2))
  have hq (n : ℕ) : Measurable (q n) := by
    apply measurable_pi_iff.2
    intro i
    apply measurable_to_bool
    have hs : (fun x : A => q n x i) ⁻¹' {true} =
        (Subtype.val : A → E) ⁻¹' Metric.closedBall (d i.1) (r i.2) := by
      ext x
      simp [q]
    rw [hs]
    exact (Metric.isClosed_closedBall.preimage continuous_subtype_val).measurableSet
  let cell (n : ℕ) (i : ι n) := q n ⁻¹' {i}
  have hcell (n : ℕ) (i : ι n) : MeasurableSet (cell n i) := (hq n) (measurableSet_singleton _)
  let center (n : ℕ) (i : ι n) : A :=
    if h : μ (cell n i) = 0 then x₀ else
      ⟨⨍ x in cell n i, (x : E) ∂μ, hc.set_average_mem hA h (measure_ne_top _ _)
        (Eventually.of_forall Subtype.property) hi.integrableOn⟩
  let b (n : ℕ) : SimpleFunc A A :=
    ((SimpleFunc.ofFinite (center n)).comp (q n) (hq n))
  have hb (n : ℕ) (x : A) : b n x = center n (q n x) := rfl
  have hcenter (n : ℕ) (i : ι n) (hi₀ : μ (cell n i) ≠ 0) :
      (center n i : E) = ⨍ x in cell n i, (x : E) ∂μ := by simp [center, hi₀]
  have hunion (n : ℕ) : ⋃ i, cell n i = univ := by ext x; simp [cell]
  have hdisj (n : ℕ) : Pairwise (Function.onFun Disjoint (cell n)) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    intro x hx hx'
    exact hij ((show q n x = i from hx).symm.trans (show q n x = j from hx'))
  refine ⟨b, ?_, ?_⟩
  · intro n
    have hsplit {g : A → E} (hg : Integrable g μ) :
        (∫ x, g x ∂μ) = ∑ i, ∫ x in cell n i, g x ∂μ := by
      simpa only [hunion, setIntegral_univ] using
        integral_iUnion_fintype (hcell n) (hdisj n) (fun _ => hg.integrableOn)
    have hbi : Integrable (fun x => (b n x : E)) μ :=
      ((b n).map Subtype.val).integrable_of_isFiniteMeasure
    rw [banachBarycenter, hsplit hi, hsplit hbi]
    apply Finset.sum_congr rfl
    intro i _
    have hconst : ∀ᵐ x ∂μ.restrict (cell n i), (b n x : E) = (center n i : E) := by
      filter_upwards [ae_restrict_mem (hcell n i)] with x hx
      rw [hb, show q n x = i from hx]
    rw [integral_congr_ae hconst, setIntegral_const]
    by_cases he : μ (cell n i) = 0
    · rw [measureReal_def, he, ENNReal.toReal_zero, zero_smul, setIntegral_measure_zero _ he]
    · rw [hcenter n i he, setAverage_eq, smul_inv_smul₀ (mt (measureReal_eq_zero_iff (measure_ne_top μ (cell n i))).1 he)]
  · have hgood (n : ℕ) : ∀ᵐ x ∂μ, μ (cell n (q n x)) ≠ 0 := by
      have he (i : ι n) : ∀ᵐ x ∂μ, x ∈ cell n i → μ (cell n i) ≠ 0 := by
        by_cases hz : μ (cell n i) = 0
        · simp [ae_iff, hz]
        · exact Eventually.of_forall fun _ _ => hz
      filter_upwards [ae_all_iff.2 he] with x hx using hx (q n x) rfl
    filter_upwards [ae_all_iff.2 hgood] with x hx
    refine Metric.tendsto_atTop.2 ?_
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
    have hr : 0 < r k := by dsimp [r]; positivity
    obtain ⟨j, hj⟩ := (denseRange_denseSeq E).exists_dist_lt (x : E) hr
    have hxball : (x : E) ∈ Metric.closedBall (d j) (r k) := by
      simpa [d, Metric.mem_closedBall, dist_comm] using hj.le
    refine ⟨max j k + 1, fun n hn => ?_⟩
    let idx : Fin n × Fin n := (⟨j, by omega⟩, ⟨k, by omega⟩)
    have hpoints : ∀ᵐ y : A ∂μ.restrict (cell n (q n x)), (y : E) ∈ Metric.closedBall (d j) (r k) := by
      filter_upwards [ae_restrict_mem (hcell n (q n x))] with y hy
      have hsame := congrFun (show q n y = q n x from hy) idx
      have H : ((y : E) ∈ Metric.closedBall (d j) (r k)) ↔
          ((x : E) ∈ Metric.closedBall (d j) (r k)) := by simpa [q, idx] using hsame
      exact H.2 hxball
    have hball : (b n x : E) ∈ Metric.closedBall (d j) (r k) := by
      rw [hb n x, hcenter n (q n x) (hx n)]
      exact (convex_closedBall _ _).set_average_mem Metric.isClosed_closedBall (hx n)
        (measure_ne_top _ _) hpoints hi.integrableOn
    change dist (b n x : E) (x : E) < ε
    have H := (dist_triangle_right (b n x : E) (x : E) (d j)).trans
      (add_le_add (Metric.mem_closedBall.1 hball) (Metric.mem_closedBall.1 hxball))
    change r k < ε / 2 at hk
    linarith

private def shiftOrderIso (m : ℝ) : EReal ≃o EReal where
  toFun x := x + (m : EReal)
  invFun x := x - (m : EReal)
  left_inv _ := EReal.add_sub_cancel_right
  right_inv _ := EReal.sub_add_cancel
  map_rel_iff' := (EReal.addLECancellable_coe m).add_le_add_iff_right

private theorem shifted_upper_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → EReal}
    (hf : Measurable f) (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, f x ≤ (M : EReal)) :
    extendedIntegral μ f = (M : EReal) - ((∫⁻ x, ((M : EReal) - f x).toENNReal ∂μ) : EReal) := by
  have hneg : Measurable (fun x => -f x) := (continuous_neg : Continuous (fun z : EReal => -z)).measurable.comp hf
  have hlow (x : X) : ((-M : ℝ) : EReal) ≤ -f x := by
    rw [EReal.coe_neg]
    exact EReal.neg_le_neg_iff.2 (hbound x)
  have h := shifted_integral μ hneg (-M) (neg_nonpos.2 hM) hlow
  have hshift (x : X) : -f x - ((-M : ℝ) : EReal) = (M : EReal) - f x := by
    rw [sub_eq_add_neg, EReal.coe_neg, neg_neg, add_comm, ← sub_eq_add_neg]
  simp only [hshift] at h
  have hP : (∫⁻ x, (f x).toENNReal ∂μ) ≠ ∞ := by
    have H : (∫⁻ x, (f x).toENNReal ∂μ) ≤ ENNReal.ofReal M := calc
      _ ≤ ∫⁻ _ : X, ENNReal.ofReal M ∂μ := lintegral_mono fun x => by
        simpa only [EReal.real_coe_toENNReal] using EReal.toENNReal_le_toENNReal (hbound x)
      _ = _ := by simp
    exact (H.trans_lt ENNReal.ofReal_lt_top).ne
  have H := congrArg Neg.neg h
  change -(((∫⁻ x, (-f x).toENNReal ∂μ) : EReal) - ((∫⁻ x, (- -f x).toENNReal ∂μ) : EReal)) = _ at H
  rw [EReal.neg_sub (.inl (EReal.coe_ennreal_ne_bot _)) (.inr (fun htop => hP (by simpa using EReal.coe_ennreal_eq_top_iff.1 htop))),
    EReal.neg_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))] at H
  simpa only [extendedIntegral, neg_neg, EReal.coe_neg, sub_eq_add_neg, add_comm] using H

/-- Upper semicontinuity permits passing from the simple barycenters by Fatou's lemma. -/
private theorem jensen_upper {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SeparableSpace E] {A : Set E} {f : E → EReal} (hA : IsClosed A)
    (hf : extendedConvexOn A f) (hu : UpperSemicontinuous (fun x : A => f x))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x ∈ A, f x ≤ (M : EReal))
    [MeasurableSpace A] [OpensMeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (hi : Integrable (Subtype.val : A → E) μ) :
    f (banachBarycenter μ) ≤ extendedIntegral μ (fun x : A => f x) := by
  classical
  let g (x : E) : ℝ≥0∞ := ((M : EReal) - f x).toENNReal
  have hg_nonneg (x : E) (hx : x ∈ A) : 0 ≤ (M : EReal) - f x := by
    exact (EReal.le_sub_iff_add_le (.inr (EReal.coe_ne_bot M)) (.inr (EReal.coe_ne_top M))).2
      (by simpa using hbound x hx)
  have hg_coe (x : E) (hx : x ∈ A) : (g x : EReal) = (M : EReal) - f x :=
    EReal.coe_toENNReal (hg_nonneg x hx)
  have hgl : LowerSemicontinuous (fun x : A => g x) := by
    have hneg : LowerSemicontinuous (fun x : A => -f x) := by
      change LowerSemicontinuous (β := EReal) (fun x : A => (EReal.negOrderIso.symm (f x)))
      exact EReal.negOrderIso.symm.continuous.comp_lowerSemicontinuous
        (show LowerSemicontinuous (β := ERealᵒᵈ) (fun x : A => f x) from hu) EReal.negOrderIso.symm.monotone
    have H := EReal.continuous_toENNReal.comp_lowerSemicontinuous
        ((shiftOrderIso M).continuous.comp_lowerSemicontinuous hneg (shiftOrderIso M).monotone)
        (fun _ _ h => EReal.toENNReal_le_toENNReal h)
    change LowerSemicontinuous (fun x : A => (-f x + (M : EReal)).toENNReal) at H
    simpa only [g, sub_eq_add_neg, add_comm] using H
  have hb_mem : banachBarycenter μ ∈ A :=
    hf.1.integral_mem hA (Eventually.of_forall Subtype.property) hi
  obtain ⟨b, hb, hconv⟩ := approximate_barycenter hA hf.1 μ hi
  have hlin (n : ℕ) : (∫⁻ x, g (b n x) ∂μ) ≤ g (banachBarycenter μ) := by
    -- The truncated deficit gives a real height in the convex epigraph.
    let trunc (k : ℕ) (x : A) : ℝ≥0∞ := min (g x) k
    have hmeas (k : ℕ) : Measurable (fun x => trunc k (b n x)) := ((b n).map (trunc k)).measurable
    have hmono : Monotone (fun k x => trunc k (b n x)) := by
      intro i j hij x
      exact min_le_min le_rfl (by exact_mod_cast hij)
    have hsup (x : A) : (⨆ k, trunc k (b n x)) = g (b n x) := by
      change (⨆ k : ℕ, g (b n x) ⊓ (k : ℝ≥0∞)) = g (b n x)
      rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    simp_rw [← hsup]
    rw [lintegral_iSup hmeas hmono]
    refine iSup_le fun k => ?_
    let c (x : A) : ℝ := M - (trunc k x).toReal
    let p : SimpleFunc A (E × ℝ) := (b n).map (fun x : A => ((x : E), c x))
    let S : Set (E × ℝ) := {p | p.1 ∈ A ∧ f p.1 ≤ (p.2 : EReal)}
    have ht (x : A) : trunc k x ≠ ∞ := ((min_le_right ..).trans_lt (ENNReal.natCast_lt_top k)).ne
    have hp (x : A) : p x ∈ S := by
      refine ⟨(b n x).2, ?_⟩
      have hle : ((trunc k (b n x) : ℝ≥0∞) : EReal) ≤ (M : EReal) - f (b n x) := by
        rw [← hg_coe _ (b n x).2]
        exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (min_le_left ..)
      have H := EReal.add_le_of_le_sub hle
      change f (b n x) ≤ ((M - (trunc k (b n x)).toReal : ℝ) : EReal)
      rw [EReal.coe_sub, EReal.coe_ennreal_toReal (ht _)]
      exact (EReal.le_sub_iff_add_le (.inl (EReal.coe_ennreal_ne_bot _))
        (.inr (EReal.coe_ne_top M))).2 (by rwa [add_comm])
    have hp_range : Set.range p ⊆ S := Set.range_subset_iff.2 hp
    have h_p : Integrable (p : A → E × ℝ) μ := p.integrable_of_isFiniteMeasure
    have hmem : (∫ x, p x ∂μ) ∈ S := by
      apply convexHull_min hp_range (convex_epigraph hf)
      exact (convex_convexHull ℝ (Set.range p)).integral_mem (p.finite_range.isClosed_convexHull ℝ)
        (Eventually.of_forall fun x => subset_convexHull ℝ _ (mem_range_self x)) h_p
    have htr_i : Integrable (fun x => (trunc k (b n x)).toReal) μ :=
      (((b n).map fun x => (trunc k x).toReal)).integrable_of_isFiniteMeasure
    have hci : Integrable (fun x => c (b n x)) μ := (integrable_const M).sub htr_i
    have hn : 0 ≤ (∫ x, (trunc k (b n x)).toReal ∂μ) := integral_nonneg fun _ => ENNReal.toReal_nonneg
    change (∫ x, ((b n x : E), c (b n x)) ∂μ) ∈ S at hmem
    have hbi : Integrable (fun x => (b n x : E)) μ :=
      ((b n).map Subtype.val).integrable_of_isFiniteMeasure
    rw [integral_pair hbi hci, hb] at hmem
    have hle := hmem.2
    change f (banachBarycenter μ) ≤ ((∫ x, M - (trunc k (b n x)).toReal ∂μ : ℝ) : EReal) at hle
    rw [integral_sub (integrable_const M) htr_i, integral_const, probReal_univ, one_smul,
      EReal.coe_sub] at hle
    have H := EReal.add_le_of_le_sub hle
    have hI : ENNReal.ofReal (∫ x, (trunc k (b n x)).toReal ∂μ) =
        ∫⁻ x, trunc k (b n x) ∂μ := by
      rw [ofReal_integral_eq_lintegral_ofReal htr_i (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
      congr 1
      ext x
      exact ENNReal.ofReal_toReal (ht _)
    rw [← hI]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.1 (by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hn, hg_coe _ hb_mem]
      exact (EReal.le_sub_iff_add_le (.inr (EReal.coe_ne_bot M)) (.inr (EReal.coe_ne_top M))).2
        (by rwa [add_comm]))
  have hL : (∫⁻ x : A, g x ∂μ) ≤ g (banachBarycenter μ) := calc
    _ ≤ ∫⁻ x : A, liminf (fun n => g (b n x)) atTop ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hconv] with x hx
      exact (hgl.le_liminf x).trans hx.liminf_le_liminf_comp
    _ ≤ liminf (fun n => ∫⁻ x, g (b n x) ∂μ) atTop :=
      lintegral_liminf_le (fun n => ((b n).map (fun x : A => g x)).measurable)
    _ ≤ _ := (liminf_le_liminf (Eventually.of_forall hlin)).trans_eq (liminf_const _)
  rw [shifted_upper_integral μ hu.measurable M hM (fun x : A => hbound x x.2)]
  apply (EReal.le_sub_iff_add_le (.inl (EReal.coe_ennreal_ne_bot _)) (.inr (EReal.coe_ne_top M))).2
  refine (add_le_add_right ((EReal.coe_ennreal_le_coe_ennreal_iff.2 hL).trans_eq (hg_coe _ hb_mem)) _).trans ?_
  simpa only [add_comm] using
    EReal.add_le_of_le_sub (le_refl ((M : EReal) - f (banachBarycenter μ)))

end IntegralJensenProof

open QAlgorithms.Papers.Independent.Dependency50.P25 IntegralJensenProof

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (A : Set E) (hclosed : IsClosed A) (hbounded : Bornology.IsBounded A)
    (f : E → EReal) (hconvex : extendedConvexOn A f)
    (hregular : LowerSemicontinuous (fun x : A => f x) ∨
      ((∃ M : ℝ, ∀ x ∈ A, f x ≤ (M : EReal)) ∧
        UpperSemicontinuous (fun x : A => f x)))
    (mu : Measure A) [IsProbabilityMeasure mu] :
    f (banachBarycenter mu) ≤ extendedIntegral mu (fun x : A => f x) := by
  obtain ⟨R, hR⟩ := hbounded.exists_norm_le
  have hi : Integrable (Subtype.val : A → E) mu :=
    Integrable.of_bound continuous_subtype_val.measurable.aestronglyMeasurable R
      (Eventually.of_forall fun x => hR x x.2)
  rcases hregular with hl | ⟨⟨M, hM⟩, hu⟩
  · exact jensen_lower hclosed hbounded hconvex hl mu hi
  · exact jensen_upper hclosed hconvex hu (max M 0) (le_max_right ..)
      (fun x hx => (hM x hx).trans (EReal.coe_le_coe_iff.2 (le_max_left ..))) mu hi
