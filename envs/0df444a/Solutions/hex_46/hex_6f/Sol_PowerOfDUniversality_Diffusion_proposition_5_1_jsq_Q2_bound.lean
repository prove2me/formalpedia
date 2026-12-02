-- Prove2me | solution 1 for PowerOfDUniversality.Diffusion.proposition_5_1_jsq_Q2_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:22:46.092009+00:00
-- url     : https://prove2.me/submissions/5aeb679e-13ef-42b8-8989-ad13cfd1e9e1

import Mathlib
import Definitions.hex_2d.hex_89.Def_PowerOfDUniversality_Diffusion_Loss
import Theorems.hex_2a.hex_12.Thm_PowerOfDUniversality_Diffusion_proposition_5_1_jsq_coupled
import Theorems.hex_a4.hex_e3.Thm_PowerOfDUniversality_Diffusion_diffusionProcessRule_regular

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion.JsqQ2D

open PowerOfDUniversality.Diffusion

/-- A càdlàg real path is bounded on `[0, t]`. -/
lemma cadlag_bdd (f : ℝ → ℝ) (hf : BellWilliams2001.ThresholdPolicy.IsCadlag f) (t : ℝ) :
    ∃ B : ℝ, ∀ s ∈ Set.Icc 0 t, |f s| ≤ B := by
  have hK : IsCompact (Set.Icc (0 : ℝ) t) := isCompact_Icc
  refine hK.induction_on (p := fun S => ∃ B : ℝ, ∀ s ∈ S, |f s| ≤ B) ⟨0, by simp⟩
    (fun S T hST ⟨B, hB⟩ => ⟨B, fun s hs => hB s (hST hs)⟩)
    (fun S T ⟨B, hB⟩ ⟨C, hC⟩ => ⟨max B C, fun s hs => by
      rcases hs with hs | hs
      · exact (hB s hs).trans (le_max_left _ _)
      · exact (hC s hs).trans (le_max_right _ _)⟩) ?_
  intro x hx
  -- right neighbourhood
  have hr : ∀ᶠ y in 𝓝[≥] x, |f y - f x| < 1 := by
    have := (hf.1 x hx.1).tendsto
    have h2 := Metric.tendsto_nhds.mp this 1 one_pos
    simpa [Real.dist_eq] using h2
  obtain ⟨u, hu, hru⟩ := (mem_nhdsGE_iff_exists_Ico_subset).mp hr
  -- left neighbourhood
  obtain ⟨v, l, hv, hlv⟩ : ∃ v l : ℝ, v < x ∧ ∀ y ∈ Set.Ioo v x, 0 ≤ y → |f y - l| < 1 := by
    rcases eq_or_lt_of_le hx.1 with h0 | h0
    · exact ⟨x - 1, 0, by linarith, fun y hy hy0 => absurd hy.2 (by linarith)⟩
    · obtain ⟨l, hl⟩ := hf.2 x h0
      have h2 := Metric.tendsto_nhds.mp hl 1 one_pos
      have h3 : ∀ᶠ y in 𝓝[<] x, |f y - l| < 1 := by simpa [Real.dist_eq] using h2
      obtain ⟨v, hv, hlv⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).mp h3
      exact ⟨v, l, hv, fun y hy _ => hlv hy⟩
  refine ⟨Set.Icc 0 t ∩ Set.Ioo v u, inter_mem_nhdsWithin _ (Ioo_mem_nhds hv hu), ?_⟩
  refine ⟨max (|f x| + 1) (|l| + 1), fun y hy => ?_⟩
  rcases lt_or_ge y x with hyx | hyx
  · have := hlv y ⟨hy.2.1, hyx⟩ hy.1.1
    have : |f y| ≤ |l| + 1 := by
      have := abs_sub_abs_le_abs_sub (f y) l; linarith
    exact this.trans (le_max_right _ _)
  · have := hru ⟨hyx, hy.2.2⟩
    have : |f y| ≤ |f x| + 1 := by
      have := abs_sub_abs_le_abs_sub (f y) (f x); simp only [Set.mem_ofPred_eq] at *; linarith
    exact this.trans (le_max_left _ _)

/-- Countable supremum of a functional `g` of the state over rational times in `[0, t]` and `t`. -/
noncomputable def Fc (t : ℝ) (g : (ℕ → ℝ) → ℝ≥0∞) (x : ℝ≥0 → ℕ → ℝ) : ℝ≥0∞ :=
  (⨆ q : ℚ, if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ t then g (x (q : ℝ).toNNReal) else 0) ⊔ g (x t.toNNReal)

lemma measurable_Fc (t : ℝ) (g : (ℕ → ℝ) → ℝ≥0∞) (hg : Measurable g) : Measurable (Fc t g) := by
  unfold Fc
  refine Measurable.sup (Measurable.iSup fun q => ?_) (hg.comp (measurable_pi_apply _))
  split_ifs
  · exact hg.comp (measurable_pi_apply _)
  · exact measurable_const

lemma Fc_le (t : ℝ) (ht : 0 ≤ t) (g : (ℕ → ℝ) → ℝ≥0∞) (x : ℝ → ℕ → ℝ) (B : ℝ≥0∞)
    (h : ∀ r : ℝ, 0 ≤ r → r ≤ t → g (x r) ≤ B) : Fc t g (fun s : ℝ≥0 => x s) ≤ B := by
  unfold Fc
  refine sup_le (iSup_le fun q => ?_) (by
    show g (x ((t.toNNReal : ℝ≥0) : ℝ)) ≤ B
    rw [Real.coe_toNNReal _ ht]; exact h t ht le_rfl)
  split_ifs with hq
  · show g (x (((q : ℝ).toNNReal : ℝ≥0) : ℝ)) ≤ B
    rw [Real.coe_toNNReal _ hq.1]; exact h q hq.1 hq.2
  · exact bot_le

lemma Fc_le_add (t : ℝ) (ht : 0 ≤ t) (g g' : (ℕ → ℝ) → ℝ≥0∞) (x y : ℝ → ℕ → ℝ) (D : ℝ≥0∞)
    (h : ∀ r : ℝ, 0 ≤ r → r ≤ t → g (x r) ≤ g' (y r) + D) :
    Fc t g (fun s : ℝ≥0 => x s) ≤ Fc t g' (fun s : ℝ≥0 => y s) + D := by
  unfold Fc
  refine sup_le (iSup_le fun q => ?_) ?_
  · split_ifs with hq
    · refine le_trans (b := g' (y (((q : ℝ).toNNReal : ℝ≥0) : ℝ)) + D) ?_
        (add_le_add (le_trans ?_ le_sup_left) (le_refl D))
      · show g (x (((q : ℝ).toNNReal : ℝ≥0) : ℝ)) ≤ g' (y (((q : ℝ).toNNReal : ℝ≥0) : ℝ)) + D
        rw [Real.coe_toNNReal _ hq.1]; exact h q hq.1 hq.2
      · refine le_trans ?_ (le_iSup _ q)
        rw [if_pos hq]
    · exact bot_le
  · refine le_trans ?_ (add_le_add le_sup_right (le_refl D))
    show g (x ((t.toNNReal : ℝ≥0) : ℝ)) ≤ g' (y ((t.toNNReal : ℝ≥0) : ℝ)) + D
    rw [Real.coe_toNNReal _ ht]; exact h t ht le_rfl

lemma coord_le_l1 (x y : ℕ → ℝ) (i : ℕ) :
    ENNReal.ofReal |x i - y i| ≤ l1Dist x y :=
  ENNReal.le_tsum (f := fun i => ENNReal.ofReal |x i - y i|) i

/-- On a right-continuous path, a level-2 exceedance in `[0, t]` is seen at a countable time. -/
lemma exceed_le_Fc (t : ℝ) (ht : 0 ≤ t) (x : ℝ → ℕ → ℝ)
    (hx : ∀ s : ℝ, 0 ≤ s → Tendsto (fun s' => l1Dist (x s') (x s)) (𝓝[≥] s) (𝓝 0))
    (c : ℝ) (s : ℝ) (hs : s ∈ Set.Icc 0 t) (hcs : c ≤ x s 2) :
    ENNReal.ofReal (c - 1) ≤ Fc t (fun y => ENNReal.ofReal (y 2)) (fun r : ℝ≥0 => x r) := by
  rcases eq_or_lt_of_le hs.2 with hst | hst
  · subst hst
    refine le_trans ?_ le_sup_right
    show ENNReal.ofReal (c - 1) ≤ ENNReal.ofReal (x ((s.toNNReal : ℝ≥0) : ℝ) 2)
    rw [Real.coe_toNNReal _ ht]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · have hev : ∀ᶠ s' in 𝓝[≥] s, l1Dist (x s') (x s) < 1 :=
      (hx s hs.1) (Iio_mem_nhds (by norm_num))
    have hev' : {s' | l1Dist (x s') (x s) < 1} ∩ Set.Iio t ∈ 𝓝[>] s :=
      Filter.inter_mem (nhdsWithin_mono _ Set.Ioi_subset_Ici_self hev)
        (nhdsWithin_le_nhds (Iio_mem_nhds hst))
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev'
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s < u from hu)
    have hq0 : (0 : ℝ) ≤ q := hs.1.trans hq1.le
    have hmem := hsub ⟨hq1, hq2⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio] at hmem
    have h1 : ENNReal.ofReal |x q 2 - x s 2| < 1 := lt_of_le_of_lt (coord_le_l1 _ _ 2) hmem.1
    rw [ENNReal.ofReal_lt_one] at h1
    refine le_trans ?_ le_sup_left
    refine le_trans ?_ (le_iSup _ q)
    rw [if_pos ⟨hq0, hmem.2.le⟩]
    show ENNReal.ofReal (c - 1) ≤ ENNReal.ofReal (x (((q : ℝ).toNNReal : ℝ≥0) : ℝ) 2)
    rw [Real.coe_toNNReal _ hq0]
    apply ENNReal.ofReal_le_ofReal
    have := neg_abs_le (x q 2 - x s 2)
    linarith

lemma l1_le_sup (x y : ℝ → ℕ → ℝ) (t r : ℝ) (h0 : 0 ≤ r) (hr : r ≤ t) :
    PowerOfDUniversality.Fluid.l1dist (x r) (y r) ≤ PowerOfDUniversality.Fluid.supDistL1 x y t :=
  le_iSup₂ (f := fun s (_ : s ∈ Set.Icc 0 t) => PowerOfDUniversality.Fluid.l1dist (x s) (y s))
    r ⟨h0, hr⟩

theorem jsqQ2 (β : ℝ) (hβ : 0 < β) (b : ℕ∞) (hb : 2 ≤ b) (k : ℕ)
    (hk : 2 ≤ k) (ν : Measure (Fin k → ℝ)) (hJSQ : JSQDiffusionLimitStatement β b k ν)
    (d : ℕ → ℕ) (lam : ℕ → ℝ) {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (Q₀ : ∀ N, Ω N → ℕ → ℕ) (E : ∀ N, Ω N → ℕ → ℝ)
    (M : ∀ N, Ω N → ℕ → Mark)
    (hseq : IsHWSequence β b k ν (fun N => N) d lam P Q₀ E M) (t : ℝ) (ht : 0 ≤ t)
    (c : ℕ → ℝ) (hc : Tendsto c atTop atTop) :
    Tendsto (fun N => P N {ω | ∃ s ∈ Set.Icc 0 t,
      c N ≤ diffusionProcessRule b N jsqPosition (Q₀ N ω) (E N ω) (M N ω) s 2}) atTop (𝓝 0) := by
  obtain ⟨M', hseq', heq⟩ :=
    proposition_5_1_jsq_coupled β b k ν (fun N => N) d lam P Q₀ E M hseq
  obtain ⟨Ω', _, P', W, ξ, Qlim, U, hlim, Ω'', _, P'', Y, Ylim, hP'', hYid, hYlimid, hYc, hconv⟩ :=
    hJSQ (fun N => N) lam Ω P Q₀ E M' hseq'
  set g2 : (ℕ → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal (y 2)
  set gabs : (ℕ → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal |y 2|
  have hgabs : Measurable gabs :=
    ENNReal.measurable_ofReal.comp ((measurable_pi_apply 2).abs)
  have hg2 : Measurable g2 := ENNReal.measurable_ofReal.comp (measurable_pi_apply 2)
  -- the limit is a.s. bounded at countably many times
  have hBfin : ∀ᵐ ω ∂P'', Fc t gabs (fun s : ℝ≥0 => Ylim ω s) ≠ ⊤ := by
    have hS : MeasurableSet {x : ℝ≥0 → ℕ → ℝ | Fc t gabs x = ⊤} :=
      measurable_Fc t gabs hgabs (measurableSet_singleton ⊤)
    have e := hYlimid.measure_mem_eq hS
    have hQ : ∀ᵐ ω ∂P', Fc t gabs (fun s : ℝ≥0 => Qlim ω s) ≠ ⊤ := by
      filter_upwards [hlim.2.2.2.2.2] with ω hω
      obtain ⟨B, hB⟩ := cadlag_bdd (fun s => Qlim ω s 2) (hω.2.2.1 2 (by norm_num) hk) t
      refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (Fc_le t ht gabs (Qlim ω) (ENNReal.ofReal B) fun r h0 hr => ?_)
      exact ENNReal.ofReal_le_ofReal (hB r ⟨h0, hr⟩)
    rw [ae_iff] at hQ ⊢
    simp only [ne_eq, not_not] at hQ ⊢
    rw [← hQ]; exact e
  -- on the coupling space the exceedance events eventually stop
  have hev : ∀ᵐ ω ∂P'', ∀ᶠ n in atTop,
      ¬ ENNReal.ofReal (c n - 1) ≤ Fc t g2 (fun s : ℝ≥0 => Y n ω s) := by
    filter_upwards [hBfin, hconv] with ω hB hcv
    have hsmall : ∀ᶠ n in atTop, PowerOfDUniversality.Fluid.supDistL1 (Y n ω) (Ylim ω) t < 1 :=
      (hcv t ht) (Iio_mem_nhds (by norm_num))
    set B := Fc t gabs (fun s : ℝ≥0 => Ylim ω s)
    have hbig : ∀ᶠ n in atTop, B.toReal + 3 ≤ c n := hc.eventually_ge_atTop _
    filter_upwards [hsmall, hbig] with n hn hbn
    intro hle
    have hup : Fc t g2 (fun s : ℝ≥0 => Y n ω s) ≤
        B + PowerOfDUniversality.Fluid.supDistL1 (Y n ω) (Ylim ω) t := by
      refine Fc_le_add t ht g2 gabs (Y n ω) (Ylim ω) _ fun r h0 hr => ?_
      calc g2 (Y n ω r) ≤ gabs (Ylim ω r) + ENNReal.ofReal |Y n ω r 2 - Ylim ω r 2| := by
            simp only [g2, gabs]
            rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
            apply ENNReal.ofReal_le_ofReal
            have h1 := le_abs_self (Ylim ω r 2)
            have h2 := le_abs_self (Y n ω r 2 - Ylim ω r 2)
            linarith
        _ ≤ gabs (Ylim ω r) + PowerOfDUniversality.Fluid.supDistL1 (Y n ω) (Ylim ω) t := by
            gcongr
            exact (coord_le_l1 _ _ 2).trans (l1_le_sup _ _ t r h0 hr)
    have h3 : B + 2 ≤ ENNReal.ofReal (c n - 1) := by
      rw [show B + 2 = ENNReal.ofReal (B.toReal + 2) by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by norm_num), ENNReal.ofReal_toReal hB]
        simp]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have h4 := h3.trans (hle.trans hup)
    have h5 : B + 2 ≤ B + 1 := h4.trans (add_le_add le_rfl hn.le)
    have hBt : B < ⊤ := lt_top_iff_ne_top.mpr hB
    have := (ENNReal.add_le_add_iff_left hBt.ne).mp h5
    norm_num at this
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp ((hYid.and hseq.system).and heq)
  set φ : ℕ → (ℝ≥0 → ℕ → ℝ) → ℝ := fun m x =>
    if ENNReal.ofReal (c (m + N0) - 1) ≤ Fc t g2 x then 1 else 0 with hφ
  have hφm : ∀ m, Measurable (φ m) := fun m =>
    Measurable.ite (measurableSet_le measurable_const (measurable_Fc t g2 hg2))
      measurable_const measurable_const
  set f : ℕ → Ω'' → ℝ := fun m ω => φ m (fun s : ℝ≥0 => Y (m + N0) ω s) with hf
  have hfm : ∀ m, AEStronglyMeasurable (f m) P'' := fun m =>
    ((hφm m).comp_aemeasurable ((hN0 (m + N0) (by omega)).1.1.aemeasurable_fst)).aestronglyMeasurable
  have hflim : ∀ᵐ ω ∂P'', Tendsto (fun m => f m ω) atTop (𝓝 0) := by
    filter_upwards [hev] with ω hω
    have h1 := (tendsto_add_atTop_nat N0).eventually hω
    apply tendsto_const_nhds.congr'
    filter_upwards [h1] with m hm
    simp only [hf, hφ, if_neg hm]
  have hTIM := tendstoInMeasure_of_tendsto_ae hfm hflim
  have hmeas := hTIM (ENNReal.ofReal (1 / 2)) (ENNReal.ofReal_pos.mpr (by norm_num))
  rw [← tendsto_add_atTop_iff_nat N0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmeas
    (fun _ => bot_le) (fun m => ?_)
  obtain ⟨⟨hid, hsys⟩, hpath⟩ := hN0 (m + N0) (by omega)
  have hreg := (diffusionProcessRule_regular (P (m + N0)) (m + N0) (d (m + N0)) (lam (m + N0)) b
    (Q₀ (m + N0)) (E (m + N0)) (M (m + N0)) hsys jsqPosition).2
  set Z := fun ω (s : ℝ≥0) => diffusionProcess b (m + N0) (Q₀ (m + N0) ω) (E (m + N0) ω)
    (M' (m + N0) ω) s
  set Bad := {ω | ¬ IsCadlagL1 (diffusionProcessRule b (m + N0) jsqPosition (Q₀ (m + N0) ω)
    (E (m + N0) ω) (M (m + N0) ω))}
  have hBad : P (m + N0) Bad = 0 := ae_iff.mp hreg
  set S := {x : ℝ≥0 → ℕ → ℝ | ENNReal.ofReal (c (m + N0) - 1) ≤ Fc t g2 x}
  have hsub : {ω | ∃ s ∈ Set.Icc 0 t, c (m + N0) ≤
      diffusionProcessRule b (m + N0) jsqPosition (Q₀ (m + N0) ω) (E (m + N0) ω) (M (m + N0) ω) s 2}
      ⊆ Bad ∪ Z ⁻¹' S := by
    intro ω hω
    by_cases hcd : IsCadlagL1 (diffusionProcessRule b (m + N0) jsqPosition (Q₀ (m + N0) ω)
      (E (m + N0) ω) (M (m + N0) ω))
    · right
      obtain ⟨s, hs, hcs⟩ := hω
      have h1 := exceed_le_Fc t ht _ hcd.2.1 _ s hs hcs
      have hZ : (fun r : ℝ≥0 => diffusionProcessRule b (m + N0) jsqPosition (Q₀ (m + N0) ω)
          (E (m + N0) ω) (M (m + N0) ω) r) = Z ω := by
        funext r; exact (hpath ω r).symm
      rw [hZ] at h1
      exact h1
    · left; exact hcd
  have hYeq := hid.measure_mem_eq (s := S)
    (measurableSet_le measurable_const (measurable_Fc t g2 hg2))
  beta_reduce
  calc P (m + N0) {ω | ∃ s ∈ Set.Icc 0 t, c (m + N0) ≤
        diffusionProcessRule b (m + N0) jsqPosition (Q₀ (m + N0) ω) (E (m + N0) ω)
          (M (m + N0) ω) s 2}
      ≤ P (m + N0) (Bad ∪ Z ⁻¹' S) := measure_mono hsub
    _ ≤ P (m + N0) Bad + P (m + N0) (Z ⁻¹' S) := measure_union_le _ _
    _ = P'' ((fun ω (s : ℝ≥0) => Y (m + N0) ω s) ⁻¹' S) := by rw [hBad, zero_add, hYeq]
    _ ≤ P'' {ω | ENNReal.ofReal (1 / 2) ≤ edist (f m ω) 0} := by
        apply measure_mono
        intro ω hω
        simp only [Set.mem_preimage, S, Set.mem_ofPred_eq] at hω ⊢
        simp only [hf, hφ, if_pos hω, edist_dist, Real.dist_eq, sub_zero, abs_one]
        exact ENNReal.ofReal_le_ofReal (by norm_num)

end PowerOfDUniversality.Diffusion.JsqQ2D

open PowerOfDUniversality.Diffusion in
theorem solution (β : ℝ) (hβ : 0 < β) (b : ℕ∞) (hb : 2 ≤ b) (k : ℕ)
    (hk : 2 ≤ k) (ν : Measure (Fin k → ℝ)) (hJSQ : JSQDiffusionLimitStatement β b k ν)
    (d : ℕ → ℕ) (lam : ℕ → ℝ) {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (Q₀ : ∀ N, Ω N → ℕ → ℕ) (E : ∀ N, Ω N → ℕ → ℝ)
    (M : ∀ N, Ω N → ℕ → Mark)
    (hseq : IsHWSequence β b k ν (fun N => N) d lam P Q₀ E M) (t : ℝ) (ht : 0 ≤ t)
    (c : ℕ → ℝ) (hc : Tendsto c atTop atTop) :
    Tendsto (fun N => P N {ω | ∃ s ∈ Set.Icc 0 t,
      c N ≤ diffusionProcessRule b N jsqPosition (Q₀ N ω) (E N ω) (M N ω) s 2}) atTop (𝓝 0) :=
  PowerOfDUniversality.Diffusion.JsqQ2D.jsqQ2 β hβ b hb k hk ν hJSQ d lam P Q₀ E M hseq t ht c hc
