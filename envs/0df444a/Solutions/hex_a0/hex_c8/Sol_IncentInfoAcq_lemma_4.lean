-- Prove2me | solution 1 for IncentInfoAcq.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:42:13.443513+00:00
-- url     : https://prove2.me/submissions/d6dd7bb4-7a1d-4d10-bce5-d1a1335f5fe4

import Mathlib
import Definitions.hex_e2.hex_73.Def_IncentInfoAcq_GeneralTransfer

import Theorems.hex_98.hex_3e.Thm_IncentInfoAcq_lemma_3

open IncentInfoAcq MeasureTheory Set Filter Topology

private lemma density_integrable {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {l : ℝ} (hl : 0 < l)
    (s : ℝ) : Integrable (fun x => sigDens ϕ x s l) :=
  ((hϕ.2.2.1.comp_mul_left' hl.ne').comp_sub_right s).const_mul l

private lemma payoff_continuous {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ → ℝ}
    (ht : IsGeneralTransfer t) {l : ℝ} (hl : 0 < l) :
    Continuous (fun p : ℝ × ℝ => generalPayoff ϕ t l p.1 p.2) := by
  let G := fun (p : ℝ × ℝ) (y : ℝ) => t (y+p.2) p.2 * sigDens ϕ (y+p.2) p.1 l
  have heq : (fun p : ℝ × ℝ => generalPayoff ϕ t l p.1 p.2) = fun p => ∫ y, G p y := by
    funext p
    exact (integral_add_right_eq_self (fun x => t x p.2 * sigDens ϕ x p.1 l) p.2).symm
  rw [heq]
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hc := hϕ.1.continuous
  have hn := hϕ.2.1
  let K := |p.2-p.1| + 1
  let B := fun y : ℝ => (Icc (-2*K) (2*K)).indicator (fun _ => l * ϕ 0) y + l * ϕ (l/2*y)
  have hB : Integrable B := by
    have h : IntegrableOn (fun _ : ℝ => l * ϕ 0) (Icc (-2*K) (2*K)) := integrableOn_const (by simp)
    exact (h.integrable_indicator measurableSet_Icc).add
      ((hϕ.2.2.1.comp_mul_left' (show l/2 ≠ 0 by positivity)).const_mul l)
  have hrad {x y : ℝ} (h : |x| ≤ |y|) : ϕ y ≤ ϕ x := by
    have habs (z : ℝ) : ϕ |z| = ϕ z := by
      rcases le_total 0 z with hz|hz
      · rw [abs_of_nonneg hz]
      · rw [abs_of_nonpos hz, hϕ.2.2.2.2.1]
    simpa only [habs] using hϕ.2.2.2.2.2 (abs_nonneg x) (abs_nonneg y) h
  refine tendsto_integral_filter_of_dominated_convergence (F := G) (f := G p) B ?_ ?_ hB ?_
  · exact Eventually.of_forall fun q => ((ht.1.comp (show Measurable (fun y => (y+q.2,q.2)) by fun_prop)).mul
      (show Measurable (fun y => sigDens ϕ (y+q.2) q.1 l) by unfold sigDens; fun_prop)).aestronglyMeasurable
  · have hk : ∀ᶠ q : ℝ × ℝ in 𝓝 p, |q.2-q.1| < K :=
      ((continuous_snd.sub continuous_fst).abs.continuousAt).eventually (gt_mem_nhds (show |p.2-p.1| < K by unfold K; linarith))
    filter_upwards [hk] with q hq
    refine Eventually.of_forall fun y => ?_
    obtain ⟨ht0,ht1⟩ := ht.2.1 (y+q.2) q.2
    have hsg : 0 ≤ sigDens ϕ (y+q.2) q.1 l := mul_nonneg hl.le (hn _)
    unfold G B
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 hsg)]
    refine (mul_le_of_le_one_left hsg ht1).trans ?_
    unfold sigDens
    by_cases hy : y ∈ Icc (-2*K) (2*K)
    · rw [indicator_of_mem hy]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hrad (by rw [abs_zero]; exact abs_nonneg _)) hl.le)
        (mul_nonneg hl.le (hn _))
    rw [indicator_of_notMem hy, zero_add]
    apply mul_le_mul_of_nonneg_left _ hl.le
    apply hrad
    rw [abs_mul, abs_mul, abs_of_pos hl, abs_of_pos (half_pos hl), div_mul_eq_mul_div, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hl.le
    have hle : 2*K < |y| := by
      by_contra! h
      exact hy ⟨by linarith [(abs_le.mp h).1], (abs_le.mp h).2⟩
    have htri := abs_sub (y+q.2-q.1) (q.2-q.1)
    rw [show y+q.2-q.1-(q.2-q.1) = y by ring] at htri
    linarith
  · refine Eventually.of_forall fun y => ?_
    have hty : Continuous (fun q : ℝ × ℝ => t (y+q.2) q.2) := (ht.2.2.1.continuous y).comp continuous_snd
    have hG : Continuous (fun q => G q y) := hty.mul (by unfold sigDens; fun_prop)
    exact hG.tendsto p

private lemma optimal_report {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ → ℝ}
    (ht : IsGeneralTransfer t) {l : ℝ} (hl : 0 < l) :
    ∃ a : ℝ → ℝ, Measurable a ∧ ∀ s, generalValue ϕ t l s = generalPayoff ϕ t l s (a s) := by
  classical
  let P := generalPayoff ϕ t l
  let C := {p : ℝ × ℝ | ∀ b, P p.1 b ≤ P p.1 p.2}
  have hC : IsClosed C := by
    have hP : Continuous (fun p : ℝ × ℝ => P p.1 p.2) := payoff_continuous hϕ ht hl
    unfold C
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun b => isClosed_le (hP.comp (continuous_fst.prodMk (continuous_const (y := b)))) hP
  have hex (s : ℝ) : ∃ z : ℝ, (s,z) ∈ C ∧ ∀ y : ℝ, (s,y) ∈ C → |z| ≤ |y| := by
    obtain ⟨a,ha⟩ := lemma_3 ϕ hϕ t ht s l hl
    have hca : (s,a) ∈ C := ha
    have hK : IsCompact (Icc (-|a|) |a| ∩ {b : ℝ | (s,b) ∈ C}) :=
      isCompact_Icc.inter_right (hC.preimage (continuous_const.prodMk continuous_id))
    obtain ⟨z,hz,hm⟩ := hK.exists_isMinOn ⟨a,abs_le.mp le_rfl,hca⟩ continuous_abs.continuousOn
    refine ⟨z,hz.2,fun y hy => ?_⟩
    rcases le_total |y| |a| with h|h
    · exact hm ⟨abs_le.mp h,hy⟩
    · exact (abs_le.mpr hz.1).trans h
  choose z hz hmin using hex
  let r := fun s => |z s|
  have hr : Measurable r := by
    apply measurable_of_Iic
    intro b
    let f := fun p : ℝ × Icc (-b) b => (p.1, (p.2 : ℝ))
    have heq : r ⁻¹' Iic b = Prod.fst '' (f ⁻¹' C) := by
      ext s
      constructor
      · intro hs
        exact ⟨(s,⟨z s,abs_le.mp hs⟩),hz s,rfl⟩
      · rintro ⟨⟨s',y⟩,hy,rfl⟩
        exact (hmin s' y hy).trans (abs_le.mpr y.property)
    rw [heq]
    exact (isClosedMap_fst_of_compactSpace _ (hC.preimage (show Continuous f by unfold f; fun_prop))).measurableSet
  let a := fun s => if (s,r s) ∈ C then r s else -r s
  refine ⟨a, Measurable.ite (hC.measurableSet.preimage (measurable_id.prodMk hr)) hr hr.neg, ?_⟩
  intro s
  have ha : (s,a s) ∈ C := by
    unfold a
    split
    · assumption
    · rename_i hh
      rcases le_total 0 (z s) with h|h
      · exact (hh (by simpa [r, abs_of_nonneg h] using hz s)).elim
      · simpa [r, abs_of_nonpos h] using hz s
  exact IsGreatest.csSup_eq ⟨⟨a s,rfl⟩, by rintro _ ⟨b,rfl⟩; exact ha b⟩

private lemma selected_payoff {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ → ℝ}
    (ht : IsGeneralTransfer t) {ν : Measure ℝ} [IsFiniteMeasure ν] {l : ℝ} (hl : 0 < l)
    {a : ℝ → ℝ} (ha : Measurable a) :
    Integrable (fun s => generalPayoff ϕ t l s (a s)) ν ∧
    (∫ s, generalPayoff ϕ t l s (a s) ∂ν) = ∫ x, (∫ s, t (x+s) (a s) ∂ν) * sigDens ϕ x 0 l := by
  let G := fun s x => t (x+s) (a s) * sigDens ϕ x 0 l
  have heq : (fun s => generalPayoff ϕ t l s (a s)) = fun s => ∫ x, G s x := by
    funext s
    unfold generalPayoff G
    rw [← integral_add_right_eq_self (fun x => t x (a s) * sigDens ϕ x s l) s]
    simp only [sigDens, add_sub_cancel_right, sub_zero]
  have hG : Integrable (Function.uncurry G) (ν.prod volume) := by
    refine ((density_integrable hϕ hl 0).comp_snd ν).mono' ?_ ?_
    · have hc := hϕ.1.continuous
      exact ((ht.1.comp ((measurable_snd.add measurable_fst).prodMk (ha.comp measurable_fst))).mul
        (show Measurable (fun p : ℝ × ℝ => sigDens ϕ p.2 0 l) by unfold sigDens; fun_prop)).aestronglyMeasurable
    · refine Eventually.of_forall fun ⟨s,x⟩ => ?_
      have hn : 0 ≤ sigDens ϕ x 0 l := mul_nonneg hl.le (hϕ.2.1 _)
      change ‖t (x+s) (a s) * sigDens ϕ x 0 l‖ ≤ sigDens ϕ x 0 l
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ht.2.1 _ _).1 hn)]
      exact mul_le_of_le_one_left hn (ht.2.1 _ _).2
  rw [heq]
  refine ⟨hG.integral_prod_left, ?_⟩
  rw [integral_integral_swap hG]
  simp only [G, integral_mul_const]

private lemma precision_at {F c : ℝ → ℝ} {l : ℝ}
    (h : IsGreatest {μ | IsBestPrecision F c μ} l) :
    precisionOf F c = if 0 ≤ F l - c l then l else 0 := by
  classical
  unfold precisionOf
  split
  · rename_i he
    obtain ⟨hmax,hpay⟩ := Classical.choose_spec he
    have hle := hmax.unique h
    rw [hle] at hpay ⊢
    exact (if_pos hpay).symm
  · rename_i he
    exact (if_neg (fun hp => he ⟨l,h,hp⟩)).symm

theorem solution (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (c : ℝ → ℝ)
    (hc : LowerSemicontinuousOn c (Set.Ici 0)) (A : Set ℝ) (hA : MeasurableSet A)
    (hA0 : 0 < MeasureTheory.volume A) (hA1 : MeasureTheory.volume A < ⊤) (t : ℝ → ℝ → ℝ)
    (ht : IsGeneralTransfer t) (hwp : WellPosedFor (EA ϕ A t) c) :
    ∃ tt : ℝ → ℝ, IsAdmissible tt ∧ inducedPrecisionGeneral ϕ c A t = inducedPrecisionHat ϕ c tt := by
  classical
  obtain ⟨l,hl⟩ := hwp
  have hbest : IsBestPrecision (EA ϕ A t) c l := hl.1
  let ν := volume.restrict A
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hA1.ne
  let m := (volume A).toReal
  have hm : 0 < m := ENNReal.toReal_pos hA0.ne' hA1.ne
  have hsel : ∃ a : ℝ → ℝ, Measurable a ∧ (0 < l → ∀ s, generalValue ϕ t l s = generalPayoff ϕ t l s (a s)) := by
    by_cases hp : 0 < l
    · obtain ⟨a,ha,ha'⟩ := optimal_report hϕ ht hp
      exact ⟨a,ha,fun _ => ha'⟩
    · exact ⟨fun _ => 0, measurable_const, fun h => (hp h).elim⟩
  obtain ⟨a,ha,hopt⟩ := hsel
  let tt := fun x => m⁻¹ * ∫ s, t (x+s) (a s) ∂ν
  have hmt : Measurable (Function.uncurry (fun x s => t (x+s) (a s))) :=
    ht.1.comp ((measurable_fst.add measurable_snd).prodMk (ha.comp measurable_snd))
  have hbound (x s : ℝ) : ‖t (x+s) (a s)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (ht.2.1 _ _).1]
    exact (ht.2.1 _ _).2
  have hms (x : ℝ) : Measurable (fun s => t (x+s) (a s)) :=
    ht.1.comp ((measurable_const.add measurable_id).prodMk ha)
  have had : IsAdmissible tt := by
    refine ⟨measurable_const.mul (hmt.stronglyMeasurable.integral_prod_right (ν := ν)).measurable, ?_, ?_⟩
    · intro x
      refine ⟨mul_nonneg (inv_nonneg.mpr hm.le) (integral_nonneg fun s => (ht.2.1 _ _).1), ?_⟩
      have hi : Integrable (fun s => t (x+s) (a s)) ν :=
        (integrable_const (1 : ℝ)).mono' (hms x).aestronglyMeasurable (Eventually.of_forall (hbound x))
      have hle := integral_mono hi (integrable_const (1 : ℝ)) (fun s => (ht.2.1 (x+s) (a s)).2)
      have hmass : (∫ _ : ℝ, (1 : ℝ) ∂ν) = m := by simp [ν, m, Measure.real]
      rw [hmass] at hle
      exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hm.le)).trans (inv_mul_cancel₀ hm.ne').le
    · have : (cocompact ℝ).IsCountablyGenerated := by rw [cocompact_eq_atBot_atTop]; infer_instance
      have htend : Tendsto (fun x => ∫ s, t (x+s) (a s) ∂ν) (cocompact ℝ) (𝓝 0) := by
        rw [← integral_zero ℝ ℝ (μ := ν)]
        refine tendsto_integral_filter_of_dominated_convergence (F := fun x s => t (x+s) (a s))
          (fun _ => 1) (Eventually.of_forall fun x => (hms x).aestronglyMeasurable)
          (Eventually.of_forall fun x => Eventually.of_forall (hbound x)) (integrable_const _) ?_
        refine Eventually.of_forall fun s => Metric.tendsto_nhds.mpr fun ε hε => ?_
        obtain ⟨K,hK⟩ := ht.2.2.2 ε hε
        filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (K + |a s - s|))] with x hx
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (ht.2.1 _ _).1]
        rw [Real.norm_eq_abs] at hx
        have hdist : K < |a s - (x+s)| := by
          rw [show a s - (x+s) = -(x-(a s-s)) by ring, abs_neg]
          linarith [abs_sub_abs_le_abs_sub x (a s-s)]
        simpa using hK (x+s) (a s-(x+s)) hdist
      simpa [tt] using htend.const_mul m⁻¹
  have hid (u : ℝ) (hu : 0 < u) : Ehat ϕ u tt = m⁻¹ * ∫ s, generalPayoff ϕ t u s (a s) ∂ν := by
    rw [Ehat, if_pos hu, reportPayoff, (selected_payoff hϕ ht (ν := ν) hu ha).2]
    simp only [tt, sub_zero, mul_assoc, integral_const_mul]
  have heq : Ehat ϕ l tt = EA ϕ A t l := by
    by_cases hp : 0 < l
    · rw [hid l hp, EA, if_pos hp, funext (hopt hp)]
    · simp [Ehat, EA, hp]
  have hle (u : ℝ) : Ehat ϕ u tt ≤ EA ϕ A t u := by
    by_cases hp : 0 < u
    · obtain ⟨b,hb,hval⟩ := optimal_report hϕ ht hp
      rw [hid u hp, EA, if_pos hp]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hm.le)
      have hi : Integrable (generalValue ϕ t u) ν := by
        rw [funext hval]
        exact (selected_payoff hϕ ht hp hb).1
      apply integral_mono (selected_payoff hϕ ht hp ha).1 hi
      intro s
      obtain ⟨z,hz⟩ := lemma_3 ϕ hϕ t ht s u hp
      have hm' : IsGreatest (range (generalPayoff ϕ t u s)) (generalPayoff ϕ t u s z) :=
        ⟨⟨z,rfl⟩, by rintro _ ⟨v,rfl⟩; exact hz v⟩
      exact (hz (a s)).trans hm'.csSup_eq.ge
    · simp [Ehat, EA, hp]
  have hg : IsGreatest {u | IsBestPrecision (fun v => Ehat ϕ v tt) c u} l := by
    refine ⟨⟨hbest.1, ?_⟩, ?_⟩
    · intro u hu
      dsimp only
      rw [heq]
      exact (sub_le_sub (hle u) le_rfl).trans (hbest.2 u hu)
    · intro u hu
      apply hl.2
      refine ⟨hu.1, fun v hv => (hbest.2 v hv).trans ?_⟩
      rw [← heq]
      exact (hu.2 l hbest.1).trans (sub_le_sub (hle u) le_rfl)
  refine ⟨tt,had,?_⟩
  unfold inducedPrecisionGeneral inducedPrecisionHat
  rw [precision_at hl, precision_at hg, heq]
