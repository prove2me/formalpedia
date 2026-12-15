-- Prove2me | solution 1 for ReferencePricing.Myopic.proposition1_myopic_vs_strategic
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:07:26.325032+00:00
-- url     : https://prove2.me/submissions/d14b1038-ae71-4603-9e20-8561ea1bc2fe

import Mathlib
import Definitions.hex_23.hex_86.Def_ReferencePricing_Myopic_Assumptions
import Definitions.hex_33.hex_fa.Def_ReferencePricing_Myopic_optPrice
import Definitions.hex_fc.hex_93.Def_ReferencePricing_Myopic_myopicPrice

open Filter Topology ReferencePricing.Myopic

lemma rpm_cvx {α a b pbar : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (ha : a ∈ Set.Icc (0:ℝ) pbar)
    (hb : b ∈ Set.Icc (0:ℝ) pbar) : α * a + (1 - α) * b ∈ Set.Icc (0:ℝ) pbar := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  constructor <;> nlinarith

lemma rpm_refPath_mem {α pbar r₀ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hr : r₀ ∈ Set.Icc (0:ℝ) pbar) (p : ℕ → ℝ) (hp : ∀ t, p t ∈ Set.Icc (0:ℝ) pbar) :
    ∀ t, refPath α r₀ p t ∈ Set.Icc (0:ℝ) pbar
  | 0 => hr
  | t + 1 => rpm_cvx hα₀ hα₁ (rpm_refPath_mem hα₀ hα₁ hr p hp t) (hp t)

lemma rpm_refPath_sub (α r r' : ℝ) (p : ℕ → ℝ) :
    ∀ t, refPath α r p t - refPath α r' p t = α ^ t * (r - r')
  | 0 => by simp [refPath]
  | t + 1 => by
    have ih := rpm_refPath_sub α r r' p t
    show α * refPath α r p t + (1 - α) * p t - (α * refPath α r' p t + (1 - α) * p t) = _
    rw [pow_succ]; linear_combination α * ih

section generic

variable (prof : ℝ → ℝ → ℝ) (α β pbar M : ℝ)

/-- standing hypotheses on a generic profit function -/
structure RPMHyp : Prop where
  hpbar : 0 < pbar
  hα₀ : 0 ≤ α
  hα₁ : α < 1
  hβ₀ : 0 < β
  hβ₁ : β < 1
  cont : Continuous (fun q : ℝ × ℝ => prof q.1 q.2)
  nonneg : ∀ p ∈ Set.Icc (0:ℝ) pbar, ∀ r ∈ Set.Icc (0:ℝ) pbar, 0 ≤ prof p r
  bdd : ∀ p ∈ Set.Icc (0:ℝ) pbar, ∀ r ∈ Set.Icc (0:ℝ) pbar, prof p r ≤ M
  mono : ∀ p ∈ Set.Icc (0:ℝ) pbar, ∀ r ∈ Set.Icc (0:ℝ) pbar, ∀ r' ∈ Set.Icc (0:ℝ) pbar,
    r ≤ r' → prof p r ≤ prof p r'

variable {prof α β pbar M}

noncomputable def rpmF (prof : ℝ → ℝ → ℝ) (α β pbar : ℝ) (s : ℕ → Set.Icc (0:ℝ) pbar) (r : ℝ) : ℝ :=
  ∑' t, β ^ t * prof (s t) (refPath α r (fun u => (s u : ℝ)) t)

lemma rpm_path_mem (H : RPMHyp prof α β pbar M) (s : ℕ → Set.Icc (0:ℝ) pbar) {r : ℝ}
    (hr : r ∈ Set.Icc (0:ℝ) pbar) (t : ℕ) :
    refPath α r (fun u => (s u : ℝ)) t ∈ Set.Icc (0:ℝ) pbar :=
  rpm_refPath_mem H.hα₀ H.hα₁ hr _ (fun u => (s u).2) t

lemma rpm_summable (H : RPMHyp prof α β pbar M) (s : ℕ → Set.Icc (0:ℝ) pbar) {r : ℝ}
    (hr : r ∈ Set.Icc (0:ℝ) pbar) :
    Summable (fun t => β ^ t * prof (s t) (refPath α r (fun u => (s u : ℝ)) t)) := by
  refine Summable.of_nonneg_of_le (fun t => ?_) (fun t => ?_)
    ((summable_geometric_of_lt_one H.hβ₀.le H.hβ₁).mul_left M)
  · exact mul_nonneg (pow_nonneg H.hβ₀.le t) (H.nonneg _ (s t).2 _ (rpm_path_mem H s hr t))
  · rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (H.bdd _ (s t).2 _ (rpm_path_mem H s hr t))
      (pow_nonneg H.hβ₀.le t)

lemma rpm_F_le (H : RPMHyp prof α β pbar M) (s : ℕ → Set.Icc (0:ℝ) pbar) {r : ℝ}
    (hr : r ∈ Set.Icc (0:ℝ) pbar) : rpmF prof α β pbar s r ≤ M * (1 - β)⁻¹ := by
  unfold rpmF
  rw [← tsum_geometric_of_lt_one H.hβ₀.le H.hβ₁, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun t => ?_) (rpm_summable H s hr)
    ((summable_geometric_of_lt_one H.hβ₀.le H.hβ₁).mul_left M)
  rw [mul_comm M]
  exact mul_le_mul_of_nonneg_left (H.bdd _ (s t).2 _ (rpm_path_mem H s hr t))
      (pow_nonneg H.hβ₀.le t)

lemma rpm_bddAbove (H : RPMHyp prof α β pbar M) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) pbar) :
    BddAbove (Set.range fun s => rpmF prof α β pbar s r) :=
  ⟨M * (1 - β)⁻¹, by rintro _ ⟨s, rfl⟩; exact rpm_F_le H s hr⟩

lemma rpm_value_eq : value prof α β pbar = fun r => ⨆ s, rpmF prof α β pbar s r := rfl

lemma rpm_nonempty (H : RPMHyp prof α β pbar M) : Nonempty (ℕ → Set.Icc (0:ℝ) pbar) :=
  ⟨fun _ => ⟨0, le_rfl, H.hpbar.le⟩⟩

lemma rpm_value_mono (H : RPMHyp prof α β pbar M) {r r' : ℝ} (hr : r ∈ Set.Icc (0:ℝ) pbar)
    (hr' : r' ∈ Set.Icc (0:ℝ) pbar) (hle : r ≤ r') :
    value prof α β pbar r ≤ value prof α β pbar r' := by
  have := rpm_nonempty H
  rw [rpm_value_eq]
  refine ciSup_le fun s => le_trans ?_ (le_ciSup (rpm_bddAbove H hr') s)
  refine Summable.tsum_le_tsum (fun t => ?_) (rpm_summable H s hr) (rpm_summable H s hr')
  refine mul_le_mul_of_nonneg_left (H.mono _ (s t).2 _ (rpm_path_mem H s hr t) _
    (rpm_path_mem H s hr' t) ?_) (pow_nonneg H.hβ₀.le t)
  have := rpm_refPath_sub α r' r (fun u => (s u : ℝ)) t
  have h2 : 0 ≤ α ^ t * (r' - r) := mul_nonneg (pow_nonneg H.hα₀ t) (by linarith)
  linarith

lemma rpm_value_close (H : RPMHyp prof α β pbar M) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : ∀ x ∈ Set.Icc (0:ℝ) pbar ×ˢ Set.Icc (0:ℝ) pbar,
      ∀ y ∈ Set.Icc (0:ℝ) pbar ×ˢ Set.Icc (0:ℝ) pbar,
      dist x y < δ → dist (prof x.1 x.2) (prof y.1 y.2) < ε)
    {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) pbar) (hy : y ∈ Set.Icc (0:ℝ) pbar) (hxy : dist x y < δ) :
    value prof α β pbar x ≤ value prof α β pbar y + ε * (1 - β)⁻¹ := by
  have := rpm_nonempty H
  rw [rpm_value_eq]
  refine ciSup_le fun s => ?_
  have hle : rpmF prof α β pbar s x ≤ rpmF prof α β pbar s y + ε * (1 - β)⁻¹ := by
    unfold rpmF
    rw [← tsum_geometric_of_lt_one H.hβ₀.le H.hβ₁, ← tsum_mul_left,
      ← Summable.tsum_add (rpm_summable H s hy)
        ((summable_geometric_of_lt_one H.hβ₀.le H.hβ₁).mul_left ε)]
    refine Summable.tsum_le_tsum (fun t => ?_) (rpm_summable H s hx)
      ((rpm_summable H s hy).add ((summable_geometric_of_lt_one H.hβ₀.le H.hβ₁).mul_left ε))
    have hd := hδ ((s t : ℝ), refPath α x (fun u => (s u : ℝ)) t)
      ⟨(s t).2, rpm_path_mem H s hx t⟩ ((s t : ℝ), refPath α y (fun u => (s u : ℝ)) t)
      ⟨(s t).2, rpm_path_mem H s hy t⟩ (by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, rpm_refPath_sub, abs_mul, abs_pow]
        refine lt_of_le_of_lt ?_ hxy
        rw [Real.dist_eq]
        refine max_le (abs_nonneg _) (le_trans (mul_le_mul_of_nonneg_right
          (pow_le_one₀ (abs_nonneg α) (by rw [abs_of_nonneg H.hα₀]; exact H.hα₁.le))
          (abs_nonneg _)) (by simp)))
    rw [Real.dist_eq] at hd
    have := (abs_lt.mp hd).2
    have hb := pow_nonneg H.hβ₀.le t
    nlinarith
  exact le_trans hle (by have := le_ciSup (rpm_bddAbove H hy) s; simp only; linarith)

lemma rpm_value_cont (H : RPMHyp prof α β pbar M) :
    ContinuousOn (value prof α β pbar) (Set.Icc (0:ℝ) pbar) := by
  have huc : UniformContinuousOn (fun q : ℝ × ℝ => prof q.1 q.2)
      (Set.Icc (0:ℝ) pbar ×ˢ Set.Icc (0:ℝ) pbar) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous H.cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  have h1β : 0 < 1 - β := by linarith [H.hβ₁]
  obtain ⟨δ, hδ, hδ'⟩ := huc (ε * (1 - β) / 2) (by positivity)
  refine ⟨δ, hδ, fun a ha hab => ?_⟩
  have e : ε * (1 - β) / 2 * (1 - β)⁻¹ = ε / 2 := by field_simp
  have h1 := rpm_value_close H (by positivity) hδ' ha hb hab
  have h2 := rpm_value_close H (by positivity) hδ' hb ha (by rwa [dist_comm])
  rw [e] at h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith


lemma rpm_contp (H : RPMHyp prof α β pbar M) (r : ℝ) : Continuous (fun p => prof p r) :=
  H.cont.comp (continuous_id.prodMk continuous_const)

lemma rpm_myo_mem (H : RPMHyp prof α β pbar M) (r : ℝ) :
    myopicPrice prof pbar r ∈
      {p | p ∈ Set.Icc (0 : ℝ) pbar ∧ ∀ p' ∈ Set.Icc (0 : ℝ) pbar, prof p' r ≤ prof p r} := by
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 H.hpbar.le)
    (rpm_contp H r).continuousOn
  have hcl : IsClosed
      {p | p ∈ Set.Icc (0 : ℝ) pbar ∧ ∀ p' ∈ Set.Icc (0 : ℝ) pbar, prof p' r ≤ prof p r} := by
    have : IsClosed (Set.Icc (0:ℝ) pbar ∩ {p | ∀ p' ∈ Set.Icc (0 : ℝ) pbar, prof p' r ≤ prof p r}) := by
      refine isClosed_Icc.inter ?_
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun p' => isClosed_iInter fun _ =>
        isClosed_le continuous_const (rpm_contp H r)
    exact this
  exact hcl.csSup_mem ⟨x, hx, isMaxOn_iff.mp hmax⟩ ⟨pbar, fun p hp => hp.1.2⟩

lemma rpm_W_exists (H : RPMHyp prof α β pbar M) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) pbar) :
    ∃ q ∈ Set.Icc (0 : ℝ) pbar, ∀ p' ∈ Set.Icc (0 : ℝ) pbar,
      bellmanObjective prof α β pbar p' r ≤ bellmanObjective prof α β pbar q r := by
  have hc : ContinuousOn (fun p => bellmanObjective prof α β pbar p r) (Set.Icc (0:ℝ) pbar) := by
    unfold bellmanObjective
    refine (rpm_contp H r).continuousOn.add (continuousOn_const.mul ?_)
    refine (rpm_value_cont H).comp (by fun_prop) (fun p hp => rpm_cvx H.hα₀ H.hα₁ hr hp)
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 H.hpbar.le) hc
  exact ⟨x, hx, isMaxOn_iff.mp hmax⟩

lemma rpm_opt_mem (H : RPMHyp prof α β pbar M) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) pbar) :
    optPrice prof α β pbar r ∈ Set.Icc (0:ℝ) pbar := by
  obtain ⟨q, hq, hqm⟩ := rpm_W_exists H hr
  unfold optPrice
  constructor
  · exact le_trans hq.1 (le_csSup ⟨pbar, fun p hp => hp.1.2⟩ ⟨hq, hqm⟩)
  · exact csSup_le ⟨q, hq, hqm⟩ fun p hp => hp.1.2

lemma rpm_part1 (H : RPMHyp prof α β pbar M) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) pbar) :
    myopicPrice prof pbar r ≤ optPrice prof α β pbar r := by
  obtain ⟨q, hq, hqm⟩ := rpm_W_exists H hr
  obtain ⟨hm, hmm⟩ := rpm_myo_mem H r
  have hbdd : BddAbove {p | p ∈ Set.Icc (0 : ℝ) pbar ∧ ∀ p' ∈ Set.Icc (0 : ℝ) pbar,
      bellmanObjective prof α β pbar p' r ≤ bellmanObjective prof α β pbar p r} :=
    ⟨pbar, fun p hp => hp.1.2⟩
  unfold optPrice
  rcases le_or_gt (myopicPrice prof pbar r) q with h | h
  · exact le_trans h (le_csSup hbdd ⟨hq, hqm⟩)
  · refine le_csSup hbdd ⟨hm, fun p' hp' => le_trans (hqm p' hp') ?_⟩
    unfold bellmanObjective
    have h1 := hmm q hq
    have h2 := rpm_value_mono H (rpm_cvx H.hα₀ H.hα₁ hr hq) (rpm_cvx H.hα₀ H.hα₁ hr hm)
      (by nlinarith [H.hα₁])
    have := H.hβ₀
    nlinarith

lemma rpm_myo_monotone (H : RPMHyp prof α β pbar M)
    (hsm : ∀ p₁ ∈ Set.Icc (0 : ℝ) pbar, ∀ p₂ ∈ Set.Icc (0 : ℝ) pbar,
      ∀ r₁ ∈ Set.Icc (0 : ℝ) pbar, ∀ r₂ ∈ Set.Icc (0 : ℝ) pbar, p₁ ≤ p₂ → r₁ ≤ r₂ →
      prof p₂ r₁ + prof p₁ r₂ ≤ prof p₂ r₂ + prof p₁ r₁) :
    MonotoneOn (myopicPrice prof pbar) (Set.Icc (0:ℝ) pbar) := by
  intro r₁ hr₁ r₂ hr₂ hle
  obtain ⟨h1, h1m⟩ := rpm_myo_mem H r₁
  obtain ⟨h2, h2m⟩ := rpm_myo_mem H r₂
  by_contra hlt
  push Not at hlt
  have key := hsm _ h2 _ h1 _ hr₁ _ hr₂ hlt.le hle
  have a := h1m _ h2
  have hin : myopicPrice prof pbar r₁ ∈
      {p | p ∈ Set.Icc (0 : ℝ) pbar ∧ ∀ p' ∈ Set.Icc (0 : ℝ) pbar, prof p' r₂ ≤ prof p r₂} :=
    ⟨h1, fun p' hp' => le_trans (h2m p' hp') (by linarith)⟩
  have := le_csSup (⟨pbar, fun p hp => hp.1.2⟩ : BddAbove
      {p | p ∈ Set.Icc (0 : ℝ) pbar ∧ ∀ p' ∈ Set.Icc (0 : ℝ) pbar, prof p' r₂ ≤ prof p r₂}) hin
  exact absurd this (not_le.mpr hlt)

lemma rpm_myo_icc (H : RPMHyp prof α β pbar M) (r : ℝ) :
    myopicPrice prof pbar r ∈ Set.Icc (0:ℝ) pbar := (rpm_myo_mem H r).1

lemma rpm_state_mem (H : RPMHyp prof α β pbar M) {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Icc (0:ℝ) pbar) :
    ∀ t, myopicState prof α pbar r₀ t ∈ Set.Icc (0:ℝ) pbar
  | 0 => hr₀
  | t + 1 => rpm_cvx H.hα₀ H.hα₁ (rpm_state_mem H hr₀ t) (rpm_myo_icc H _)

lemma rpm_part2 (H : RPMHyp prof α β pbar M)
    (hmon : MonotoneOn (myopicPrice prof pbar) (Set.Icc (0:ℝ) pbar))
    {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Icc (0:ℝ) pbar) (t : ℕ) :
    myopicPricePath prof α pbar r₀ t ≤ pricePath prof α β pbar r₀ t := by
  have key : ∀ t, statePath prof α β pbar r₀ t ∈ Set.Icc (0:ℝ) pbar ∧
      myopicState prof α pbar r₀ t ≤ statePath prof α β pbar r₀ t := by
    intro t
    induction t with
    | zero => exact ⟨hr₀, le_rfl⟩
    | succ t ih =>
      obtain ⟨hm, hle⟩ := ih
      have hs := rpm_state_mem H hr₀ t
      refine ⟨rpm_cvx H.hα₀ H.hα₁ hm (rpm_opt_mem H hm), ?_⟩
      show α * myopicState prof α pbar r₀ t +
          (1 - α) * myopicPrice prof pbar (myopicState prof α pbar r₀ t) ≤
        α * statePath prof α β pbar r₀ t + (1 - α) * optPrice prof α β pbar (statePath prof α β pbar r₀ t)
      have h1 := hmon hs hm hle
      have h2 := rpm_part1 H hm
      have := H.hα₁
      have := H.hα₀
      nlinarith
  obtain ⟨hm, hle⟩ := key t
  exact le_trans (hmon (rpm_state_mem H hr₀ t) hm hle) (rpm_part1 H hm)

lemma rpm_limit (H : RPMHyp prof α β pbar M) {r₀ A L : ℝ} (hr₀ : r₀ ∈ Set.Icc (0:ℝ) pbar)
    (hA : Tendsto (myopicState prof α pbar r₀) atTop (𝓝 A))
    (hL : Tendsto (myopicPricePath prof α pbar r₀) atTop (𝓝 L)) :
    L ∈ Set.Icc (0:ℝ) pbar ∧ ∀ p' ∈ Set.Icc (0:ℝ) pbar, prof p' L ≤ prof L L := by
  have hA1 : Tendsto (fun t => myopicState prof α pbar r₀ (t + 1)) atTop (𝓝 A) :=
    (tendsto_add_atTop_iff_nat 1).mpr hA
  have hA2 : Tendsto (fun t => myopicState prof α pbar r₀ (t + 1)) atTop
      (𝓝 (α * A + (1 - α) * L)) :=
    (tendsto_const_nhds.mul hA).add (tendsto_const_nhds.mul hL)
  have hAL := tendsto_nhds_unique hA1 hA2
  have hAeq : A = L := by
    have := H.hα₁
    have h3 : (1 - α) * (A - L) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h | h <;> linarith
  subst hAeq
  have hLmem : A ∈ Set.Icc (0:ℝ) pbar :=
    isClosed_Icc.mem_of_tendsto hL (Eventually.of_forall fun t => rpm_myo_icc H _)
  refine ⟨hLmem, fun p' hp' => ?_⟩
  have h1 : Tendsto (fun t => prof p' (myopicState prof α pbar r₀ t)) atTop (𝓝 (prof p' A)) :=
    ((H.cont.comp (continuous_const.prodMk continuous_id)).tendsto A).comp hA
  have h2 : Tendsto (fun t => prof (myopicPricePath prof α pbar r₀ t)
      (myopicState prof α pbar r₀ t)) atTop (𝓝 (prof A A)) :=
    (H.cont.tendsto (A, A)).comp (hL.prodMk_nhds hA)
  exact le_of_tendsto_of_tendsto' h1 h2 fun t => (rpm_myo_mem H _).2 p' hp'

lemma rpm_conv (H : RPMHyp prof α β pbar M)
    (hmon : MonotoneOn (myopicPrice prof pbar) (Set.Icc (0:ℝ) pbar))
    {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Icc (0:ℝ) pbar) :
    ∃ L, (L ∈ Set.Icc (0:ℝ) pbar ∧ ∀ p' ∈ Set.Icc (0:ℝ) pbar, prof p' L ≤ prof L L) ∧
      (Monotone (myopicPricePath prof α pbar r₀) ∨ Antitone (myopicPricePath prof α pbar r₀)) ∧
      Tendsto (myopicPricePath prof α pbar r₀) atTop (𝓝 L) := by
  set rs := myopicState prof α pbar r₀ with hrs
  have hmem := rpm_state_mem H hr₀
  have hrec : ∀ t, rs (t + 1) = α * rs t + (1 - α) * myopicPrice prof pbar (rs t) :=
    fun t => rfl
  have hpp : myopicPricePath prof α pbar r₀ = fun t => myopicPrice prof pbar (rs t) := rfl
  have hbA : BddAbove (Set.range rs) := ⟨pbar, by rintro _ ⟨t, rfl⟩; exact (hmem t).2⟩
  have hbB : BddBelow (Set.range rs) := ⟨0, by rintro _ ⟨t, rfl⟩; exact (hmem t).1⟩
  have hpA : BddAbove (Set.range (myopicPricePath prof α pbar r₀)) :=
    ⟨pbar, by rintro _ ⟨t, rfl⟩; exact (rpm_myo_icc H _).2⟩
  have hpB : BddBelow (Set.range (myopicPricePath prof α pbar r₀)) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact (rpm_myo_icc H _).1⟩
  have := H.hα₁
  have := H.hα₀
  rcases le_total (rs 0) (rs 1) with h01 | h10
  · have hstep : ∀ t, rs t ≤ rs (t + 1) := by
      intro t
      induction t with
      | zero => exact h01
      | succ t ih =>
        have h' : myopicPrice prof pbar (rs t) ≤ myopicPrice prof pbar (rs (t+1)) :=
          hmon (hmem t) (hmem (t+1)) ih
        have e2 := hrec t
        have h3 : rs t ≤ myopicPrice prof pbar (rs t) := by
          have h4 : (1 - α) * rs t ≤ (1 - α) * myopicPrice prof pbar (rs t) := by linarith
          exact le_of_mul_le_mul_left h4 (by linarith)
        rw [hrec (t + 1)]
        have h5 : rs (t+1) ≤ myopicPrice prof pbar (rs (t+1)) := by nlinarith
        nlinarith
    have hm : Monotone rs := monotone_nat_of_le_succ hstep
    have hpm : Monotone (myopicPricePath prof α pbar r₀) := by
      rw [hpp]; exact fun a b hab => hmon (hmem a) (hmem b) (hm hab)
    have hL := tendsto_atTop_ciSup hpm hpA
    exact ⟨_, rpm_limit H hr₀ (tendsto_atTop_ciSup hm hbA) hL, Or.inl hpm, hL⟩
  · have hstep : ∀ t, rs (t + 1) ≤ rs t := by
      intro t
      induction t with
      | zero => exact h10
      | succ t ih =>
        have h' : myopicPrice prof pbar (rs (t+1)) ≤ myopicPrice prof pbar (rs t) :=
          hmon (hmem (t+1)) (hmem t) ih
        have e2 := hrec t
        have h3 : myopicPrice prof pbar (rs t) ≤ rs t := by
          have h4 : (1 - α) * myopicPrice prof pbar (rs t) ≤ (1 - α) * rs t := by linarith
          exact le_of_mul_le_mul_left h4 (by linarith)
        rw [hrec (t + 1)]
        have h5 : myopicPrice prof pbar (rs (t+1)) ≤ rs (t+1) := by nlinarith
        nlinarith
    have hm : Antitone rs := antitone_nat_of_succ_le hstep
    have hpm : Antitone (myopicPricePath prof α pbar r₀) := by
      rw [hpp]; exact fun a b hab => hmon (hmem b) (hmem a) (hm hab)
    have hL := tendsto_atTop_ciInf hpm hpB
    exact ⟨_, rpm_limit H hr₀ (tendsto_atTop_ciInf hm hbB) hL, Or.inr hpm, hL⟩

lemma rpm_part3 (H : RPMHyp prof α β pbar M)
    (hmon : MonotoneOn (myopicPrice prof pbar) (Set.Icc (0:ℝ) pbar))
    (hfix : ∀ a ∈ Set.Icc (0:ℝ) pbar, ∀ b ∈ Set.Icc (0:ℝ) pbar, a < b →
      (∀ p' ∈ Set.Icc (0:ℝ) pbar, prof p' a ≤ prof a a) →
      (∀ p' ∈ Set.Icc (0:ℝ) pbar, prof p' b ≤ prof b b) → False) :
    ∃ pM ∈ Set.Icc (0 : ℝ) pbar, ∀ r₀ ∈ Set.Icc (0 : ℝ) pbar,
      (Monotone (myopicPricePath prof α pbar r₀) ∨ Antitone (myopicPricePath prof α pbar r₀)) ∧
        Tendsto (myopicPricePath prof α pbar r₀) atTop (𝓝 pM) := by
  obtain ⟨L0, ⟨hL0, hf0⟩, -, -⟩ := rpm_conv H hmon (r₀ := 0) ⟨le_rfl, H.hpbar.le⟩
  refine ⟨L0, hL0, fun r₀ hr₀ => ?_⟩
  obtain ⟨L, ⟨hL, hf⟩, hmono, htend⟩ := rpm_conv H hmon hr₀
  rcases lt_trichotomy L L0 with h | h | h
  · exact (hfix L hL L0 hL0 h hf hf0).elim
  · exact ⟨hmono, h ▸ htend⟩
  · exact (hfix L0 hL0 L hL h hf0 hf).elim

end generic

lemma rpm_der_right {g : ℝ → ℝ} {g' a c : ℝ} (h : HasDerivAt g g' a) (hac : a < c)
    (hmax : ∀ y ∈ Set.Ioo a c, g y ≤ g a) : g' ≤ 0 := by
  refine le_of_tendsto h.tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hac)] with t ht
  have := hmax (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht.1.le) (by linarith)

lemma rpm_der_left {g : ℝ → ℝ} {g' a c : ℝ} (h : HasDerivAt g g' a) (hca : c < a)
    (hmax : ∀ y ∈ Set.Ioo c a, g y ≤ g a) : 0 ≤ g' := by
  refine ge_of_tendsto h.tendsto_slope_zero_left ?_
  filter_upwards [Ioo_mem_nhdsLT (sub_neg.2 hca)] with t ht
  have := hmax (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 ht.2.le) (by linarith)

lemma rpm_hasDeriv {d : ℝ → ℝ} {R : ℝ → ℝ → ℝ} (hd : Differentiable ℝ d) (hA2 : Assumption2 R)
    (hR0 : ∀ r, R 0 r = 0) (r : ℝ) :
    HasDerivAt (fun p => profit d R p r) (deriv (baseProfit d) r - r * refSlope R r) r := by
  have e : (fun p => profit d R p r) = fun p => baseProfit d p + p * R (r - p) r := by
    funext p; unfold profit demand baseProfit; ring
  rw [e]
  have hb : DifferentiableAt ℝ (baseProfit d) r := by
    have : DifferentiableAt ℝ (fun p => p * d p) r := differentiableAt_id.mul (hd r)
    exact this
  have hdiff : DifferentiableAt ℝ (fun x => R x r) 0 := by
    have hpm : DifferentiableAt ℝ (fun x : ℝ => (x, r)) (0:ℝ) := by fun_prop
    have := (hA2.1 (0, r)).comp (0:ℝ) hpm
    exact this
  have hR : HasDerivAt (fun x => R x r) (refSlope R r) (r - r) := by
    rw [sub_self]; exact hdiff.hasDerivAt
  have hc := hR.comp r ((hasDerivAt_const r r).sub (hasDerivAt_id r))
  have h2 : HasDerivAt (fun p => baseProfit d p + p * R (r - p) r)
      (deriv (baseProfit d) r + (1 * R (r - r) r + r * (refSlope R r * (0 - 1)))) r :=
    hb.hasDerivAt.add ((hasDerivAt_id' r).mul hc)
  refine h2.congr_deriv ?_
  rw [sub_self, hR0]; ring

lemma rpm_profit_hyp {d : ℝ → ℝ} {R : ℝ → ℝ → ℝ} {α β pbar : ℝ}
    (hpbar : 0 < pbar) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hd : Differentiable ℝ d) (hA1 : Assumption1 d R pbar) (hA2 : Assumption2 R) :
    ∃ M, RPMHyp (profit d R) α β pbar M := by
  obtain ⟨Md, hMd⟩ := hA1.demand_bounded
  refine ⟨pbar * Md, hpbar, hα₀, hα₁, hβ₀, hβ₁, ?_, ?_, ?_, ?_⟩
  · have hR : Continuous (Function.uncurry R) := hA2.1.continuous
    unfold profit demand
    exact continuous_fst.mul ((hd.continuous.comp continuous_fst).add
      (hR.comp ((continuous_snd.sub continuous_fst).prodMk continuous_snd)))
  · intro p hp r hr
    exact mul_nonneg hp.1 (hA1.demand_nonneg p hp r hr)
  · intro p hp r hr
    have h1 := hA1.demand_nonneg p hp r hr
    have h2 := hMd p hp r hr
    unfold profit
    nlinarith [hp.1, hp.2]
  · intro p hp r hr r' hr' hle
    exact mul_le_mul_of_nonneg_left (hA1.demand_monotone_ref p hp hr hr' hle) hp.1

theorem solution (d : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (α β pbar : ℝ)
    (hpbar : 0 < pbar) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hR0 : ∀ r, R 0 r = 0) (hd : Differentiable ℝ d)
    (hA1 : Assumption1 d R pbar) (hA2 : Assumption2 R) (hA3 : Assumption3 d R pbar) :
    (∀ r ∈ Set.Icc (0 : ℝ) pbar,
        myopicPrice (profit d R) pbar r ≤ optPrice (profit d R) α β pbar r) ∧
      (∀ r₀ ∈ Set.Icc (0 : ℝ) pbar, ∀ t : ℕ,
        myopicPricePath (profit d R) α pbar r₀ t ≤ pricePath (profit d R) α β pbar r₀ t) ∧
      (∃ pM ∈ Set.Icc (0 : ℝ) pbar, ∀ r₀ ∈ Set.Icc (0 : ℝ) pbar,
        (Monotone (myopicPricePath (profit d R) α pbar r₀) ∨
            Antitone (myopicPricePath (profit d R) α pbar r₀)) ∧
          Tendsto (myopicPricePath (profit d R) α pbar r₀) atTop (𝓝 pM)) := by
  obtain ⟨M, H⟩ := rpm_profit_hyp hpbar hα₀ hα₁ hβ₀ hβ₁ hd hA1 hA2
  have hsm : ∀ p₁ ∈ Set.Icc (0 : ℝ) pbar, ∀ p₂ ∈ Set.Icc (0 : ℝ) pbar,
      ∀ r₁ ∈ Set.Icc (0 : ℝ) pbar, ∀ r₂ ∈ Set.Icc (0 : ℝ) pbar, p₁ ≤ p₂ → r₁ ≤ r₂ →
      profit d R p₂ r₁ + profit d R p₁ r₂ ≤ profit d R p₂ r₂ + profit d R p₁ r₁ := by
    intro p₁ hp₁ p₂ hp₂ r₁ hr₁ r₂ hr₂ h1 h2
    have := hA3.refProfit_supermodular p₁ hp₁ p₂ hp₂ r₁ hr₁ r₂ hr₂ h1 h2
    unfold profit demand
    unfold refProfit at this
    nlinarith
  have hmon := rpm_myo_monotone H hsm
  refine ⟨fun r hr => rpm_part1 H hr, fun r₀ hr₀ t => rpm_part2 H hmon hr₀ t,
    rpm_part3 H hmon ?_⟩
  intro a ha b hb hab hfa hfb
  have h1 := rpm_der_right (rpm_hasDeriv hd hA2 hR0 a) hab
    (fun y hy => hfa y ⟨by linarith [hy.1, ha.1], by linarith [hy.2, hb.2]⟩)
  have h2 := rpm_der_left (rpm_hasDeriv hd hA2 hR0 b) hab
    (fun y hy => hfb y ⟨by linarith [hy.1, ha.1], by linarith [hy.2, hb.2]⟩)
  have h3 := hA3.marginal_strictAnti ha hb hab
  simp only at h3
  linarith
