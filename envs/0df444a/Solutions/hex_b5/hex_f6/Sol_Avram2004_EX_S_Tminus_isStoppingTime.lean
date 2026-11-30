-- Prove2me | solution 1 for Avram2004.EX.S_Tminus_isStoppingTime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:05:03.770129+00:00
-- url     : https://prove2.me/submissions/780a9867-8fa0-4d0b-b6a3-d216b3fd15ac

import Definitions.hex_4a.hex_cf.Def_Avram2004_EX_Defs

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.INFRA

open Avram2004.Markov92562e40

lemma iInf_coe_of_nonempty (S : Set ℝ≥0) (hS : S.Nonempty) :
    (⨅ t ∈ S, (t : WithTop ℝ≥0)) = ((sInf S : ℝ≥0) : WithTop ℝ≥0) := by
  rw [← sInf_image, WithTop.coe_sInf' hS (OrderBot.bddBelow S)]

lemma iInf_coe_of_empty (S : Set ℝ≥0) (hS : S = ∅) :
    (⨅ t ∈ S, (t : WithTop ℝ≥0)) = ⊤ := by
  rw [← sInf_image, hS]; simp

lemma of_iInf_coe_eq (S : Set ℝ≥0) (t₀ : ℝ≥0)
    (h : (⨅ t ∈ S, (t : WithTop ℝ≥0)) = (t₀ : WithTop ℝ≥0)) : S.Nonempty ∧ t₀ = sInf S := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [iInf_coe_of_empty S hS] at h; exact absurd h WithTop.top_ne_coe
  · refine ⟨hS, ?_⟩
    rw [iInf_coe_of_nonempty S hS] at h
    exact (WithTop.coe_injective h).symm

lemma le_at_sInf (f : ℝ≥0 → ℝ) (hrc : ∀ t, ContinuousWithinAt f (Set.Ici t) t) (a : ℝ)
    (S : Set ℝ≥0) (hS : S.Nonempty) (hsub : ∀ t ∈ S, f t ≤ a) : f (sInf S) ≤ a := by
  by_contra h
  push Not at h
  have hev : ∀ᶠ t in 𝓝[≥] (sInf S), a < f t := (hrc _).eventually (lt_mem_nhds h)
  obtain ⟨u, hu, hsub'⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hev
  have hut : u ≤ sInf S := by
    apply le_csInf hS
    intro x hx
    by_contra hxu
    push Not at hxu
    have hx1 : sInf S ≤ x := csInf_le (OrderBot.bddBelow S) hx
    exact absurd (hsub x hx) (not_le.mpr (hsub' ⟨hx1, hxu⟩))
  exact absurd hu (not_lt.mpr hut)

theorem S_Tminus_le_pf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (x a : ℝ) (ω : Ω) (t : ℝ≥0)
    (ht : Exit.Tminus x X a ω = (t : WithTop ℝ≥0)) : x + X t ω ≤ a := by
  obtain ⟨hne, rfl⟩ := of_iInf_coe_eq _ t ht
  exact le_at_sInf (fun r => x + X r ω)
    (fun r => continuousWithinAt_const.add (hX.right_continuous ω r)) a _ hne (fun s hs => hs.2)

theorem S_Tplus_creep_pf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) {x b : ℝ} (hxb : x < b) (ω : Ω) (t : ℝ≥0)
    (ht : Exit.Tplus x X b ω = (t : WithTop ℝ≥0)) : x + X t ω = b := by
  obtain ⟨hne, rfl⟩ := of_iInf_coe_eq _ t ht
  set S := {t : ℝ≥0 | 0 < t ∧ b ≤ x + X t ω}
  have hge : b ≤ x + X (sInf S) ω := by
    have := le_at_sInf (fun r => -(x + X r ω))
      (fun r => (continuousWithinAt_const.add (hX.right_continuous ω r)).neg) (-b) S hne
      (fun s hs => by simp only [neg_le_neg_iff]; exact hs.2)
    simpa using this
  have hpos : 0 < sInf S := by
    rcases eq_or_lt_of_le (zero_le : (0:ℝ≥0) ≤ sInf S) with h | h
    · rw [← h, hX.start_zero] at hge; linarith
    · exact h
  have hbefore : ∀ s, s < sInf S → x + X s ω < b := by
    intro s hs
    rcases eq_or_lt_of_le (zero_le : (0:ℝ≥0) ≤ s) with h | h
    · rw [← h, hX.start_zero]; linarith
    · by_contra hc
      push Not at hc
      exact absurd (csInf_le (OrderBot.bddBelow S) ⟨h, hc⟩) (not_le.mpr hs)
  obtain ⟨l, hl⟩ := hX.left_limits ω _ hpos
  have : (𝓝[<] (sInf S)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
  have hlim : Function.leftLim (fun r => X r ω) (sInf S) = l := leftLim_eq_of_tendsto hl
  have hla : x + l ≤ b := by
    have : Tendsto (fun r => x + X r ω) (𝓝[<] (sInf S)) (𝓝 (x + l)) := hl.const_add x
    exact le_of_tendsto this (eventually_nhdsWithin_of_forall fun s hs => (hbefore s hs).le)
  have := hX.no_positive_jumps ω _ hpos
  rw [hlim] at this
  linarith

lemma discount_top (q : ℝ) : Exit.discount q ⊤ = 0 := rfl

lemma discount_coe (q : ℝ) (t : ℝ≥0) : Exit.discount q (t : WithTop ℝ≥0) = Real.exp (-q * (t : ℝ)) :=
  rfl

lemma discount_nonneg (q : ℝ) (T : WithTop ℝ≥0) : 0 ≤ Exit.discount q T := by
  induction T using WithTop.recTopCoe with
  | top => rw [discount_top]
  | coe t => rw [discount_coe]; exact (Real.exp_pos _).le

lemma discount_le_one {q : ℝ} (hq : 0 ≤ q) (T : WithTop ℝ≥0) : Exit.discount q T ≤ 1 := by
  induction T using WithTop.recTopCoe with
  | top => rw [discount_top]; norm_num
  | coe t =>
    rw [discount_coe, Real.exp_le_one_iff]
    have := mul_nonneg hq (NNReal.coe_nonneg t)
    linarith

lemma discount_ge_of_le {q : ℝ} (hq : 0 ≤ q) {T : WithTop ℝ≥0} {s : ℝ≥0}
    (h : T ≤ (s : WithTop ℝ≥0)) : Real.exp (-(q * (s : ℝ))) ≤ Exit.discount q T := by
  induction T using WithTop.recTopCoe with
  | top => exact absurd h (not_le.mpr (WithTop.coe_lt_top s))
  | coe t =>
    rw [discount_coe, Real.exp_le_exp]
    have hts : (t : ℝ) ≤ s := by exact_mod_cast WithTop.coe_le_coe.mp h
    nlinarith

lemma Tplus_le_pass {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} (hX0 : ∀ ω, X 0 ω = 0) (x b c : ℝ)
    (hc0 : 0 ≤ c) (hbc : b ≤ x + c) (ω : Ω) (hex : ∃ t, c < X t ω) :
    Exit.Tplus x X b ω ≤ ((Markov92562e40.pass X c ω : ℝ≥0) : WithTop ℝ≥0) := by
  unfold Exit.Tplus Markov92562e40.pass
  have hne : {t | c < X t ω}.Nonempty := hex
  rw [← iInf_coe_of_nonempty _ hne]
  refine biInf_mono fun t (ht : c < X t ω) => ?_
  refine ⟨?_, by linarith⟩
  rcases eq_or_lt_of_le (zero_le : (0:ℝ≥0) ≤ t) with h | h
  · rw [← h, hX0] at ht; linarith
  · exact h

lemma pass_le_of_Tplus {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} (x b c' : ℝ) (hc : c' < b - x) (ω : Ω)
    (t : ℝ≥0) (ht : Exit.Tplus x X b ω = (t : WithTop ℝ≥0)) :
    (∃ s, c' < X s ω) ∧ Markov92562e40.pass X c' ω ≤ t := by
  obtain ⟨hne, rfl⟩ := of_iInf_coe_eq _ t ht
  have hsub : {s : ℝ≥0 | 0 < s ∧ b ≤ x + X s ω} ⊆ {s | c' < X s ω} := fun s hs => by
    have := hs.2
    show c' < X s ω
    linarith
  obtain ⟨s0, hs0⟩ := hne
  exact ⟨⟨s0, hsub hs0⟩, csInf_le_csInf (OrderBot.bddBelow _) ⟨s0, hs0⟩ hsub⟩

noncomputable def GG {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (q c : ℝ) (ω : Ω) : ℝ≥0∞ :=
  {ω | ∃ t, c < X t ω}.indicator (expPass X q c) ω

lemma measurable_GG {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (q c : ℝ) : Measurable (GG X q c) :=
  (measurable_expPass hX q c).indicator (measurableSet_exceeds hX c)

lemma GG_lt_top {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (q c : ℝ) (ω : Ω) : GG X q c ω < ⊤ := by
  unfold GG Set.indicator
  split_ifs
  · exact ENNReal.ofReal_lt_top
  · exact ENNReal.zero_lt_top

lemma lintegral_GG {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 ≤ q) {c : ℝ} (hc : 0 < c) :
    ∫⁻ ω, GG X q c ω ∂P = ENNReal.ofReal (Real.exp (-(kap P X q * c))) := by
  unfold GG
  rw [lintegral_indicator (measurableSet_exceeds hX.isSNLevy c), laplace_rpow 𝓕 P X hX hq hc,
    laplace_eq_kap 𝓕 P X hX hq, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hc.le,
    ← Real.exp_mul]
  congr 2
  ring

lemma GG_le_Tplus {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} (hX0 : ∀ ω, X 0 ω = 0) {q : ℝ} (hq : 0 ≤ q)
    (x b c : ℝ) (hc0 : 0 ≤ c) (hbc : b ≤ x + c) (ω : Ω) :
    GG X q c ω ≤ ENNReal.ofReal (Exit.discount q (Exit.Tplus x X b ω)) := by
  unfold GG
  by_cases hex : ∃ t, c < X t ω
  · rw [Set.indicator_of_mem (show ω ∈ {ω | ∃ t, c < X t ω} from hex)]
    exact ENNReal.ofReal_le_ofReal
      (discount_ge_of_le hq (Tplus_le_pass hX0 x b c hc0 hbc ω hex))
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | ∃ t, c < X t ω} from hex)]
    exact zero_le

lemma Tplus_le_GG {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (x b c' : ℝ) (hc : c' < b - x) (ω : Ω) :
    ENNReal.ofReal (Exit.discount q (Exit.Tplus x X b ω)) ≤ GG X q c' ω := by
  generalize hT : Exit.Tplus x X b ω = T
  induction T using WithTop.recTopCoe with
  | top => rw [discount_top, ENNReal.ofReal_zero]; exact zero_le
  | coe t =>
    obtain ⟨hex, hle⟩ := pass_le_of_Tplus x b c' hc ω t hT
    unfold GG
    rw [Set.indicator_of_mem (show ω ∈ {ω | ∃ t, c' < X t ω} from hex), discount_coe]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have : (Markov92562e40.pass X c' ω : ℝ) ≤ t := by exact_mod_cast hle
    nlinarith

theorem S_up_laplace_pf {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) {y b : ℝ} (hyb : y < b) :
    ∫ ω, Exit.discount q (Exit.Tplus y X b ω) ∂P = Real.exp (-(kap P X q * (b - y))) := by
  set c := b - y with hc_def
  have hc : 0 < c := by rw [hc_def]; linarith
  have hX0 := hX.isSNLevy.start_zero
  set cs : ℕ → ℝ := fun n => c - c / 2 * (1 / ((n : ℝ) + 1)) with hcs
  have hcs_lt : ∀ n, cs n < c := fun n => by
    have : 0 < c / 2 * (1 / ((n : ℝ) + 1)) := by positivity
    simp only [hcs]; linarith
  have hcs_pos : ∀ n, 0 < cs n := fun n => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have : c / 2 * (1 / ((n : ℝ) + 1)) ≤ c / 2 := by
      calc c / 2 * (1 / ((n : ℝ) + 1)) ≤ c / 2 * 1 := by gcongr
        _ = c / 2 := mul_one _
    simp only [hcs]; linarith
  have hcs_tend : Tendsto cs atTop (𝓝 c) := by
    have := (tendsto_const_nhds (x := c)).sub
      ((tendsto_const_nhds (x := c / 2)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [mul_zero, sub_zero] at this
    exact this
  set H : Ω → ℝ≥0∞ := fun ω => ⨅ n, GG X q (cs n) ω with hH
  have hHm : Measurable H := Measurable.iInf fun n => measurable_GG hX.isSNLevy q (cs n)
  have hlow : ∀ ω, GG X q c ω ≤ ENNReal.ofReal (Exit.discount q (Exit.Tplus y X b ω)) :=
    fun ω => GG_le_Tplus hX0 hq.le y b c hc.le (by rw [hc_def]; linarith) ω
  have hup : ∀ ω, ENNReal.ofReal (Exit.discount q (Exit.Tplus y X b ω)) ≤ H ω :=
    fun ω => le_iInf fun n => Tplus_le_GG hq.le y b (cs n) (hcs_lt n) ω
  have hintH : ∫⁻ ω, H ω ∂P ≤ ∫⁻ ω, GG X q c ω ∂P := by
    rw [lintegral_GG 𝓕 P X hX hq.le hc]
    have htend : Tendsto (fun n => ENNReal.ofReal (Real.exp (-(kap P X q * cs n)))) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (-(kap P X q * c))))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds.mul hcs_tend).neg))
    refine ge_of_tendsto' htend fun n => ?_
    rw [← lintegral_GG 𝓕 P X hX hq.le (hcs_pos n)]
    exact lintegral_mono fun ω => iInf_le _ n
  have hae : GG X q c =ᵐ[P] H :=
    ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ fun ω => (hlow ω).trans (hup ω))
      (by rw [lintegral_GG 𝓕 P X hX hq.le hc]; exact ENNReal.ofReal_ne_top)
      hHm.aemeasurable hintH
  have hF : (fun ω => Exit.discount q (Exit.Tplus y X b ω)) =ᵐ[P] fun ω => (GG X q c ω).toReal := by
    filter_upwards [hae] with ω hω
    have h1 : ENNReal.ofReal (Exit.discount q (Exit.Tplus y X b ω)) = GG X q c ω :=
      le_antisymm (hω ▸ hup ω) (hlow ω)
    rw [← h1, ENNReal.toReal_ofReal (discount_nonneg _ _)]
  rw [integral_congr_ae hF, integral_toReal (measurable_GG hX.isSNLevy q c).aemeasurable
    (ae_of_all _ fun ω => GG_lt_top X q c ω), lintegral_GG 𝓕 P X hX hq.le hc,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem S_Tplus_zero_ae_pf {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X) :
    ∀ᵐ ω ∂P, Exit.Tplus 0 X 0 ω = 0 := by
  have hX0 := hX.isSNLevy.start_zero
  set cs : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hcs
  have hcs_pos : ∀ n, 0 < cs n := fun n => by simp only [hcs]; positivity
  have hcs_tend : Tendsto cs atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set H : Ω → ℝ≥0∞ := fun ω => ⨆ n, GG X 1 (cs n) ω with hH
  have hHm : Measurable H := Measurable.iSup fun n => measurable_GG hX.isSNLevy 1 (cs n)
  have hlow : ∀ ω, H ω ≤ ENNReal.ofReal (Exit.discount 1 (Exit.Tplus 0 X 0 ω)) :=
    fun ω => iSup_le fun n => GG_le_Tplus hX0 zero_le_one 0 0 (cs n) (hcs_pos n).le
      (by linarith [hcs_pos n]) ω
  have hup : ∀ ω, ENNReal.ofReal (Exit.discount 1 (Exit.Tplus 0 X 0 ω)) ≤ 1 := fun ω =>
    ENNReal.ofReal_le_one.mpr (discount_le_one zero_le_one _)
  have hint : ∫⁻ _ω, (1 : ℝ≥0∞) ∂P ≤ ∫⁻ ω, H ω ∂P := by
    rw [lintegral_const, measure_univ, mul_one]
    have htend : Tendsto (fun n => ENNReal.ofReal (Real.exp (-(kap P X 1 * cs n)))) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (-(kap P X 1 * 0))))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds.mul hcs_tend).neg))
    rw [mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one] at htend
    refine le_of_tendsto' htend fun n => ?_
    rw [← lintegral_GG 𝓕 P X hX zero_le_one (hcs_pos n)]
    exact lintegral_mono fun ω => le_iSup (fun n => GG X 1 (cs n) ω) n
  have hae : H =ᵐ[P] fun _ => 1 :=
    ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ fun ω => (hlow ω).trans (hup ω))
      (ne_top_of_le_ne_top (b := ∫⁻ _ω, (1 : ℝ≥0∞) ∂P) (by simp)
        (lintegral_mono fun ω => (hlow ω).trans (hup ω)))
      aemeasurable_const hint
  filter_upwards [hae] with ω hω
  have h1 : ENNReal.ofReal (Exit.discount 1 (Exit.Tplus 0 X 0 ω)) = 1 :=
    le_antisymm (hup ω) (hω ▸ hlow ω)
  rw [ENNReal.ofReal_eq_one] at h1
  generalize hT : Exit.Tplus 0 X 0 ω = T at h1
  induction T using WithTop.recTopCoe with
  | top => rw [discount_top] at h1; norm_num at h1
  | coe t =>
    rw [discount_coe, Real.exp_eq_one_iff] at h1
    have : (t : ℝ) = 0 := by linarith
    have ht0 : t = 0 := by exact_mod_cast this
    rw [ht0]; rfl

def DD (α β : ℝ≥0) : Set ℝ≥0 := insert β {r | α ≤ r ∧ r ≤ β ∧ ∃ q : ℚ, (r : ℝ) = q}

lemma DD_countable (α β : ℝ≥0) : (DD α β).Countable := by
  refine Set.Countable.insert β ?_
  refine (Set.countable_range (fun q : ℚ => Real.toNNReal q)).mono ?_
  rintro r ⟨-, -, q, hq⟩
  exact ⟨q, by show Real.toNNReal (q : ℝ) = r; rw [← hq, Real.toNNReal_coe]⟩

lemma DD_sub {α β : ℝ≥0} (h : α ≤ β) : DD α β ⊆ Icc α β := by
  rintro r (rfl | ⟨h1, h2, -⟩)
  exacts [⟨h, le_rfl⟩, ⟨h1, h2⟩]

lemma exists_DD_near (α β s : ℝ≥0) (hαs : α ≤ s) (hsβ : s < β) (δ : ℝ) (hδ : 0 < δ) :
    ∃ r ∈ DD α β, s < r ∧ (r : ℝ) < s + δ := by
  have hlt : (s : ℝ) < min ((s : ℝ) + δ) β := lt_min (by linarith) (by exact_mod_cast hsβ)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  have hq0 : (0 : ℝ) ≤ q := le_trans s.coe_nonneg hq1.le
  have hsr : s < Real.toNNReal q := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0]; exact hq1
  have hrβ : Real.toNNReal q ≤ β := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]
    exact (hq2.trans_le (min_le_right _ _)).le
  refine ⟨Real.toNNReal q, Or.inr ⟨hαs.trans hsr.le, hrβ, q, Real.coe_toNNReal _ hq0⟩, hsr, ?_⟩
  rw [Real.coe_toNNReal _ hq0]
  exact hq2.trans_le (min_le_left _ _)

lemma Icc_hit_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (x a : ℝ) (ω : Ω) {α β : ℝ≥0} (hαβ : α ≤ β) :
    (∃ s ∈ Icc α β, x + X s ω ≤ a) ↔
      ∀ j : ℕ, ∃ r ∈ DD α β, x + X r ω < a + 1 / ((j : ℝ) + 1) := by
  constructor
  · rintro ⟨s, hs, hsa⟩ j
    have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    rcases eq_or_lt_of_le hs.2 with h | h
    · exact ⟨β, Or.inl rfl, by rw [← h]; linarith⟩
    · obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 (hX.right_continuous ω s) _ hj
      obtain ⟨r, hrD, hsr, hrδ⟩ := exists_DD_near α β s hs.1 h δ hδ
      refine ⟨r, hrD, ?_⟩
      have hd : dist r s < δ := by
        rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hsr.le))]
        linarith
      have := hδ' (show r ∈ Set.Ici s from hsr.le) hd
      rw [Real.dist_eq, abs_lt] at this
      linarith
  · intro h
    by_contra hne
    have hall : ∀ s ∈ Icc α β, -(x + X s ω) < -a := by
      intro s hs
      by_contra hc
      exact hne ⟨s, hs, by linarith [not_lt.mp hc]⟩
    have hl : ∀ s : ℝ≥0, 0 < s → ∀ c, (fun u => -(x + X u ω)) s < c →
        ∀ᶠ u in 𝓝[<] s, (fun u => -(x + X u ω)) u < c := by
      intro s hs c hc
      have hc' : -(x + X s ω) < c := hc
      obtain ⟨l, hl⟩ := hX.left_limits ω s hs
      have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
      have hjump : X s ω ≤ l := by
        have := hX.no_positive_jumps ω s hs
        rwa [leftLim_eq_of_tendsto hl] at this
      have hlim : Tendsto (fun u => -(x + X u ω)) (𝓝[<] s) (𝓝 (-(x + l))) := (hl.const_add x).neg
      exact hlim.eventually_lt_const (by linarith)
    obtain ⟨ε, hε, hgap⟩ := Avram2004.Canadized.AV1.uniform_gap (fun u => -(x + X u ω))
      (fun s => (continuousWithinAt_const.add (hX.right_continuous ω s)).neg) hl (-a)
      isCompact_Icc hall
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨r, hr, hra⟩ := h j
    have := hgap r (DD_sub hαβ hr)
    linarith

theorem S_Tminus_isStoppingTime_pf {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (x a : ℝ) : IsStoppingTime 𝓕 (Exit.Tminus x X a) := by
  have hL := hX.isSNLevy
  have := hX.right_continuous_filtration
  refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous fun t => ?_
  have hset : {ω | Exit.Tminus x X a ω < t} = ⋃ (p : ℚ) (q : ℚ), {ω | 0 < p ∧ p ≤ q ∧ (q : ℝ) < t ∧
      ∃ s ∈ Icc (Real.toNNReal p) (Real.toNNReal q), x + X s ω ≤ a} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    unfold Exit.Tminus
    simp only [iInf_lt_iff]
    constructor
    · rintro ⟨s, ⟨hs0, hsa⟩, hst⟩
      have hst' : (s : ℝ) < t := by exact_mod_cast WithTop.coe_lt_coe.mp hst
      have hs0' : (0 : ℝ) < s := by exact_mod_cast hs0
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hs0'
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hst'
      have hq0 : (0 : ℝ) ≤ q := by linarith
      refine ⟨p, q, by exact_mod_cast hp1, by exact_mod_cast (hp2.trans hq1).le, hq2, s, ⟨?_, ?_⟩, hsa⟩
      · exact Real.toNNReal_le_iff_le_coe.mpr hp2.le
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]; exact hq1.le
    · rintro ⟨p, q, hp, hpq, hqt, s, ⟨hs1, hs2⟩, hsa⟩
      have hp' : (0 : ℝ) < p := by exact_mod_cast hp
      have hq0 : (0 : ℝ) ≤ q := by
        have : (p : ℝ) ≤ q := by exact_mod_cast hpq
        linarith
      refine ⟨s, ⟨lt_of_lt_of_le (Real.toNNReal_pos.mpr hp') hs1, hsa⟩, ?_⟩
      refine WithTop.coe_lt_coe.mpr (lt_of_le_of_lt hs2 ?_)
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0]; exact hqt
  rw [hset]
  refine MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q => ?_
  by_cases h : 0 < p ∧ p ≤ q ∧ (q : ℝ) < t
  · have hp' : (0 : ℝ) < p := by exact_mod_cast h.1
    have hpq' : (p : ℝ) ≤ q := by exact_mod_cast h.2.1
    have hq0 : (0 : ℝ) ≤ q := by linarith
    have hαβ : Real.toNNReal p ≤ Real.toNNReal q := Real.toNNReal_le_toNNReal hpq'
    have hqt : Real.toNNReal q < t := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0]; exact h.2.2
    have heq : {ω | 0 < p ∧ p ≤ q ∧ (q : ℝ) < t ∧
        ∃ s ∈ Icc (Real.toNNReal p) (Real.toNNReal q), x + X s ω ≤ a} =
        ⋂ j : ℕ, ⋃ r ∈ DD (Real.toNNReal p) (Real.toNNReal q),
          {ω | x + X r ω < a + 1 / ((j : ℝ) + 1)} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
      rw [← Icc_hit_iff hL x a ω hαβ]
      exact ⟨fun h' => h'.2.2.2, fun h' => ⟨h.1, h.2.1, h.2.2, h'⟩⟩
    rw [heq]
    refine MeasurableSet.iInter fun j => MeasurableSet.biUnion (DD_countable _ _) fun r hr => ?_
    have hrt : r ≤ t := (DD_sub hαβ hr).2.trans hqt.le
    exact 𝓕.mono hrt _ (((hX.adapted r).const_add x) measurableSet_Iio)
  · have : {ω | 0 < p ∧ p ≤ q ∧ (q : ℝ) < t ∧
        ∃ s ∈ Icc (Real.toNNReal p) (Real.toNNReal q), x + X s ω ≤ a} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h'
      exact h ⟨h'.1, h'.2.1, h'.2.2.1⟩
    rw [this]
    exact @MeasurableSet.empty _ (𝓕 t)


end Avram2004.EX.INFRA

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open Avram2004 Avram2004.EX Avram2004.Markov92562e40

theorem solution {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (x a : ℝ) : IsStoppingTime 𝓕 (Exit.Tminus x X a) :=
  @Avram2004.EX.INFRA.S_Tminus_isStoppingTime_pf Ω m 𝓕 P _ X hX x a
