-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.lemma_4_3_history_before_kth_arrival
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:57:56.244451+00:00
-- url     : https://prove2.me/submissions/17b788c2-d1d9-43ce-89fd-0f7ff360e5f3

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
import Definitions.hex_3e.hex_bc.Def_RankBasedSDI_LoadBalancing_PoissonProcess
import Definitions.hex_81.hex_d4.Def_RankBasedSDI_LoadBalancing_StochasticBasis
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
import Definitions.hex_5f.hex_c4.Def_RankBasedSDI_LoadBalancing_RankBasedEquations
import Definitions.hex_47.hex_bd.Def_RankBasedSDI_LoadBalancing_Model
import Definitions.hex_4b.hex_aa.Def_RankBasedSDI_LoadBalancing_ScaledProcesses
import Theorems.hex_cb.hex_f3.Thm_RankBasedSDI_LoadBalancing_queue_length_recovery
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Nat
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_hr
open RankBasedSDI.LoadBalancing

/-- `f` agrees `P`-a.s. with an `m`-measurable function. -/
def AEM {Ω β : Type*} (m : MeasurableSpace Ω) [MeasurableSpace Ω] [MeasurableSpace β]
    (P : Measure Ω) (f : Ω → β) : Prop :=
  ∃ g : Ω → β, Measurable[m] g ∧ f =ᵐ[P] g

theorem meas_pi_aux {Ω ι : Type*} [m : MeasurableSpace Ω] {β' : ι → Type*}
    [∀ i, MeasurableSpace (β' i)] {g : ∀ i, Ω → β' i} (hg : ∀ i, Measurable (g i)) :
    Measurable (fun ω i => g i ω) := measurable_pi_lambda _ hg

theorem AEM.mono {Ω β : Type*} {m m' : MeasurableSpace Ω} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} (hmm : m ≤ m') {f : Ω → β} (hf : AEM m P f) : AEM m' P f := by
  obtain ⟨g, hg, hfg⟩ := hf
  exact ⟨g, hg.mono hmm le_rfl, hfg⟩

/-- The σ-algebra of sets that agree a.s. with an `m`-measurable set. -/
def aeSigma {Ω : Type*} (m : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω) :
    MeasurableSpace Ω where
  MeasurableSet' B := ∃ B', MeasurableSet[m] B' ∧ B =ᵐ[P] B'
  measurableSet_empty := ⟨∅, @MeasurableSet.empty Ω m, EventuallyEq.rfl⟩
  measurableSet_compl := fun _ ⟨B', h1, h2⟩ => ⟨B'ᶜ, h1.compl, h2.compl⟩
  measurableSet_iUnion := fun f hf => by
    choose g hg1 hg2 using hf
    exact ⟨⋃ i, g i, MeasurableSet.iUnion hg1, Filter.EventuallyEq.countable_iUnion hg2⟩

section
variable {Ω β γ : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] [MeasurableSpace β]
  [MeasurableSpace γ] {P : Measure Ω}

theorem AEM.of_meas {f : Ω → β} (hf : Measurable[m] f) : AEM m P f := ⟨f, hf, EventuallyEq.rfl⟩

variable {m}

theorem AEM.congr {f g : Ω → β} (hf : AEM m P f) (h : g =ᵐ[P] f) : AEM m P g := by
  obtain ⟨f', hf', hff'⟩ := hf
  exact ⟨f', hf', h.trans hff'⟩


theorem AEM.comp {f : Ω → β} (hf : AEM m P f) {h : β → γ} (hh : Measurable h) :
    AEM m P (fun ω => h (f ω)) := by
  obtain ⟨g, hg, hfg⟩ := hf
  exact ⟨fun ω => h (g ω), hh.comp hg, hfg.fun_comp h⟩

theorem AEM.prodMk {f : Ω → β} {g : Ω → γ} (hf : AEM m P f) (hg : AEM m P g) :
    AEM m P (fun ω => (f ω, g ω)) := by
  obtain ⟨f', hf', hff'⟩ := hf
  obtain ⟨g', hg', hgg'⟩ := hg
  exact ⟨fun ω => (f' ω, g' ω), hf'.prodMk hg', hff'.prodMk hgg'⟩

theorem AEM.pi {ι : Type*} [Countable ι] {β' : ι → Type*} [∀ i, MeasurableSpace (β' i)]
    {f : ∀ i, Ω → β' i} (hf : ∀ i, AEM m P (f i)) : AEM m P (fun ω i => f i ω) := by
  choose g hg hfg using hf
  refine ⟨fun ω i => g i ω, meas_pi_aux (m := m) hg, ?_⟩
  filter_upwards [ae_all_iff.2 hfg] with ω hω
  funext i; exact hω i

theorem AEM.comp₂ {δ : Type*} [MeasurableSpace δ] {f : Ω → β} {g : Ω → γ} (hf : AEM m P f)
    (hg : AEM m P g) {h : β → γ → δ} (hh : Measurable (fun p : β × γ => h p.1 p.2)) :
    AEM m P (fun ω => h (f ω) (g ω)) :=
  (hf.prodMk hg).comp hh

theorem AEM.add {f g : Ω → ℝ} (hf : AEM m P f) (hg : AEM m P g) : AEM m P (fun ω => f ω + g ω) :=
  hf.comp₂ hg (by fun_prop)

theorem AEM.sub {f g : Ω → ℝ} (hf : AEM m P f) (hg : AEM m P g) : AEM m P (fun ω => f ω - g ω) :=
  hf.comp₂ hg (by fun_prop)

theorem AEM.mul {f g : Ω → ℝ} (hf : AEM m P f) (hg : AEM m P g) : AEM m P (fun ω => f ω * g ω) :=
  hf.comp₂ hg (by fun_prop)

theorem AEM.const (c : β) : AEM m P (fun _ : Ω => c) := AEM.of_meas m measurable_const

theorem AEM.finset_sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, AEM m P (f i)) :
    AEM m P (fun ω => ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AEM.const (m := m) (P := P) (0 : ℝ)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem AEM.limit {f : ℕ → Ω → ℝ} (hf : ∀ k, AEM m P (f k)) {g : Ω → ℝ}
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun k => f k ω) atTop (𝓝 (g ω))) : AEM m P g := by
  choose f' hf' hff' using hf
  refine ⟨fun ω => limsup (fun k => f' k ω) atTop, Measurable.limsup hf', ?_⟩
  filter_upwards [ae_all_iff.2 hff', hlim] with ω hω hl
  have : (fun k => f' k ω) = fun k => f k ω := funext fun k => (hω k).symm
  rw [this, hl.limsup_eq]

/-- Picking a member of a countable family at an `m`-measurable index. -/
theorem meas_nat_index {Y : ℕ → Ω → β} (hY : ∀ k, Measurable[m] (Y k)) {K : Ω → ℕ}
    (hK : Measurable[m] K) : Measurable[m] (fun ω => Y (K ω) ω) := by
  have h : Measurable[@Prod.instMeasurableSpace Ω ℕ m _] (fun p : Ω × ℕ => Y p.2 p.1) :=
    @measurable_from_prod_countable_left Ω ℕ β m _ _ _ _ _ (fun k => hY k)
  exact h.comp (measurable_id.prodMk hK)

theorem le_aeSigma : m ≤ aeSigma m P := fun B hB => ⟨B, hB, EventuallyEq.rfl⟩

theorem AEM.meas_aeSigma {f : Ω → β} (hf : AEM m P f) : Measurable[aeSigma m P] f := by
  obtain ⟨g, hg, hfg⟩ := hf
  intro A hA
  refine ⟨g ⁻¹' A, hg hA, ?_⟩
  filter_upwards [hfg] with ω h
  change (ω ∈ f ⁻¹' A) = (ω ∈ g ⁻¹' A)
  rw [Set.mem_preimage, Set.mem_preimage, h]

end
theorem cadlag_measurable_max (f : ℝ → ℝ) (hf : IsCadlag f) :
    Measurable (fun s => f (max s 0)) := by
  set g : ℕ → ℝ → ℝ := fun n s => ((⌊((n : ℝ) + 1) * s⌋₊ : ℝ) + 1) / ((n : ℝ) + 1) with hg
  have hgm : ∀ n, Measurable (fun s => f (g n s)) := by
    intro n
    have : (fun s => f (g n s)) =
        (fun k : ℕ => f (((k : ℝ) + 1) / ((n : ℝ) + 1))) ∘ (fun s : ℝ => ⌊((n : ℝ) + 1) * s⌋₊) :=
      rfl
    rw [this]
    exact measurable_from_nat.comp (Nat.measurable_floor.comp (measurable_const.mul measurable_id))
  refine measurable_of_tendsto_metrizable hgm ?_
  rw [tendsto_pi_nhds]
  intro s
  have hc := hf.1 (max s 0) (le_max_right _ _)
  refine hc.tendsto.comp ?_
  have hlow : ∀ n : ℕ, max s 0 < g n s := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [hg]
    rw [lt_div_iff₀ hn]
    rcases le_total 0 s with hs | hs
    · rw [max_eq_left hs]
      have := Nat.lt_floor_add_one (((n : ℝ) + 1) * s)
      linarith
    · rw [max_eq_right hs]
      have : (0 : ℝ) ≤ (⌊((n : ℝ) + 1) * s⌋₊ : ℝ) := Nat.cast_nonneg _
      linarith
  have hup : ∀ n : ℕ, g n s ≤ max s 0 + 1 / ((n : ℝ) + 1) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    show ((⌊((n : ℝ) + 1) * s⌋₊ : ℝ) + 1) / ((n : ℝ) + 1) ≤ max s 0 + 1 / ((n : ℝ) + 1)
    rw [div_le_iff₀ hn]
    have key : (max s 0 + 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = ((n : ℝ) + 1) * max s 0 + 1 := by
      field_simp
    rw [key]
    have : (⌊((n : ℝ) + 1) * s⌋₊ : ℝ) ≤ ((n : ℝ) + 1) * max s 0 := by
      rcases le_total 0 s with hs | hs
      · rw [max_eq_left hs]; exact Nat.floor_le (by positivity)
      · rw [max_eq_right hs, Nat.floor_eq_zero.2 (by nlinarith)]; simp
    linarith
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Filter.Eventually.of_forall fun n => (hlow n).le⟩
  have h2 : Tendsto (fun n : ℕ => max s 0 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (max s 0)) := by
    have := (tendsto_const_nhds (x := max s 0)).add tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun n => (hlow n).le) hup

theorem meas_rankCount {N : ℕ} (i : Fin N) :
    Measurable (fun x : Fin N → ℝ => rankCount x i) := by
  classical
  unfold rankCount
  simp only [Finset.card_filter]
  refine (Finset.measurable_sum _ fun j _ => ?_).add (Finset.measurable_sum _ fun j _ => ?_)
  · exact Measurable.ite (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))
      measurable_const measurable_const
  · refine Measurable.ite ?_ measurable_const measurable_const
    by_cases hji : j ≤ i
    · simp only [hji, true_and]
      exact measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)
    · simp only [hji, false_and, Set.setOf_false, MeasurableSet.empty]

theorem meas_rank {N : ℕ} (i : Fin N) : Measurable (fun x : Fin N → ℝ => rank x i) := by
  refine measurable_to_countable' fun k => ?_
  have : (fun x : Fin N → ℝ => rank x i) ⁻¹' {k} =
      (fun x : Fin N → ℝ => rankCount x i - 1) ⁻¹' {k.val} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff]
    rfl
  rw [this]
  exact ((meas_rankCount i).sub_const 1) (measurableSet_singleton _)

theorem p_le_one {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (S : LoadBalancingSequence Ω N)
    (r : Fin N) : S.p r ≤ 1 := by
  rw [← S.p_sum]
  exact Finset.single_le_sum (f := S.p) (fun j _ => S.p_nonneg j) (Finset.mem_univ r)

variable {N : ℕ}
/-! ### Interval integrability of the rank-based integrand -/

theorem pint {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ) (ω : Ω)
    (i : Fin N) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun x => S.p (rank (fun j => S.X n j ω x) i)) volume a b := by
  set q : ℝ → ℝ := fun x => S.p (rank (fun j => S.X n j ω x) i) with hq
  set q' : ℝ → ℝ := fun x => S.p (rank (fun j => S.X n j ω (max x 0)) i) with hq'
  have hq'm : Measurable q' := by
    have h1 : Measurable (fun x : ℝ => fun j => S.X n j ω (max x 0)) :=
      measurable_pi_lambda _ fun j => cadlag_measurable_max _ (S.X_cadlag n j ω)
    exact (measurable_of_countable S.p).comp ((meas_rank i).comp h1)
  have hsub : Set.uIcc a b ⊆ Set.Ici 0 := fun x hx =>
    Set.mem_Ici.2 (le_trans (le_min ha hb) hx.1)
  have h1 : IntegrableOn q' (Set.uIcc a b) := by
    refine Measure.integrableOn_of_bounded (M := 1) measure_Icc_lt_top.ne
      hq'm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (S.p_nonneg _)]
    exact p_le_one S _
  have h2 : IntegrableOn q (Set.uIcc a b) := by
    refine h1.congr_fun (fun x hx => ?_) measurableSet_uIcc
    simp only [hq, hq', max_eq_left (Set.mem_Ici.1 (hsub hx))]
  exact h2.intervalIntegrable

theorem incr_I {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ)
    (i : Fin N) (ω : Ω) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) :
    0 ≤ (∫ x in (0 : ℝ)..u, S.p (rank (fun j => S.X n j ω x) i)) -
        ∫ x in (0 : ℝ)..s, S.p (rank (fun j => S.X n j ω x) i) ∧
      (∫ x in (0 : ℝ)..u, S.p (rank (fun j => S.X n j ω x) i)) -
        ∫ x in (0 : ℝ)..s, S.p (rank (fun j => S.X n j ω x) i) ≤ u - s := by
  have hu : 0 ≤ u := hs.trans hsu
  rw [intervalIntegral.integral_interval_sub_left (pint S n ω i 0 u le_rfl hu)
    (pint S n ω i 0 s le_rfl hs)]
  constructor
  · exact intervalIntegral.integral_nonneg hsu (fun x _ => S.p_nonneg _)
  · have := intervalIntegral.integral_mono_on hsu (pint S n ω i s u hs hu)
      (intervalIntegrable_const (c := (1 : ℝ))) (fun x _ => p_le_one S _)
    simpa using this

structure CountPath (a : ℝ → ℝ) : Prop where
  zero : a 0 = 0
  nat : ∀ w, 0 ≤ w → ∃ k : ℕ, a w = k
  mono : MonotoneOn a (Set.Ici 0)
  rc : ∀ w, 0 ≤ w → ContinuousWithinAt a (Set.Ici w) w
  unit : ∀ s, 0 < s → ∃ v, 0 ≤ v ∧ v < s ∧ ∀ w ∈ Set.Ico v s, a s ≤ a w + 1

noncomputable def tau (a : ℝ → ℝ) (k : ℕ) : ℝ := sInf {w : ℝ | 0 ≤ w ∧ (k : ℝ) ≤ a w}

theorem tau_spec {a : ℝ → ℝ} (h : CountPath a) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk1 : 1 ≤ k)
    (hkt : (k : ℝ) ≤ a t) :
    0 < tau a k ∧ tau a k ≤ t ∧ a (tau a k) = k ∧ ∀ w, 0 ≤ w → w < tau a k → a w + 1 ≤ k := by
  set T : Set ℝ := {w : ℝ | 0 ≤ w ∧ (k : ℝ) ≤ a w} with hT
  have hne : T.Nonempty := ⟨t, ht, hkt⟩
  have hbdd : BddBelow T := ⟨0, fun w hw => hw.1⟩
  have hτt : tau a k ≤ t := csInf_le hbdd ⟨ht, hkt⟩
  have hτ0 : 0 ≤ tau a k := le_csInf hne fun w hw => hw.1
  have hbelow : ∀ w, 0 ≤ w → w < tau a k → a w + 1 ≤ k := by
    intro w hw0 hwτ
    have hnot : w ∉ T := fun hw => absurd (csInf_le hbdd hw) (not_le.2 hwτ)
    have hlt : a w < k := by
      by_contra hc; exact hnot ⟨hw0, not_lt.1 hc⟩
    obtain ⟨kw, hkw⟩ := h.nat w hw0
    rw [hkw] at hlt ⊢
    have : kw < k := by exact_mod_cast hlt
    have : kw + 1 ≤ k := this
    exact_mod_cast this
  have hge : (k : ℝ) ≤ a (tau a k) := by
    by_contra hc
    push Not at hc
    have hev := (h.rc _ hτ0).eventually (gt_mem_nhds hc)
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
    obtain ⟨w, hwT, hwu⟩ := exists_lt_of_csInf_lt hne (show tau a k < u from hu)
    have hτw : tau a k ≤ w := csInf_le hbdd hwT
    have := hsub ⟨hτw, hwu⟩
    exact absurd hwT.2 (not_le.2 this)
  have hpos : 0 < tau a k := by
    rcases eq_or_lt_of_le hτ0 with h0 | h0
    · rw [← h0, h.zero] at hge
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    · exact h0
  obtain ⟨v, hv0, hvτ, hv⟩ := h.unit _ hpos
  have h1 := hv v ⟨le_rfl, hvτ⟩
  have h2 := hbelow v hv0 hvτ
  exact ⟨hpos, hτt, le_antisymm (by linarith) hge, hbelow⟩

theorem right_const (f : ℝ → ℝ) (hf : IsCadlag f) (hnat : ∀ w, 0 ≤ w → ∃ k : ℕ, f w = k)
    {x : ℝ} (hx : 0 ≤ x) : ∀ᶠ w in 𝓝[≥] x, f w = f x := by
  have hc : ContinuousWithinAt f (Set.Ici x) x := hf.1 x hx
  have h2 := (hc.tendsto.sub_const (f x)).abs
  simp only [sub_self, abs_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    self_mem_nhdsWithin] with w hw hwx
  obtain ⟨kw, hkw⟩ := hnat w (hx.trans hwx)
  obtain ⟨kx, hkx⟩ := hnat x hx
  rw [hkw, hkx] at hw ⊢
  by_contra hne
  have hne' : (kw : ℤ) - kx ≠ 0 := sub_ne_zero.2 (fun e => hne (by exact_mod_cast e))
  have h1 : (1 : ℝ) ≤ |(((kw : ℤ) - kx : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne'
  push_cast at h1
  linarith


theorem nat_close {x y : ℝ} {k m : ℕ} (hx : x = k) (hy : y = m) (h : |x - y| < 1) : x = y := by
  rw [hx, hy] at h ⊢
  rw [abs_sub_lt_iff] at h
  have h1 : (k : ℝ) < m + 1 := by linarith
  have h2 : (m : ℝ) < k + 1 := by linarith
  have h1' : k < m + 1 := by exact_mod_cast h1
  have h2' : m < k + 1 := by exact_mod_cast h2
  have : k = m := by omega
  rw [this]

theorem left_ev (f : ℝ → ℝ) (hf : IsCadlag f) (hnat : ∀ w, 0 ≤ w → ∃ k : ℕ, f w = k)
    {τ : ℝ} (hτ : 0 < τ) : ∀ᶠ u in 𝓝[<] τ, f u = Function.leftLim f τ := by
  obtain ⟨l, hl⟩ := hf.2 τ hτ
  have hll : Function.leftLim f τ = l := leftLim_eq_of_tendsto hl
  have h2 := (hl.sub_const l).abs
  simp only [sub_self, abs_zero] at h2
  have hev : ∀ᶠ u in 𝓝[<] τ, |f u - l| < 1 / 2 ∧ 0 < u :=
    (h2.eventually (gt_mem_nhds (by norm_num))).and
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hτ) fun u hu => hu.1 : ∀ᶠ u in 𝓝[<] τ, 0 < u)
  obtain ⟨lo, hlo, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
  set u0 := (lo + τ) / 2 with hu0
  have hu0I : u0 ∈ Set.Ioo lo τ := ⟨by rw [hu0]; linarith [Set.mem_Iio.1 hlo],
    by rw [hu0]; linarith [Set.mem_Iio.1 hlo]⟩
  have key : ∀ u ∈ Set.Ioo lo τ, f u = f u0 := by
    intro u hu
    obtain ⟨h1, h1p⟩ := hsub hu
    obtain ⟨h2, h2p⟩ := hsub hu0I
    obtain ⟨k, hk⟩ := hnat u h1p.le
    obtain ⟨m, hm⟩ := hnat u0 h2p.le
    refine nat_close hk hm ?_
    calc |f u - f u0| = |(f u - l) - (f u0 - l)| := by ring_nf
      _ ≤ |f u - l| + |f u0 - l| := abs_sub _ _
      _ < 1 := by linarith
  have hT : Tendsto f (𝓝[<] τ) (𝓝 (f u0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (Set.mem_Iio.1 hlo)] with u hu
    exact (key u hu).symm
  have hl0 : l = f u0 := tendsto_nhds_unique hl hT
  filter_upwards [Ioo_mem_nhdsLT (Set.mem_Iio.1 hlo)] with u hu
  rw [hll, key u hu, hl0]

theorem left_ev_tuple {N : ℕ} (x : Fin N → ℝ → ℝ) (hcad : ∀ j, IsCadlag (x j))
    (hnat : ∀ j w, 0 ≤ w → ∃ k : ℕ, x j w = k) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ u in 𝓝[<] τ, (fun j => x j u) = fun j => Function.leftLim (x j) τ := by
  have := eventually_all.2 fun j => left_ev (x j) (hcad j) (hnat j) hτ
  exact this.mono fun u hu => funext hu

theorem jump_countable (f : ℝ → ℝ) (hf : IsCadlag f) (hnat : ∀ w, 0 ≤ w → ∃ k : ℕ, f w = k) :
    {v : ℝ | 0 < v ∧ Function.leftLim f v ≠ f v}.Countable := by
  set J := {v : ℝ | 0 < v ∧ Function.leftLim f v ≠ f v} with hJ
  have hq : ∀ v : J, ∃ q : ℚ, (v : ℝ) < q ∧ ∀ w ∈ Set.Icc (v : ℝ) q, f w = f v := by
    intro v
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (right_const f hf hnat v.2.1.le)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (Set.mem_Ioi.1 hu)
    exact ⟨q, hq1, fun w hw => hsub ⟨hw.1, lt_of_le_of_lt hw.2 hq2⟩⟩
  choose qf hqf using hq
  have key : ∀ v w : J, (v : ℝ) < w → qf v = qf w → False := by
    intro v w hlt heq
    have hw_lt : (w : ℝ) < qf v := by rw [heq]; exact (hqf w).1
    have hconst : ∀ z ∈ Set.Ico (v : ℝ) w, f z = f v := fun z hz =>
      (hqf v).2 z ⟨hz.1, hz.2.le.trans hw_lt.le⟩
    have hfw : f w = f v := (hqf v).2 w ⟨hlt.le, hw_lt.le⟩
    have hll : Function.leftLim f w = f v := by
      refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
      filter_upwards [Ico_mem_nhdsLT hlt] with z hz
      exact (hconst z hz).symm
    exact w.2.2 (hll.trans hfw.symm)
  have hinj : Function.Injective qf := by
    intro v w hvw
    rcases lt_trichotomy (v : ℝ) w with h | h | h
    · exact (key v w h hvw).elim
    · exact Subtype.ext h
    · exact (key w v h hvw.symm).elim
  have : Countable J := hinj.countable
  exact Set.countable_coe_iff.1 this

/-! ### Grids -/

noncomputable def gridR (s t : ℝ) (m j : ℕ) : ℝ := s + j * ((t - s) / (m + 1))

noncomputable def phiR (s t : ℝ) (m : ℕ) (v : ℝ) : ℝ :=
  s + ((⌈(v - s) / ((t - s) / (m + 1))⌉₊ : ℝ) - 1) * ((t - s) / (m + 1))

theorem delta_pos {s t : ℝ} (hst : s < t) (m : ℕ) : 0 < (t - s) / ((m : ℝ) + 1) := by
  have : (0 : ℝ) < m + 1 := by positivity
  exact div_pos (by linarith) this

theorem grid_zero (s t : ℝ) (m : ℕ) : gridR s t m 0 = s := by simp [gridR]

theorem grid_last {s t : ℝ} (m : ℕ) : gridR s t m (m + 1) = t := by
  unfold gridR
  have : (m : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem grid_succ (s t : ℝ) (m j : ℕ) :
    gridR s t m (j + 1) - gridR s t m j = (t - s) / (m + 1) := by
  unfold gridR; push_cast; ring

theorem grid_mono {s t : ℝ} (hst : s ≤ t) (m : ℕ) : Monotone (gridR s t m) := by
  intro j k hjk
  unfold gridR
  have : (0 : ℝ) ≤ (t - s) / (m + 1) := div_nonneg (by linarith) (by positivity)
  have : (j : ℝ) ≤ k := by exact_mod_cast hjk
  nlinarith

theorem grid_ge {s t : ℝ} (hst : s ≤ t) (m j : ℕ) : s ≤ gridR s t m j := by
  have := grid_mono hst m (Nat.zero_le j); rwa [grid_zero] at this

theorem phi_bounds {s t : ℝ} (hst : s < t) (m : ℕ) {v : ℝ} (hv : s < v) :
    phiR s t m v < v ∧ v - (t - s) / (m + 1) ≤ phiR s t m v := by
  have hΔ := delta_pos hst m
  set Δ := (t - s) / ((m : ℝ) + 1) with hΔd
  set c := (v - s) / Δ with hc
  have hc0 : 0 ≤ c := div_nonneg (by linarith) hΔ.le
  have hcΔ : c * Δ = v - s := by rw [hc]; field_simp
  have h1 := Nat.le_ceil c
  have h2 := Nat.ceil_lt_add_one hc0
  unfold phiR
  rw [← hΔd, ← hc]
  constructor <;> nlinarith

theorem phi_grid {s t : ℝ} (hst : s < t) (m j : ℕ) {v : ℝ} (h1 : gridR s t m j < v)
    (h2 : v ≤ gridR s t m (j + 1)) : phiR s t m v = gridR s t m j := by
  have hΔ := delta_pos hst m
  set Δ := (t - s) / ((m : ℝ) + 1) with hΔd
  have hc : ⌈(v - s) / Δ⌉₊ = j + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero j)]
    unfold gridR at h1 h2
    rw [← hΔd] at h1 h2
    push_cast at h2 ⊢
    try simp only [Nat.add_sub_cancel]
    constructor
    · rw [lt_div_iff₀ hΔ]; linarith
    · rw [div_le_iff₀ hΔ]; linarith
  unfold phiR gridR
  rw [← hΔd, hc]
  push_cast
  ring

theorem phi_tendsto {s t : ℝ} (hst : s < t) {v : ℝ} (hv : s < v) :
    Tendsto (fun m => phiR s t m v) atTop (𝓝[<] v) := by
  have hΔ : Tendsto (fun m : ℕ => (t - s) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t - s)
    simpa [div_eq_mul_inv] using this
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => (phi_bounds hst m hv).1⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun m : ℕ => v - (t - s) / ((m : ℝ) + 1))
    (h := fun _ => v) ?_ tendsto_const_nhds (fun m => (phi_bounds hst m hv).2)
    (fun m => (phi_bounds hst m hv).1.le)
  simpa using (tendsto_const_nhds (x := v)).sub hΔ

theorem phi_meas (s t : ℝ) (m : ℕ) {β : Type*} [MeasurableSpace β] (G : ℝ → β) :
    Measurable (fun v => G (phiR s t m v)) := by
  have : (fun v => G (phiR s t m v)) = (fun k : ℕ => G (s + ((k : ℝ) - 1) * ((t - s) / (m + 1))))
      ∘ (fun v => ⌈(v - s) / ((t - s) / (m + 1))⌉₊) := rfl
  rw [this]
  exact measurable_from_nat.comp (Nat.measurable_ceil.comp
    ((measurable_id.sub_const s).div_const _))

/-! ### Jump-sum identity -/

theorem sum_Ioc_split (G : ℕ → ℝ) (b : ℕ → ℕ) (hb : Monotone b) (M : ℕ) :
    ∑ k ∈ Finset.Ioc (b 0) (b M), G k =
      ∑ j ∈ Finset.range M, ∑ k ∈ Finset.Ioc (b j) (b (j + 1)), G k := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih,
      Finset.sum_Ioc_consecutive _ (hb (Nat.zero_le M)) (hb (Nat.le_succ M))]

theorem floor_cast {a : ℝ → ℝ} (h : CountPath a) {w : ℝ} (hw : 0 ≤ w) : (⌊a w⌋₊ : ℝ) = a w := by
  obtain ⟨k, hk⟩ := h.nat w hw
  rw [hk, Nat.floor_natCast]

theorem tau_between {a : ℝ → ℝ} (h : CountPath a) {u u' : ℝ} (hu : 0 ≤ u) (huu : u ≤ u') {k : ℕ}
    (hk : k ∈ Finset.Ioc ⌊a u⌋₊ ⌊a u'⌋₊) : u < tau a k ∧ tau a k ≤ u' := by
  rw [Finset.mem_Ioc] at hk
  have hk1 : 1 ≤ k := by omega
  have hku' : (k : ℝ) ≤ a u' := by
    rw [← floor_cast h (hu.trans huu)]; exact_mod_cast hk.2
  obtain ⟨hτ0, hτu', hτk, -⟩ := tau_spec h (hu.trans huu) hk1 hku'
  refine ⟨?_, hτu'⟩
  by_contra hc
  push Not at hc
  have := h.mono (Set.mem_Ici.2 hτ0.le) (Set.mem_Ici.2 hu) hc
  rw [hτk, ← floor_cast h hu] at this
  have : k ≤ ⌊a u⌋₊ := by exact_mod_cast this
  omega

theorem jump_identity {a : ℝ → ℝ} (h : CountPath a) (F : ℝ → ℝ) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s < t) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), F (gridR s t m j) * (a (gridR s t m (j + 1)) - a (gridR s t m j)) =
      ∑ k ∈ Finset.Ioc ⌊a s⌋₊ ⌊a t⌋₊, F (phiR s t m (tau a k)) := by
  set b : ℕ → ℕ := fun j => ⌊a (gridR s t m j)⌋₊ with hb
  have hg0 : ∀ j, 0 ≤ gridR s t m j := fun j => hs.trans (grid_ge hst.le m j)
  have hbm : Monotone b := by
    intro j k hjk
    exact Nat.floor_le_floor (h.mono (Set.mem_Ici.2 (hg0 j)) (Set.mem_Ici.2 (hg0 k))
      (grid_mono hst.le m hjk))
  have hb0 : b 0 = ⌊a s⌋₊ := by simp only [hb, grid_zero]
  have hbM : b (m + 1) = ⌊a t⌋₊ := by simp only [hb, grid_last]
  rw [← hb0, ← hbM, sum_Ioc_split _ b hbm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hin : ∀ k ∈ Finset.Ioc (b j) (b (j + 1)), F (phiR s t m (tau a k)) = F (gridR s t m j) := by
    intro k hk
    obtain ⟨h1, h2⟩ := tau_between h (hg0 j) (grid_mono hst.le m (Nat.le_succ j)) hk
    rw [phi_grid hst m j h1 h2]
  rw [Finset.sum_congr rfl hin, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul,
    Nat.cast_sub (hbm (Nat.le_succ j)), hb]
  simp only
  rw [floor_cast h (hg0 _), floor_cast h (hg0 _)]
  ring

theorem cdiff {a : ℝ → ℝ} (h : CountPath a) (G : ℕ → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∑ k ∈ Finset.Icc 1 ⌊a t⌋₊, G k - ∑ k ∈ Finset.Icc 1 ⌊a s⌋₊, G k =
      ∑ k ∈ Finset.Ioc ⌊a s⌋₊ ⌊a t⌋₊, G k := by
  have hI : ∀ n : ℕ, Finset.Icc 1 n = Finset.Ioc 0 n := fun n => by
    rw [← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  rw [hI, hI, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le _)
    (Nat.floor_le_floor (h.mono (Set.mem_Ici.2 hs) (Set.mem_Ici.2 (hs.trans hst)) hst))]
  ring

/-! ### Riemann-sum identity -/

theorem riemann_identity (F : ℝ → ℝ) {s t : ℝ} (hst : s < t) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), F (gridR s t m j) * ((t - s) / (m + 1)) =
      ∫ v in s..t, F (phiR s t m v) := by
  have hpiece : ∀ j, Set.EqOn (fun _ => F (gridR s t m j)) (fun v => F (phiR s t m v))
      (Set.uIoc (gridR s t m j) (gridR s t m (j + 1))) := by
    intro j v hv
    rw [Set.uIoc_of_le (grid_mono hst.le m (Nat.le_succ j))] at hv
    simp only
    rw [phi_grid hst m j hv.1 hv.2]
  have hint : ∀ k < m + 1, IntervalIntegrable (fun v => F (phiR s t m v)) volume
      (gridR s t m k) (gridR s t m (k + 1)) :=
    fun k _ => IntervalIntegrable.congr (hpiece k) intervalIntegrable_const
  have h := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [grid_zero, grid_last] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← intervalIntegral.integral_congr_ae (Eventually.of_forall fun v hv => hpiece j hv),
    intervalIntegral.integral_const, grid_succ,
    smul_eq_mul, mul_comm]

/-! ### The two limits -/

theorem det_limits {N : ℕ} {a : ℝ → ℝ} (ha : CountPath a) (x : Fin N → ℝ → ℝ)
    (hcad : ∀ j, IsCadlag (x j)) (hnat : ∀ j w, 0 ≤ w → ∃ k : ℕ, x j w = k)
    (F : (Fin N → ℝ) → ℝ) (hF : ∀ y, |F y| ≤ 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    Tendsto (fun m => ∑ j ∈ Finset.range (m + 1), F (fun l => x l (gridR s t m j)) *
        (a (gridR s t m (j + 1)) - a (gridR s t m j))) atTop
      (𝓝 (∑ k ∈ Finset.Icc 1 ⌊a t⌋₊, F (fun l => Function.leftLim (x l) (tau a k)) -
        ∑ k ∈ Finset.Icc 1 ⌊a s⌋₊, F (fun l => Function.leftLim (x l) (tau a k)))) ∧
    Tendsto (fun m => ∑ j ∈ Finset.range (m + 1), F (fun l => x l (gridR s t m j)) *
        ((t - s) / (m + 1))) atTop (𝓝 (∫ v in s..t, F (fun l => x l v))) := by
  have hconv : ∀ v, s < v → Tendsto (fun m => F (fun l => x l (phiR s t m v))) atTop
      (𝓝 (F (fun l => Function.leftLim (x l) v))) := by
    intro v hv
    refine tendsto_const_nhds.congr' ?_
    have := (phi_tendsto hst hv).eventually (left_ev_tuple x hcad hnat (hs.trans_lt hv))
    exact this.mono fun m hm => by simp only at hm ⊢; rw [hm]
  constructor
  · simp_rw [jump_identity ha (fun v => F (fun l => x l v)) hs hst, cdiff ha _ hs hst.le]
    refine tendsto_finsetSum _ fun k hk => hconv _ ?_
    exact (tau_between ha hs hst.le hk).1
  · simp_rw [riemann_identity (fun v => F (fun l => x l v)) hst]
    have hlim : Tendsto (fun m => ∫ v in s..t, F (fun l => x l (phiR s t m v))) atTop
        (𝓝 (∫ v in s..t, F (fun l => Function.leftLim (x l) v))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
        (Eventually.of_forall fun m => ?_) (Eventually.of_forall fun m => ?_)
        intervalIntegrable_const ?_
      · exact (phi_meas s t m (fun v => F (fun l => x l v))).aestronglyMeasurable
      · exact Eventually.of_forall fun v _ => by rw [Real.norm_eq_abs]; exact hF _
      · refine Eventually.of_forall fun v hv => hconv v ?_
        rw [Set.uIoc_of_le hst.le] at hv; exact hv.1
    convert hlim using 2
    refine intervalIntegral.integral_congr_ae ?_
    have hJ : (⋃ j, {v : ℝ | 0 < v ∧ Function.leftLim (x j) v ≠ x j v}).Countable :=
      Set.countable_iUnion fun j => jump_countable (x j) (hcad j) (hnat j)
    filter_upwards [hJ.ae_notMem volume] with v hv hvI
    rw [Set.uIoc_of_le hst.le] at hvI
    have hv0 : 0 < v := hs.trans_lt hvI.1
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and, not_not] at hv
    congr 1
    funext l
    exact (hv l hv0).symm

theorem pois_shift1 (r : ℝ≥0) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * (poissonMeasure r).real {n + 1} = (r : ℝ) * (poissonMeasure r).real {n} := by
  simp only [poissonMeasure_real_singleton, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have h1 : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp

theorem pois_shift2 (r : ℝ≥0) (n : ℕ) :
    ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (poissonMeasure r).real {n + 2} =
    (r : ℝ) ^ 2 * (poissonMeasure r).real {n} := by
  simp only [poissonMeasure_real_singleton, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have h1 : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have h3 : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

theorem pois_one (r : ℝ≥0) : HasSum (fun n ↦ (poissonMeasure r).real {n}) 1 := by
  simpa only [poissonMeasure_real_singleton] using hasSum_one_poissonMeasure r

theorem pois_mean (r : ℝ≥0) :
    HasSum (fun (n : ℕ) ↦ (n : ℝ) * (poissonMeasure r).real {n}) (r : ℝ) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have key : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * (poissonMeasure r).real {n + 1} =
      (r : ℝ) * (poissonMeasure r).real {n} := pois_shift1 r
  simp_rw [key]
  simpa [mul_one] using (pois_one r).mul_left (r : ℝ)

theorem pois_fact2 (r : ℝ≥0) :
    HasSum (fun (n : ℕ) ↦ ((n : ℝ) * ((n : ℝ) - 1)) * (poissonMeasure r).real {n}) ((r : ℝ) ^ 2) := by
  apply (hasSum_nat_add_iff' 2).mp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    zero_mul, zero_add, sub_self, mul_zero, sub_zero]
  have key : ∀ n : ℕ, (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) * (poissonMeasure r).real {n + 2} =
      (r : ℝ) ^ 2 * (poissonMeasure r).real {n} := by
    intro n
    have : ((n + 2 : ℕ) : ℝ) - 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [this]
    exact pois_shift2 r n
  simp_rw [key]
  simpa [mul_one] using (pois_one r).mul_left ((r : ℝ) ^ 2)


theorem pois_ge_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {r : ℝ≥0}
    (hX : HasLaw X ((poissonMeasure r).map (fun k : ℕ => (k : ℝ))) P) :
    P {ω | 2 ≤ X ω} ≤ ENNReal.ofReal ((r : ℝ) ^ 2 / 2) := by
  have hmeas : MeasurableSet {x : ℝ | 2 ≤ x} := measurableSet_Ici
  rw [hX.measure_eq hmeas, Measure.map_apply (measurable_from_nat (f := fun k : ℕ => (k : ℝ)))
    hmeas]
  set f : ℕ → ℝ := fun n => (n : ℝ) * ((n : ℝ) - 1) / 2 with hf
  have hf0 : ∀ n : ℕ, 0 ≤ f n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hf]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      simp only [hf]; positivity
  have hs := (pois_fact2 r).div_const 2
  simp only [poissonMeasure_real_singleton] at hs
  have hint : Integrable f (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    refine hs.summable.congr fun n => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 n)]
    simp only [hf]
    ring
  have hval : ∫ n, f n ∂(poissonMeasure r) = (r : ℝ) ^ 2 / 2 := by
    rw [integral_poissonMeasure, ← hs.tsum_eq]
    congr 1; ext n; simp only [hf, smul_eq_mul]; ring
  calc (poissonMeasure r) ((fun k : ℕ => (k : ℝ)) ⁻¹' {x : ℝ | 2 ≤ x})
      = ∫⁻ n, ((fun k : ℕ => (k : ℝ)) ⁻¹' {x : ℝ | 2 ≤ x}).indicator 1 n ∂(poissonMeasure r) :=
        (lintegral_indicator_one (MeasurableSet.of_discrete)).symm
    _ ≤ ∫⁻ n, ENNReal.ofReal (f n) ∂(poissonMeasure r) := by
        refine lintegral_mono fun n => ?_
        by_cases hn : n ∈ (fun k : ℕ => (k : ℝ)) ⁻¹' {x : ℝ | 2 ≤ x}
        · rw [Set.indicator_of_mem hn, Pi.one_apply, ENNReal.one_le_ofReal]
          have h2 : (2 : ℝ) ≤ n := hn
          simp only [hf]; nlinarith
        · rw [Set.indicator_of_notMem hn]; exact bot_le
    _ = ENNReal.ofReal (∫ n, f n ∂(poissonMeasure r)) :=
        (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hf0)).symm
    _ = ENNReal.ofReal ((r : ℝ) ^ 2 / 2) := by rw [hval]


/-- On `[0, T]`, a Poisson process has no jump of size `≥ 2`, almost surely. -/
theorem unit_T {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {rate : ℝ≥0} {a : Ω → ℝ → ℝ}
    (ha : IsPoissonProcess P rate a) (T : ℝ) (hT : 0 < T) :
    ∀ᵐ ω ∂P, ∀ s, 0 < s → s ≤ T → ∃ v, 0 ≤ v ∧ v < s ∧ ∀ w ∈ Set.Ico v s, a ω s ≤ a ω w + 1 := by
  obtain ⟨-, hnat, hmono, -, -, hlaw⟩ := ha
  rw [ae_iff]
  set B := {ω | ¬ ∀ s, 0 < s → s ≤ T → ∃ v, 0 ≤ v ∧ v < s ∧
    ∀ w ∈ Set.Ico v s, a ω s ≤ a ω w + 1} with hB
  have hbound : ∀ m : ℕ, 0 < m →
      P B ≤ ENNReal.ofReal ((rate : ℝ) ^ 2 * T ^ 2 / (2 * m)) := by
    intro m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    set h : ℝ := T / m with hh
    have hh0 : 0 < h := by positivity
    have hsub : B ⊆ ⋃ k ∈ Finset.range m, {ω | 2 ≤ a ω ((k + 1 : ℕ) * h) - a ω (k * h)} := by
      intro ω hω
      simp only [hB, Set.mem_ofPred_eq, not_forall, not_exists, not_and] at hω
      obtain ⟨s, hs, hsT, hbad⟩ := hω
      set K' := ⌈s / h⌉₊ with hK'
      have hK'1 : 1 ≤ K' := Nat.one_le_iff_ne_zero.2 (by
        rw [hK']; exact (Nat.ceil_pos.2 (by positivity)).ne')
      have hK'm : K' ≤ m := by
        rw [hK']
        refine Nat.ceil_le.2 ?_
        rw [div_le_iff₀ hh0, hh]
        field_simp
        exact hsT
      have hup : s ≤ (K' : ℝ) * h := by
        have := Nat.le_ceil (s / h)
        rw [← hK'] at this
        rwa [div_le_iff₀ hh0] at this
      have hlow : ((K' - 1 : ℕ) : ℝ) * h < s := by
        have := Nat.ceil_lt_add_one (show 0 ≤ s / h by positivity)
        rw [← hK'] at this
        have e : ((K' - 1 : ℕ) : ℝ) = (K' : ℝ) - 1 := by
          rw [Nat.cast_sub hK'1]; simp
        rw [e]
        have : (K' : ℝ) - 1 < s / h := by linarith
        rwa [lt_div_iff₀ hh0] at this
      have hv0 : (0 : ℝ) ≤ ((K' - 1 : ℕ) : ℝ) * h := by positivity
      obtain ⟨w, hw, hws⟩ := hbad _ hv0 hlow
      refine Set.mem_iUnion₂.2 ⟨K' - 1, Finset.mem_range.2 (by omega), ?_⟩
      have hw0 : 0 ≤ w := hv0.trans hw.1
      have e1 : ((K' - 1 + 1 : ℕ) : ℝ) = K' := by
        rw [Nat.sub_add_cancel hK'1]
      show 2 ≤ a ω ((K' - 1 + 1 : ℕ) * h) - a ω ((K' - 1 : ℕ) * h)
      rw [e1]
      have m1 := hmono ω (Set.mem_Ici.2 hv0) (Set.mem_Ici.2 hw0) hw.1
      have m2 := hmono ω (Set.mem_Ici.2 hs.le) (Set.mem_Ici.2 (hs.le.trans hup)) hup
      obtain ⟨kw, hkw⟩ := hnat ω w hw0
      obtain ⟨ks, hks⟩ := hnat ω s hs.le
      have hgap : (kw : ℝ) + 1 < ks := by rw [← hkw, ← hks]; linarith
      have hgap' : kw + 2 ≤ ks := by
        have : kw + 1 < ks := by exact_mod_cast hgap
        omega
      have : (kw : ℝ) + 2 ≤ ks := by exact_mod_cast hgap'
      rw [hkw] at m1
      rw [hks] at m2
      linarith
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    have hk : ∀ k ∈ Finset.range m, P {ω | 2 ≤ a ω ((k + 1 : ℕ) * h) - a ω (k * h)} ≤
        ENNReal.ofReal (((rate : ℝ) * h) ^ 2 / 2) := by
      intro k _
      have hk0 : (0 : ℝ) ≤ k * h := by positivity
      have hkk : (k : ℝ) * h ≤ (k + 1 : ℕ) * h := by push_cast; nlinarith
      have := pois_ge_two (hlaw _ _ hk0 hkk)
      have e : ((k + 1 : ℕ) : ℝ) * h - k * h = h := by push_cast; ring
      rw [e, NNReal.coe_mul, Real.coe_toNNReal _ hh0.le] at this
      exact this
    refine (Finset.sum_le_sum hk).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hh]
    field_simp
  have hT0 : Tendsto (fun m : ℕ => ENNReal.ofReal ((rate : ℝ) ^ 2 * T ^ 2 / (2 * ((m : ℝ) + 1))))
      atTop (𝓝 (ENNReal.ofReal 0)) := by
    refine ENNReal.tendsto_ofReal ?_
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul ((rate : ℝ) ^ 2 * T ^ 2 / 2)
    rw [mul_zero] at this
    refine this.congr fun m => ?_
    field_simp
  rw [ENNReal.ofReal_zero] at hT0
  refine le_antisymm (ge_of_tendsto' hT0 fun m => ?_) bot_le
  have := hbound (m + 1) (Nat.succ_pos m)
  push_cast at this
  exact this

theorem countPath_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {rate : ℝ≥0}
    {a : Ω → ℝ → ℝ} (ha : IsPoissonProcess P rate a) : ∀ᵐ ω ∂P, CountPath (a ω) := by
  have hall : ∀ᵐ ω ∂P, ∀ T : ℕ, ∀ s : ℝ, 0 < s → s ≤ ((T + 1 : ℕ) : ℝ) →
      ∃ v : ℝ, 0 ≤ v ∧ v < s ∧ ∀ w ∈ Set.Ico v s, a ω s ≤ a ω w + 1 :=
    ae_all_iff.2 fun T => unit_T ha _ (by positivity)
  filter_upwards [hall] with ω hω
  obtain ⟨h0, hnat, hmono, hrc, -, -⟩ := ha
  refine ⟨h0 ω, hnat ω, hmono ω, hrc ω, fun s hs => ?_⟩
  obtain ⟨T, hT⟩ := exists_nat_ge s
  exact hω T s hs (hT.trans (by push_cast; linarith))


/-! ### The history filtration -/


theorem jump_limit' {N : ℕ} {a : ℝ → ℝ} (ha : CountPath a) (x : Fin N → ℝ → ℝ)
    (hcad : ∀ j, IsCadlag (x j)) (hnat : ∀ j w, 0 ≤ w → ∃ k : ℕ, x j w = k)
    (F : ℕ → (Fin N → ℝ) → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    Tendsto (fun m => ∑ j ∈ Finset.range (m + 1),
        ∑ k ∈ Finset.Ioc ⌊a (gridR s t m j)⌋₊ ⌊a (gridR s t m (j + 1))⌋₊,
          F k (fun l => x l (gridR s t m j))) atTop
      (𝓝 (∑ k ∈ Finset.Ioc ⌊a s⌋₊ ⌊a t⌋₊,
        F k (fun l => Function.leftLim (x l) (tau a k)))) := by
  have hg0 : ∀ m j, 0 ≤ gridR s t m j := fun m j => hs.trans (grid_ge hst.le m j)
  have hid : ∀ m, ∑ j ∈ Finset.range (m + 1),
      ∑ k ∈ Finset.Ioc ⌊a (gridR s t m j)⌋₊ ⌊a (gridR s t m (j + 1))⌋₊,
        F k (fun l => x l (gridR s t m j)) =
      ∑ k ∈ Finset.Ioc ⌊a s⌋₊ ⌊a t⌋₊, F k (fun l => x l (phiR s t m (tau a k))) := by
    intro m
    have hbm : Monotone (fun j => ⌊a (gridR s t m j)⌋₊) := fun j k hjk =>
      Nat.floor_le_floor (ha.mono (Set.mem_Ici.2 (hg0 m j)) (Set.mem_Ici.2 (hg0 m k))
        (grid_mono hst.le m hjk))
    have h := sum_Ioc_split (fun k => F k (fun l => x l (phiR s t m (tau a k))))
      (fun j => ⌊a (gridR s t m j)⌋₊) hbm (m + 1)
    simp only [grid_zero, grid_last] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨h1, h2⟩ := tau_between ha (hg0 m j) (grid_mono hst.le m (Nat.le_succ j)) hk
    rw [phi_grid hst m j h1 h2]
  simp_rw [hid]
  refine tendsto_finsetSum _ fun k hk => ?_
  have hv := (tau_between ha hs hst.le hk).1
  refine tendsto_const_nhds.congr' ?_
  have := (phi_tendsto hst hv).eventually (left_ev_tuple x hcad hnat (hs.trans_lt hv))
  exact this.mono fun m hm => by simp only at hm ⊢; rw [hm]

/-! ### The primitive σ-algebra -/

def primO {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ) :
    MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (i : Fin N) => ((S.X0m n i ω : ℝ), S.Z n i 0 ω)) inferInstance ⊔
    (⨆ i : Fin N, MeasurableSpace.comap (S.E n i) inferInstance) ⊔
    (⨆ i : Fin N, MeasurableSpace.comap (fun ω (k : ℕ) => S.Z n i (k + 1) ω) inferInstance) ⊔
    MeasurableSpace.comap (fun ω (k : ℕ) => S.θ n (k + 1) ω) inferInstance

def pastA {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ) (s : ℝ≥0) :
    MeasurableSpace Ω :=
  ⨆ (v : ℝ≥0) (_ : v ≤ s), MeasurableSpace.comap (fun ω => S.A0 n ω v) inferInstance

def Gs {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ) (s : ℝ≥0) :
    MeasurableSpace Ω := primO S n ⊔ pastA S n s

theorem ioc_sum_meas : Measurable (fun p : (ℕ → ℝ) × (ℕ × ℕ) =>
    ∑ k ∈ Finset.Ioc p.2.1 p.2.2, p.1 k) :=
  measurable_from_prod_countable_left fun y => by
    show Measurable fun x : ℕ → ℝ => ∑ k ∈ Finset.Ioc y.1 y.2, x k
    exact Finset.measurable_sum _ fun k _ => measurable_pi_apply k

theorem AEM.ioc_sum {Ω : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {B1 B2 : Ω → ℕ} (hB1 : AEM m P B1) (hB2 : AEM m P B2) {h : ℕ → Ω → ℝ}
    (hh : ∀ k, 1 ≤ k → AEM m P (h k)) :
    AEM m P (fun ω => ∑ k ∈ Finset.Ioc (B1 ω) (B2 ω), h k ω) := by
  have hh' : ∀ k, AEM m P (fun ω => if 1 ≤ k then h k ω else 0) := by
    intro k
    by_cases hk : 1 ≤ k
    · simpa [hk] using hh k hk
    · simpa [hk] using AEM.const (m := m) (P := P) (0 : ℝ)
  have hT := (AEM.pi hh').prodMk (hB1.prodMk hB2)
  refine (hT.comp ioc_sum_meas).congr (Eventually.of_forall fun ω => ?_)
  refine Finset.sum_congr rfl fun k hk => ?_
  have : 1 ≤ k := by have := (Finset.mem_Ioc.1 hk).1; omega
  simp [this]

theorem rank_eq_meas (i : Fin N) : Measurable (fun p : (Fin N → ℝ) × Fin N =>
    if rank p.1 i = p.2 then (1 : ℝ) else 0) :=
  measurable_from_prod_countable_left fun r =>
    Measurable.ite ((meas_rank i) (measurableSet_singleton r)) measurable_const measurable_const

/-- The σ-algebra generated by the primitives, the whole arrival path and `θ_1, …, θ_{k-1}`. -/
def Qk {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n k : ℕ) :
    MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (i : Fin N) => ((S.X0m n i ω : ℝ), S.Z n i 0 ω)) inferInstance ⊔
    (⨆ i : Fin N, MeasurableSpace.comap (S.E n i) inferInstance) ⊔
    (⨆ i : Fin N, MeasurableSpace.comap (fun ω (k : ℕ) => S.Z n i (k + 1) ω) inferInstance) ⊔
    MeasurableSpace.comap (S.A0 n) inferInstance ⊔
    (⨆ (j : ℕ) (_ : j + 1 < k), MeasurableSpace.comap (S.θ n (j + 1)) inferInstance)

theorem arrivalEpoch_eq_tau (a : ℝ → ℝ) (k : ℕ) : arrivalEpoch a k = tau a k := rfl

/-- Selecting the rank indicator of the `k`-th arrival inside a grid cell. -/
theorem sel_meas (i : Fin N) (k : ℕ) (r : Fin N) : Measurable (fun p : (Fin N → ℝ) × (ℕ × ℕ) =>
    if p.2.1 < k ∧ k ≤ p.2.2 then (if rank p.1 i = r then (1 : ℝ) else 0) else 0) :=
  measurable_from_prod_countable_left fun ab => by
    by_cases h : ab.1 < k ∧ k ≤ ab.2
    · simp only [h.1, h.2, and_self, ↓reduceIte]
      exact Measurable.ite ((meas_rank i) (measurableSet_singleton r)) measurable_const
        measurable_const
    · simp only [h, if_false]
      exact measurable_const

end Aux_RankBasedSDI_hr

open Aux_RankBasedSDI_hr RankBasedSDI.LoadBalancing in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (n : ℕ) (i : Fin N) {k : ℕ} (hk : 1 ≤ k) (s t : ℝ≥0)
    {B : Set Ω} (hB : MeasurableSet[historySigma S n s] B) (r : Fin N) :
    ∃ B' : Set Ω, MeasurableSet[
        MeasurableSpace.comap (fun ω (i : Fin N) => ((S.X0m n i ω : ℝ), S.Z n i 0 ω)) inferInstance ⊔
        (⨆ i : Fin N, MeasurableSpace.comap (S.E n i) inferInstance) ⊔
        (⨆ i : Fin N, MeasurableSpace.comap (fun ω (k : ℕ) => S.Z n i (k + 1) ω) inferInstance) ⊔
        MeasurableSpace.comap (S.A0 n) inferInstance ⊔
        (⨆ (j : ℕ) (_ : j + 1 < k), MeasurableSpace.comap (S.θ n (j + 1)) inferInstance)] B' ∧
      {ω | ω ∈ B ∧ ⌊S.A0 n ω s⌋₊ < k ∧ k ≤ ⌊S.A0 n ω t⌋₊ ∧
        rank (fun j => Function.leftLim (S.X n j ω) (arrivalEpoch (S.A0 n ω) k)) i = r}
        =ᵐ[S.P] B' := by
  -- measurability of the primitives with respect to `Qk`
  have hRQ : ∀ v : ℝ≥0,
      MeasurableSpace.comap (fun ω (i : Fin N) => ((S.X0m n i ω : ℝ), S.Z n i 0 ω)) inferInstance ⊔
        (⨆ i : Fin N, MeasurableSpace.comap (S.E n i) inferInstance) ⊔
        (⨆ i : Fin N, MeasurableSpace.comap (fun ω (k : ℕ) => S.Z n i (k + 1) ω) inferInstance) ⊔
        (⨆ (u : ℝ≥0) (_ : u ≤ v), MeasurableSpace.comap (fun ω => S.A0 n ω u) inferInstance) ⊔
        (⨆ (j : ℕ) (_ : j + 1 < k), MeasurableSpace.comap (S.θ n (j + 1)) inferInstance)
        ≤ Qk S n k := by
    intro v
    unfold Qk
    refine sup_le_sup_right (sup_le_sup_left (iSup₂_le fun u _ => ?_) _) _
    exact Measurable.comap_le (f := fun ω => S.A0 n ω u)
      ((measurable_pi_apply (u : ℝ)).comp (comap_measurable (S.A0 n)))
  have hA0Q : ∀ u : ℝ, Measurable[Qk S n k] (fun ω => S.A0 n ω u) := fun u =>
    (measurable_pi_apply u).comp ((comap_measurable (S.A0 n)).mono
      (le_sup_of_le_left le_sup_right) le_rfl)
  have hθQ : ∀ j, 1 ≤ j → j < k → Measurable[Qk S n k] (S.θ n j) := by
    intro j hj1 hjk
    have hj' : j - 1 + 1 = j := Nat.sub_add_cancel hj1
    rw [← hj']
    exact (comap_measurable (S.θ n (j - 1 + 1))).mono (le_sup_of_le_right
      (le_iSup₂_of_le (f := fun (j : ℕ) (_ : j + 1 < k) =>
        MeasurableSpace.comap (S.θ n (j + 1)) inferInstance) (j - 1) (by omega) le_rfl)) le_rfl
  have hEQ : ∀ i (v : ℝ), Measurable[Qk S n k] (fun ω => S.E n i ω v) := fun i v =>
    (measurable_pi_apply v).comp ((comap_measurable (S.E n i)).mono
      (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_right
        (le_iSup (fun i : Fin N => MeasurableSpace.comap (S.E n i) inferInstance) i))))) le_rfl)
  have hinitQ : Measurable[Qk S n k]
      (fun ω (i : Fin N) => ((S.X0m n i ω : ℝ), S.Z n i 0 ω)) :=
    (comap_measurable _).mono (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left
      le_sup_left))) le_rfl
  have hX0Q : ∀ i, Measurable[Qk S n k] (fun ω => (S.X0m n i ω : ℝ)) := fun i =>
    measurable_fst.comp ((measurable_pi_apply i).comp hinitQ)
  have hEk : MeasurableSet {ω | ⌊S.A0 n ω s⌋₊ < k} :=
    measurableSet_lt (Nat.measurable_floor.comp (S.A0_measurable n s)) measurable_const
  have hEkQ : MeasurableSet[Qk S n k] {ω | ⌊S.A0 n ω s⌋₊ < k} :=
    (Nat.measurable_floor.comp (hA0Q s)) measurableSet_Iio
  set P' := S.P.restrict {ω | ⌊S.A0 n ω s⌋₊ < k} with hP'
  have hmono : ∀ ω (v : ℝ≥0), v ≤ s → ⌊S.A0 n ω v⌋₊ ≤ ⌊S.A0 n ω s⌋₊ := fun ω v hv =>
    Nat.floor_le_floor ((S.A0_poisson n).2.2.1 ω (Set.mem_Ici.2 v.2) (Set.mem_Ici.2 s.2)
      (NNReal.coe_le_coe.2 hv))
  -- queue lengths on the event `{A0(s) < k}`
  have hX : ∀ v : ℝ≥0, v ≤ s → ∀ i, AEM (Qk S n k) P' (fun ω => S.X n i ω v) := by
    intro v hv i
    obtain ⟨Y, hY, hXY⟩ := queue_length_recovery S n i v k
    refine ⟨Y, hY.mono (hRQ v) le_rfl, ?_⟩
    filter_upwards [ae_restrict_of_ae hXY, ae_restrict_mem hEk] with ω hω hE
    exact hω (lt_of_le_of_lt (hmono ω v hv) hE)
  have hgp : ∀ v : ℝ≥0, v ≤ s → ∀ m j, j ≤ m + 1 →
      ∀ i, AEM (Qk S n k) P' (fun ω => S.X n i ω (gridR 0 v m j)) := by
    intro v hv m j hj i
    have h0 : 0 ≤ gridR 0 (v : ℝ) m j := grid_ge v.2 m j
    have hle : gridR 0 (v : ℝ) m j ≤ v := by
      have := grid_mono v.2 m hj; rwa [grid_last] at this
    exact hX ⟨gridR 0 v m j, h0⟩ (NNReal.coe_le_coe.1 (hle.trans (NNReal.coe_le_coe.2 hv))) i
  have hcp := countPath_ae (S.A0_poisson n)
  -- busy times
  have hT : ∀ v : ℝ≥0, v ≤ s → ∀ i, AEM (Qk S n k) P' (fun ω => S.T n i ω v) := by
    intro v hv i
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ v from zero_le) with h0 | hpos
    · subst h0
      refine (AEM.const (0 : ℝ)).congr ?_
      filter_upwards [ae_restrict_of_ae (S.busy n i)] with ω hω
      rw [NNReal.coe_zero, hω _ le_rfl]; simp
    · have hvR : (0 : ℝ) < v := hpos
      refine AEM.limit (f := fun m ω => ∑ j ∈ Finset.range (m + 1),
        (fun y : Fin N → ℝ => if 0 < y i then (1 : ℝ) else 0)
          (fun l => S.X n l ω (gridR 0 v m j)) * (((v : ℝ) - 0) / (m + 1))) (fun m => ?_) ?_
      · refine AEM.finset_sum _ fun j hj => AEM.mul ?_ (AEM.const _)
        have hj' : j ≤ m + 1 := by have := Finset.mem_range.1 hj; omega
        exact (hgp v hv m j hj' i).comp
          (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
            measurable_const)
      · filter_upwards [ae_restrict_of_ae hcp, ae_restrict_of_ae (S.busy n i)] with ω hω hb
        have := (det_limits hω (fun j => S.X n j ω) (fun j => S.X_cadlag n j ω)
          (fun j w hw => S.X_nat n j ω w hw) (fun y : Fin N → ℝ => if 0 < y i then (1 : ℝ) else 0)
          (fun y => by split_ifs <;> norm_num) le_rfl hvR).2
        rw [hb v v.2]
        exact this
  -- routed arrivals (only the marks `θ_1, …, θ_{k-1}` enter on `{A0(s) < k}`)
  have hA : ∀ v : ℝ≥0, v ≤ s → ∀ i, AEM (Qk S n k) P' (fun ω => S.A n i ω v) := by
    intro v hv i
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ v from zero_le) with h0 | hpos
    · subst h0
      refine (AEM.const (0 : ℝ)).congr ?_
      filter_upwards [ae_restrict_of_ae (S.routing n i)] with ω hω
      rw [NNReal.coe_zero, hω _ le_rfl]
      unfold routedCount
      simp [(S.A0_poisson n).1 ω]
    · have hvR : (0 : ℝ) < v := hpos
      refine AEM.limit (f := fun m ω => ∑ j ∈ Finset.range (m + 1),
        ∑ k' ∈ Finset.Ioc ⌊S.A0 n ω (gridR 0 v m j)⌋₊ ⌊S.A0 n ω (gridR 0 v m (j + 1))⌋₊,
          (fun k' (y : Fin N → ℝ) =>
            if k' < k then (if rank y i = S.θ n k' ω then (1 : ℝ) else 0) else 0) k'
            (fun l => S.X n l ω (gridR 0 v m j))) (fun m => ?_) ?_
      · refine AEM.finset_sum _ fun j hj => ?_
        have hj' : j ≤ m + 1 := by have := Finset.mem_range.1 hj; omega
        have hj'' : j + 1 ≤ m + 1 := by have := Finset.mem_range.1 hj; omega
        have hgle : ∀ j, j ≤ m + 1 → (⟨gridR 0 v m j, grid_ge v.2 m j⟩ : ℝ≥0) ≤ s := by
          intro j hj
          have hle : gridR 0 (v : ℝ) m j ≤ v := by
            have := grid_mono v.2 m hj; rwa [grid_last] at this
          exact NNReal.coe_le_coe.1 (hle.trans (NNReal.coe_le_coe.2 hv))
        refine AEM.ioc_sum ?_ ?_ fun k' hk' => ?_
        · exact AEM.of_meas _ (Nat.measurable_floor.comp (hA0Q _))
        · exact AEM.of_meas _ (Nat.measurable_floor.comp (hA0Q _))
        · by_cases hkk : k' < k
          · simp only [hkk, if_true]
            exact (AEM.pi fun l => hgp v hv m j hj' l).comp₂ (AEM.of_meas _ (hθQ k' hk' hkk))
              (h := fun (y : Fin N → ℝ) (r : Fin N) => if rank y i = r then (1 : ℝ) else 0)
              (rank_eq_meas i)
          · simp only [hkk, if_false]
            exact AEM.const _
      · filter_upwards [ae_restrict_of_ae hcp, ae_restrict_of_ae (S.routing n i),
          ae_restrict_mem hEk] with ω hω hr hE
        have := jump_limit' hω (fun j => S.X n j ω) (fun j => S.X_cadlag n j ω)
          (fun j w hw => S.X_nat n j ω w hw)
          (fun k' (y : Fin N → ℝ) =>
            if k' < k then (if rank y i = S.θ n k' ω then (1 : ℝ) else 0) else 0) le_rfl hvR
        rw [hr v v.2]
        unfold routedCount
        have hI : Finset.Icc 1 ⌊S.A0 n ω v⌋₊ = Finset.Ioc ⌊S.A0 n ω 0⌋₊ ⌊S.A0 n ω v⌋₊ := by
          rw [(S.A0_poisson n).1 ω, Nat.floor_zero, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
        rw [hI]
        convert this using 2
        refine Finset.sum_congr rfl fun k' hk' => ?_
        have : k' < k := lt_of_le_of_lt ((Finset.mem_Ioc.1 hk').2)
          (lt_of_le_of_lt (hmono ω v hv) hE)
        simp only [this, ↓reduceIte]
        rfl
  -- departures, by the balance equation
  have hD : ∀ v : ℝ≥0, v ≤ s → ∀ i, AEM (Qk S n k) P' (fun ω => S.D n i ω v) := by
    intro v hv i
    refine ((((AEM.of_meas _ (hX0Q i)).add (AEM.of_meas _ (hEQ i v))).add (hA v hv i)).sub
      (hX v hv i)).congr ?_
    filter_upwards [ae_restrict_of_ae (S.balance n i)] with ω hω
    rw [hω v v.2]; ring
  -- the routing mark of the latest arrival
  have hθlast : ∀ v : ℝ≥0, v ≤ s → AEM (Qk S n k) P' (fun ω =>
      (if 1 ≤ ⌊S.A0 n ω v⌋₊ then ((S.θ n ⌊S.A0 n ω v⌋₊ ω : ℕ) + 1) else 0 : ℕ)) := by
    intro v hv
    refine (AEM.of_meas _ (meas_nat_index (m := Qk S n k)
      (Y := fun k' ω => (if 1 ≤ k' ∧ k' < k then ((S.θ n k' ω : ℕ) + 1) else 0 : ℕ))
      (fun k' => ?_) (Nat.measurable_floor.comp (hA0Q v)))).congr ?_
    · by_cases hk' : 1 ≤ k' ∧ k' < k
      · simp only [hk', and_self, if_true]
        exact (measurable_of_countable (fun r : Fin N => (r : ℕ) + 1)).comp (hθQ k' hk'.1 hk'.2)
      · simp only [hk', if_false]
        exact measurable_const
    · filter_upwards [ae_restrict_mem hEk] with ω hE
      have hlt : ⌊S.A0 n ω v⌋₊ < k := lt_of_le_of_lt (hmono ω v hv) hE
      by_cases h1 : 1 ≤ ⌊S.A0 n ω v⌋₊
      · simp [h1, hlt]
      · simp [h1]
  have hle : historySigma S n s ≤ aeSigma (Qk S n k) P' := by
    unfold historySigma
    refine sup_le ((Measurable.comap_le hinitQ).trans le_aeSigma) (iSup₂_le fun v hv => ?_)
    refine AEM.meas_aeSigma ?_ |>.comap_le
    refine AEM.prodMk (AEM.pi fun i => ?_)
      ((AEM.of_meas _ (hA0Q v)).prodMk (hθlast v hv))
    exact (AEM.of_meas _ (hEQ i v)).prodMk ((hA v hv i).prodMk ((hD v hv i).prodMk
      ((hX v hv i).prodMk (hT v hv i))))
  obtain ⟨B1, hB1, hBB1⟩ := hle B hB
  -- the rank of the `k`-th arrival
  have hg : AEM (Qk S n k) S.P (fun ω => if k ≤ ⌊S.A0 n ω t⌋₊ ∧
      rank (fun j => Function.leftLim (S.X n j ω) (arrivalEpoch (S.A0 n ω) k)) i = r
      then (1 : ℝ) else 0) := by
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from zero_le) with h0 | hpos
    · subst h0
      refine (AEM.const (0 : ℝ)).congr (Eventually.of_forall fun ω => ?_)
      beta_reduce
      rw [if_neg]
      intro h
      have h' := h.1
      simp only [NNReal.coe_zero, (S.A0_poisson n).1 ω, Nat.floor_zero] at h'
      omega
    · have htR : (0 : ℝ) < t := hpos
      refine AEM.limit (f := fun m ω => ∑ j ∈ Finset.range (m + 1),
        ∑ k' ∈ Finset.Ioc ⌊S.A0 n ω (gridR 0 t m j)⌋₊ ⌊S.A0 n ω (gridR 0 t m (j + 1))⌋₊,
          (fun k' (y : Fin N → ℝ) =>
            if k' = k then (if rank y i = r then (1 : ℝ) else 0) else 0) k'
            (fun l => S.X n l ω (gridR 0 t m j))) (fun m => ?_) ?_
      · refine AEM.finset_sum _ fun j _ => ?_
        choose Y hY hXY using fun l => queue_length_recovery S n l
          ⟨gridR 0 t m j, grid_ge t.2 m j⟩ k
        have hYQ : ∀ l, Measurable[Qk S n k] (Y l) := fun l => (hY l).mono (hRQ _) le_rfl
        refine (((AEM.pi fun l => AEM.of_meas _ (hYQ l)).prodMk
          ((AEM.of_meas _ (Nat.measurable_floor.comp (hA0Q (gridR 0 t m j)))).prodMk
          (AEM.of_meas _ (Nat.measurable_floor.comp (hA0Q (gridR 0 t m (j + 1))))))).comp
          (sel_meas i k r)).congr ?_
        filter_upwards [ae_all_iff.2 hXY] with ω hω
        simp only [Function.comp_apply]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_Ioc]
        by_cases h : ⌊S.A0 n ω (gridR 0 t m j)⌋₊ < k ∧ k ≤ ⌊S.A0 n ω (gridR 0 t m (j + 1))⌋₊
        · have hx : (fun l => S.X n l ω (gridR 0 t m j)) = fun l => Y l ω :=
            funext fun l => hω l h.1
          rw [if_pos h, if_pos h, hx]
        · rw [if_neg h, if_neg h]
      · filter_upwards [hcp] with ω hω
        have := jump_limit' hω (fun j => S.X n j ω) (fun j => S.X_cadlag n j ω)
          (fun j w hw => S.X_nat n j ω w hw)
          (fun k' (y : Fin N → ℝ) => if k' = k then (if rank y i = r then (1 : ℝ) else 0) else 0)
          le_rfl htR
        convert this using 2
        rw [(S.A0_poisson n).1 ω, Nat.floor_zero, Finset.sum_ite_eq', arrivalEpoch_eq_tau]
        simp only [Finset.mem_Ioc]
        by_cases h1 : k ≤ ⌊S.A0 n ω t⌋₊
        · have h1' : 0 < k ∧ k ≤ ⌊S.A0 n ω t⌋₊ := ⟨hk, h1⟩
          rw [if_pos h1']
          by_cases h2 : rank (fun j => Function.leftLim (S.X n j ω) (tau (S.A0 n ω) k)) i = r
          · simp [h1, h2]
          · simp [h1, h2]
        · have h1' : ¬ (0 < k ∧ k ≤ ⌊S.A0 n ω t⌋₊) := fun h => h1 h.2
          rw [if_neg h1']
          simp [h1]
  obtain ⟨C2, hC2, hgC2⟩ := (AEM.meas_aeSigma hg) (measurableSet_singleton (1 : ℝ))
  have hpre : (fun ω => if k ≤ ⌊S.A0 n ω t⌋₊ ∧
      rank (fun j => Function.leftLim (S.X n j ω) (arrivalEpoch (S.A0 n ω) k)) i = r
      then (1 : ℝ) else 0) ⁻¹' {1} = {ω | k ≤ ⌊S.A0 n ω t⌋₊ ∧
      rank (fun j => Function.leftLim (S.X n j ω) (arrivalEpoch (S.A0 n ω) k)) i = r} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · exact ⟨fun h' => absurd h' (by norm_num), fun h' => absurd h' h⟩
  rw [hpre] at hgC2
  refine ⟨(B1 ∩ {ω | ⌊S.A0 n ω s⌋₊ < k}) ∩ C2,
    (show MeasurableSet[Qk S n k] _ from (hB1.inter hEkQ).inter hC2), ?_⟩
  have hBB1' := (ae_restrict_iff' hEk).1 hBB1
  filter_upwards [hBB1', hgC2] with ω h1 h2
  apply propext
  change (ω ∈ B ∧ _ ∧ _ ∧ _) ↔ ((ω ∈ B1 ∧ ⌊S.A0 n ω s⌋₊ < k) ∧ ω ∈ C2)
  have h2' : (k ≤ ⌊S.A0 n ω t⌋₊ ∧
      rank (fun j => Function.leftLim (S.X n j ω) (arrivalEpoch (S.A0 n ω) k)) i = r) ↔ ω ∈ C2 :=
    Iff.of_eq h2
  by_cases hE : ⌊S.A0 n ω s⌋₊ < k
  · have h1' : ω ∈ B ↔ ω ∈ B1 := Iff.of_eq (h1 hE)
    rw [← h2', ← h1']
    tauto
  · constructor
    · intro h; exact absurd h.2.1 hE
    · intro h; exact absurd h.1.2 hE
