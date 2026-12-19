-- Prove2me | solution 1 for UnstructuredDemand.S.exists_std_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T15:37:30.551767+00:00
-- url     : https://prove2.me/submissions/974518ed-f5a9-42b8-a5a5-402f6c6408ce

import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.style.longLine false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.S
/-- Ternary weight. -/
noncomputable def tw (β : ℕ → ℝ) (k : ℕ) : ℝ := 2 * β k / 3 ^ (k + 1)
lemma tw_abs_le (β : ℕ → ℝ) (hβ : ∀ k, β k = 0 ∨ β k = 1) (k : ℕ) :
    |tw β k| ≤ 2 / 3 ^ (k + 1) := by
  unfold tw
  rcases hβ k with h | h <;> rw [h] <;> simp [abs_div] <;> positivity
lemma summable_geo3 : Summable (fun k : ℕ => (2 : ℝ) / 3 ^ (k + 1)) := by
  have : (fun k : ℕ => (2 : ℝ) / 3 ^ (k + 1)) = fun k => (2 / 3) * (1 / 3 : ℝ) ^ k := by
    funext k; rw [pow_succ, one_div_pow]; field_simp
  rw [this]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
lemma summable_tw (β : ℕ → ℝ) (hβ : ∀ k, β k = 0 ∨ β k = 1) : Summable (tw β) :=
  Summable.of_norm_bounded summable_geo3 (fun k => by
    rw [Real.norm_eq_abs]; exact tw_abs_le β hβ k)
lemma tsum_tail_geo (j : ℕ) : ∑' k : ℕ, (2 : ℝ) / 3 ^ (k + j + 2) = 1 / 3 ^ (j + 1) := by
  have : (fun k : ℕ => (2 : ℝ) / 3 ^ (k + j + 2)) = fun k => (2 / 3 ^ (j + 2)) * (1 / 3 : ℝ) ^ k := by
    funext k
    rw [one_div_pow, show k + j + 2 = k + (j + 2) by ring, pow_add]
    field_simp
  rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ,
    pow_succ]
  field_simp
  norm_num
lemma tern_inj (β β' : ℕ → ℝ) (hβ : ∀ k, β k = 0 ∨ β k = 1) (hβ' : ∀ k, β' k = 0 ∨ β' k = 1)
    (h : ∑' k, tw β k = ∑' k, tw β' k) : β = β' := by
  by_contra hne
  have hex : ∃ k, β k ≠ β' k := by
    by_contra hc; push Not at hc; exact hne (funext hc)
  classical
  set j := Nat.find hex with hj
  have hjne : β j ≠ β' j := Nat.find_spec hex
  have hlt : ∀ k < j, β k = β' k := fun k hk => by
    have := Nat.find_min hex hk; push Not at this; exact this
  set d : ℕ → ℝ := fun k => tw β k - tw β' k with hd
  have hds : Summable d := (summable_tw β hβ).sub (summable_tw β' hβ')
  have hd0 : ∑' k, d k = 0 := by
    rw [hd, (summable_tw β hβ).tsum_sub (summable_tw β' hβ'), h, sub_self]
  have hsplit := hds.sum_add_tsum_nat_add (j + 1)
  have hhead : ∑ i ∈ Finset.range (j + 1), d i = d j := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
    intro k hk
    simp only [hd, tw, hlt k (Finset.mem_range.1 hk), sub_self]
  have hdj : |d j| = 2 / 3 ^ (j + 1) := by
    simp only [hd, tw]
    rcases hβ j with h1 | h1 <;> rcases hβ' j with h2 | h2 <;> rw [h1, h2] at hjne ⊢ <;>
      simp_all [abs_div]
  have htail : |∑' i, d (i + (j + 1))| ≤ 1 / 3 ^ (j + 1) := by
    have hb : ∀ i, |d (i + (j + 1))| ≤ 2 / 3 ^ (i + j + 2) := by
      intro i
      have h1 := tw_abs_le β hβ (i + (j + 1))
      have h2 := tw_abs_le β' hβ' (i + (j + 1))
      have e : i + (j + 1) + 1 = i + j + 2 := by ring
      rw [e] at h1 h2
      simp only [hd]
      have : |tw β (i + (j + 1)) - tw β' (i + (j + 1))| ≤
          |tw β (i + (j + 1))| + |tw β' (i + (j + 1))| := abs_sub _ _
      have p1 : 0 ≤ tw β (i + (j + 1)) := by
        unfold tw; rcases hβ (i + (j + 1)) with h | h <;> rw [h] <;> positivity
      have p2 : 0 ≤ tw β' (i + (j + 1)) := by
        unfold tw; rcases hβ' (i + (j + 1)) with h | h <;> rw [h] <;> positivity
      rw [abs_of_nonneg p1] at h1; rw [abs_of_nonneg p2] at h2
      rw [abs_le]; constructor <;> linarith
    have hsg : Summable (fun i : ℕ => (2 : ℝ) / 3 ^ (i + j + 2)) := by
      have := (summable_nat_add_iff (j + 1)).2 summable_geo3
      refine this.congr fun i => ?_
      show (2:ℝ) / 3 ^ (i + (j + 1) + 1) = 2 / 3 ^ (i + j + 2); congr 2
    calc |∑' i, d (i + (j + 1))| ≤ ∑' i, |d (i + (j + 1))| := by
          rw [← Real.norm_eq_abs]
          refine (norm_tsum_le_tsum_norm ?_).trans_eq (by simp [Real.norm_eq_abs])
          exact ((summable_nat_add_iff (j + 1)).2 hds).norm
      _ ≤ ∑' i, (2 : ℝ) / 3 ^ (i + j + 2) := by
          refine Summable.tsum_le_tsum hb ?_ hsg
          exact ((summable_nat_add_iff (j + 1)).2 hds).abs
      _ = 1 / 3 ^ (j + 1) := tsum_tail_geo j
  rw [hhead, hd0] at hsplit
  have : d j = -∑' i, d (i + (j + 1)) := by linarith
  rw [this, abs_neg] at hdj
  have hpos : (0 : ℝ) < 1 / 3 ^ (j + 1) := by positivity
  have : 2 / 3 ^ (j + 1) = 2 * (1 / 3 ^ (j + 1) : ℝ) := by ring
  linarith
end UnstructuredDemand.S
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
namespace UnstructuredDemand.S
/-- Generalized inverse of the standard normal cdf. -/
noncomputable def gQ (u : ℝ) : ℝ := sInf {x : ℝ | u ≤ cdf (gaussianReal 0 1) x}
lemma gQ_le_iff {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (x : ℝ) :
    gQ u ≤ x ↔ u ≤ cdf (gaussianReal 0 1) x := by
  set Φ := cdf (gaussianReal 0 1)
  set T := {x : ℝ | u ≤ Φ x} with hT
  obtain ⟨y0, hy0⟩ : ∃ y0, Φ y0 < u :=
    ((tendsto_cdf_atBot (μ := gaussianReal 0 1)).eventually (gt_mem_nhds hu0)).exists
  obtain ⟨y1, hy1⟩ : ∃ y1, u < Φ y1 :=
    ((tendsto_cdf_atTop (μ := gaussianReal 0 1)).eventually (lt_mem_nhds hu1)).exists
  have hbdd : BddBelow T := ⟨y0, fun x hx => by
    by_contra h; push Not at h
    have := Φ.mono h.le
    simp only [hT, mem_ofPred_eq] at hx
    linarith⟩
  have hne : T.Nonempty := ⟨y1, by simp only [hT, mem_ofPred_eq]; exact hy1.le⟩
  constructor
  · intro hx
    suffices h : u ≤ Φ (gQ u) from h.trans (Φ.mono hx)
    have hrc : Tendsto Φ (𝓝[>] (gQ u)) (𝓝 (Φ (gQ u))) :=
      (Φ.right_continuous (gQ u)).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    refine ge_of_tendsto hrc ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨s, hs, hsy⟩ := exists_lt_of_csInf_lt hne (show sInf T < y from hy)
    exact le_trans hs (Φ.mono hsy.le)
  · intro hx
    exact csInf_le hbdd hx
/-- A measurable version of the quantile function. -/
noncomputable def gQt (u : ℝ) : ℝ := if u ∈ Ioo (0 : ℝ) 1 then gQ u else 0
lemma measurable_gQt : Measurable gQt := by
  apply measurable_of_Iic
  intro x
  have : gQt ⁻¹' Iic x = (Ioo (0 : ℝ) 1 ∩ Iic (cdf (gaussianReal 0 1) x)) ∪
      ((Ioo (0 : ℝ) 1)ᶜ ∩ {_u | (0 : ℝ) ≤ x}) := by
    ext u
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, gQt]
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · rw [if_pos hu, gQ_le_iff hu.1 hu.2]; tauto
    · rw [if_neg hu]; tauto
  rw [this]
  refine (measurableSet_Ioo.inter measurableSet_Iic).union (measurableSet_Ioo.compl.inter ?_)
  by_cases h : (0 : ℝ) ≤ x
  · simp [h]
  · simp [h]
/-- For a probability measure on `ℝ` with no atoms, the cdf is continuous. -/
lemma cdf_continuous (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (h : ∀ a, ρ {a} = 0) :
    Continuous (cdf ρ) := by
  rw [continuous_iff_continuousAt]
  intro a
  have hm := (cdf ρ).mono
  rw [hm.continuousAt_iff_leftLim_eq_rightLim]
  have h1 : (cdf ρ).measure {a} = ENNReal.ofReal (cdf ρ a - Function.leftLim (cdf ρ) a) :=
    (cdf ρ).measure_singleton a
  rw [measure_cdf, h a] at h1
  have h2 : cdf ρ a - Function.leftLim (cdf ρ) a ≤ 0 := ENNReal.ofReal_eq_zero.1 h1.symm
  have h3 : Function.leftLim (cdf ρ) a ≤ cdf ρ a := hm.leftLim_le le_rfl
  have h4 : Function.rightLim (cdf ρ) a = cdf ρ a :=
    rightLim_eq_of_tendsto
      ((cdf ρ).right_continuous a |>.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
  rw [h4]; linarith
/-- Probability integral transform. -/
lemma pit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → ℝ) (hW : Measurable W) (hc : Continuous (cdf (μ.map W))) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) :
    μ {ω | cdf (μ.map W) (W ω) ≤ u} = ENNReal.ofReal u := by
  haveI : IsProbabilityMeasure (μ.map W) := Measure.isProbabilityMeasure_map hW.aemeasurable
  set F := cdf (μ.map W)
  set S := {y : ℝ | F y ≤ u} with hS
  obtain ⟨y0, hy0⟩ : ∃ y0, F y0 < u :=
    ((tendsto_cdf_atBot (μ := μ.map W)).eventually (gt_mem_nhds hu0)).exists
  obtain ⟨y1, hy1⟩ : ∃ y1, u < F y1 :=
    ((tendsto_cdf_atTop (μ := μ.map W)).eventually (lt_mem_nhds hu1)).exists
  have hne : S.Nonempty := ⟨y0, hy0.le⟩
  have hB : BddAbove S := ⟨y1, fun y hy => by
    by_contra h; push Not at h
    have := F.mono h.le
    simp only [hS, mem_ofPred_eq] at hy
    linarith⟩
  have hcl : IsClosed S := isClosed_le hc continuous_const
  set a := sSup S
  have ha : a ∈ S := hcl.csSup_mem hne hB
  have hFa : F a = u := by
    apply le_antisymm ha
    have hrc : Tendsto F (𝓝[>] a) (𝓝 (F a)) := hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hrc ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    by_contra h; push Not at h
    have : y ≤ a := le_csSup hB h.le
    exact absurd hy (not_lt.2 this)
  have hset : {ω | F (W ω) ≤ u} = W ⁻¹' Iic a := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_Iic]
    constructor
    · intro h; exact le_csSup hB h
    · intro h; exact (F.mono h).trans hFa.le
  rw [hset, ← Measure.map_apply hW measurableSet_Iic, ← ofReal_cdf, hFa]
end UnstructuredDemand.S
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
namespace UnstructuredDemand.S
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
/-- Indicator bits. -/
noncomputable def bit (Y : ℕ → Ω → ℝ) (q : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  if Y k ω ≤ q then 1 else 0
lemma bit_01 (Y : ℕ → Ω → ℝ) (q : ℝ) (ω : Ω) (k : ℕ) :
    bit Y q k ω = 0 ∨ bit Y q k ω = 1 := by
  unfold bit; split_ifs <;> simp
/-- Ternary encoding of the bit sequence. -/
noncomputable def tern (Y : ℕ → Ω → ℝ) (q : ℝ) (ω : Ω) : ℝ :=
  ∑' k, tw (fun k => bit Y q k ω) k
lemma measurable_tern (Y : ℕ → Ω → ℝ) (q : ℝ) :
    Measurable[⨆ k, MeasurableSpace.comap (Y k) inferInstance] (tern Y q) := by
  set 𝒴 : MeasurableSpace Ω := ⨆ k, MeasurableSpace.comap (Y k) inferInstance
  have hb : ∀ k, Measurable[𝒴] (bit Y q k) := by
    intro k
    have hs : MeasurableSet[𝒴] {ω | Y k ω ≤ q} :=
      le_iSup (fun k => MeasurableSpace.comap (Y k) (inferInstance : MeasurableSpace ℝ)) k _
        ⟨Iic q, measurableSet_Iic, rfl⟩
    exact Measurable.ite hs measurable_const measurable_const
  have hpart : ∀ n, Measurable[𝒴] (fun ω => ∑ k ∈ Finset.range n, tw (fun k => bit Y q k ω) k) := by
    intro n
    refine Finset.measurable_sum _ fun k _ => ?_
    unfold tw
    exact ((hb k).const_mul 2).div_const _
  refine measurable_of_tendsto_metrizable hpart ?_
  rw [tendsto_pi_nhds]
  intro ω
  exact (summable_tw _ (bit_01 Y q ω)).hasSum.tendsto_sum_nat
lemma tern_atomless (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → ℝ) (hY : ∀ k, Measurable (Y k)) (hind : iIndepFun Y μ)
    (hid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ) (q : ℝ)
    (hq0 : 0 < μ {w | Y 0 w ≤ q}) (hq1 : μ {w | Y 0 w ≤ q} < 1) (x : ℝ) :
    μ {ω | tern Y q ω = x} = 0 := by
  set p := μ {w | Y 0 w ≤ q}
  set c := max p (1 - p)
  have hc : c < 1 := max_lt hq1 (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hq0.ne')
  let S : Ω → ℕ → Set ℝ := fun ω0 k => if Y k ω0 ≤ q then Iic q else (Iic q)ᶜ
  have hSm : ∀ ω0 k, MeasurableSet (S ω0 k) := by
    intro ω0 k; simp only [S]; split_ifs
    · exact measurableSet_Iic
    · exact measurableSet_Iic.compl
  have hSle : ∀ ω0 k, μ (Y k ⁻¹' S ω0 k) ≤ c := by
    intro ω0 k
    rw [(hid k).measure_mem_eq (hSm ω0 k)]
    simp only [S]; split_ifs
    · exact le_max_left _ _
    · rw [preimage_compl, prob_compl_eq_one_sub ((hY 0) measurableSet_Iic)]
      exact le_max_right _ _
  have hbound : ∀ m : ℕ, μ {ω | tern Y q ω = x} ≤ c ^ m := by
    intro m
    rcases Set.eq_empty_or_nonempty {ω | tern Y q ω = x} with he | ⟨ω0, hω0⟩
    · rw [he]; simp
    have hsub : {ω | tern Y q ω = x} ⊆ ⋂ k ∈ Finset.range m, Y k ⁻¹' S ω0 k := by
      intro ω hω
      have heq : (fun k => bit Y q k ω) = fun k => bit Y q k ω0 :=
        tern_inj _ _ (bit_01 Y q ω) (bit_01 Y q ω0)
          (by have h1 : tern Y q ω = x := hω
              have h2 : tern Y q ω0 = x := hω0
              unfold tern at h1 h2; rw [h1, h2])
      simp only [mem_iInter, mem_preimage]
      intro k _
      have hk : bit Y q k ω = bit Y q k ω0 := congrFun heq k
      by_cases h0 : Y k ω0 ≤ q
      · have h' : bit Y q k ω = 1 := hk.trans (by simp [bit, h0])
        simp only [S, if_pos h0, mem_Iic]
        by_contra hc; simp [bit, hc] at h'
      · have h' : bit Y q k ω = 0 := hk.trans (by simp [bit, h0])
        simp only [S, if_neg h0, mem_compl_iff, mem_Iic]
        intro hc; simp [bit, hc] at h'
    calc μ {ω | tern Y q ω = x} ≤ μ (⋂ k ∈ Finset.range m, Y k ⁻¹' S ω0 k) := measure_mono hsub
      _ = ∏ k ∈ Finset.range m, μ (Y k ⁻¹' S ω0 k) :=
          hind.measure_inter_preimage_eq_mul _ (fun k _ => hSm ω0 k)
      _ ≤ c ^ (Finset.range m).card := Finset.prod_le_pow_card _ _ _ (fun k _ => hSle ω0 k)
      _ = c ^ m := by rw [Finset.card_range]
  have ht := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc
  exact le_antisymm (ge_of_tendsto' ht hbound) bot_le
/-- (S1) A standard Gaussian, measurable w.r.t. the σ-algebra generated by an i.i.d.
nondegenerate real sequence. -/
theorem exists_std_gaussian (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → ℝ) (hY : ∀ k, Measurable (Y k)) (hind : iIndepFun Y μ)
    (hid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ) (q : ℝ)
    (hq0 : 0 < μ {w | Y 0 w ≤ q}) (hq1 : μ {w | Y 0 w ≤ q} < 1) :
    ∃ G : Ω → ℝ, Measurable[⨆ k, MeasurableSpace.comap (Y k) inferInstance] G ∧
      μ.map G = gaussianReal 0 1 := by
  have h𝒴le : (⨆ k, MeasurableSpace.comap (Y k) (inferInstance : MeasurableSpace ℝ)) ≤ mΩ :=
    iSup_le fun k => (hY k).comap_le
  set W := tern Y q
  have hW𝒴 := measurable_tern Y q
  have hW : Measurable W := hW𝒴.mono h𝒴le le_rfl
  haveI : IsProbabilityMeasure (μ.map W) := Measure.isProbabilityMeasure_map hW.aemeasurable
  have hatom : ∀ a, μ.map W {a} = 0 := by
    intro a
    rw [Measure.map_apply hW (measurableSet_singleton a)]
    exact tern_atomless μ Y hY hind hid q hq0 hq1 a
  set F := cdf (μ.map W)
  have hFc : Continuous F := cdf_continuous _ hatom
  set U : Ω → ℝ := fun ω => F (W ω) with hUdef
  have hUm : Measurable U := F.mono.measurable.comp hW
  have hUle : ∀ ω, U ω ≤ 1 := fun ω => cdf_le_one _ _
  have h0 : μ {ω | U ω ≤ 0} = 0 := by
    have hb : ∀ n : ℕ, μ {ω | U ω ≤ 0} ≤ ENNReal.ofReal (1 / ((n : ℝ) + 2)) := by
      intro n
      have hp : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hp1 : 1 / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      rw [← pit μ W hW hFc hp hp1]
      exact measure_mono fun ω (h : U ω ≤ 0) => show U ω ≤ _ by linarith
    have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      apply ENNReal.tendsto_ofReal
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      refine squeeze_zero (fun n => by positivity) (fun n => ?_) this
      apply one_div_le_one_div_of_le (by positivity); linarith
    exact le_antisymm (ge_of_tendsto' ht hb) bot_le
  have h1 : μ {ω | 1 ≤ U ω} = 0 := by
    have hb : ∀ n : ℕ, μ {ω | 1 ≤ U ω} ≤ 1 - ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2)) := by
      intro n
      have hp : (0 : ℝ) < 1 - 1 / ((n : ℝ) + 2) := by
        have : 1 / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        linarith
      have hp1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      rw [← pit μ W hW hFc hp hp1]
      show μ {ω | 1 ≤ U ω} ≤ 1 - μ (U ⁻¹' Iic (1 - 1 / ((n : ℝ) + 2)))
      rw [← prob_compl_eq_one_sub (hUm measurableSet_Iic)]
      refine measure_mono fun ω (h : 1 ≤ U ω) => ?_
      simp only [mem_compl_iff, mem_preimage, mem_Iic, not_le]
      show 1 - 1 / ((n : ℝ) + 2) < U ω
      linarith
    have ht : Tendsto (fun n : ℕ => 1 - ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 1) := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.tendsto_ofReal
        have h3 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          refine squeeze_zero (fun n => by positivity) (fun n => ?_) this
          apply one_div_le_one_div_of_le (by positivity); linarith
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h3
      have := ENNReal.Tendsto.sub tendsto_const_nhds h2 (Or.inl ENNReal.one_ne_top)
      simpa using this
    exact le_antisymm (ge_of_tendsto' ht hb) bot_le
  have hae : ∀ᵐ ω ∂μ, U ω ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) (measure_union_null h0 h1)
    simp only [mem_ofPred_eq, mem_Ioo, not_and_or, not_lt] at hω
    rcases hω with h | h
    · exact Or.inl h
    · exact Or.inr h
  set G : Ω → ℝ := fun ω => gQt (U ω)
  refine ⟨G, measurable_gQt.comp (F.mono.measurable.comp hW𝒴), ?_⟩
  have hG : Measurable G := measurable_gQt.comp hUm
  haveI : IsProbabilityMeasure (μ.map G) := Measure.isProbabilityMeasure_map hG.aemeasurable
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply hG measurableSet_Iic, ← ofReal_cdf]
  have hcong : G ⁻¹' Iic x =ᵐ[μ] {ω | U ω ≤ cdf (gaussianReal 0 1) x} := by
    rw [Filter.eventuallyEq_set]
    filter_upwards [hae] with ω hω
    simp only [G, mem_preimage, mem_Iic, mem_ofPred_eq, gQt, if_pos hω]
    exact gQ_le_iff hω.1 hω.2 x
  rw [measure_congr hcong]
  rcases eq_or_lt_of_le (cdf_nonneg (gaussianReal 0 1) x) with hu | hu
  · rw [← hu, ENNReal.ofReal_zero]; exact h0
  rcases eq_or_lt_of_le (cdf_le_one (gaussianReal 0 1) x) with hu' | hu'
  · rw [hu', ENNReal.ofReal_one]
    have : {ω | U ω ≤ 1} = univ := eq_univ_of_forall hUle
    rw [this, measure_univ]
  · exact pit μ W hW hFc hu hu'
end UnstructuredDemand.S

open UnstructuredDemand


open MeasureTheory ProbabilityTheory Filter Topology


theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → ℝ) (hY : ∀ k, Measurable (Y k)) (hind : iIndepFun Y μ)
    (hid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ) (q : ℝ)
    (hq0 : 0 < μ {w | Y 0 w ≤ q}) (hq1 : μ {w | Y 0 w ≤ q} < 1) :
    ∃ G : Ω → ℝ, Measurable[⨆ k, MeasurableSpace.comap (Y k) inferInstance] G ∧
      μ.map G = gaussianReal 0 1 := by
  apply UnstructuredDemand.S.exists_std_gaussian <;> assumption


