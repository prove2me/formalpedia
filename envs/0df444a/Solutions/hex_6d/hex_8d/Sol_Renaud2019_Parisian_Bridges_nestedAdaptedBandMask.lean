-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.nestedAdaptedBandMask
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:53:34.87418+00:00
-- url     : https://prove2.me/submissions/fd01bd20-2247-4acb-b4ae-5db2807c5e18

import Mathlib.Probability.Process.Adapted
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Data.NNReal.Defs
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    (U : ℝ≥0 → Ω → ℝ) (hU : Adapted 𝓕 U)
    (hUm : Measurable (Function.uncurry U)) (R : ℝ)
    (hleft : ∀ ω s, 0 < s → ∃ l ≥ U s ω, Tendsto (fun r => U r ω) (𝓝[<] s) (𝓝 l))
    (hright : ∀ ω s, ∃ l ≤ U s ω, Tendsto (fun r => U r ω) (𝓝[>] s) (𝓝 l)) :
    let r (a : ℚ) := (a : ℝ).toNNReal
    let B (s : ℝ≥0) : Set Ω := {ω | U s ω ∈ Icc (-R) R ∧
      ∀ a : ℚ, r a ≤ s → U (r a) ω ∈ Icc (-R) R}
    Antitone B ∧ (∀ s, MeasurableSet[𝓕 s] (B s)) ∧
      MeasurableSet {z : ℝ≥0 × Ω | z.2 ∈ B z.1} := by
  dsimp only
  let r (a : ℚ) := (a : ℝ).toNNReal
  let B (s : ℝ≥0) : Set Ω := {ω | U s ω ∈ Icc (-R) R ∧
    ∀ a : ℚ, r a ≤ s → U (r a) ω ∈ Icc (-R) R}
  have hRat (s t : ℝ≥0) (hst : s < t) : ∃ a : ℚ, s < r a ∧ r a < t := by
    obtain ⟨a,ha,hb⟩ := exists_rat_btwn (show (s : ℝ) < t from hst)
    have hc : 0 ≤ (a : ℝ) := (show 0 ≤ (s : ℝ) from s.coe_nonneg).trans ha.le
    refine ⟨a,?_,?_⟩
    · exact_mod_cast ((Real.coe_toNNReal _ hc).symm ▸ ha)
    · exact_mod_cast ((Real.coe_toNNReal _ hc).symm ▸ hb)
  refine ⟨?_,?_,?_⟩
  · intro s t hst ω hω
    change U t ω ∈ Icc (-R) R ∧ (∀ a, r a ≤ t → U (r a) ω ∈ Icc (-R) R) at hω
    change U s ω ∈ Icc (-R) R ∧ (∀ a, r a ≤ s → U (r a) ω ∈ Icc (-R) R)
    refine ⟨?_,fun a ha => hω.2 a (ha.trans hst)⟩
    rcases hst.eq_or_lt with he | hst
    · simpa only [he] using hω.1
    rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ s from bot_le) with hs | hs
    · have h₀ := hω.2 0 (show r 0 ≤ t by simp [r])
      rw [← hs]
      simpa [r] using h₀
    constructor
    · by_contra! h
      obtain ⟨l,hl,hlim⟩ := hright ω s
      have hev : ∀ᶠ v in 𝓝[>] s, U v ω < -R := hlim (Iio_mem_nhds (hl.trans_lt h))
      rw [eventually_nhdsWithin_iff] at hev
      have hn := inter_mem hev (Iio_mem_nhds hst)
      rcases (mem_nhds_iff_exists_Ioo_subset' ⟨0,hs⟩ (exists_gt s)).mp hn with ⟨a,b,⟨has,hsb⟩,hsub⟩
      obtain ⟨q,hq,hq'⟩ := hRat s b hsb
      have hgood := hsub ⟨has.trans hq,hq'⟩
      have hu := hω.2 q hgood.2.le
      exact (hgood.1 hq).not_ge hu.1
    · by_contra! h
      obtain ⟨l,hl,hlim⟩ := hleft ω s hs
      have hev : ∀ᶠ v in 𝓝[<] s, R < U v ω := hlim (Ioi_mem_nhds (h.trans_le hl))
      rw [eventually_nhdsWithin_iff] at hev
      rcases (mem_nhds_iff_exists_Ioo_subset' ⟨0,hs⟩ (exists_gt s)).mp hev with ⟨a,b,⟨has,hsb⟩,hsub⟩
      obtain ⟨q,hq,hq'⟩ := hRat a s has
      have hgood := hsub ⟨hq,hq'.trans hsb⟩
      have hu := hω.2 q (hq'.le.trans hst.le)
      exact (hgood hq').not_ge hu.2
  · intro s
    have H := hU s (measurableSet_Icc (a := -R) (b := R))
    change MeasurableSet[𝓕 s] (B s)
    rw [show B s = ({ω | U s ω ∈ Icc (-R) R} ∩
      ⋂ a : ℚ, {ω | r a ≤ s → U (r a) ω ∈ Icc (-R) R}) by
      ext ω
      simp only [B,mem_ofPred_eq,mem_inter_iff,mem_iInter]]
    refine H.inter (MeasurableSet.iInter (fun a => ?_))
    by_cases ha : r a ≤ s
    · rw [show {ω | r a ≤ s → U (r a) ω ∈ Icc (-R) R} =
        (U (r a)) ⁻¹' (Icc (-R) R) by ext ω; simp [ha]]
      exact ((hU (r a)).mono (𝓕.mono ha) le_rfl) (measurableSet_Icc (a := -R) (b := R))
    · simp [ha]
  · change MeasurableSet {z : ℝ≥0 × Ω | z.2 ∈ B z.1}
    rw [show {z : ℝ≥0 × Ω | z.2 ∈ B z.1} =
      ({z : ℝ≥0 × Ω | U z.1 z.2 ∈ Icc (-R) R} ∩
        ⋂ a : ℚ, {z : ℝ≥0 × Ω | r a ≤ z.1 → U (r a) z.2 ∈ Icc (-R) R}) by
      ext z
      simp only [B,mem_setOf_eq,mem_inter_iff,mem_iInter]]
    refine (hUm measurableSet_Icc).inter (MeasurableSet.iInter (fun a => ?_))
    have h₁ : MeasurableSet {z : ℝ≥0 × Ω | ¬ (r a ≤ z.1)} :=
      (measurable_fst (measurableSet_Ici (a := r a))).compl
    have h₂ : MeasurableSet {z : ℝ≥0 × Ω | U (r a) z.2 ∈ Icc (-R) R} :=
      (((hU (r a)).mono (𝓕.le _) le_rfl).comp measurable_snd) measurableSet_Icc
    rw [show {z : ℝ≥0 × Ω | r a ≤ z.1 → U (r a) z.2 ∈ Icc (-R) R} =
      {z : ℝ≥0 × Ω | ¬ (r a ≤ z.1)} ∪ {z : ℝ≥0 × Ω | U (r a) z.2 ∈ Icc (-R) R} by
      ext z; simp only [mem_ofPred_eq,mem_union,imp_iff_not_or]]
    exact h₁.union h₂
