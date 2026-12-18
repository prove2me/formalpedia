-- Prove2me | solution 1 for ScreeningTollsDamages.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:42:56.743195+00:00
-- url     : https://prove2.me/submissions/9088b47a-a45d-4aa3-b14b-ea1848988618

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_f8.hex_9f.Def_ScreeningTollsDamages_tollMech
import Theorems.hex_2e.hex_98.Thm_ScreeningTollsDamages_Gen_efficiency
import Theorems.hex_b1.hex_e9.Thm_ScreeningTollsDamages_Gen_undamaged_le
import Theorems.hex_11.hex_4e.Thm_ScreeningTollsDamages_Gen_toll_feasible

open MeasureTheory Set Filter
open scoped ENNReal

namespace ScreeningTollsDamages.PERTL1
open ScreeningTollsDamages ScreeningTollsDamages.Mechanism

lemma util_ind (N : Mechanism) (q : ℝ × ℝ) : N.util q q =
    {q | N.good q = some Good.A}.indicator (fun q => N.qual q * q.1 - N.toll q) q +
    {q | N.good q = some Good.B}.indicator (fun q => N.qual q * q.2 - N.toll q) q := by
  simp only [Mechanism.util, Set.indicator, Set.mem_setOf_eq]
  rcases h : N.good q with _ | ⟨_ | _⟩ <;> simp [value]

lemma paid_ind (N : Mechanism) (q : ℝ × ℝ) : N.paid q =
    {q | N.good q = some Good.A}.indicator N.toll q +
    {q | N.good q = some Good.B}.indicator N.toll q := by
  simp only [Mechanism.paid, Set.indicator, Set.mem_setOf_eq]
  rcases h : N.good q with _ | ⟨_ | _⟩ <;> simp

lemma util_meas {T : Set (ℝ × ℝ)} (N : Mechanism) (h : N.WellFormed T) :
    Measurable (fun q => N.util q q) := by
  obtain ⟨_, ht, hq, hA, hB⟩ := h
  simp_rw [util_ind]
  exact (((hq.mul measurable_fst).sub ht).indicator hA).add
    (((hq.mul measurable_snd).sub ht).indicator hB)

lemma paid_meas {T : Set (ℝ × ℝ)} (N : Mechanism) (h : N.WellFormed T) :
    Measurable N.paid := by
  obtain ⟨_, ht, _, hA, hB⟩ := h
  have : N.paid = fun q => {q | N.good q = some Good.A}.indicator N.toll q +
      {q | N.good q = some Good.B}.indicator N.toll q := by funext q; exact paid_ind N q
  rw [this]
  exact (ht.indicator hA).add (ht.indicator hB)

lemma bounds {L : ℝ} (N : Mechanism) (hWF : N.WellFormed (typeSquare L)) (hIR : N.IsIR (typeSquare L))
    (q : ℝ × ℝ) (hq : q ∈ typeSquare L) :
    |N.util q q| ≤ L ∧ |N.paid q| ≤ L := by
  obtain ⟨ht0, hq0, hq1⟩ := hWF.1 q hq
  have hu0 := hIR q hq
  obtain ⟨⟨ha0, ha1⟩, hb0, hb1⟩ := hq
  have hL : 0 ≤ L := le_trans ha0 ha1
  have hu := hu0
  simp only [Mechanism.util, Mechanism.paid] at hu ⊢
  rcases h : N.good q with _ | ⟨_ | _⟩
  · simp [hL]
  · simp only [h, value] at hu ⊢
    have : N.qual q * q.1 ≤ L := by nlinarith
    rw [abs_of_nonneg hu, abs_of_nonneg ht0]
    constructor <;> nlinarith
  · simp only [h, value] at hu ⊢
    have : N.qual q * q.2 ≤ L := by nlinarith
    rw [abs_of_nonneg hu, abs_of_nonneg ht0]
    constructor <;> nlinarith

lemma density_apply' {L : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hg0 : ∀ p ∈ typeSquare L, 0 ≤ g p.1 p.2) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    densityMeasure L g E = ENNReal.ofReal (∫ q in E ∩ typeSquare L, g q.1 q.2) := by
  rw [densityMeasure, withDensity_apply _ hE, Measure.restrict_restrict hE]
  have hint : IntegrableOn (fun p : ℝ × ℝ => g p.1 p.2) (E ∩ typeSquare L) :=
    (hg.integrableOn_compact ((isCompact_Icc).prod isCompact_Icc)).mono_set inter_subset_right
  rw [ofReal_integral_eq_lintegral_ofReal hint]
  filter_upwards [ae_restrict_mem (hE.inter (measurableSet_Icc.prod measurableSet_Icc))] with p hp
  exact hg0 p hp.2

lemma finite_density {L : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hg0 : ∀ p ∈ typeSquare L, 0 ≤ g p.1 p.2) : IsFiniteMeasure (densityMeasure L g) :=
  ⟨by rw [density_apply' hg hg0 MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩

lemma compl_null {L : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hg0 : ∀ p ∈ typeSquare L, 0 ≤ g p.1 p.2) : densityMeasure L g (typeSquare L)ᶜ = 0 := by
  have hTm : MeasurableSet (typeSquare L) := measurableSet_Icc.prod measurableSet_Icc
  rw [density_apply' hg hg0 hTm.compl,
    compl_inter_self, Measure.restrict_empty, integral_zero_measure, ENNReal.ofReal_zero]

lemma integrable_of_bdd {L : ℝ} (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (hT : μ (typeSquare L)ᶜ = 0) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (hb : ∀ q ∈ typeSquare L, |F q| ≤ L) : Integrable F μ := by
  refine Integrable.of_bound hF.aestronglyMeasurable L ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hT] with q hq
  rw [Real.norm_eq_abs]; exact hb q (by simpa using hq)

end ScreeningTollsDamages.PERTL1

open ScreeningTollsDamages ScreeningTollsDamages.Mechanism MeasureTheory
open ScreeningTollsDamages.PERTL1 in
theorem solution (f : ℝ → ℝ → ℝ) (hf : Assumption1 f) (sA sB : ℝ) (hs : TwoDimSupply sA sB)
    (cA cB : ℝ) (hmc : IsMarketClearing (typeSquare 1) (densityMeasure 1 f) sA sB cA cB) :
    ∀ γ ∈ Set.Icc (0 : ℝ) 1, IsOptimalIn (NoDamage (typeSquare 1)) (typeSquare 1)
      (densityMeasure 1 f) sA sB (fun _ => 1) γ (tollMech cA cB) := by
  intro γ hγ
  obtain ⟨hpos, ⟨K, hK⟩, _⟩ := hf
  have hfc : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (typeSquare 1) := hK.continuousOn
  have hf0 : ∀ p ∈ typeSquare 1, 0 ≤ f p.1 p.2 := fun p hp => (hpos p hp).le
  have : IsFiniteMeasure (densityMeasure 1 f) := finite_density hfc hf0
  have hT := compl_null hfc hf0
  obtain ⟨hfeas, hutil⟩ := Gen.toll_feasible (densityMeasure 1 f) sA sB cA cB hmc
  refine ⟨fun q _ _ => rfl, hfeas, fun M hND hM => ?_⟩
  have hu := Gen.undamaged_le one_pos f hfc hf0
    (fun p hp => hpos p ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩)
    sA sB cA cB hs.1 hs.2.1 hmc M hM hND
  have heff := Gen.efficiency (densityMeasure 1 f) hT sA sB cA cB hmc M hM
  have key : ∀ N : Mechanism, N.Feasible (typeSquare 1) (densityMeasure 1 f) sA sB →
      wObjective (densityMeasure 1 f) (fun _ => 1) γ N =
        (1 - γ) * (∫ q, N.util q q ∂(densityMeasure 1 f)) +
          γ * ∫ q, (N.util q q + N.paid q) ∂(densityMeasure 1 f) := by
    intro N hN
    have iu := integrable_of_bdd (densityMeasure 1 f) hT (util_meas N hN.1)
      (fun q hq => (bounds N hN.1 hN.2.2.1 q hq).1)
    have ip := integrable_of_bdd (densityMeasure 1 f) hT (paid_meas N hN.1)
      (fun q hq => (bounds N hN.1 hN.2.2.1 q hq).2)
    unfold wObjective
    have e : (fun q => (1 : ℝ) * (N.util q q + γ * N.paid q)) =
        fun q => (1 - γ) * N.util q q + γ * (N.util q q + N.paid q) := by
      funext q; ring
    have iup : Integrable (fun q => N.util q q + N.paid q) (densityMeasure 1 f) := iu.add ip
    rw [e, integral_add (iu.const_mul _) (iup.const_mul _), integral_const_mul,
      integral_const_mul]
  rw [key M hM, key _ hfeas]
  have iuM := integrable_of_bdd (densityMeasure 1 f) hT (util_meas M hM.1)
    (fun q hq => (bounds M hM.1 hM.2.2.1 q hq).1)
  have iuT := integrable_of_bdd (densityMeasure 1 f) hT (util_meas _ hfeas.1)
    (fun q hq => (bounds _ hfeas.1 hfeas.2.2.1 q hq).1)
  have hmono : ∫ q, M.util q q ∂(densityMeasure 1 f) ≤
      ∫ q, (tollMech cA cB).util q q ∂(densityMeasure 1 f) := by
    refine integral_mono_ae iuM iuT ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hT] with q hq
    have hq' : q ∈ typeSquare 1 := by simpa using hq
    rw [hutil q]; exact hu q hq'
  have h1 : 0 ≤ 1 - γ := by linarith [hγ.2]
  have := mul_le_mul_of_nonneg_left hmono h1
  have := mul_le_mul_of_nonneg_left heff hγ.1
  linarith
