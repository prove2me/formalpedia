-- Prove2me | solution 1 for BulowKlemperer429.Bundling.regular_rev_le_bspa_two_le_two_brev
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:21:13.269051+00:00
-- url     : https://prove2.me/submissions/66f86e7a-3eb8-412b-8570-f988f79f86bf

import Mathlib
import Definitions.hex_10.hex_d1.Def_BulowKlemperer429_Bundling_Revenue
import Definitions.hex_07.hex_ca.Def_MultiItemRev_BundlingOpt_Model
import Definitions.hex_ae.hex_31.Def_BulowKlemperer429_Bundling_Residual
import Theorems.hex_a7.hex_c1.Thm_BulowKlemperer429_Bundling_display_1
import Theorems.hex_81.hex_ff.Thm_BulowKlemperer429_Bundling_theorem_3_4
open MeasureTheory
open scoped NNReal ENNReal
set_option autoImplicit false
namespace BKMain
open BulowKlemperer429.Bundling
lemma secondHighest_two (y : Fin 2 → ℝ≥0) : secondHighest y = min (y 0) (y 1) := by
  classical
  unfold secondHighest
  simp [Fin.univ_succ, Finset.sup_insert, min_comm]
lemma bspa_two_eq {ι : Type} [Fintype ι] (ν : ι → Measure ℝ≥0) [IsProbabilityMeasure (bundleLaw ν)] :
    BSPA 2 ν = ∫⁻ p, (min p.1 p.2 : ℝ≥0∞) ∂((bundleLaw ν).prod (bundleLaw ν)) := by
  unfold BSPA
  rw [← (measurePreserving_finTwoArrow (bundleLaw ν)).lintegral_comp_emb
    (MeasurableEquiv.finTwoArrow).measurableEmbedding]
  refine lintegral_congr fun y => ?_
  rw [secondHighest_two]
  simp [MeasurableEquiv.finTwoArrow, ENNReal.coe_min]
lemma lintegral_min_le_two (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    ∫⁻ p, (min p.1 p.2 : ℝ≥0∞) ∂(F.prod F) ≤ 2 * postedRevenue F := by
  set B := postedRevenue F
  have hB : ∀ a : ℝ≥0, (a : ℝ≥0∞) * F {x | a ≤ x} ≤ B := fun a =>
    le_iSup (fun t : ℝ≥0 => (t : ℝ≥0∞) * F {x | t ≤ x}) a
  have hm1 : Measurable fun p : ℝ≥0 × ℝ≥0 =>
      {p : ℝ≥0 × ℝ≥0 | p.1 ≤ p.2}.indicator (fun p => (p.1 : ℝ≥0∞)) p :=
    (measurable_coe_nnreal_ennreal.comp measurable_fst).indicator (measurableSet_le measurable_fst measurable_snd)
  have hm2 : Measurable fun p : ℝ≥0 × ℝ≥0 =>
      {p : ℝ≥0 × ℝ≥0 | p.2 ≤ p.1}.indicator (fun p => (p.2 : ℝ≥0∞)) p :=
    (measurable_coe_nnreal_ennreal.comp measurable_snd).indicator (measurableSet_le measurable_snd measurable_fst)
  have hpt : ∀ p : ℝ≥0 × ℝ≥0, (min p.1 p.2 : ℝ≥0∞) ≤
      {p : ℝ≥0 × ℝ≥0 | p.1 ≤ p.2}.indicator (fun p => (p.1 : ℝ≥0∞)) p +
      {p : ℝ≥0 × ℝ≥0 | p.2 ≤ p.1}.indicator (fun p => (p.2 : ℝ≥0∞)) p := by
    intro p
    rcases le_total p.1 p.2 with h | h
    · have : (min p.1 p.2 : ℝ≥0∞) = p.1 := by simp [h]
      rw [this, Set.indicator_of_mem (show p ∈ {p : ℝ≥0 × ℝ≥0 | p.1 ≤ p.2} from h)]
      exact le_self_add
    · have : (min p.1 p.2 : ℝ≥0∞) = p.2 := by simp [h]
      rw [this, Set.indicator_of_mem (show p ∈ {p : ℝ≥0 × ℝ≥0 | p.2 ≤ p.1} from h)]
      exact le_add_self
  have h1 : ∫⁻ p, {p : ℝ≥0 × ℝ≥0 | p.1 ≤ p.2}.indicator (fun p => (p.1 : ℝ≥0∞)) p ∂(F.prod F) ≤ B := by
    rw [lintegral_prod _ hm1.aemeasurable]
    calc ∫⁻ a, ∫⁻ b, {p : ℝ≥0 × ℝ≥0 | p.1 ≤ p.2}.indicator (fun p => (p.1 : ℝ≥0∞)) (a, b) ∂F ∂F
        = ∫⁻ a, (a : ℝ≥0∞) * F {x | a ≤ x} ∂F := by
          refine lintegral_congr fun a => ?_
          have : (fun b => {p : ℝ≥0 × ℝ≥0 | p.1 ≤ p.2}.indicator (fun p => (p.1 : ℝ≥0∞)) (a, b))
              = {x | a ≤ x}.indicator (fun _ => (a : ℝ≥0∞)) := by
            funext b; simp [Set.indicator]
          rw [this]; exact lintegral_indicator_const (measurableSet_Ici) _
      _ ≤ ∫⁻ _, B ∂F := lintegral_mono fun a => hB a
      _ = B := by simp
  have h2 : ∫⁻ p, {p : ℝ≥0 × ℝ≥0 | p.2 ≤ p.1}.indicator (fun p => (p.2 : ℝ≥0∞)) p ∂(F.prod F) ≤ B := by
    rw [lintegral_prod_symm _ hm2.aemeasurable]
    calc ∫⁻ b, ∫⁻ a, {p : ℝ≥0 × ℝ≥0 | p.2 ≤ p.1}.indicator (fun p => (p.2 : ℝ≥0∞)) (a, b) ∂F ∂F
        = ∫⁻ b, (b : ℝ≥0∞) * F {x | b ≤ x} ∂F := by
          refine lintegral_congr fun b => ?_
          have : (fun a => {p : ℝ≥0 × ℝ≥0 | p.2 ≤ p.1}.indicator (fun p => (p.2 : ℝ≥0∞)) (a, b))
              = {x | b ≤ x}.indicator (fun _ => (b : ℝ≥0∞)) := by
            funext a; simp [Set.indicator]
          rw [this]; exact lintegral_indicator_const (measurableSet_Ici) _
      _ ≤ ∫⁻ _, B ∂F := lintegral_mono fun a => hB a
      _ = B := by simp
  calc ∫⁻ p, (min p.1 p.2 : ℝ≥0∞) ∂(F.prod F)
      ≤ ∫⁻ p, ({p : ℝ≥0 × ℝ≥0 | p.1 ≤ p.2}.indicator (fun p => (p.1 : ℝ≥0∞)) p +
        {p : ℝ≥0 × ℝ≥0 | p.2 ≤ p.1}.indicator (fun p => (p.2 : ℝ≥0∞)) p) ∂(F.prod F) :=
        lintegral_mono hpt
    _ = _ := lintegral_add_left hm1 _
    _ ≤ B + B := add_le_add h1 h2
    _ = 2 * B := (two_mul B).symm
lemma bundleLaw_prob {ι : Type} [Fintype ι] (ν : ι → Measure ℝ≥0) [∀ j, IsProbabilityMeasure (ν j)] :
    IsProbabilityMeasure (bundleLaw ν) := by
  unfold bundleLaw
  exact Measure.isProbabilityMeasure_map (by unfold totalValue; fun_prop)
lemma bspa_two_le {ι : Type} [Fintype ι] (ν : ι → Measure ℝ≥0) [∀ j, IsProbabilityMeasure (ν j)] :
    BSPA 2 ν ≤ 2 * BREV ν := by
  have := bundleLaw_prob ν
  rw [bspa_two_eq]
  exact lintegral_min_le_two _
end BKMain
namespace BKMain
open BulowKlemperer429.Bundling MultiItemRev.BundlingOpt
variable {ι : Type} [Fintype ι]
lemma s_zero_le (M : Mechanism ι) (hIR : IsIR M) : M.s 0 ≤ 0 := by
  have := hIR 0
  unfold buyerPayoff at this
  simp at this
  linarith
lemma s_zero_le_s (M : Mechanism ι) (hIC : IsIC M) (x : ι → ℝ≥0) : M.s 0 ≤ M.s x := by
  have := hIC 0 x
  unfold buyerPayoff at this
  simp at this
  linarith
def normMech (M : Mechanism ι) : Mechanism ι := ⟨M.q, fun x => M.s x - M.s 0⟩
lemma payoff_normMech (M : Mechanism ι) (x : ι → ℝ≥0) :
    buyerPayoff (normMech M) x = buyerPayoff M x + M.s 0 := by
  unfold buyerPayoff normMech; ring
lemma normMech_adm (M : Mechanism ι) (hM : IsAdmissible M) :
    IsAdmissible (normMech M) ∧ IsNPT (normMech M) := by
  obtain ⟨hF, hIC, hIR, hs⟩ := hM
  refine ⟨⟨hF, ?_, ?_, hs.sub_const _⟩, ?_⟩
  · intro x x'
    rw [payoff_normMech]
    have := hIC x x'
    show ∑ i, M.q x' i * (x i : ℝ) - (M.s x' - M.s 0) ≤ _
    linarith
  · intro x
    rw [payoff_normMech]
    have h := hIC x 0
    have : 0 ≤ ∑ i, M.q 0 i * (x i : ℝ) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hF 0 i).1 (x i).2
    linarith
  · intro x
    show 0 ≤ M.s x - M.s 0
    linarith [s_zero_le_s M hIC x]
lemma payoff_sub_le (M : Mechanism ι) (hF : IsFeasible M) (hIC : IsIC M) (x y : ι → ℝ≥0) :
    buyerPayoff M x - buyerPayoff M y ≤ ∑ i, |(x i : ℝ) - y i| := by
  have h := hIC y x
  have hx : buyerPayoff M x = ∑ i, M.q x i * (x i : ℝ) - M.s x := rfl
  have : ∑ i, M.q x i * (x i : ℝ) - ∑ i, M.q x i * (y i : ℝ) ≤ ∑ i, |(x i : ℝ) - y i| := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hq := hF x i
    rw [← mul_sub]
    calc M.q x i * ((x i : ℝ) - y i) ≤ |M.q x i * ((x i : ℝ) - y i)| := le_abs_self _
      _ = |M.q x i| * |(x i : ℝ) - y i| := abs_mul _ _
      _ ≤ 1 * |(x i : ℝ) - y i| := by
          gcongr; rw [abs_of_nonneg hq.1]; exact hq.2
      _ = _ := one_mul _
  linarith
lemma sum_abs_le_dist (x y : ι → ℝ≥0) :
    ∑ i, |(x i : ℝ) - y i| ≤ (Fintype.card ι : ℝ) * dist x y := by
  calc ∑ i, |(x i : ℝ) - y i| ≤ ∑ _i : ι, dist x y := by
        apply Finset.sum_le_sum; intro i _
        have := dist_le_pi_dist x y i
        rwa [NNReal.dist_eq] at this
    _ = _ := by simp
lemma payoff_continuous (M : Mechanism ι) (hF : IsFeasible M) (hIC : IsIC M) :
    Continuous (buyerPayoff M) := by
  apply LipschitzWith.continuous (K := (Fintype.card ι : ℝ≥0))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, abs_le]
  have h1 := payoff_sub_le M hF hIC x y
  have h2 := payoff_sub_le M hF hIC y x
  have h3 := sum_abs_le_dist x y
  have h4 := sum_abs_le_dist y x
  rw [dist_comm] at h4
  have h5 : ∑ i, |(y i : ℝ) - x i| = ∑ i, |(x i : ℝ) - y i| :=
    Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
  simp only [NNReal.coe_natCast]
  constructor <;> linarith
noncomputable def truncMech (M : Mechanism ι) (P : ℝ) : Mechanism ι := by
  classical
  exact ⟨fun x i => if buyerPayoff M x < (∑ j, (x j : ℝ)) - P then 1 else M.q x i,
         fun x => if buyerPayoff M x < (∑ j, (x j : ℝ)) - P then P else M.s x⟩
lemma trunc_q (M : Mechanism ι) (P : ℝ) (x : ι → ℝ≥0) (i : ι) :
    (truncMech M P).q x i = if buyerPayoff M x < (∑ j, (x j : ℝ)) - P then 1 else M.q x i := rfl
lemma trunc_s (M : Mechanism ι) (P : ℝ) (x : ι → ℝ≥0) :
    (truncMech M P).s x = if buyerPayoff M x < (∑ j, (x j : ℝ)) - P then P else M.s x := rfl
lemma payoff_trunc (M : Mechanism ι) (P : ℝ) (x : ι → ℝ≥0) :
    buyerPayoff (truncMech M P) x = max (buyerPayoff M x) ((∑ j, (x j : ℝ)) - P) := by
  have key : buyerPayoff (truncMech M P) x =
      ∑ i, (truncMech M P).q x i * (x i : ℝ) - (truncMech M P).s x := rfl
  rw [key, trunc_s]
  simp_rw [trunc_q]
  by_cases h : buyerPayoff M x < (∑ j, (x j : ℝ)) - P
  · simp only [if_pos h, one_mul]
    rw [max_eq_right h.le]
  · simp only [if_neg h]
    rw [max_eq_left (not_lt.1 h)]
    rfl
lemma trunc_adm (M : Mechanism ι) (hM : IsAdmissible M) (hN : IsNPT M) (P : ℝ) (hP : 0 ≤ P) :
    IsAdmissible (truncMech M P) ∧ IsNPT (truncMech M P) := by
  classical
  obtain ⟨hF, hIC, hIR, hs⟩ := hM
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x i
    unfold truncMech
    dsimp only
    split_ifs
    · norm_num
    · exact hF x i
  · intro x x'
    rw [payoff_trunc]
    unfold truncMech
    dsimp only
    split_ifs with h
    · simp only [one_mul]; exact le_max_right _ _
    · exact (hIC x x').trans (le_max_left _ _)
  · intro x
    rw [payoff_trunc]
    exact (hIR x).trans (le_max_left _ _)
  · unfold truncMech
    dsimp only
    refine Measurable.ite ?_ measurable_const hs
    exact measurableSet_lt (payoff_continuous M hF hIC).measurable
      ((continuous_finsetSum _ fun j _ => (NNReal.continuous_coe.comp (continuous_apply j))).sub
        continuous_const).measurable
  · intro x
    unfold truncMech
    dsimp only
    split_ifs
    · exact hP
    · exact hN x
lemma residual_trunc (M : Mechanism ι) (P : ℝ) (x : ι → ℝ≥0) :
    BulowKlemperer429.Bundling.residual (truncMech M P) x = min (BulowKlemperer429.Bundling.residual M x) P := by
  unfold BulowKlemperer429.Bundling.residual
  rw [payoff_trunc]
  rw [← min_sub_sub_left, sub_sub_cancel]
lemma s_trunc_ge (M : Mechanism ι) (P : ℝ) (x : ι → ℝ≥0) :
    min (M.s x) P ≤ (truncMech M P).s x := by
  classical
  unfold truncMech
  dsimp only
  split_ifs
  · exact min_le_right _ _
  · exact min_le_left _ _
lemma residual_le_sum (M : Mechanism ι) (hIR : IsIR M) (x : ι → ℝ≥0) :
    BulowKlemperer429.Bundling.residual M x ≤ ∑ j, (x j : ℝ) := by
  unfold BulowKlemperer429.Bundling.residual; linarith [hIR x]
lemma unallocated_eq (M : Mechanism ι) (x : ι → ℝ≥0) :
    unallocated M x = BulowKlemperer429.Bundling.residual M x - M.s x := by
  unfold unallocated BulowKlemperer429.Bundling.residual buyerPayoff
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  have : ∑ i, M.q x i * (x i : ℝ) = ∑ i, (x i : ℝ) * M.q x i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [this]; ring
lemma unallocated_nonneg (M : Mechanism ι) (hF : IsFeasible M) (x : ι → ℝ≥0) :
    0 ≤ unallocated M x := by
  unfold unallocated
  exact Finset.sum_nonneg fun j _ => mul_nonneg (x j).2 (by linarith [(hF x j).2])
lemma residual_continuous (M : Mechanism ι) (hF : IsFeasible M) (hIC : IsIC M) :
    Continuous (BulowKlemperer429.Bundling.residual M) := by
  unfold BulowKlemperer429.Bundling.residual
  exact (continuous_finsetSum _ fun j _ => (NNReal.continuous_coe.comp (continuous_apply j))).sub
    (payoff_continuous M hF hIC)
end BKMain
namespace BKMain
open BulowKlemperer429.Bundling MultiItemRev.BundlingOpt
variable {ι : Type} [Fintype ι]
omit [Fintype ι] in
lemma exprev_le (μ : Measure (ι → ℝ≥0)) (M : Mechanism ι) :
    (expRevenue μ M).toENNReal ≤ ∫⁻ x, ENNReal.ofReal (M.s x) ∂μ := by
  unfold expRevenue
  calc _ ≤ ((∫⁻ x, ENNReal.ofReal (M.s x) ∂μ : ℝ≥0∞) : EReal).toENNReal := by
        apply EReal.toENNReal_le_toENNReal
        exact EReal.sub_le_of_le_add (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))
    _ = _ := EReal.toENNReal_coe
lemma core (ν : ι → Measure ℝ≥0) [∀ j, IsProbabilityMeasure (ν j)] (hreg : ∀ j, IsRegular (ν j))
    (M : Mechanism ι) (hM : IsAdmissible M) (hN : IsNPT M) (P : ℝ)
    (hw : ∀ x, BulowKlemperer429.Bundling.residual M x ≤ P) :
    ∫⁻ x, ENNReal.ofReal (M.s x) ∂Measure.pi ν ≤
      ∫⁻ p, ENNReal.ofReal (min (BulowKlemperer429.Bundling.residual M p.1)
        (BulowKlemperer429.Bundling.residual M p.2)) ∂((Measure.pi ν).prod (Measure.pi ν)) := by
  set μ := Measure.pi ν with hμ
  set W := BulowKlemperer429.Bundling.residual M with hWdef
  obtain ⟨hF, hIC, hIR, hs⟩ := hM
  have hs_le : ∀ x, M.s x ≤ W x := fun x => by
    have := unallocated_nonneg M hF x
    rw [unallocated_eq] at this; linarith
  have hW0 : ∀ x, 0 ≤ W x := fun x => (hN x).trans (hs_le x)
  have hWm : Measurable W := (residual_continuous M hF hIC).measurable
  have hWi : Integrable W μ :=
    Integrable.of_mem_Icc 0 P hWm.aemeasurable (ae_of_all _ fun x => ⟨hW0 x, hw x⟩)
  have hsi : Integrable M.s μ :=
    Integrable.of_mem_Icc 0 P hs.aemeasurable (ae_of_all _ fun x => ⟨hN x, (hs_le x).trans (hw x)⟩)
  have hℓ : unallocated M = fun x => W x - M.s x := funext (unallocated_eq M)
  have hd1 := display_1 ν hreg M ⟨hF, hIC, hIR, hs⟩ hN ⟨P, hw⟩
  rw [hℓ, integral_sub hWi hsi] at hd1
  have i1 : Integrable (fun p : (ι → ℝ≥0) × (ι → ℝ≥0) => W p.1) (μ.prod μ) := hWi.comp_fst μ
  have i2 : Integrable (fun p : (ι → ℝ≥0) × (ι → ℝ≥0) => W p.2) (μ.prod μ) := hWi.comp_snd μ
  have i3 : Integrable (fun p : (ι → ℝ≥0) × (ι → ℝ≥0) => |W p.1 - W p.2|) (μ.prod μ) :=
    (i1.sub i2).abs
  have hmin : ∫ p, min (W p.1) (W p.2) ∂(μ.prod μ) = ∫ x, W x ∂μ - variation μ W := by
    have : ∀ p : (ι → ℝ≥0) × (ι → ℝ≥0),
        min (W p.1) (W p.2) = (W p.1 + W p.2) / 2 - |W p.1 - W p.2| / 2 := fun p => by
      rcases le_total (W p.1) (W p.2) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    simp_rw [this]
    have i12 : Integrable (fun p : (ι → ℝ≥0) × (ι → ℝ≥0) => (W p.1 + W p.2) / 2) (μ.prod μ) :=
      (i1.add i2).div_const 2
    have i32 : Integrable (fun p : (ι → ℝ≥0) × (ι → ℝ≥0) => |W p.1 - W p.2| / 2) (μ.prod μ) :=
      i3.div_const 2
    rw [integral_sub i12 i32, integral_div, integral_div,
      integral_add i1 i2, integral_fun_fst, integral_fun_snd]
    unfold variation
    simp only [probReal_univ, one_smul]
    ring
  have hle : ∫ x, M.s x ∂μ ≤ ∫ p, min (W p.1) (W p.2) ∂(μ.prod μ) := by
    rw [hmin]; linarith
  have imin : Integrable (fun p : (ι → ℝ≥0) × (ι → ℝ≥0) => min (W p.1) (W p.2)) (μ.prod μ) :=
    Integrable.of_mem_Icc 0 P ((hWm.comp measurable_fst).min (hWm.comp measurable_snd)).aemeasurable
      (ae_of_all _ fun p => ⟨le_min (hW0 _) (hW0 _), (min_le_left _ _).trans (hw _)⟩)
  rw [← ofReal_integral_eq_lintegral_ofReal hsi (ae_of_all _ hN),
    ← ofReal_integral_eq_lintegral_ofReal imin (ae_of_all _ fun p => le_min (hW0 _) (hW0 _))]
  exact ENNReal.ofReal_le_ofReal hle
lemma min_total_bound (x y : ι → ℝ≥0) (a b : ℝ) (ha : a ≤ ∑ j, (x j : ℝ)) (hb : b ≤ ∑ j, (y j : ℝ)) :
    ENNReal.ofReal (min a b) ≤ (min (totalValue x) (totalValue y) : ℝ≥0∞) := by
  have : (min (totalValue x) (totalValue y) : ℝ≥0∞) =
      ENNReal.ofReal (min (∑ j, (x j : ℝ)) (∑ j, (y j : ℝ))) := by
    rw [← ENNReal.coe_min, ← ENNReal.ofReal_coe_nnreal]
    unfold totalValue
    push_cast
    rfl
  rw [this]
  exact ENNReal.ofReal_le_ofReal (min_le_min ha hb)
lemma total_eq_bspa (ν : ι → Measure ℝ≥0) [∀ j, IsProbabilityMeasure (ν j)] :
    ∫⁻ p, (min (totalValue p.1) (totalValue p.2) : ℝ≥0∞) ∂((Measure.pi ν).prod (Measure.pi ν)) =
      BSPA 2 ν := by
  have := bundleLaw_prob ν
  rw [bspa_two_eq]
  have hT : Measurable (totalValue : (ι → ℝ≥0) → ℝ≥0) := by unfold totalValue; fun_prop
  unfold bundleLaw
  rw [Measure.map_prod_map _ _ hT hT, lintegral_map _ (hT.prodMap hT)]
  · rfl
  · exact (measurable_coe_nnreal_ennreal.comp measurable_fst).min
      (measurable_coe_nnreal_ennreal.comp measurable_snd)
lemma npt_bound (ν : ι → Measure ℝ≥0) [∀ j, IsProbabilityMeasure (ν j)] (hreg : ∀ j, IsRegular (ν j))
    (M : Mechanism ι) (hM : IsAdmissible M) (hN : IsNPT M) :
    ∫⁻ x, ENNReal.ofReal (M.s x) ∂Measure.pi ν ≤ BSPA 2 ν := by
  have hs := hM.2.2.2
  calc ∫⁻ x, ENNReal.ofReal (M.s x) ∂Measure.pi ν
      ≤ ∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (min (M.s x) n) ∂Measure.pi ν := by
        refine lintegral_mono fun x => ?_
        obtain ⟨n, hn⟩ := exists_nat_ge (M.s x)
        exact le_iSup_of_le n (by rw [min_eq_left hn])
    _ = ⨆ n : ℕ, ∫⁻ x, ENNReal.ofReal (min (M.s x) n) ∂Measure.pi ν := by
        refine lintegral_iSup (fun n => (hs.min measurable_const).ennreal_ofReal) ?_
        intro n m h x
        exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 h))
    _ ≤ BSPA 2 ν := by
        refine iSup_le fun n => ?_
        obtain ⟨hMt, hNt⟩ := trunc_adm M hM hN n (Nat.cast_nonneg n)
        have hwt : ∀ x, BulowKlemperer429.Bundling.residual (truncMech M n) x ≤ n := fun x => by
          rw [residual_trunc]; exact min_le_right _ _
        calc ∫⁻ x, ENNReal.ofReal (min (M.s x) n) ∂Measure.pi ν
            ≤ ∫⁻ x, ENNReal.ofReal ((truncMech M n).s x) ∂Measure.pi ν :=
              lintegral_mono fun x => ENNReal.ofReal_le_ofReal (s_trunc_ge M n x)
          _ ≤ _ := core ν hreg _ hMt hNt n hwt
          _ ≤ ∫⁻ p, (min (totalValue p.1) (totalValue p.2) : ℝ≥0∞)
                ∂((Measure.pi ν).prod (Measure.pi ν)) :=
              lintegral_mono fun p => min_total_bound _ _ _ _
                (residual_le_sum _ hMt.2.2.1 _) (residual_le_sum _ hMt.2.2.1 _)
          _ = BSPA 2 ν := total_eq_bspa ν
lemma rev_le_bspa (ν : ι → Measure ℝ≥0) [∀ j, IsProbabilityMeasure (ν j)] (hreg : ∀ j, IsRegular (ν j)) :
    Rev (Measure.pi ν) ≤ BSPA 2 ν := by
  unfold Rev
  refine iSup₂_le fun M hM => ?_
  obtain ⟨h1, h2⟩ := normMech_adm M hM
  calc (expRevenue (Measure.pi ν) M).toENNReal ≤ ∫⁻ x, ENNReal.ofReal (M.s x) ∂Measure.pi ν :=
        exprev_le _ M
    _ ≤ ∫⁻ x, ENNReal.ofReal ((normMech M).s x) ∂Measure.pi ν := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        show M.s x ≤ M.s x - M.s 0
        linarith [s_zero_le M hM.2.2.1]
    _ ≤ BSPA 2 ν := npt_bound ν hreg _ h1 h2
end BKMain
open BulowKlemperer429.Bundling in
theorem solution :
    (∀ (ι : Type) [Fintype ι] (ν : ι → Measure ℝ≥0),
      (∀ j, IsProbabilityMeasure (ν j)) → (∀ j, IsRegular (ν j)) →
      MultiItemRev.BundlingOpt.Rev (Measure.pi ν) ≤ BSPA 2 ν ∧
        BSPA 2 ν ≤ 2 * BREV ν) ∧
    (∀ ε : ℝ, 0 < ε → ∃ ν : Fin 2 → Measure ℝ≥0,
      (∀ j, IsProbabilityMeasure (ν j)) ∧ (∀ j, NullSingletonClass (ν j)) ∧
      (∀ j, IsRegular (ν j)) ∧ 0 < BREV ν ∧
      ENNReal.ofReal (2 - ε) * BREV ν ≤ MultiItemRev.BundlingOpt.Rev (Measure.pi ν)) := by
  refine ⟨fun ι _ ν hP hR => ?_, theorem_3_4⟩
  have := hP
  exact ⟨BKMain.rev_le_bspa ν hR, BKMain.bspa_two_le ν⟩
