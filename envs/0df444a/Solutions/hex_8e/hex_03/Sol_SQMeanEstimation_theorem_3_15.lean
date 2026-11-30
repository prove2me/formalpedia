-- Prove2me | solution 1 for SQMeanEstimation.theorem_3_15
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T09:07:12.73016+00:00
-- url     : https://prove2.me/submissions/e0b47897-bb4c-4af3-86dd-1ffbb7508f5b

import Mathlib
import Definitions.hex_6f.hex_51.Def_SQMeanEstimation_NonadaptiveSQ
import Definitions.hex_4b.hex_b7.Def_SQMeanEstimation_SolvesLqMeanEstimation
import Definitions.hex_08.hex_ff.Def_SQMeanEstimation_lqNorm
import Definitions.hex_96.hex_d6.Def_SQMeanEstimation_vstatTol
import Definitions.hex_9e.hex_9e.Def_SQMeanEstimation_posPart
import Definitions.hex_c4.hex_77.Def_SQMeanEstimation_negPart
import Definitions.hex_4f.hex_85.Def_SQMeanEstimation_ringPart
import Definitions.hex_85.hex_85.Def_SQMeanEstimation_ringInf
import Theorems.hex_fc.hex_9b.Thm_SQMeanEstimation_ring_decomposition
import Theorems.hex_8f.hex_a7.Thm_SQMeanEstimation_eq_2
import Theorems.hex_28.hex_a0.Thm_SQMeanEstimation_level_bound
import Theorems.hex_e2.hex_04.Thm_SQMeanEstimation_ringInf_estimate

open MeasureTheory

namespace SQMeanEstimation

lemma lqNorm_eq_norm {d : ℕ} {q : ℝ} (hq : 0 < q) (x : Fin d → ℝ) :
    lqNorm q x = ‖WithLp.toLp (ENNReal.ofReal q) x‖ := by
  have h : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
  rw [PiLp.norm_eq_sum (by rw [h]; exact hq), h]
  simp [lqNorm, Real.norm_eq_abs]

lemma lqNorm_add_le {d : ℕ} {q : ℝ} (hq : 1 ≤ q) (x y : Fin d → ℝ) :
    lqNorm q (x + y) ≤ lqNorm q x + lqNorm q y := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using hq⟩
  have hq0 : 0 < q := by linarith
  rw [lqNorm_eq_norm hq0, lqNorm_eq_norm hq0, lqNorm_eq_norm hq0, WithLp.toLp_add]
  exact norm_add_le _ _

lemma lqNorm_neg {d : ℕ} (q : ℝ) (x : Fin d → ℝ) : lqNorm q (-x) = lqNorm q x := by
  simp [lqNorm]

lemma lqNorm_zero {d : ℕ} {q : ℝ} (hq : 0 < q) : lqNorm q (0 : Fin d → ℝ) = 0 := by
  simp [lqNorm, Real.zero_rpow hq.ne', Real.zero_rpow (inv_pos.mpr hq).ne']

lemma lqNorm_sub_le {d : ℕ} {q : ℝ} (hq : 1 ≤ q) (x y : Fin d → ℝ) :
    lqNorm q (x - y) ≤ lqNorm q x + lqNorm q y := by
  rw [sub_eq_add_neg]; exact (lqNorm_add_le hq _ _).trans_eq (by rw [lqNorm_neg])

lemma lqNorm_sum_le {d : ℕ} {q : ℝ} (hq : 1 ≤ q) {ι : Type*} (s : Finset ι)
    (f : ι → Fin d → ℝ) : lqNorm q (∑ i ∈ s, f i) ≤ ∑ i ∈ s, lqNorm q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lqNorm_zero (by linarith : (0:ℝ) < q)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (lqNorm_add_le hq _ _).trans (by linarith)

lemma lqNorm_integral_le_one {d : ℕ} {q : ℝ} (hq : 1 ≤ q) (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ w ∂μ, lqNorm q w ≤ 1) : lqNorm q (∫ w, w ∂μ) ≤ 1 := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using hq⟩
  have hq0 : 0 < q := by linarith
  let L := (PiLp.continuousLinearEquiv (ENNReal.ofReal q) ℝ (fun _ : Fin d => ℝ)).symm
  have hL : ∀ x, L x = WithLp.toLp (ENNReal.ofReal q) x := fun x => rfl
  rw [lqNorm_eq_norm hq0, ← hL, ← ContinuousLinearEquiv.integral_comp_comm]
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun w => L w) (C := 1)
    (hμ.mono fun w hw => by rw [hL, ← lqNorm_eq_norm hq0]; exact hw)
  simpa using this

lemma vstatTol_anti {n N : ℝ} (hn : 0 < n) (hnN : n ≤ N) (p : ℝ) :
    vstatTol N p ≤ vstatTol n p := by
  unfold vstatTol
  apply max_le_max (one_div_le_one_div_of_le hn hnN)
  rcases le_total 0 (p * (1 - p)) with h | h
  · exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left h hn hnN)
  · rw [Real.sqrt_eq_zero'.mpr (div_nonpos_of_nonpos_of_nonneg h (hn.le.trans hnN))]
    exact Real.sqrt_nonneg _

lemma negPart_eq {d : ℕ} (w : Fin d → ℝ) : negPart w = posPart (-w) := by
  funext i; simp only [negPart, posPart, Pi.neg_apply]; split_ifs <;> linarith

lemma ringInf_pos_sub_neg {d : ℕ} (k : ℤ) (w : Fin d → ℝ) :
    ringInf k (posPart w) - ringInf k (negPart w) = ringInf k w := by
  funext i; simp only [ringInf, posPart, negPart, Pi.sub_apply]
  by_cases h : w i < 0
  · have : ¬ 0 ≤ w i := by linarith
    simp only [this, h, if_true, if_false, abs_neg, abs_zero]; split_ifs <;> simp_all
  · have : 0 ≤ w i := by linarith
    simp only [this, h, if_true, if_false, abs_zero]; split_ifs <;> simp_all

lemma measurable_ringPart_posPart {d : ℕ} (j : ℕ) (i : Fin d) :
    Measurable fun w : Fin d → ℝ => ringPart j (posPart w) i := by
  have hp : Measurable fun w : Fin d → ℝ => posPart w i :=
    Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i))
      (measurable_pi_apply i) measurable_const
  have ha : Measurable fun w : Fin d → ℝ => |posPart w i| := continuous_abs.measurable.comp hp
  exact Measurable.ite ((measurableSet_lt measurable_const ha).inter
    (measurableSet_le ha measurable_const)) hp measurable_const

lemma ringPart_posPart_bounds {d : ℕ} (j : ℕ) (w : Fin d → ℝ) (i : Fin d) :
    0 ≤ ringPart j (posPart w) i ∧ ringPart j (posPart w) i ≤ 1 := by
  obtain ⟨h0, h1⟩ := ring_decomposition.2 w j i
  have hj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  constructor <;> nlinarith

lemma integrable_ringPart_posPart {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (j : ℕ) (i : Fin d) : Integrable (fun w => ringPart j (posPart w) i) μ :=
  Integrable.of_bound (measurable_ringPart_posPart j i).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun w => by
      obtain ⟨h0, h1⟩ := ringPart_posPart_bounds j w i
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)

lemma level_err {d : ℕ} {q n ε' : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (hn : 0 < n) (hε' : 0 < ε')
    (hnε : n = (ε' / 8) ^ (-(q / (q - 1)))) (j : ℕ)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hμ : ∀ᵐ w ∂μ, lqNorm q w ≤ 1)
    (v' : Fin d → ℝ)
    (hv' : ∀ i, |v' i - ∫ w, (2 : ℝ) ^ j * ringPart j (posPart w) i ∂μ| ≤
      vstatTol n (∫ w, (2 : ℝ) ^ j * ringPart j (posPart w) i ∂μ)) :
    lqNorm q ((∫ w, ringPart j (posPart w) ∂μ) - (2 : ℝ) ^ (-(j : ℤ)) • zeroSmall n v') ≤ ε' := by
  set mbar := ∫ w, ringPart j (posPart w) ∂μ with hmbar
  set u : Fin d → ℝ := (2 : ℝ) ^ j • mbar with hu
  have hui : ∀ i, u i = ∫ w, (2 : ℝ) ^ j * ringPart j (posPart w) i ∂μ := by
    intro i
    rw [integral_const_mul, hu, Pi.smul_apply, smul_eq_mul, hmbar,
      eval_integral (fun i => integrable_ringPart_posPart μ j i)]
  have hu0 : ∀ i, 0 ≤ u i := fun i => by
    rw [hui]; exact integral_nonneg fun w => (ring_decomposition.2 w j i).1
  have hu1 : ∀ i, u i ≤ 1 := fun i => by
    rw [hui]
    have := integral_mono ((integrable_ringPart_posPart μ j i).const_mul ((2 : ℝ) ^ j))
      (integrable_const (1 : ℝ)) (fun w => (ring_decomposition.2 w j i).2)
    simpa using this
  have hsum : ∑ i, u i ≤ (2 : ℝ) ^ (((j : ℝ) + 1) * q - 1) := by
    obtain ⟨h1, h2⟩ := eq_2 q hq1 hq2 j μ hμ
    refine (Finset.sum_le_sum fun i _ => le_abs_self (u i)).trans ?_
    rw [← h2]
    simpa [hu, hmbar] using h1
  have hv : ∀ i, |v' i - u i| ≤ vstatTol n (u i) := fun i => by rw [hui]; exact hv' i
  obtain ⟨-, h2, h3⟩ := level_bound q n hq1 hq2 hn j u v' hu0 hu1 hsum hv
  obtain ⟨he, hle⟩ := h2 mbar rfl
  rw [he, ← h3 ε' hε' hnε]
  exact hle

lemma level_err_neg {d : ℕ} {q n ε' : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (hn : 0 < n) (hε' : 0 < ε')
    (hnε : n = (ε' / 8) ^ (-(q / (q - 1)))) (j : ℕ)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hμ : ∀ᵐ w ∂μ, lqNorm q w ≤ 1)
    (v' : Fin d → ℝ)
    (hv' : ∀ i, |v' i - ∫ w, (2 : ℝ) ^ j * ringPart j (posPart (-w)) i ∂μ| ≤
      vstatTol n (∫ w, (2 : ℝ) ^ j * ringPart j (posPart (-w)) i ∂μ)) :
    lqNorm q ((∫ w, ringPart j (negPart w) ∂μ) - (2 : ℝ) ^ (-(j : ℤ)) • zeroSmall n v') ≤ ε' := by
  let e := MeasurableEquiv.neg (Fin d → ℝ)
  have : IsProbabilityMeasure (μ.map e) :=
    Measure.isProbabilityMeasure_map e.measurable.aemeasurable
  have hμ' : ∀ᵐ w ∂(μ.map e), lqNorm q w ≤ 1 := by
    rw [e.measurableEmbedding.ae_map_iff]
    exact hμ.mono fun w hw => by simpa [e, lqNorm_neg] using hw
  have key := level_err hq1 hq2 hn hε' hnε j (μ.map e) hμ' v' (fun i => by
    rw [integral_map_equiv]; exact hv' i)
  rw [integral_map_equiv] at key
  simpa [e, negPart_eq] using key

lemma logb_ge_one {d : ℕ} (hd : 2 ≤ d) : 1 ≤ Real.logb 2 d := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < d))]
  simpa using (by exact_mod_cast hd : (2 : ℝ) ≤ d)

lemma two_K_add_one_le {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq1 : 1 < q) :
    (2 * ((ringDepth d q + 1).toNat : ℝ) + 1) ≤ 2 * Real.logb 2 d := by
  have hL := logb_ge_one hd
  rcases le_or_gt (ringDepth d q + 1) 0 with h | h
  · rw [Int.toNat_of_nonpos h]; push_cast; linarith
  · have hK : (((ringDepth d q + 1).toNat : ℤ) : ℝ) = ((ringDepth d q + 1 : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg h.le]
    push_cast at hK
    rw [hK]
    have hf := Int.floor_le (Real.logb 2 d / q)
    have hdiv : Real.logb 2 d / q ≤ Real.logb 2 d := div_le_self (by linarith) hq1.le
    simp only [ringDepth]; push_cast
    linarith

lemma abs_le_one_of_lqNorm {d : ℕ} {q : ℝ} (hq : 0 < q) (w : Fin d → ℝ) (hw : lqNorm q w ≤ 1)
    (i : Fin d) : |w i| ≤ 1 := by
  by_contra h'
  have h := not_le.mp h'
  have h1 : 1 < |w i| ^ q := Real.one_lt_rpow h hq
  have h2 : |w i| ^ q ≤ ∑ j, |w j| ^ q :=
    Finset.single_le_sum (f := fun j => |w j| ^ q) (fun j _ => by positivity) (Finset.mem_univ i)
  have h3 : 1 < lqNorm q w := Real.one_lt_rpow (by linarith) (by positivity)
  linarith

lemma integrable_ringPart_negPart {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (j : ℕ) : Integrable (fun w => ringPart j (negPart w)) μ := by
  refine integrable_pi_iff.2 fun i => ?_
  simp only [negPart_eq]
  exact Integrable.of_bound
    ((measurable_ringPart_posPart j i).comp measurable_neg).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun w => by
      obtain ⟨h0, h1⟩ := ringPart_posPart_bounds j (-w) i
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)

lemma integrable_ringInf {d : ℕ} {q : ℝ} (hq : 0 < q) (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ w ∂μ, lqNorm q w ≤ 1) (k : ℤ) :
    Integrable (fun w => ringInf k w) μ := by
  refine integrable_pi_iff.2 fun i => ?_
  have hm : Measurable fun w : Fin d → ℝ => ringInf k w i :=
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply i))
      measurable_const) (measurable_pi_apply i) measurable_const
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (hμ.mono fun w hw => ?_)
  have := abs_le_one_of_lqNorm hq w hw i
  simp only [ringInf, Real.norm_eq_abs]
  split_ifs <;> simp [this]

/-- Level query `2ʲ·Rⱼ(w⁺)ᵢ` (`b = true`) or `2ʲ·Rⱼ(w⁻)ᵢ = 2ʲ·Rⱼ((−w)⁺)ᵢ` (`b = false`). -/
noncomputable def levelQuery {d : ℕ} (j : ℕ) (b : Bool) (i : Fin d) (w : Fin d → ℝ) : ℝ :=
  (2 : ℝ) ^ j * ringPart j (posPart (cond b w (-w))) i

lemma measurable_levelQuery {d : ℕ} (j : ℕ) (b : Bool) (i : Fin d) :
    Measurable (levelQuery j b i) := by
  cases b
  · exact ((measurable_ringPart_posPart j i).comp measurable_neg).const_mul _
  · exact (measurable_ringPart_posPart j i).const_mul _

/-- Queries of the combined algorithm. -/
noncomputable def combQuery {d K : ℕ} (B : NonadaptiveSQ d d) :
    (Fin K × Bool × Fin d) ⊕ Fin d → (Fin d → ℝ) → ℝ
  | .inl (j, b, i) => levelQuery j b i
  | .inr i => B.query i

/-- Output of the combined algorithm. -/
noncomputable def combOutput {d K : ℕ} (n : ℝ) (B : NonadaptiveSQ d d)
    (vv : (Fin K × Bool × Fin d) ⊕ Fin d → ℝ) : Fin d → ℝ :=
  (∑ j : Fin K, ((2 : ℝ) ^ (-((j : ℕ) : ℤ)) • zeroSmall n (fun i => vv (.inl (j, true, i))) -
      (2 : ℝ) ^ (-((j : ℕ) : ℤ)) • zeroSmall n (fun i => vv (.inl (j, false, i))))) +
    B.output (fun i => vv (.inr i))

/-- The combined non-adaptive algorithm. -/
noncomputable def combine {d : ℕ} (K : ℕ) (n : ℝ) (B : NonadaptiveSQ d d) :
    NonadaptiveSQ d (Fintype.card ((Fin K × Bool × Fin d) ⊕ Fin d)) where
  query t := combQuery B ((Fintype.equivFin _).symm t)
  measurable_query t := by
    rcases (Fintype.equivFin _).symm t with ⟨j, b, i⟩ | i
    · exact measurable_levelQuery j b i
    · exact B.measurable_query i
  query_mem t w := by
    rcases (Fintype.equivFin _).symm t with ⟨j, b, i⟩ | i
    · exact ring_decomposition.2 (cond b w (-w)) j i
    · exact B.query_mem i w
  output v := combOutput n B (fun s => v (Fintype.equivFin _ s))

theorem main (q ε : ℝ) (hq1 : 1 < q) (hq2 : q < 2) (hε : 0 < ε) (d : ℕ) (hd : 2 ≤ d) :
    ∃ m : ℕ, (m : ℝ) ≤ 2 * d * Real.logb 2 d ∧
      ∃ A : NonadaptiveSQ d m,
        SolvesLqMeanEstimation q ε ((16 * Real.logb 2 d / ε) ^ (q / (q - 1))) A := by
  have hL := logb_ge_one hd
  rcases le_or_gt 1 ε with hε1 | hε1
  · refine ⟨0, by simp; positivity, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun _ => 0⟩, ?_⟩
    intro μ _ hμ v _
    simpa using (lqNorm_integral_le_one hq1.le μ hμ).trans hε1
  set L := Real.logb 2 d with hLdef
  set k := ringDepth d q with hk
  set K := (k + 1).toNat with hKdef
  have hK : (2 * (K : ℝ) + 1) ≤ 2 * L := two_K_add_one_le hd hq1
  set ε' := ε / (2 * K + 1) with hε'def
  have hKpos : (0 : ℝ) < 2 * K + 1 := by positivity
  have hε' : 0 < ε' := div_pos hε hKpos
  set p := q / (q - 1) with hpdef
  have hp2 : 2 ≤ p := by rw [hpdef, le_div_iff₀ (by linarith)]; linarith
  set n := (ε' / 8) ^ (-p) with hndef
  have hn : 0 < n := Real.rpow_pos_of_pos (by positivity) _
  set N := (16 * L / ε) ^ p with hNdef
  have hx1 : 1 ≤ 16 * L / ε := by rw [le_div_iff₀ hε]; linarith
  have h8 : 8 / ε' ≤ 16 * L / ε := by
    rw [hε'def, div_div_eq_mul_div, div_le_div_iff_of_pos_right hε]; linarith
  have hnN : n ≤ N := by
    rw [hndef, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    exact Real.rpow_le_rpow (by positivity) h8 (by linarith)
  have hB0 : 0 < (4 / ε') ^ 2 := by positivity
  have hBN : (4 / ε') ^ 2 ≤ N := by
    have h4 : 4 / ε' ≤ 16 * L / ε :=
      (div_le_div_of_nonneg_right (by norm_num) hε'.le).trans h8
    calc (4 / ε') ^ 2 ≤ (16 * L / ε) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
      _ = (16 * L / ε) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ ≤ N := Real.rpow_le_rpow_of_exponent_le hx1 hp2
  obtain ⟨B, hB⟩ := (ringInf_estimate (by omega : 1 ≤ d) q hq1 hq2).2 ε' hε'
  refine ⟨_, ?_, combine K n B, ?_⟩
  · have hc : Fintype.card ((Fin K × Bool × Fin d) ⊕ Fin d) = K * (2 * d) + d := by simp
    rw [hc]; push_cast
    have hd0 : (0 : ℝ) ≤ d := by positivity
    nlinarith
  intro μ _ hμ v hv
  set e := Fintype.equivFin ((Fin K × Bool × Fin d) ⊕ Fin d)
  set vv := fun s => v (e s) with hvv
  have hv' : ∀ s, |vv s - ∫ w, combQuery B s w ∂μ| ≤ vstatTol N (∫ w, combQuery B s w ∂μ) := by
    intro s
    have := hv (e s)
    simpa [combine, e] using this
  have hq0 : (0 : ℝ) < q := by linarith
  have hnε : n = (ε' / 8) ^ (-(q / (q - 1))) := rfl
  have hpos : ∀ j : Fin K, lqNorm q ((∫ w, ringPart j (posPart w) ∂μ) -
      (2 : ℝ) ^ (-((j : ℕ) : ℤ)) • zeroSmall n (fun i => vv (.inl (j, true, i)))) ≤ ε' :=
    fun j => level_err hq1 hq2 hn hε' hnε j μ hμ _
      (fun i => (hv' (.inl (j, true, i))).trans (vstatTol_anti hn hnN _))
  have hneg : ∀ j : Fin K, lqNorm q ((∫ w, ringPart j (negPart w) ∂μ) -
      (2 : ℝ) ^ (-((j : ℕ) : ℤ)) • zeroSmall n (fun i => vv (.inl (j, false, i)))) ≤ ε' :=
    fun j => level_err_neg hq1 hq2 hn hε' hnε j μ hμ _
      (fun i => (hv' (.inl (j, false, i))).trans (vstatTol_anti hn hnN _))
  have hinf : lqNorm q ((∫ w, ringInf k w ∂μ) - B.output (fun i => vv (.inr i))) ≤ ε' :=
    (hB μ hμ _ (fun i => (hv' (.inr i)).trans (vstatTol_anti hB0 hBN _))).2
  have hae : (fun w : Fin d → ℝ => w) =ᵐ[μ] fun w =>
      (∑ j ∈ Finset.range K, (ringPart j (posPart w) - ringPart j (negPart w))) +
        ringInf k w := hμ.mono fun w hw => by
    have := ring_decomposition.1 k w (abs_le_one_of_lqNorm hq0 w hw)
    rwa [ringInf_pos_sub_neg] at this
  have hdec : ∫ w, w ∂μ = (∑ j : Fin K, ((∫ w, ringPart j (posPart w) ∂μ) -
      ∫ w, ringPart j (negPart w) ∂μ)) + ∫ w, ringInf k w ∂μ := by
    rw [integral_congr_ae hae, integral_add, integral_finsetSum,
      ← Fin.sum_univ_eq_sum_range (fun j => ∫ w, ringPart j (posPart w) - ringPart j (negPart w) ∂μ)]
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      exact integral_sub (integrable_pi_iff.2 (integrable_ringPart_posPart μ j))
        (integrable_ringPart_negPart μ j)
    · exact fun j _ => (integrable_pi_iff.2 (integrable_ringPart_posPart μ j)).sub
        (integrable_ringPart_negPart μ j)
    · exact integrable_finsetSum _ fun j _ =>
        (integrable_pi_iff.2 (integrable_ringPart_posPart μ j)).sub
          (integrable_ringPart_negPart μ j)
    · exact integrable_ringInf hq0 μ hμ k
  show lqNorm q (∫ w, w ∂μ - combOutput n B vv) ≤ ε
  rw [hdec]
  have herr : (∑ j : Fin K, ((∫ w, ringPart j (posPart w) ∂μ) - ∫ w, ringPart j (negPart w) ∂μ)) +
      (∫ w, ringInf k w ∂μ) - combOutput n B vv =
      (∑ j : Fin K, (((∫ w, ringPart j (posPart w) ∂μ) -
        (2 : ℝ) ^ (-((j : ℕ) : ℤ)) • zeroSmall n (fun i => vv (.inl (j, true, i)))) -
        ((∫ w, ringPart j (negPart w) ∂μ) -
        (2 : ℝ) ^ (-((j : ℕ) : ℤ)) • zeroSmall n (fun i => vv (.inl (j, false, i)))))) +
      ((∫ w, ringInf k w ∂μ) - B.output (fun i => vv (.inr i))) := by
    simp only [combOutput, Finset.sum_sub_distrib]; abel
  rw [herr]
  calc _ ≤ _ := lqNorm_add_le hq1.le _ _
    _ ≤ (∑ j : Fin K, (ε' + ε')) + ε' := by
      gcongr
      refine (lqNorm_sum_le hq1.le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      exact (lqNorm_sub_le hq1.le _ _).trans (add_le_add (hpos j) (hneg j))
    _ = ε := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hε'def]; field_simp; ring

end SQMeanEstimation

theorem solution (q ε : ℝ) (hq1 : 1 < q) (hq2 : q < 2) (hε : 0 < ε) (d : ℕ) (hd : 2 ≤ d) :
    ∃ m : ℕ, (m : ℝ) ≤ 2 * d * Real.logb 2 d ∧
      ∃ A : SQMeanEstimation.NonadaptiveSQ d m,
        SQMeanEstimation.SolvesLqMeanEstimation q ε
          ((16 * Real.logb 2 d / ε) ^ (q / (q - 1))) A :=
  SQMeanEstimation.main q ε hq1 hq2 hε d hd
