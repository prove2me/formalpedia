-- Prove2me | solution 1 for LearnThenTest.clt_pvalue_asymptotically_valid
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T16:41:37.52108+00:00
-- url     : https://prove2.me/submissions/38383705-d7e0-47c7-a0d2-42d08dd8f717

import Mathlib
import Definitions.hex_5a.hex_15.Def_LearnThenTest_Basic

open MeasureTheory ProbabilityTheory Filter

namespace LearnThenTest

theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (L : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (L i))
    (hind : iIndepFun L P) (hident : ∀ i, IdentDistrib (L i) (L 0) P P)
    (hL2 : MemLp (L 0) 2 P) (hvar : 0 < variance (L 0) P) (α : ℝ)
    (hnull : α ≤ ∫ ω, L 0 ω ∂P) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1,
      limsup (fun n : ℕ => P {ω | cltPValue α (fun i : Fin n => L i ω) ≤ u}) atTop ≤
        ENNReal.ofReal u := by
  let μ := ∫ ω, L 0 ω ∂P
  have comparison {n : ℕ} (l : Fin n → ℝ) : cltPValue μ l ≤ cltPValue α l := by
    apply sub_le_sub_left
    apply monotone_cdf
    exact div_le_div_of_nonneg_right (sub_le_sub_right hnull _)
      (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have central := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (P := P) (Y := id) (HasLaw.id (μ := gaussianReal 0 (variance (L 0) P).toNNReal))
    hL2 hind hident
  have means := strong_law_ae_real L (hL2.integrable (by norm_num))
    (fun _ _ hij => hind.indepFun hij) hident
  let square := fun x : ℝ => x ^ 2
  have ms : Measurable square := measurable_id.pow_const 2
  have squares := strong_law_ae_real (fun i => square ∘ L i) hL2.integrable_sq
    (fun _ _ hij => (hind.indepFun hij).comp ms ms) (fun i => (hident i).comp ms)
  have consistency : ∀ᵐ ω ∂P, Tendsto
      (fun n => sigmaHat (fun i : Fin n => L i ω)) atTop
      (nhds (Real.sqrt (variance (L 0) P))) := by
    filter_upwards [means, squares] with ω hm hs
    have hfactor : Tendsto (fun n : ℕ => 1 - 1 / (n : ℝ)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [variance_eq_sub hL2]
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp
      ((hs.sub (hm.pow 2)).div hfactor one_ne_zero)
    simp only [div_one] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    let Y := fun i : ℕ => L i ω
    change Real.sqrt (((∑ i ∈ Finset.range n, Y i ^ 2) / n -
        ((∑ i ∈ Finset.range n, Y i) / n)^2) / (1 - 1/(n : ℝ))) =
      Real.sqrt ((∑ i : Fin n, (Y i - (∑ j : Fin n, Y j) / n)^2) / (n-1 : ℝ))
    apply congrArg Real.sqrt
    rw [← Fin.sum_univ_eq_sum_range Y n, ← Fin.sum_univ_eq_sum_range (fun i => Y i ^ 2) n]
    simp_rw [sub_sq]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn', hn1]
    ring_nf
    rw [← Finset.sum_mul]
    ring
  let invSD := fun (n : ℕ) ω => (sigmaHat (fun i : Fin n => L i ω))⁻¹
  have measInv (n : ℕ) : Measurable (invSD n) := by
    unfold invSD sigmaHat empRisk
    fun_prop
  have probInv : TendstoInMeasure P invSD atTop
      (fun _ => (Real.sqrt (variance (L 0) P))⁻¹) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (measInv n).aestronglyMeasurable)
    filter_upwards [consistency] with ω hω
    exact hω.inv₀ (Real.sqrt_pos.2 hvar).ne'
  have student := central.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun z : ℝ × ℝ => -(z.1 * z.2)) (by fun_prop) probInv
    (fun n => (measInv n).aemeasurable)
  intro u hu
  apply le_trans (Filter.limsup_le_limsup (f := atTop)
    (Filter.Eventually.of_forall (fun n : ℕ => measure_mono (show
      {ω | cltPValue α (fun i : Fin n => L i ω) ≤ u} ⊆
      {ω | cltPValue μ (fun i : Fin n => L i ω) ≤ u} from fun ω h =>
        (comparison _).trans h))))
  let G := gaussianReal 0 1
  have left (x : ℝ) : Function.leftLim (cdf G) x = cdf G x := by
    have h := (cdf G).measure_singleton x
    have hz : G {x} = 0 :=
      gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton x)
    rw [measure_cdf, hz, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos] at h
    exact le_antisymm ((monotone_cdf G).leftLim_le le_rfl) h
  have cont : Continuous (cdf G) := continuous_iff_continuousAt.mpr fun x =>
    (monotone_cdf G).continuousAt_iff_leftLim_eq_rightLim.mpr
      ((left x).trans ((cdf G).rightLim_eq x).symm)
  let V := variance (L 0) P
  let Q := gaussianReal 0 V.toNNReal
  have hz : HasLaw (fun z : ℝ => z / Real.sqrt V) G Q := by
    unfold G
    convert! gaussianReal_div_const (HasLaw.id (μ := Q)) (Real.sqrt V)
    · simp
    · ext
      simp [V, Real.sq_sqrt hvar.le, hvar.ne', hvar.le]
  have hz' : HasLaw (fun z : ℝ => -(id z * (Real.sqrt V)⁻¹)) G Q := by
    unfold G at hz ⊢
    simpa [Pi.neg_def, div_eq_mul_inv] using gaussianReal_neg hz
  let T := fun (n : ℕ) ω =>
    -(((Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, L k ω - n * μ)) * invSD n ω)
  have algebra (n : ℕ) (hn : 0 < n) (ω : Ω) :
      (μ - empRisk (fun i : Fin n => L i ω)) /
        (sigmaHat (fun i : Fin n => L i ω) / Real.sqrt n) = T n ω := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs := Real.sq_sqrt hn'.le
    by_cases hd : sigmaHat (fun i : Fin n => L i ω) = 0
    · simp [T, invSD, hd]
    · simp only [T, invSD, empRisk, Fin.sum_univ_eq_sum_range]
      field_simp [hd, (Real.sqrt_pos.2 hn').ne', hn'.ne']
      rw [Fin.sum_univ_eq_sum_range (fun i => L i ω) n] <;> nlinarith [congrArg (fun z : ℝ => z * (μ * n - ∑ i ∈ Finset.range n, L i ω)) hs]
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have he : (0 : ℝ) < ε := by exact_mod_cast hε
  apply le_trans _ (le_of_eq (show ENNReal.ofReal (u + (ε : ℝ)) = ENNReal.ofReal u + ε by
    exact (ENNReal.ofReal_add (p := u) (q := (ε : ℝ)) hu.1 ε.2).trans (by simp)))
  by_cases hbig : 1 ≤ u + (ε : ℝ)
  · apply le_trans (Filter.limsup_le_of_le (h := (Filter.Eventually.of_forall
        (fun n => (prob_le_one (μ := P) (s := {ω | cltPValue μ (fun i : Fin n => L i ω) ≤ u}))))))
    simpa using ENNReal.ofReal_le_ofReal hbig
  obtain ⟨a, ha⟩ : ∃ a : ℝ, cdf G a = 1 - (u + ε) := by
    apply intermediate_value_univ₂_eventually₂ (l₁ := atBot (α := ℝ)) (l₂ := atTop (α := ℝ)) cont continuous_const
    · exact ((tendsto_cdf_atBot G).eventually_lt_const (by linarith)).mono fun _ h => h.le
    · exact ((tendsto_cdf_atTop G).eventually_const_lt (by linarith [hu.1])).mono fun _ h => h.le
  have hm := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto student.tendsto
    (isClosed_Ici (a := a))
  have port : limsup (fun n => P {ω | a ≤ T n ω}) atTop ≤ G (Set.Ici a) := by
    change limsup (fun n => P.map (T n) (Set.Ici a)) atTop ≤
      Q.map (fun z : ℝ => -(id z * (Real.sqrt V)⁻¹)) (Set.Ici a) at hm
    rw [hz'.map_eq] at hm
    have eqm (n : ℕ) : P.map (T n) (Set.Ici a) = P {ω | a ≤ T n ω} :=
      Measure.map_apply_of_aemeasurable (student.forall_aemeasurable n) measurableSet_Ici
    simpa only [eqm] using hm
  apply le_trans (Filter.limsup_le_limsup (f := atTop) _) (port.trans _)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    apply measure_mono
    intro ω h
    change 1 - cdf G _ ≤ u at h
    rw [algebra n hn ω] at h
    change a ≤ T n ω
    by_contra! hlt
    have hh := monotone_cdf G (le_of_lt hlt)
    linarith
  · rw [← measure_cdf G, (cdf G).measure_Ici (tendsto_cdf_atTop G), left, ha]
    simp

end LearnThenTest
