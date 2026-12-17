-- Prove2me | solution 1 for BKMultiUnit.endpoint_revenue_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:05:40.340032+00:00
-- url     : https://prove2.me/submissions/8190cd61-2e06-4a2e-922a-92edbb56b211

import Definitions.hex_5f.hex_e7.Def_BKMultiUnit_revOPTWith
import Definitions.hex_4f.hex_b1.Def_BKMultiUnit_revVCG
import Definitions.hex_7d.hex_c6.Def_matrix_completion_fixed_cardinality

open BKMultiUnit MeasureTheory Set MatrixCompletion
open scoped ENNReal
open Classical in
private noncomputable def success {N : ℕ} (A : Set ℝ) (v : Fin N → ℝ) : Finset (Fin N) := Finset.univ.filter fun i => v i ∈ A

private lemma success_fiber {N : ℕ} (A : Set ℝ) (S : Finset (Fin N)) :
    success A ⁻¹' {S} = univ.pi (fun i => if i ∈ S then A else Aᶜ) := by
  classical
  ext v
  simp only [mem_preimage,mem_singleton_iff,mem_univ_pi,success,Finset.ext_iff,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor <;> intro h i <;> specialize h i <;> by_cases hi : i ∈ S <;> simpa [hi] using h

private lemma meas_fiber {N : ℕ} {A : Set ℝ} (hA : MeasurableSet A) (S : Finset (Fin N)) :
    MeasurableSet (success A ⁻¹' {S}) := by
  rw [success_fiber]
  exact MeasurableSet.univ_pi fun i => by split <;> simp_all

private lemma card_law (μ : Measure ℝ) [IsProbabilityMeasure μ] (N k : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    Measure.pi (fun _ : Fin N => μ) {v | (success A v).card = k} =
      (N.choose k : ℝ≥0∞)*(μ A)^k*(μ Aᶜ)^(N-k) := by
  classical
  let P := Measure.pi (fun _ : Fin N => μ)
  have rect (S : Finset (Fin N)) : P (success A ⁻¹' {S}) = (μ A)^S.card*(μ Aᶜ)^(N-S.card) := by
    rw [success_fiber, show P = _ from rfl,Measure.pi_pi]
    simp only [apply_ite μ,Finset.prod_ite]
    simp [Finset.filter_not,Finset.card_sdiff_of_subset (Finset.subset_univ S)]
  have eqs : {v : Fin N → ℝ | (success A v).card = k} =
      success A ⁻¹' ↑(Finset.univ.powersetCard k : Finset (Finset (Fin N))) := by ext v; simp
  rw [eqs, ← sum_measure_preimage_singleton _ (fun s _ => meas_fiber hA s)]
  change ∑ s ∈ Finset.univ.powersetCard k, P (success A ⁻¹' {s}) = _
  simp_rw [rect]
  rw [Finset.sum_congr rfl (g := fun _ => (μ A)^k*(μ Aᶜ)^(N-k)) (fun s hs => by rw [(Finset.mem_powersetCard.mp hs).2])]
  simp [mul_assoc]

private lemma count_event (μ : Measure ℝ) [IsProbabilityMeasure μ] (N : ℕ) (I : Finset ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    Measure.pi (fun _ : Fin N => μ) {v | (success A v).card ∈ I} =
      ∑ k ∈ I, (N.choose k : ℝ≥0∞)*(μ A)^k*(μ Aᶜ)^(N-k) := by
  classical
  change Measure.pi (fun _ : Fin N => μ) ((fun v => (success A v).card) ⁻¹' (I : Set ℕ)) = _
  rw [← sum_measure_preimage_singleton]
  · exact Finset.sum_congr rfl fun k _ => card_law μ N k hA
  · intro k _
    have he : (fun v : Fin N → ℝ => (success A v).card) ⁻¹' {k} =
        ⋃ s ∈ (Finset.univ.powersetCard k : Finset (Finset (Fin N))), success A ⁻¹' {s} := by
      ext v; simp
    rw [he]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) (fun s _ => meas_fiber hA s)

open BKMultiUnit

private lemma kth_finite {N : ℕ} (k : ℕ) (v : Fin N → ℝ) : kthHighest k v ≠ ⊤ := by
  unfold kthHighest
  exact Finset.sup_lt_iff (by simp : (⊥:ℝ≥0∞) < ⊤) |>.mpr (fun _ _ => ENNReal.ofReal_lt_top) |>.ne

private lemma kth_ge_iff {N : ℕ} {k : ℕ} (hk : 0 < k) (v : Fin N → ℝ) {x : ℝ} (hx : 0 < x) :
    x ≤ (kthHighest k v).toReal ↔ k ≤ (success (Ici x) v).card := by
  classical
  rw [← ENNReal.ofReal_le_iff_le_toReal (kth_finite k v),kthHighest,Finset.le_sup_iff (ENNReal.ofReal_pos.mpr hx)]
  constructor
  · rintro ⟨i,hi,hh⟩
    have hv : x ≤ v i := (ENNReal.ofReal_le_ofReal_iff'.mp hh).resolve_right hx.not_ge
    refine (Finset.mem_filter.mp hi).2.trans (Finset.card_le_card ?_)
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv.trans (Finset.mem_filter.mp hj).2⟩
  · intro H
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (success (Ici x) v) v
      (Finset.card_pos.mp (hk.trans_le H))
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.trans (Finset.card_le_card ?_)⟩,?_⟩
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmin j hj⟩
    · exact ENNReal.ofReal_le_ofReal (Finset.mem_filter.mp hi).2

private lemma meas_card_eq {N k : ℕ} {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet {v : Fin N → ℝ | (success A v).card = k} := by
  classical
  have he : {v : Fin N → ℝ | (success A v).card = k} =
        ⋃ s ∈ (Finset.univ.powersetCard k : Finset (Finset (Fin N))), success A ⁻¹' {s} := by
    ext v; simp
  rw [he]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) (fun s _ => meas_fiber hA s)

private noncomputable def allocated (m n : ℕ) (F : Measure ℝ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ v : Fin n → ℝ, (min m (success (Ici r) v).card : ℕ) ∂Measure.pi (fun _ => F)

private lemma alloc_sum (m n : ℕ) (F : Measure ℝ) [IsProbabilityMeasure F] (r : ℝ) :
    allocated m n F r = ∑ k ∈ Finset.range (n+1), (min m k : ℕ) *
      ((n.choose k : ℝ≥0∞)*(F (Ici r))^k*(1-F (Ici r))^(n-k)) := by
  classical
  have he (v : Fin n → ℝ) : ((min m (success (Ici r) v).card : ℕ) : ℝ≥0∞) =
      ∑ k ∈ Finset.range (n+1), {w : Fin n → ℝ | (success (Ici r) w).card = k}.indicator (fun _ => ((min m k : ℕ):ℝ≥0∞)) v := by
    have hb : (success (Ici r) v).card ≤ n := by simpa using Finset.card_le_univ (success (Ici r) v)
    simp [indicator,Finset.sum_ite_eq,Nat.lt_succ_iff,hb]
  unfold allocated
  simp_rw [he]
  rw [lintegral_finsetSum _ (fun k _ => measurable_const.indicator (meas_card_eq measurableSet_Ici))]
  simp_rw [lintegral_indicator (meas_card_eq measurableSet_Ici),setLIntegral_const,card_law F _ _ measurableSet_Ici,
    measure_compl measurableSet_Ici (measure_ne_top _ _),measure_univ]

private lemma pmf {μ : Measure ℝ} [IsProbabilityMeasure μ] (n j : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    ENNReal.ofReal (binomialCardinalityProb n j (μ.real A)) =
      (n.choose j : ℝ≥0∞)*(μ A)^j*(μ Aᶜ)^(n-j) := by
  have hc : 1-μ.real A = (μ Aᶜ).toReal := by
    rw [measure_compl hA (measure_ne_top _ _),measure_univ,ENNReal.toReal_sub_of_le prob_le_one (by simp)]
    rfl
  unfold binomialCardinalityProb
  rw [hc]
  simp only [measureReal_def]
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
  simp [ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma pmf_nonneg (n j : ℕ) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) : 0 ≤ binomialCardinalityProb n j p := by
  have := hp.1; have := sub_nonneg.mpr hp.2; unfold binomialCardinalityProb; positivity

private lemma preal {μ : Measure ℝ} [IsProbabilityMeasure μ] (A : Set ℝ) : μ.real A ∈ Icc (0:ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg,ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (prob_le_one (μ := μ) (s := A)))⟩

private lemma rank_threshold (N s : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] {z : ℝ} (hz : 0 < z) :
    let G := {v : Fin N → ℝ | z ≤ (kthHighest (s+1) v).toReal}
    MeasurableSet G ∧ (Measure.pi (fun _ : Fin N => μ)).real G = 1-binomialLowerTailProb N s (μ.real (Ici z)) := by
  classical
  intro G
  let P := Measure.pi (fun _ : Fin N => μ)
  have he : Gᶜ = {v : Fin N → ℝ | (success (Ici z) v).card ∈ Finset.range (s+1)} := by
    ext v; simp [G,kth_ge_iff (Nat.succ_pos s) v hz]
  have hm : MeasurableSet Gᶜ := by
    rw [he]
    have hh : {v : Fin N → ℝ | (success (Ici z) v).card ∈ Finset.range (s+1)} =
        ⋃ k ∈ Finset.range (s+1), {v : Fin N → ℝ | (success (Ici z) v).card=k} := by ext; simp
    rw [hh]; exact MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ => meas_card_eq measurableSet_Ici
  have hG : MeasurableSet G := by simpa using hm.compl
  refine ⟨hG,?_⟩
  have hc : P Gᶜ = ENNReal.ofReal (binomialLowerTailProb N s (μ.real (Ici z))) := by
    rw [he,count_event μ N _ measurableSet_Ici,binomialLowerTailProb,ENNReal.ofReal_sum_of_nonneg (fun k _ => pmf_nonneg _ _ (preal _))]
    exact Finset.sum_congr rfl fun k _ => (pmf _ _ measurableSet_Ici).symm
  have hcr := congrArg ENNReal.toReal hc
  have hn : 0 ≤ binomialLowerTailProb N s (μ.real (Ici z)) := Finset.sum_nonneg fun k _ => pmf_nonneg _ _ (preal _)
  rw [ENNReal.toReal_ofReal hn] at hcr
  change P.real Gᶜ = _ at hcr
  rw [measureReal_compl hG,probReal_univ] at hcr
  change P.real G = _; linarith

private lemma bounded_rank {μ : Measure ℝ} [IsProbabilityMeasure μ] (N j : ℕ) {a : ℝ} (ha : ∀ᵐ x ∂μ, x ≤ a) :
    ∀ᵐ v : Fin N → ℝ ∂Measure.pi (fun _ => μ), kthHighest j v ≤ ENNReal.ofReal a := by
  have hall : ∀ᵐ v : Fin N → ℝ ∂Measure.pi (fun _ => μ), ∀ i, v i ≤ a := ae_all_iff.mpr
    fun i => (measurePreserving_eval (fun _ : Fin N => μ) i).quasiMeasurePreserving.ae ha
  filter_upwards [hall] with v hv
  exact Finset.sup_le fun i _ => ENNReal.ofReal_le_ofReal (hv i)

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) (ha : 0 ≤ a)
    (hb : ∀ᵐ x ∂μ, x ≤ a) (m n s N : ℕ) :
    revOPTWith m n μ a =
      ENNReal.ofReal (a * ∑ j ∈ Finset.range (n+1), (min m j : ℕ) * binomialCardinalityProb n j (μ.real (Ici a))) ∧
    ∀ z : ℝ, 0 < z →
      let t := 1-binomialLowerTailProb N s (μ.real (Ici z))
      ENNReal.ofReal ((s:ℝ)*z*t) ≤ revVCG s N μ ∧
      revVCG s N μ ≤ ENNReal.ofReal ((s:ℝ)*(z+a*t)) := by
  classical
  constructor
  · have eqn : revOPTWith m n μ a = ENNReal.ofReal a * allocated m n μ a := by
      rw [revOPTWith,allocated,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr_ae
      filter_upwards [bounded_rank n (m+1) hb] with v hv
      rw [max_eq_left hv,mul_comm]; rfl
    rw [eqn,alloc_sum,ENNReal.ofReal_mul ha,ENNReal.ofReal_sum_of_nonneg]
    · congr 1
      apply Finset.sum_congr rfl; intro j _
      rw [ENNReal.ofReal_mul (by positivity),pmf _ _ measurableSet_Ici,measure_compl measurableSet_Ici (measure_ne_top _ _),measure_univ]
      rcases le_total m j with H|H <;> simp [H]
    · intro j _; exact mul_nonneg (by positivity) (pmf_nonneg _ _ (preal _))
  · intro z hz t
    let P := Measure.pi (fun _ : Fin N => μ)
    let G := {v : Fin N → ℝ | z ≤ (kthHighest (s+1) v).toReal}
    obtain ⟨hG,ht⟩ := rank_threshold N s μ hz
    change P.real G = t at ht
    have ht0 : 0 ≤ t := ht ▸ ENNReal.toReal_nonneg
    have hconv : ENNReal.ofReal t = P G := by rw [← ht,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have ind (b : ℝ) : (∫⁻ v, G.indicator (fun _ => ENNReal.ofReal b) v ∂P) = ENNReal.ofReal b * P G := by
      rw [lintegral_indicator hG,setLIntegral_const]
    rw [revVCG,lintegral_const_mul' _ _ (by simp)]
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add hz.le (mul_nonneg ha ht0),ENNReal.ofReal_mul ha,hconv]
    simp only [ENNReal.ofReal_natCast,mul_assoc]
    constructor
    · apply mul_le_mul_of_nonneg_left _ zero_le
      rw [← ind]; apply lintegral_mono; intro v
      by_cases h : v ∈ G
      · rw [indicator_of_mem h]
        exact (ENNReal.ofReal_le_iff_le_toReal (kth_finite _ _)).mpr h
      · simp [indicator_of_notMem h]
    · apply mul_le_mul_of_nonneg_left _ zero_le
      have hint : (∫⁻ v, ENNReal.ofReal z + G.indicator (fun _ => ENNReal.ofReal a) v ∂P) =
          ENNReal.ofReal z + ENNReal.ofReal a * P G := by
        rw [lintegral_add_left measurable_const _]; simp [ind]
      rw [← hint]; apply lintegral_mono_ae
      filter_upwards [bounded_rank N (s+1) hb] with v hv
      by_cases h : v ∈ G
      · simpa [indicator_of_mem h] using hv.trans (le_add_self : ENNReal.ofReal a ≤ ENNReal.ofReal z + ENNReal.ofReal a)
      · have hh : (kthHighest (s+1) v).toReal ≤ z := le_of_not_ge h
        simpa [indicator_of_notMem h,ENNReal.ofReal_toReal (kth_finite _ _)] using ENNReal.ofReal_le_ofReal hh
