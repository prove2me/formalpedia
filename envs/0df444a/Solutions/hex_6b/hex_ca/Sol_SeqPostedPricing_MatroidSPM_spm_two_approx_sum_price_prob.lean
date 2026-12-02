-- Prove2me | solution 1 for SeqPostedPricing.MatroidSPM.spm_two_approx_sum_price_prob
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:07:39.507349+00:00
-- url     : https://prove2.me/submissions/04636d23-d355-4dad-b164-8b26298178f1

import Mathlib
import Definitions.hex_82.hex_b3.Def_SeqPostedPricing_MatroidSPM_spmOffered
import Definitions.hex_72.hex_02.Def_SeqPostedPricing_MatroidSPM_spmRevenue
import Definitions.hex_12.hex_ad.Def_SeqPostedPricing_MatroidSPM_IsMatroid
import Definitions.hex_23.hex_88.Def_SeqPostedPricing_MatroidSPM_rank
import Definitions.hex_da.hex_16.Def_SeqPostedPricing_MatroidSPM_IsDecreasingOrder
open MeasureTheory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.all false
open MeasureTheory Set SeqPostedPricing.MatroidSPM
namespace Round5ScoutFormula
lemma update_measurable {n : ℕ} (i : Fin n) :
    Measurable (fun z : (Fin n → ℝ) × ℝ => Function.update z.1 i z.2) := by
  refine measurable_pi_lambda _ fun j => ?_
  by_cases h : j = i
  · subst h; simp only [Function.update_self]; exact measurable_snd
  · simp only [Function.update_of_ne h]; exact (measurable_pi_apply j).comp measurable_fst

lemma update_mp {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (i : Fin n) :
    MeasurePreserving (fun z : (Fin n → ℝ) × ℝ => Function.update z.1 i z.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  refine ⟨update_measurable i, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (update_measurable i) (MeasurableSet.univ_pi hs)]
  have hpre : (fun z : (Fin n → ℝ) × ℝ => Function.update z.1 i z.2) ⁻¹' (univ.pi s)
      = (univ.pi (Function.update s i univ)) ×ˢ (s i) := by
    ext ⟨v, w⟩
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j = i
        · subst hj; simp
        · rw [Function.update_of_ne hj]; have := h j; rwa [Function.update_of_ne hj] at this
      · have := h i; rwa [Function.update_self] at this
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; rwa [Function.update_self]
      · rw [Function.update_of_ne hj]; have := h1 j; rwa [Function.update_of_ne hj] at this
  rw [hpre, Measure.prod_prod, Measure.pi_pi,
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i), Function.update_self, measure_univ,
    one_mul, Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i) (fun j => μ j (s j)), mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have : j ≠ i := by simpa using hj
  rw [Function.update_of_ne this]

lemma spm_zero {n : ℕ} (Feas : Finset (Fin n) → Prop) (p : Fin n → ℝ) (active : Finset (Fin n))
    (σ : Fin n ≃ Fin n) (v : Fin n → ℝ) : spmServedBefore Feas p active σ v 0 = ∅ := by
  simp [spmServedBefore]

lemma spm_succ {n : ℕ} (Feas : Finset (Fin n) → Prop) (p : Fin n → ℝ) (active : Finset (Fin n))
    (σ : Fin n ≃ Fin n) (v : Fin n → ℝ) (m : ℕ) (hm : m < n) :
    spmServedBefore Feas p active σ v (m + 1)
      = spmStep Feas p active v (spmServedBefore Feas p active σ v m) (σ ⟨m, hm⟩) := by
  unfold spmServedBefore
  rw [List.take_add_one, List.foldl_append]
  simp [hm]

lemma step_cases {n : ℕ} (Feas : Finset (Fin n) → Prop) (p : Fin n → ℝ) (active : Finset (Fin n))
    (v : Fin n → ℝ) (A : Finset (Fin n)) (x : Fin n) :
    (x ∈ active ∧ Feas (insert x A) ∧ p x ≤ v x ∧ spmStep Feas p active v A x = insert x A) ∨
    (¬ (x ∈ active ∧ Feas (insert x A) ∧ p x ≤ v x) ∧ spmStep Feas p active v A x = A) := by
  unfold spmStep
  by_cases h : x ∈ active ∧ Feas (insert x A) ∧ p x ≤ v x
  · left; exact ⟨h.1, h.2.1, h.2.2, if_pos h⟩
  · right; exact ⟨h, if_neg h⟩


lemma spm_congr {n : ℕ} (Feas : Finset (Fin n) → Prop) (p : Fin n → ℝ) (active : Finset (Fin n))
    (σ : Fin n ≃ Fin n) (v v' : Fin n → ℝ) (h : ∀ j, p j ≤ v j ↔ p j ≤ v' j) (m : ℕ) :
    spmServedBefore Feas p active σ v m = spmServedBefore Feas p active σ v' m := by
  have e : spmStep Feas p active v = spmStep Feas p active v' := by
    funext A i
    unfold spmStep
    have hi := h i
    by_cases h1 : i ∈ active ∧ Feas (insert i A) ∧ p i ≤ v i
    · rw [if_pos h1, if_pos ⟨h1.1, h1.2.1, hi.1 h1.2.2⟩]
    · rw [if_neg h1, if_neg (fun h2 => h1 ⟨h2.1, h2.2.1, hi.2 h2.2.2⟩)]
  simp only [spmServedBefore, e]

lemma spm_meas {n : ℕ} (Feas : Finset (Fin n) → Prop) (p : Fin n → ℝ) (active : Finset (Fin n))
    (σ : Fin n ≃ Fin n) (m : ℕ) (j : Fin n) :
    MeasurableSet {v : Fin n → ℝ | j ∈ spmServedBefore Feas p active σ v m} := by
  classical
  let b : (Fin n → ℝ) → (Fin n → Bool) := fun v i => decide (p i ≤ v i)
  let w : (Fin n → Bool) → (Fin n → ℝ) := fun β i => if β i then p i else p i - 1
  have hb : Measurable b := by
    refine measurable_pi_lambda _ fun i => ?_
    refine measurable_to_countable' fun x => ?_
    cases x
    · have e : (fun v : Fin n → ℝ => decide (p i ≤ v i)) ⁻¹' {false} = {v | v i < p i} := by
        ext v; simp
      rw [e]; exact measurableSet_lt (measurable_pi_apply i) measurable_const
    · have e : (fun v : Fin n → ℝ => decide (p i ≤ v i)) ⁻¹' {true} = {v | p i ≤ v i} := by
        ext v; simp
      rw [e]; exact measurableSet_le measurable_const (measurable_pi_apply i)
  have hwb : ∀ v, ∀ i, p i ≤ v i ↔ p i ≤ w (b v) i := by
    intro v i
    by_cases h : p i ≤ v i <;> simp [w, b, h] <;> linarith
  have e : {v : Fin n → ℝ | j ∈ spmServedBefore Feas p active σ v m}
      = b ⁻¹' {β | j ∈ spmServedBefore Feas p active σ (w β) m} := by
    ext v
    simp only [mem_setOf_eq, mem_preimage]
    rw [spm_congr Feas p active σ v (w (b v)) (hwb v)]
  rw [e]
  exact hb (MeasurableSet.of_discrete)

section Mat
variable {n : ℕ} (Feas : Finset (Fin n) → Prop) (p : Fin n → ℝ) (active : Finset (Fin n))
  (σ : Fin n ≃ Fin n)

lemma spm_mem (v : Fin n → ℝ) (j : Fin n) : ∀ m : ℕ, m ≤ n →
    (j ∈ spmServedBefore Feas p active σ v m ↔
      ((σ.symm j).val < m ∧ j ∈ active ∧
        Feas (insert j (spmServedBefore Feas p active σ v (σ.symm j).val)) ∧ p j ≤ v j)) := by
  intro m
  induction m with
  | zero => intro _; simp [spm_zero]
  | succ m ih =>
    intro hm
    have hm' : m < n := hm
    have ih := ih hm'.le
    rw [spm_succ _ _ _ _ _ m hm']
    by_cases hjx : j = σ ⟨m, hm'⟩
    · have hidx : (σ.symm j).val = m := by rw [hjx]; simp
      have hjS : j ∉ spmServedBefore Feas p active σ v m := by
        intro h; have := (ih.1 h).1; omega
      rw [hidx]
      rcases step_cases Feas p active v (spmServedBefore Feas p active σ v m) (σ ⟨m, hm'⟩)
        with ⟨ha, hf, hpv, he⟩ | ⟨hno, he⟩
      · rw [he]
        constructor
        · intro _
          rw [hjx]
          exact ⟨by omega, ha, hf, hpv⟩
        · intro _
          rw [hjx]; exact Finset.mem_insert_self _ _
      · rw [he]
        constructor
        · intro h; exact absurd h hjS
        · rintro ⟨_, ha, hf, hpv⟩
          rw [hjx] at ha hf hpv
          exact absurd ⟨ha, hf, hpv⟩ hno
    · have hidx : (σ.symm j).val ≠ m := by
        intro h
        apply hjx
        have : σ.symm j = ⟨m, hm'⟩ := Fin.ext h
        rw [← this, Equiv.apply_symm_apply]
      have hmem : j ∈ spmStep Feas p active v (spmServedBefore Feas p active σ v m) (σ ⟨m, hm'⟩)
          ↔ j ∈ spmServedBefore Feas p active σ v m := by
        rcases step_cases Feas p active v (spmServedBefore Feas p active σ v m) (σ ⟨m, hm'⟩)
          with ⟨_, _, _, he⟩ | ⟨_, he⟩
        · rw [he, Finset.mem_insert]
          constructor
          · rintro (h | h)
            · exact absurd h hjx
            · exact h
          · exact fun h => Or.inr h
        · rw [he]
      rw [hmem, ih]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

lemma spm_congr_lt (v v' : Fin n → ℝ) : ∀ m : ℕ, m ≤ n →
    (∀ k : Fin n, k.val < m → (p (σ k) ≤ v (σ k) ↔ p (σ k) ≤ v' (σ k))) →
    spmServedBefore Feas p active σ v m = spmServedBefore Feas p active σ v' m := by
  intro m
  induction m with
  | zero => intro _ _; rw [spm_zero, spm_zero]
  | succ m ih =>
    intro hm h
    have hm' : m < n := hm
    rw [spm_succ _ _ _ _ _ m hm', spm_succ _ _ _ _ _ m hm', ih hm'.le (fun k hk => h k (by omega))]
    have hx := h ⟨m, hm'⟩ (by simp)
    unfold spmStep
    by_cases h1 : σ ⟨m, hm'⟩ ∈ active ∧
        Feas (insert (σ ⟨m, hm'⟩) (spmServedBefore Feas p active σ v' m)) ∧
        p (σ ⟨m, hm'⟩) ≤ v (σ ⟨m, hm'⟩)
    · rw [if_pos h1, if_pos ⟨h1.1, h1.2.1, hx.1 h1.2.2⟩]
    · rw [if_neg h1, if_neg (fun h2 => h1 ⟨h2.1, h2.2.1, hx.2 h2.2.2⟩)]

lemma spm_update (v : Fin n → ℝ) (j : Fin n) (w : ℝ) :
    spmServedBefore Feas p active σ (Function.update v j w) (σ.symm j).val
      = spmServedBefore Feas p active σ v (σ.symm j).val := by
  refine spm_congr_lt Feas p active σ _ _ _ (σ.symm j).isLt.le (fun k hk => ?_)
  have hne : σ k ≠ j := by
    intro h; rw [← h, Equiv.symm_apply_apply] at hk; exact lt_irrefl _ hk
  rw [Function.update_of_ne hne]

lemma spm_meas_gen (P : Finset (Fin n) → Prop) (m : ℕ) :
    MeasurableSet {v : Fin n → ℝ | P (spmServedBefore Feas p active σ v m)} := by
  classical
  let b : (Fin n → ℝ) → (Fin n → Bool) := fun v i => decide (p i ≤ v i)
  let w : (Fin n → Bool) → (Fin n → ℝ) := fun β i => if β i then p i else p i - 1
  have hb : Measurable b := by
    refine measurable_pi_lambda _ fun i => ?_
    refine measurable_to_countable' fun x => ?_
    cases x
    · have e : (fun v : Fin n → ℝ => decide (p i ≤ v i)) ⁻¹' {false} = {v | v i < p i} := by
        ext v; simp
      rw [e]; exact measurableSet_lt (measurable_pi_apply i) measurable_const
    · have e : (fun v : Fin n → ℝ => decide (p i ≤ v i)) ⁻¹' {true} = {v | p i ≤ v i} := by
        ext v; simp
      rw [e]; exact measurableSet_le measurable_const (measurable_pi_apply i)
  have hwb : ∀ v, ∀ i, p i ≤ v i ↔ p i ≤ w (b v) i := by
    intro v i
    by_cases h : p i ≤ v i <;> simp [w, b, h] <;> linarith
  have e : {v : Fin n → ℝ | P (spmServedBefore Feas p active σ v m)}
      = b ⁻¹' {β | P (spmServedBefore Feas p active σ (w β) m)} := by
    ext v
    simp only [mem_setOf_eq, mem_preimage]
    rw [spm_congr Feas p active σ v (w (b v)) (hwb v)]
  rw [e]
  exact hb (MeasurableSet.of_discrete)

end Mat

lemma prob_split {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (j : Fin n)
    (E : Set (Fin n → ℝ)) (hEm : MeasurableSet E)
    (hE : ∀ v w, Function.update v j w ∈ E ↔ v ∈ E) (c : ℝ) :
    Measure.pi μ ({v | c ≤ v j} ∩ E) = Measure.pi μ E * μ j (Ici c) := by
  have hmp := update_mp μ j
  have hX : MeasurableSet ({v : Fin n → ℝ | c ≤ v j} ∩ E) :=
    (measurableSet_le measurable_const (measurable_pi_apply j)).inter hEm
  rw [← hmp.measure_preimage hX.nullMeasurableSet]
  have e : (fun z : (Fin n → ℝ) × ℝ => Function.update z.1 j z.2) ⁻¹' ({v | c ≤ v j} ∩ E)
      = E ×ˢ Ici c := by
    ext ⟨v, w⟩
    simp only [mem_preimage, mem_inter_iff, mem_setOf_eq, Function.update_self, mem_prod,
      mem_Ici, hE]
    exact and_comm
  rw [e, Measure.prod_prod]


end Round5ScoutFormula
open Round5ScoutFormula
private theorem spm_revenue_formula_aux {n : ℕ} (Feas : Finset (Fin n) → Prop)
    (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (p : Fin n → ℝ) (active : Finset (Fin n)) (σ : Fin n ≃ Fin n) :
    spmRevenue Feas μ p active σ =
      ∑ t : Fin n, (Measure.pi μ {v | spmOffered Feas p active σ v t}).toReal
        * (μ (σ t) (Set.Ici (p (σ t)))).toReal * p (σ t) := by
  classical
  have hmeas (j : Fin n) :
      MeasurableSet {v : Fin n → ℝ | spmOffered Feas p active σ v (σ.symm j)} := by
    simpa only [spmOffered, Equiv.apply_symm_apply] using
      spm_meas_gen Feas p active σ (fun A => j ∈ active ∧ Feas (insert j A)) (σ.symm j).val
  have hpr (j : Fin n) :
      Measure.pi μ {v | j ∈ spmServedBefore Feas p active σ v n} =
        Measure.pi μ {v | spmOffered Feas p active σ v (σ.symm j)} * μ j (Set.Ici (p j)) := by
    have he : {v : Fin n → ℝ | j ∈ spmServedBefore Feas p active σ v n} =
        {v | p j ≤ v j} ∩ {v | spmOffered Feas p active σ v (σ.symm j)} := by
      ext v
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, spmOffered, Equiv.apply_symm_apply]
      rw [spm_mem Feas p active σ v j n le_rfl]
      have := (σ.symm j).isLt
      tauto
    rw [he]
    apply prob_split μ j _ (hmeas j)
    intro v w
    simp only [Set.mem_setOf_eq, spmOffered, Equiv.apply_symm_apply]
    rw [spm_update]
  have he : (fun v => ∑ i ∈ spmServedBefore Feas p active σ v n, p i) =
      fun v => ∑ i : Fin n,
        {v | i ∈ spmServedBefore Feas p active σ v n}.indicator (fun _ => p i) v := by
    funext v
    simp only [Set.indicator, Set.mem_setOf_eq]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  unfold spmRevenue
  rw [he, integral_finset_sum _ (fun i _ => (integrable_const (p i)).indicator
    (spm_meas Feas p active σ n i))]
  have ht : ∀ i : Fin n,
      (∫ v, {v | i ∈ spmServedBefore Feas p active σ v n}.indicator
        (fun _ => p i) v ∂(Measure.pi μ)) =
        (Measure.pi μ {v | spmOffered Feas p active σ v (σ.symm i)}).toReal *
          (μ i (Set.Ici (p i))).toReal * p i := by
    intro i
    rw [integral_indicator_const _ (spm_meas Feas p active σ n i), measureReal_def,
      smul_eq_mul, hpr i, ENNReal.toReal_mul]
  simp_rw [ht]
  simpa only [Equiv.symm_apply_apply] using
    (Equiv.sum_comp σ (fun i => (Measure.pi μ {v | spmOffered Feas p active σ v (σ.symm i)}).toReal *
      (μ i (Set.Ici (p i))).toReal * p i)).symm

open MeasureTheory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.all false
open MeasureTheory Set SeqPostedPricing.MatroidSPM
namespace Round5ScoutLost
lemma abel_threshold {ι : Type*} [DecidableEq ι] : ∀ (N : ℕ) (s : Finset ι) (p d : ι → ℝ),
    s.card ≤ N → (∀ i ∈ s, 0 ≤ p i) →
    (∀ t : ℝ, 0 ≤ ∑ i ∈ s.filter (fun i => t < p i), d i) → 0 ≤ ∑ i ∈ s, p i * d i := by
  intro N
  induction N with
  | zero =>
    intro s p d hc _ _
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hc), Finset.sum_empty]
  | succ N ih =>
    intro s p d hc hp h
    rcases s.eq_empty_or_nonempty with hs | hne
    · rw [hs, Finset.sum_empty]
    obtain ⟨i0, hi0, hmin⟩ := s.exists_min_image p hne
    have hm0 : 0 ≤ p i0 := hp i0 hi0
    have hs'card : (s.filter (fun i => p i0 < p i)).card ≤ N := by
      have hss : s.filter (fun i => p i0 < p i) ⊂ s := Finset.filter_ssubset.2 ⟨i0, hi0, lt_irrefl _⟩
      have := Finset.card_lt_card hss
      omega
    have hsplit : ∑ i ∈ s, p i * d i = p i0 * ∑ i ∈ s, d i
        + ∑ i ∈ s.filter (fun i => p i0 < p i), (p i - p i0) * d i := by
      have e1 : ∑ i ∈ s, p i * d i = ∑ i ∈ s, (p i0 * d i + (p i - p i0) * d i) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [e1, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not s (fun i => p i0 < p i)
        (fun i => (p i - p i0) * d i)]
      have e2 : ∑ i ∈ s.filter (fun i => ¬ p i0 < p i), (p i - p i0) * d i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_filter] at hi
        have : p i = p i0 := le_antisymm (not_lt.1 hi.2) (hmin i hi.1)
        rw [this, sub_self, zero_mul]
      rw [e2, add_zero]
    have h1 : 0 ≤ ∑ i ∈ s, d i := by
      have := h (p i0 - 1)
      rwa [Finset.filter_true_of_mem (fun i hi => by linarith [hmin i hi])] at this
    have h2 : 0 ≤ ∑ i ∈ s.filter (fun i => p i0 < p i), (p i - p i0) * d i := by
      refine ih _ (fun i => p i - p i0) d hs'card (fun i hi => ?_) (fun t => ?_)
      · have := (Finset.mem_filter.1 hi).2; show 0 ≤ p i - p i0; linarith
      · have hf : (s.filter (fun i => p i0 < p i)).filter (fun i => t < p i - p i0)
            = s.filter (fun i => max (t + p i0) (p i0) < p i) := by
          ext i
          simp only [Finset.mem_filter, max_lt_iff]
          constructor
          · rintro ⟨⟨hi, h1⟩, h2⟩; exact ⟨hi, by linarith, h1⟩
          · rintro ⟨hi, h1, h2⟩; exact ⟨⟨hi, h2⟩, by linarith⟩
        show 0 ≤ ∑ i ∈ (s.filter (fun i => p i0 < p i)).filter (fun i => t < p i - p i0), d i
        rw [hf]; exact h _
    rw [hsplit]; exact add_nonneg (mul_nonneg hm0 h1) h2

lemma abel_threshold' {ι : Type*} [DecidableEq ι] (s : Finset ι) (p a b : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (h : ∀ t : ℝ, ∑ i ∈ s.filter (fun i => t < p i), b i ≤ ∑ i ∈ s.filter (fun i => t < p i), a i) :
    ∑ i ∈ s, p i * b i ≤ ∑ i ∈ s, p i * a i := by
  have := abel_threshold s.card s p (fun i => a i - b i) le_rfl hp (fun t => by
    simp only [Finset.sum_sub_distrib]; linarith [h t])
  simp only [mul_sub, Finset.sum_sub_distrib] at this
  linarith

lemma spm_zero {n : ℕ} (Feas : Finset (Fin n) → Prop) (p : Fin n → ℝ) (active : Finset (Fin n))
    (σ : Fin n ≃ Fin n) (v : Fin n → ℝ) : spmServedBefore Feas p active σ v 0 = ∅ := by
  simp [spmServedBefore]

lemma spm_succ {n : ℕ} (Feas : Finset (Fin n) → Prop) (p : Fin n → ℝ) (active : Finset (Fin n))
    (σ : Fin n ≃ Fin n) (v : Fin n → ℝ) (m : ℕ) (hm : m < n) :
    spmServedBefore Feas p active σ v (m + 1)
      = spmStep Feas p active v (spmServedBefore Feas p active σ v m) (σ ⟨m, hm⟩) := by
  unfold spmServedBefore
  rw [List.take_add_one, List.foldl_append]
  simp [hm]

lemma step_cases {n : ℕ} (Feas : Finset (Fin n) → Prop) (p : Fin n → ℝ) (active : Finset (Fin n))
    (v : Fin n → ℝ) (A : Finset (Fin n)) (x : Fin n) :
    (x ∈ active ∧ Feas (insert x A) ∧ p x ≤ v x ∧ spmStep Feas p active v A x = insert x A) ∨
    (¬ (x ∈ active ∧ Feas (insert x A) ∧ p x ≤ v x) ∧ spmStep Feas p active v A x = A) := by
  unfold spmStep
  by_cases h : x ∈ active ∧ Feas (insert x A) ∧ p x ≤ v x
  · left; exact ⟨h.1, h.2.1, h.2.2, if_pos h⟩
  · right; exact ⟨h, if_neg h⟩


lemma spm_congr {n : ℕ} (Feas : Finset (Fin n) → Prop) (p : Fin n → ℝ) (active : Finset (Fin n))
    (σ : Fin n ≃ Fin n) (v v' : Fin n → ℝ) (h : ∀ j, p j ≤ v j ↔ p j ≤ v' j) (m : ℕ) :
    spmServedBefore Feas p active σ v m = spmServedBefore Feas p active σ v' m := by
  have e : spmStep Feas p active v = spmStep Feas p active v' := by
    funext A i
    unfold spmStep
    have hi := h i
    by_cases h1 : i ∈ active ∧ Feas (insert i A) ∧ p i ≤ v i
    · rw [if_pos h1, if_pos ⟨h1.1, h1.2.1, hi.1 h1.2.2⟩]
    · rw [if_neg h1, if_neg (fun h2 => h1 ⟨h2.1, h2.2.1, hi.2 h2.2.2⟩)]
  simp only [spmServedBefore, e]

lemma spm_meas {n : ℕ} (Feas : Finset (Fin n) → Prop) (p : Fin n → ℝ) (active : Finset (Fin n))
    (σ : Fin n ≃ Fin n) (m : ℕ) (j : Fin n) :
    MeasurableSet {v : Fin n → ℝ | j ∈ spmServedBefore Feas p active σ v m} := by
  classical
  let b : (Fin n → ℝ) → (Fin n → Bool) := fun v i => decide (p i ≤ v i)
  let w : (Fin n → Bool) → (Fin n → ℝ) := fun β i => if β i then p i else p i - 1
  have hb : Measurable b := by
    refine measurable_pi_lambda _ fun i => ?_
    refine measurable_to_countable' fun x => ?_
    cases x
    · have e : (fun v : Fin n → ℝ => decide (p i ≤ v i)) ⁻¹' {false} = {v | v i < p i} := by
        ext v; simp
      rw [e]; exact measurableSet_lt (measurable_pi_apply i) measurable_const
    · have e : (fun v : Fin n → ℝ => decide (p i ≤ v i)) ⁻¹' {true} = {v | p i ≤ v i} := by
        ext v; simp
      rw [e]; exact measurableSet_le measurable_const (measurable_pi_apply i)
  have hwb : ∀ v, ∀ i, p i ≤ v i ↔ p i ≤ w (b v) i := by
    intro v i
    by_cases h : p i ≤ v i <;> simp [w, b, h] <;> linarith
  have e : {v : Fin n → ℝ | j ∈ spmServedBefore Feas p active σ v m}
      = b ⁻¹' {β | j ∈ spmServedBefore Feas p active σ (w β) m} := by
    ext v
    simp only [mem_setOf_eq, mem_preimage]
    rw [spm_congr Feas p active σ v (w (b v)) (hwb v)]
  rw [e]
  exact hb (MeasurableSet.of_discrete)

section Mat
variable {n : ℕ} (Feas : Finset (Fin n) → Prop) (p : Fin n → ℝ) (active : Finset (Fin n))
  (σ : Fin n ≃ Fin n)

lemma spm_basic (hF0 : Feas ∅) (v : Fin n → ℝ) : ∀ m : ℕ, m ≤ n →
    (∀ j ∈ spmServedBefore Feas p active σ v m, j ∈ active ∧ (σ.symm j).val < m)
    ∧ Feas (spmServedBefore Feas p active σ v m) := by
  intro m
  induction m with
  | zero => intro _; rw [spm_zero]; exact ⟨by simp, hF0⟩
  | succ m ih =>
    intro hm
    have hm' : m < n := hm
    obtain ⟨h1, h2⟩ := ih hm'.le
    rw [spm_succ _ _ _ _ _ m hm']
    rcases step_cases Feas p active v (spmServedBefore Feas p active σ v m) (σ ⟨m, hm'⟩)
      with ⟨ha, hf, _, he⟩ | ⟨_, he⟩
    · rw [he]
      refine ⟨fun j hj => ?_, hf⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact ⟨ha, by simp⟩
      · exact ⟨(h1 j hj).1, by have := (h1 j hj).2; omega⟩
    · rw [he]
      exact ⟨fun j hj => ⟨(h1 j hj).1, by have := (h1 j hj).2; omega⟩, h2⟩

lemma spm_mem (v : Fin n → ℝ) (j : Fin n) : ∀ m : ℕ, m ≤ n →
    (j ∈ spmServedBefore Feas p active σ v m ↔
      ((σ.symm j).val < m ∧ j ∈ active ∧
        Feas (insert j (spmServedBefore Feas p active σ v (σ.symm j).val)) ∧ p j ≤ v j)) := by
  intro m
  induction m with
  | zero => intro _; simp [spm_zero]
  | succ m ih =>
    intro hm
    have hm' : m < n := hm
    have ih := ih hm'.le
    rw [spm_succ _ _ _ _ _ m hm']
    by_cases hjx : j = σ ⟨m, hm'⟩
    · have hidx : (σ.symm j).val = m := by rw [hjx]; simp
      have hjS : j ∉ spmServedBefore Feas p active σ v m := by
        intro h; have := (ih.1 h).1; omega
      rw [hidx]
      rcases step_cases Feas p active v (spmServedBefore Feas p active σ v m) (σ ⟨m, hm'⟩)
        with ⟨ha, hf, hpv, he⟩ | ⟨hno, he⟩
      · rw [he]
        constructor
        · intro _
          rw [hjx]
          exact ⟨by omega, ha, hf, hpv⟩
        · intro _
          rw [hjx]; exact Finset.mem_insert_self _ _
      · rw [he]
        constructor
        · intro h; exact absurd h hjS
        · rintro ⟨_, ha, hf, hpv⟩
          rw [hjx] at ha hf hpv
          exact absurd ⟨ha, hf, hpv⟩ hno
    · have hidx : (σ.symm j).val ≠ m := by
        intro h
        apply hjx
        have : σ.symm j = ⟨m, hm'⟩ := Fin.ext h
        rw [← this, Equiv.apply_symm_apply]
      have hmem : j ∈ spmStep Feas p active v (spmServedBefore Feas p active σ v m) (σ ⟨m, hm'⟩)
          ↔ j ∈ spmServedBefore Feas p active σ v m := by
        rcases step_cases Feas p active v (spmServedBefore Feas p active σ v m) (σ ⟨m, hm'⟩)
          with ⟨_, _, _, he⟩ | ⟨_, he⟩
        · rw [he, Finset.mem_insert]
          constructor
          · rintro (h | h)
            · exact absurd h hjx
            · exact h
          · exact fun h => Or.inr h
        · rw [he]
      rw [hmem, ih]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

lemma spm_congr_lt (v v' : Fin n → ℝ) : ∀ m : ℕ, m ≤ n →
    (∀ k : Fin n, k.val < m → (p (σ k) ≤ v (σ k) ↔ p (σ k) ≤ v' (σ k))) →
    spmServedBefore Feas p active σ v m = spmServedBefore Feas p active σ v' m := by
  intro m
  induction m with
  | zero => intro _ _; rw [spm_zero, spm_zero]
  | succ m ih =>
    intro hm h
    have hm' : m < n := hm
    rw [spm_succ _ _ _ _ _ m hm', spm_succ _ _ _ _ _ m hm', ih hm'.le (fun k hk => h k (by omega))]
    have hx := h ⟨m, hm'⟩ (by simp)
    unfold spmStep
    by_cases h1 : σ ⟨m, hm'⟩ ∈ active ∧
        Feas (insert (σ ⟨m, hm'⟩) (spmServedBefore Feas p active σ v' m)) ∧
        p (σ ⟨m, hm'⟩) ≤ v (σ ⟨m, hm'⟩)
    · rw [if_pos h1, if_pos ⟨h1.1, h1.2.1, hx.1 h1.2.2⟩]
    · rw [if_neg h1, if_neg (fun h2 => h1 ⟨h2.1, h2.2.1, hx.2 h2.2.2⟩)]

lemma spm_update (v : Fin n → ℝ) (j : Fin n) (w : ℝ) :
    spmServedBefore Feas p active σ (Function.update v j w) (σ.symm j).val
      = spmServedBefore Feas p active σ v (σ.symm j).val := by
  refine spm_congr_lt Feas p active σ _ _ _ (σ.symm j).isLt.le (fun k hk => ?_)
  have hne : σ k ≠ j := by
    intro h; rw [← h, Equiv.symm_apply_apply] at hk; exact lt_irrefl _ hk
  rw [Function.update_of_ne hne]

lemma spm_meas_gen (P : Finset (Fin n) → Prop) (m : ℕ) :
    MeasurableSet {v : Fin n → ℝ | P (spmServedBefore Feas p active σ v m)} := by
  classical
  let b : (Fin n → ℝ) → (Fin n → Bool) := fun v i => decide (p i ≤ v i)
  let w : (Fin n → Bool) → (Fin n → ℝ) := fun β i => if β i then p i else p i - 1
  have hb : Measurable b := by
    refine measurable_pi_lambda _ fun i => ?_
    refine measurable_to_countable' fun x => ?_
    cases x
    · have e : (fun v : Fin n → ℝ => decide (p i ≤ v i)) ⁻¹' {false} = {v | v i < p i} := by
        ext v; simp
      rw [e]; exact measurableSet_lt (measurable_pi_apply i) measurable_const
    · have e : (fun v : Fin n → ℝ => decide (p i ≤ v i)) ⁻¹' {true} = {v | p i ≤ v i} := by
        ext v; simp
      rw [e]; exact measurableSet_le measurable_const (measurable_pi_apply i)
  have hwb : ∀ v, ∀ i, p i ≤ v i ↔ p i ≤ w (b v) i := by
    intro v i
    by_cases h : p i ≤ v i <;> simp [w, b, h] <;> linarith
  have e : {v : Fin n → ℝ | P (spmServedBefore Feas p active σ v m)}
      = b ⁻¹' {β | P (spmServedBefore Feas p active σ (w β) m)} := by
    ext v
    simp only [mem_setOf_eq, mem_preimage]
    rw [spm_congr Feas p active σ v (w (b v)) (hwb v)]
  rw [e]
  exact hb (MeasurableSet.of_discrete)

end Mat


end Round5ScoutLost
open Round5ScoutLost
private theorem lost_revenue_bound_aux {n : ℕ} (Feas : Finset (Fin n) → Prop)
    (hmat : IsMatroid Feas) (p q : Fin n → ℝ) (active : Finset (Fin n)) (σ : Fin n ≃ Fin n)
    (hσ : IsDecreasingOrder p active σ) (hp0 : ∀ i ∈ active, 0 ≤ p i) (hq0 : ∀ i, 0 ≤ q i)
    (hrank : ∀ T : Finset (Fin n), ∑ i ∈ T, q i ≤ (rank Feas T : ℝ)) (v : Fin n → ℝ) :
    ∑ t ∈ Finset.univ.filter (fun t => σ t ∈ active ∧ ¬ spmOffered Feas p active σ v t),
        p (σ t) * q (σ t)
      ≤ ∑ i ∈ spmServedBefore Feas p active σ v n, p i := by
  classical
  let S := spmServedBefore Feas p active σ v n
  have hSa : S ⊆ active := by
    intro j hj
    exact ((Round5ScoutLost.spm_mem Feas p active σ v j n le_rfl).1 hj).2.1
  by_cases hF0 : Feas ∅
  · have hthr (t : ℝ) :
        ∑ j ∈ active.filter (fun j => t < p j),
          (if ¬ spmOffered Feas p active σ v (σ.symm j) then q j else 0)
        ≤ ∑ j ∈ active.filter (fun j => t < p j), (if j ∈ S then (1 : ℝ) else 0) := by
      let T := active.filter (fun j => t < p j)
      let B := T.filter (fun j => ¬ spmOffered Feas p active σ v (σ.symm j))
      let G := S ∩ T
      have hGf : Feas G :=
        hmat.1 _ _ (spm_basic Feas p active σ hF0 v n le_rfl).2 Finset.inter_subset_left
      have hBb : ∀ j ∈ B, ¬ Feas (insert j G) := by
        intro j hjB hfe
        have hjB' := Finset.mem_filter.1 hjB
        have hjT := Finset.mem_filter.1 hjB'.1
        apply hjB'.2
        simp only [spmOffered, Equiv.apply_symm_apply]
        refine ⟨hjT.1, hmat.1 _ _ hfe (Finset.insert_subset_insert j ?_)⟩
        intro k hk
        have hk' := (Round5ScoutLost.spm_mem Feas p active σ v k _ (σ.symm j).isLt.le).1 hk
        have hkn : k ∈ S :=
          (Round5ScoutLost.spm_mem Feas p active σ v k n le_rfl).2 ⟨(σ.symm k).isLt, hk'.2⟩
        have hle : p j ≤ p k := by
          have := hσ (σ.symm k) (σ.symm j) (Fin.le_iff_val_le_val.2 hk'.1.le)
            (by rw [Equiv.apply_symm_apply]; exact hk'.2.1)
            (by rw [Equiv.apply_symm_apply]; exact hjT.1)
          rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
        exact Finset.mem_inter.2 ⟨hkn, Finset.mem_filter.2 ⟨hk'.2.1, by linarith [hjT.2]⟩⟩
      have hr : rank Feas B ≤ G.card := by
        unfold rank
        apply Finset.sup_le
        intro A hA
        obtain ⟨hAB, hAf⟩ := Finset.mem_filter.1 hA
        have hAB' := Finset.mem_powerset.1 hAB
        by_contra h
        obtain ⟨e, he, hfe⟩ := hmat.2 A G hAf hGf (lt_of_not_ge h)
        exact hBb e (hAB' (Finset.mem_sdiff.1 he).1) hfe
      have hbound : ∑ j ∈ B, q j ≤ (G.card : ℝ) :=
        (hrank B).trans (Nat.cast_le.2 hr)
      have heL : ∑ j ∈ T, (if ¬ spmOffered Feas p active σ v (σ.symm j) then q j else 0) =
          ∑ j ∈ B, q j := (Finset.sum_filter _ _).symm
      have heR : ∑ j ∈ T, (if j ∈ S then (1 : ℝ) else 0) = (G.card : ℝ) := by
        rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
        simp only [G, Finset.inter_comm]
      change _ ≤ _ at hbound
      change ∑ j ∈ T, _ ≤ ∑ j ∈ T, _
      rw [heL, heR]
      exact hbound
    have habel := abel_threshold' active p
      (fun j => if j ∈ S then (1 : ℝ) else 0)
      (fun j => if ¬ spmOffered Feas p active σ v (σ.symm j) then q j else 0) hp0 hthr
    have heR : ∑ j ∈ active, p j * (if j ∈ S then (1 : ℝ) else 0) = ∑ j ∈ S, p j := by
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hSa]
    rw [heR] at habel
    have heL : ∑ t ∈ Finset.univ.filter (fun t => σ t ∈ active ∧ ¬ spmOffered Feas p active σ v t),
        p (σ t) * q (σ t) =
        ∑ j ∈ active, p j * (if ¬ spmOffered Feas p active σ v (σ.symm j) then q j else 0) := by
      rw [Finset.sum_filter]
      calc
        (∑ t : Fin n, if σ t ∈ active ∧ ¬ spmOffered Feas p active σ v t
            then p (σ t) * q (σ t) else 0) =
            ∑ t : Fin n, if σ t ∈ active then
              p (σ t) * (if ¬ spmOffered Feas p active σ v t then q (σ t) else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro t _
          by_cases ha : σ t ∈ active <;>
            by_cases hb : ¬ spmOffered Feas p active σ v t <;> simp [ha, hb]
        _ = ∑ j : Fin n, if j ∈ active then
              p j * (if ¬ spmOffered Feas p active σ v (σ.symm j) then q j else 0) else 0 := by
          simpa only [Equiv.symm_apply_apply] using
            Equiv.sum_comp σ (fun j => if j ∈ active then
              p j * (if ¬ spmOffered Feas p active σ v (σ.symm j) then q j else 0) else 0)
        _ = _ := by rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [heL]
    exact habel
  · have hnone (A : Finset (Fin n)) : ¬ Feas A :=
      fun hA => hF0 (hmat.1 A ∅ hA (Finset.empty_subset A))
    have hzero : ∀ j, q j = 0 := by
      intro j
      have h := hrank {j}
      simp [rank, hnone] at h
      exact le_antisymm h (hq0 j)
    simp only [hzero, mul_zero, Finset.sum_const_zero]
    exact Finset.sum_nonneg (fun j hj => hp0 j (hSa hj))

theorem solution {n : ℕ} (Feas : Finset (Fin n) → Prop)
    (hmat : IsMatroid Feas) (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (p : Fin n → ℝ) (active : Finset (Fin n)) (σ : Fin n ≃ Fin n)
    (hσ : IsDecreasingOrder p active σ) (hp0 : ∀ i ∈ active, 0 ≤ p i)
    (hrank : ∀ T : Finset (Fin n),
      ∑ i ∈ T ∩ active, (μ i (Set.Ici (p i))).toReal ≤ (rank Feas T : ℝ)) :
    ∑ i ∈ active, p i * (μ i (Set.Ici (p i))).toReal ≤
      2 * spmRevenue Feas μ p active σ := by
  classical
  let q : Fin n → ℝ := fun i => (μ i (Set.Ici (p i))).toReal
  let O : Fin n → Set (Fin n → ℝ) := fun t => {v | spmOffered Feas p active σ v t}
  let B : Fin n → Set (Fin n → ℝ) := fun t => {v | σ t ∈ active ∧ ¬ spmOffered Feas p active σ v t}
  let K : Fin n → ℝ := fun t => p (σ t) * q (σ t)
  let A : (Fin n → ℝ) → ℝ := fun v => ∑ t : Fin n, (O t).indicator (fun _ => K t) v
  let L : (Fin n → ℝ) → ℝ := fun v => ∑ t : Fin n, (B t).indicator (fun _ => K t) v
  let S : (Fin n → ℝ) → ℝ := fun v => ∑ i ∈ spmServedBefore Feas p active σ v n, p i
  have hOm (t : Fin n) : MeasurableSet (O t) :=
    Round5ScoutFormula.spm_meas_gen Feas p active σ
      (fun X => σ t ∈ active ∧ Feas (insert (σ t) X)) t.val
  have hBm (t : Fin n) : MeasurableSet (B t) := by
    by_cases ht : σ t ∈ active
    · simpa only [B, ht, true_and, O, Set.compl_setOf] using (hOm t).compl
    · simp only [B, ht, false_and, Set.setOf_false, MeasurableSet.empty]
  have hAi (t : Fin n) : Integrable ((O t).indicator (fun _ => K t)) (Measure.pi μ) :=
    (integrable_const (K t)).indicator (hOm t)
  have hLi (t : Fin n) : Integrable ((B t).indicator (fun _ => K t)) (Measure.pi μ) :=
    (integrable_const (K t)).indicator (hBm t)
  have hAint : Integrable A (Measure.pi μ) := integrable_finset_sum _ (fun t _ => hAi t)
  have hLint : Integrable L (Measure.pi μ) := integrable_finset_sum _ (fun t _ => hLi t)
  have hSrep : S = fun v => ∑ i : Fin n,
      {v | i ∈ spmServedBefore Feas p active σ v n}.indicator (fun _ => p i) v := by
    funext v
    simp only [S, Set.indicator, Set.mem_setOf_eq, Finset.sum_ite_mem, Finset.univ_inter]
  have hSint : Integrable S (Measure.pi μ) := by
    rw [hSrep]
    exact integrable_finset_sum _ (fun i _ => (integrable_const (p i)).indicator
      (Round5ScoutFormula.spm_meas Feas p active σ n i))
  have hAeval : (∫ v, A v ∂(Measure.pi μ)) = spmRevenue Feas μ p active σ := by
    rw [spm_revenue_formula_aux]
    change (∫ v, ∑ t : Fin n, (O t).indicator (fun _ => K t) v ∂(Measure.pi μ)) = _
    rw [integral_finset_sum _ (fun t _ => hAi t)]
    apply Finset.sum_congr rfl
    intro t _
    rw [integral_indicator_const _ (hOm t), measureReal_def, smul_eq_mul]
    dsimp [O, K, q]
    ring
  have hpoint (v : Fin n → ℝ) : L v ≤ S v := by
    have h := lost_revenue_bound_aux Feas hmat p
      (fun j => if j ∈ active then q j else 0) active σ hσ hp0
      (fun j => by split_ifs; exact ENNReal.toReal_nonneg; exact le_rfl) (by
        intro T
        simpa only [Finset.sum_ite_mem] using hrank T) v
    have hrewrite : L v =
        ∑ t ∈ Finset.univ.filter (fun t => σ t ∈ active ∧ ¬ spmOffered Feas p active σ v t),
          p (σ t) * (if σ t ∈ active then q (σ t) else 0) := by
      simp only [L, B, Set.indicator, Set.mem_setOf_eq, K, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ha : σ t ∈ active <;>
        by_cases ho : spmOffered Feas p active σ v t <;> simp [ha, ho]
    rw [hrewrite]
    exact h
  have hloss : (∫ v, L v ∂(Measure.pi μ)) ≤ spmRevenue Feas μ p active σ :=
    integral_mono hLint hSint hpoint
  have hsum (v : Fin n → ℝ) : A v + L v = ∑ i ∈ active, p i * q i := by
    change (∑ t : Fin n, (O t).indicator (fun _ => K t) v) +
      (∑ t : Fin n, (B t).indicator (fun _ => K t) v) = _
    rw [← Finset.sum_add_distrib]
    calc
      (∑ t : Fin n, ((O t).indicator (fun _ => K t) v + (B t).indicator (fun _ => K t) v)) =
          ∑ t : Fin n, if σ t ∈ active then K t else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases ho : spmOffered Feas p active σ v t
        · have ha : σ t ∈ active := ho.1
          simp [O, B, Set.indicator, ho, ha]
        · by_cases ha : σ t ∈ active <;> simp [O, B, Set.indicator, ho, ha]
      _ = ∑ i : Fin n, if i ∈ active then p i * q i else 0 :=
        Equiv.sum_comp σ (fun i => if i ∈ active then p i * q i else 0)
      _ = _ := by rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hidentity : spmRevenue Feas μ p active σ + (∫ v, L v ∂(Measure.pi μ)) =
      ∑ i ∈ active, p i * q i := by
    rw [← hAeval, ← integral_add hAint hLint]
    simp_rw [hsum]
    simp
  change ∑ i ∈ active, p i * q i ≤ _
  linarith
