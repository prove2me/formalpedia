-- Prove2me | solution 1 for GIGnBounds.Tail.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:54:02.085474+00:00
-- url     : https://prove2.me/submissions/d8c5778a-84c5-4658-b146-44044978374d

import Mathlib
import Definitions.hex_d9.hex_7d.Def_GIGnBounds_Tail_Setting
import Theorems.hex_27.hex_c1.Thm_GIGnBounds_Tail_lemma_18
import Theorems.hex_c6.hex_32.Thm_GIGnBounds_Tail_pooled_increment_stationary

open MeasureTheory ProbabilityTheory

namespace GIGnBounds.Tail
namespace L12Aux


lemma measurable_natCard {Ω : Type*} [MeasurableSpace Ω] (p : ℕ → Ω → Prop)
    (hp : ∀ k, MeasurableSet {ω | p k ω}) : Measurable (fun ω => Nat.card {k // p k ω}) := by
  classical
  apply measurable_to_countable'
  intro m
  -- infinite part
  set Inf := {ω | ∀ N : ℕ, ∃ k, N ≤ k ∧ p k ω} with hInf
  have hInfm : MeasurableSet Inf := by
    have : Inf = ⋂ N : ℕ, ⋃ k : ℕ, ⋃ (_ : N ≤ k), {ω | p k ω} := by
      ext ω; simp [hInf]
    rw [this]
    exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun k =>
      MeasurableSet.iUnion fun _ => hp k
  -- finite part: exists a finset equal to the set
  set Fin' := ⋃ F : Finset ℕ, ⋃ (_ : F.card = m), {ω | ∀ k, p k ω ↔ k ∈ F} with hFin'
  have hFinm : MeasurableSet Fin' := by
    refine MeasurableSet.iUnion fun F => MeasurableSet.iUnion fun _ => ?_
    have : {ω | ∀ k, p k ω ↔ k ∈ F} = ⋂ k : ℕ, (if k ∈ F then {ω | p k ω} else {ω | p k ω}ᶜ) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine forall_congr' fun k => ?_
      split_ifs with h <;> simp [h]
    rw [this]
    exact MeasurableSet.iInter fun k => by split_ifs <;> [exact hp k; exact (hp k).compl]
  have key : (fun ω => Nat.card {k // p k ω}) ⁻¹' {m} =
      Fin' ∪ (if m = 0 then Inf else ∅) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union]
    by_cases hfin : {k | p k ω}.Finite
    · have hnotInf : ω ∉ Inf := by
        intro h
        obtain ⟨N, hN⟩ := hfin.bddAbove
        obtain ⟨k, hk1, hk2⟩ := h (N + 1)
        have := hN hk2; omega
      have hc : Nat.card {k // p k ω} = hfin.toFinset.card := by
        rw [← Set.ncard_eq_toFinset_card _ hfin]; rfl
      rw [hc]
      constructor
      · intro h
        left
        simp only [hFin', Set.mem_iUnion, Set.mem_ofPred_eq]
        exact ⟨hfin.toFinset, h, fun k => by simp⟩
      · rintro (h | h)
        · simp only [hFin', Set.mem_iUnion, Set.mem_ofPred_eq] at h
          obtain ⟨F, hF, hFk⟩ := h
          have : hfin.toFinset = F := by ext k; simp [hFk k]
          rw [this, hF]
        · split_ifs at h with hm
          · exact absurd h hnotInf
          · exact absurd h (Set.notMem_empty _)
    · have hInfω : ω ∈ Inf := by
        intro N
        by_contra hcon
        push Not at hcon
        apply hfin
        exact (Set.finite_lt_nat N).subset (fun k hk => by
          show k < N
          by_contra h; exact hcon k (not_lt.mp h) hk)
      have hc : Nat.card {k // p k ω} = 0 := by
        have : Infinite {k // p k ω} := Set.infinite_coe_iff.mpr hfin
        exact Nat.card_eq_zero_of_infinite
      rw [hc]
      have hnotFin : ω ∉ Fin' := by
        simp only [hFin', Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
        intro F _ hF
        apply hfin
        exact F.finite_toSet.subset (fun k hk => (hF k).mp hk)
      constructor
      · intro h; right; rw [if_pos h.symm]; exact hInfω
      · rintro (h | h)
        · exact absurd h hnotFin
        · split_ifs at h with hm
          · exact hm.symm
          · exact absurd h (Set.notMem_empty _)
  rw [key]
  exact hFinm.union (by split_ifs <;> [exact hInfm; exact MeasurableSet.empty])

lemma measurable_eqCount {Ω : Type*} [MeasurableSpace Ω] (R : Ω → ℝ) (X : ℕ → Ω → ℝ)
    (hR : Measurable R) (hX : ∀ j, Measurable (X j)) (t : ℝ) :
    Measurable (fun ω => GIGnBounds.Tail.eqCount (R ω) (fun j => X j ω) t) := by
  unfold GIGnBounds.Tail.eqCount
  apply measurable_natCard (fun k ω => R ω + ∑ j ∈ Finset.range k, X j ω ≤ t)
  intro k
  exact measurableSet_le (hR.add (Finset.measurable_sum _ fun j _ => hX j)) measurable_const



/-- `N_{e,i}(0) = 0` almost surely: the first renewal interval is positive and the later ones are
nonnegative almost surely. -/
lemma Ne_zero_ae {n : ℕ} {μS : Measure ℝ} [IsProbabilityMeasure μS] (hS : IsTimeLaw μS)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : ServiceFamily Ω P n μS) : ∀ᵐ ω ∂P, ∀ i, F.Ne i ω 0 = 0 := by
  have h1 : ∀ i, ∀ᵐ ω ∂P, 0 < F.srv i none ω := by
    intro i
    rw [ae_iff]
    have hm := F.measurable_srv i none
    have : {ω | ¬ 0 < F.srv i none ω} = F.srv i none ⁻¹' Set.Iic 0 := by
      ext ω; simp
    rw [this, ← Measure.map_apply hm measurableSet_Iic, F.law_srv_none i]
    unfold eqLaw
    rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have : Set.Iic (0:ℝ) ∩ Set.Ioi 0 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_empty_iff_false,
        iff_false, not_and, not_lt]; intro h; exact h
    rw [this, Measure.restrict_empty, lintegral_zero_measure]
  have h2 : ∀ i j, ∀ᵐ ω ∂P, 0 ≤ F.srv i (some j) ω := by
    intro i j
    rw [ae_iff]
    have hm := F.measurable_srv i (some j)
    have : {ω | ¬ 0 ≤ F.srv i (some j) ω} = F.srv i (some j) ⁻¹' Set.Iio 0 := by
      ext ω; simp
    rw [this, ← Measure.map_apply hm measurableSet_Iio, F.law_srv_some i j]
    exact hS.nonneg
  have h1' : ∀ᵐ ω ∂P, ∀ i, 0 < F.srv i none ω := ae_all_iff.mpr h1
  have h2' : ∀ᵐ ω ∂P, ∀ i j, 0 ≤ F.srv i (some j) ω := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact h2 i
  filter_upwards [h1', h2'] with ω hω1 hω2 i
  unfold ServiceFamily.Ne eqCount
  rw [Nat.card_eq_zero]
  left
  constructor
  rintro ⟨k, hk⟩
  have : 0 ≤ ∑ j ∈ Finset.range k, F.srv i (some j) ω :=
    Finset.sum_nonneg (fun j _ => hω2 i j)
  have := hω1 i
  linarith


lemma measurable_Ne {n : ℕ} {μS : Measure ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (F : ServiceFamily Ω P n μS) (i : Fin n) (t : ℝ) :
    Measurable (fun ω => (F.Ne i ω t : ℝ)) := by
  have := measurable_eqCount (F.srv i none) (fun j => F.srv i (some j))
    (F.measurable_srv i none) (fun j => F.measurable_srv i (some j)) t
  exact (measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp this

lemma markov_rpow {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (Z : Ω → ℝ) (hZ : Measurable Z) (r y B : ℝ) (hr : 0 < r) (hy : 0 < y) (hB0 : 0 ≤ B)
    (hB : ∫⁻ ω, ENNReal.ofReal (|Z ω| ^ r) ∂P ≤ ENNReal.ofReal B) :
    P.real {ω | y ≤ |Z ω|} ≤ B * y ^ (-r) := by
  have hm : AEMeasurable (fun ω => ENNReal.ofReal (|Z ω| ^ r)) P := by
    apply Measurable.aemeasurable
    exact ENNReal.measurable_ofReal.comp ((hZ.abs).pow_const r)
  have h1 := mul_meas_ge_le_lintegral₀ hm (ENNReal.ofReal (y ^ r))
  have hsub : {ω | y ≤ |Z ω|} ⊆ {ω | ENNReal.ofReal (y ^ r) ≤ ENNReal.ofReal (|Z ω| ^ r)} := by
    intro ω hω
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hy.le hω hr.le)
  have h2 : ENNReal.ofReal (y ^ r) * P {ω | y ≤ |Z ω|} ≤ ENNReal.ofReal B :=
    (mul_le_mul_right (measure_mono hsub) _).trans (h1.trans hB)
  have hyr : 0 < y ^ r := by positivity
  rw [measureReal_def]
  have hfin : P {ω | y ≤ |Z ω|} ≠ ⊤ := measure_ne_top _ _
  have h3 : ENNReal.ofReal (y ^ r) * P {ω | y ≤ |Z ω|} = ENNReal.ofReal (y ^ r * (P {ω | y ≤ |Z ω|}).toReal) := by
    rw [ENNReal.ofReal_mul hyr.le, ENNReal.ofReal_toReal hfin]
  rw [h3, ENNReal.ofReal_le_ofReal_iff hB0] at h2
  rw [Real.rpow_neg hy.le, ← div_eq_mul_inv, le_div_iff₀ hyr]
  linarith

lemma telescope (f : ℕ → ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j + 1) :
    ∑ l ∈ Finset.Icc i j, (f l - f (l - 1)) = f j - f (i - 1) := by
  induction j with
  | zero =>
    have : i = 1 := by omega
    subst this; simp
  | succ j ih =>
    rcases Nat.lt_or_ge (j + 1) i with h | h
    · have : i = j + 2 := by omega
      subst this
      rw [Finset.Icc_eq_empty (by omega)]; simp
    · rw [Finset.sum_Icc_succ_top h, ih (by omega)]
      simp

end L12Aux
end GIGnBounds.Tail

open GIGnBounds.Tail GIGnBounds.Tail.L12Aux

theorem solution (n : ℕ) (hn : 1 ≤ n) (μS : Measure ℝ) [IsProbabilityMeasure μS]
    (hS : IsTimeLaw μS) (hS1 : mean μS = 1)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ServiceFamily Ω P n μS) (C₁ r₁ s : ℝ) (hC₁ : 0 < C₁) (hs : 1 < s) (hr₁s : s ≤ r₁)
    (hi : ∀ t : ℝ, 1 ≤ t →
      ∫⁻ ω, ENNReal.ofReal (|∑ i, (F.Ne i ω t : ℝ) - n * t| ^ r₁) ∂P ≤
        ENNReal.ofReal (C₁ * (n : ℝ) ^ (r₁ / 2) * t ^ s))
    (k : ℕ) (x : ℝ) (hx : 0 < x) :
    P.real {ω | ∃ j ∈ Finset.Icc 1 k, x ≤ |(n : ℝ) * j - ∑ i, (F.Ne i ω j : ℝ)|} ≤
      9 / 4 * 2 ^ s * (2 * (r₁ + 1) / (s - 1)) ^ (r₁ + 1) * C₁ * (n : ℝ) ^ (r₁ / 2) *
        (k : ℝ) ^ s * x ^ (-r₁) := by
  set D := C₁ * (n : ℝ) ^ (r₁ / 2) with hD
  have hD0 : 0 < D := by positivity
  set C := D ^ s⁻¹ with hC
  have hC0 : 0 < C := by positivity
  have hCs : C ^ s = D := Real.rpow_inv_rpow hD0.le (by linarith)
  set M : ℕ → Ω → ℝ := fun l ω => ∑ i, (F.Ne i ω l : ℝ) with hM
  set X : ℕ → Ω → ℝ := fun l ω => (n : ℝ) - (M l ω - M (l - 1) ω) with hX
  have hblock : ∀ ω (i j : ℕ), 1 ≤ i → i ≤ j →
      ∑ l ∈ Finset.Icc i j, X l ω = (n : ℝ) * ((j : ℝ) - i + 1) - (M j ω - M (i - 1) ω) := by
    intro ω i j hi hij
    have h1 : ∑ l ∈ Finset.Icc i j, X l ω =
        ∑ l ∈ Finset.Icc i j, (n : ℝ) - ∑ l ∈ Finset.Icc i j, (M l ω - M (l - 1) ω) := by
      rw [← Finset.sum_sub_distrib]
    rw [h1, telescope (fun l => M l ω) i j hi (by omega), Finset.sum_const, Nat.card_Icc,
      nsmul_eq_mul]
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hcond : ∀ y : ℝ, 0 < y → ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ k →
      P.real {ω | y ≤ |∑ l ∈ Finset.Icc i j, X l ω|} ≤ (C * ((j : ℝ) - i + 1)) ^ s * y ^ (-r₁) := by
    intro y hy i j hi1 hij _
    set τ : ℝ := (j : ℝ) - i + 1 with hτ
    have hτ1 : 1 ≤ τ := by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      linarith
    set a : ℝ := ((i - 1 : ℕ) : ℝ) with ha
    have ha0 : 0 ≤ a := Nat.cast_nonneg _
    have haτ : a + τ = (j : ℝ) := by
      rw [ha, hτ, Nat.cast_sub hi1]; push_cast; ring
    set Z : Ω → ℝ := fun ω => ∑ i', ((F.Ne i' ω (a + τ) : ℝ) - (F.Ne i' ω a : ℝ)) - n * τ with hZ
    have hZeq : ∀ ω, |∑ l ∈ Finset.Icc i j, X l ω| = |Z ω| := by
      intro ω
      rw [hblock ω i j hi1 hij, hZ]
      simp only [Finset.sum_sub_distrib, hM]
      rw [haτ, abs_sub_comm]
    simp only [hZeq]
    have hZm : Measurable Z := by
      simp only [hZ]
      exact (Finset.measurable_sum _ fun i' _ =>
        (measurable_Ne F i' _).sub (measurable_Ne F i' _)).sub measurable_const
    have hmom : ∫⁻ ω, ENNReal.ofReal (|Z ω| ^ r₁) ∂P ≤ ENNReal.ofReal (D * τ ^ s) := by
      have hg : Measurable (fun u : ℝ => ENNReal.ofReal (|u - n * τ| ^ r₁)) :=
        ENNReal.measurable_ofReal.comp ((measurable_id.sub measurable_const).abs.pow_const r₁)
      have := pooled_increment_stationary n μS hS Ω P F a τ ha0 (by linarith) _ hg
      simp only [hZ]
      rw [this]
      exact hi τ hτ1
    refine (markov_rpow P Z hZm r₁ y (D * τ ^ s) (by linarith) hy (by positivity) hmom).trans
      (le_of_eq ?_)
    rw [Real.mul_rpow hC0.le (by linarith), hCs]
  have hL18 := lemma_18 P k X s r₁ C hs hr₁s hC0 hcond x hx
  -- relate events
  have hsub : {ω | ∃ j ∈ Finset.Icc 1 k, x ≤ |(n : ℝ) * j - ∑ i, (F.Ne i ω j : ℝ)|} ⊆
      {ω | ∃ i ∈ Finset.Icc 1 k, x ≤ |∑ l ∈ Finset.Icc 1 i, X l ω|} ∪ {ω | ¬ ∀ i, F.Ne i ω 0 = 0} := by
    intro ω hω
    by_cases h0 : ∀ i, F.Ne i ω 0 = 0
    · left
      obtain ⟨j, hj, hxj⟩ := hω
      refine ⟨j, hj, ?_⟩
      rw [Finset.mem_Icc] at hj
      rw [hblock ω 1 j le_rfl hj.1]
      have : M (1 - 1) ω = 0 := by simp [hM, h0]
      rw [this]; simp only [hM]; push_cast
      convert hxj using 2; ring
    · right; exact h0
  have hnull : P {ω | ¬ ∀ i, F.Ne i ω 0 = 0} = 0 := by
    have := Ne_zero_ae hS F
    rw [ae_iff] at this; exact this
  calc P.real {ω | ∃ j ∈ Finset.Icc 1 k, x ≤ |(n : ℝ) * j - ∑ i, (F.Ne i ω j : ℝ)|}
      ≤ P.real {ω | ∃ i ∈ Finset.Icc 1 k, x ≤ |∑ l ∈ Finset.Icc 1 i, X l ω|} +
          P.real {ω | ¬ ∀ i, F.Ne i ω 0 = 0} :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    _ = P.real {ω | ∃ i ∈ Finset.Icc 1 k, x ≤ |∑ l ∈ Finset.Icc 1 i, X l ω|} := by
        rw [measureReal_def _ {ω | ¬ ∀ i, F.Ne i ω 0 = 0}, hnull]; simp
    _ ≤ _ := hL18
    _ = _ := by
        rw [Real.mul_rpow hC0.le (Nat.cast_nonneg _), hCs, hD]; ring
