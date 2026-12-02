-- Prove2me | solution 1 for GIGnBounds.Tail.maximal_mz
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:18:43.820736+00:00
-- url     : https://prove2.me/submissions/24d4bda9-83e4-4210-96ba-19c952adf677

import Mathlib
import Theorems.hex_4d.hex_4f.Thm_GIGnBounds_Tail_lemma_26

open MeasureTheory ProbabilityTheory Real

namespace GIGnBounds.Tail
namespace MaxAux

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

section
variable (X : ℕ → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
  (hid : ∀ i, P.map (X i) = P.map (X 0)) (hint : ∀ i, Integrable (X i) P)
  (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (r : ℝ) (hr : 2 ≤ r)
  (hmom : ∫⁻ ω, ENNReal.ofReal (|X 0 ω| ^ r) ∂P < ⊤)
include hXm hind hid hint hmean hr hmom

lemma sum_moment (s : Finset ℕ) :
    ∫⁻ ω, ENNReal.ofReal (|∑ j ∈ s, X j ω| ^ r) ∂P ≤
      ENNReal.ofReal ((43 / 10 * r ^ ((1 : ℝ) / 2)) ^ r * (s.card : ℝ) ^ (r / 2)) *
        ∫⁻ ω, ENNReal.ofReal (|X 0 ω| ^ r) ∂P := by
  have hmomj : ∀ j, ∫⁻ ω, ENNReal.ofReal (|X j ω| ^ r) ∂P =
      ∫⁻ ω, ENNReal.ofReal (|X 0 ω| ^ r) ∂P := by
    intro j
    rw [← lintegral_map (f := fun x : ℝ => ENNReal.ofReal (|x| ^ r)) (by fun_prop) (hXm j), hid j,
      lintegral_map (by fun_prop) (hXm 0)]
  rcases s.eq_empty_or_nonempty with hs | ⟨j0, hj0⟩
  · subst hs
    simp only [Finset.sum_empty, abs_zero]
    rw [zero_rpow (by linarith)]; simp
  · have h26 := lemma_26 (ι := s) P (fun i => X i.1) (fun i => hXm _)
      (hind.precomp Subtype.val_injective) ⟨j0, hj0⟩ (fun i => by rw [hid i.1, hid j0])
      (hint j0) (hmean j0) r hr (by rw [hmomj]; exact hmom)
    simp only [Fintype.card_coe] at h26
    rw [hmomj] at h26
    refine le_of_eq_of_le ?_ h26
    congr 1; funext ω
    rw [Finset.sum_coe_sort s (fun j => X j ω)]

lemma markov_sum (s : Finset ℕ) (x : ℝ) (hx : 0 < x) :
    P {ω | x ≤ |∑ j ∈ s, X j ω|} ≤
      ENNReal.ofReal ((43 / 10 * r ^ ((1 : ℝ) / 2)) ^ r * (s.card : ℝ) ^ (r / 2)) *
        (∫⁻ ω, ENNReal.ofReal (|X 0 ω| ^ r) ∂P) / ENNReal.ofReal (x ^ r) := by
  have hr0 : 0 < r := by linarith
  have hxr : 0 < x ^ r := rpow_pos_of_pos hx r
  refine le_trans ?_ ((meas_ge_le_lintegral_div (f := fun ω => ENNReal.ofReal (|∑ j ∈ s, X j ω| ^ r))
    (by fun_prop) (by simpa using hxr) ENNReal.ofReal_ne_top).trans
    (ENNReal.div_le_div_right (sum_moment X hXm hind hid hint hmean r hr hmom s) _))
  apply measure_mono
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact ENNReal.ofReal_le_ofReal (rpow_le_rpow hx.le hω hr0.le)

end

section ott
variable (X : ℕ → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
include hXm hind

lemma ottaviani (n : ℕ) (x : ℝ) (hx : 0 < x)
    (hhalf : ∀ k ≤ n, P {ω | x ≤ |∑ j ∈ Finset.Ico k n, X j ω|} ≤ 2⁻¹) :
    P {ω | 2 * x ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => |∑ j ∈ Finset.range k, X j ω|)} ≤
      2 * P {ω | x ≤ |∑ j ∈ Finset.range n, X j ω|} := by
  classical
  set D : ℕ → Ω → ℝ := fun k ω => ∑ j ∈ Finset.range k, X j ω with hD
  set A : ℕ → Set Ω := fun k => {ω | 2 * x ≤ |D k ω|} ∩
    ⋂ i, ⋂ (_ : i < k), {ω | |D i ω| < 2 * x} with hA
  set B : Set Ω := {ω | x ≤ |D n ω|} with hB
  set C : ℕ → Set Ω := fun k => {ω | |∑ j ∈ Finset.Ico k n, X j ω| < x} with hC
  have hDm : ∀ k, Measurable (D k) := fun k => Finset.measurable_sum _ fun j _ => hXm j
  have hAm : ∀ k, MeasurableSet (A k) := fun k =>
    (measurableSet_le measurable_const (hDm k).abs).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        measurableSet_lt (hDm i).abs measurable_const)
  have hBm : MeasurableSet B := measurableSet_le measurable_const (hDm n).abs
  -- covering
  have h1 : {ω | 2 * x ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k => |∑ j ∈ Finset.range k, X j ω|)} ⊆ ⋃ k ∈ Finset.range (n + 1), A k := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_range] at hω
    have hex : ∃ k, k < n + 1 ∧ 2 * x ≤ |D k ω| := hω
    let k0 := Nat.find hex
    have hk0 := Nat.find_spec hex
    simp only [Set.mem_iUnion, Finset.mem_range, hA, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    refine ⟨k0, hk0.1, hk0.2, fun i hi => ?_⟩
    have := Nat.find_min hex hi
    simp only [not_and, not_le] at this
    exact this (by have := hk0.1; omega)
  -- disjointness
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (n + 1))) (fun k => A k ∩ B) := by
    intro k _ k' _ hkk'
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨⟨h1, h2⟩, _⟩ ⟨⟨h1', h2'⟩, _⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at h1 h2 h1' h2'
    rcases lt_or_gt_of_ne hkk' with h | h
    · have := h2' k h; linarith
    · have := h2 k' h; linarith
  -- independence
  set m : ℕ → MeasurableSpace Ω := fun j => (inferInstance : MeasurableSpace ℝ).comap (X j) with hm
  have hiInd : iIndep m P := (iIndepFun_iff_iIndep _ _ _).mp hind
  have h_le : ∀ j, m j ≤ ‹MeasurableSpace Ω› := fun j => (hXm j).comap_le
  have hkey : ∀ k ≤ n, P (A k) ≤ 2 * P (A k ∩ B) := by
    intro k hk
    set S1 : Set ℕ := {j | j < k} with hS1
    set S2 : Set ℕ := {j | k ≤ j} with hS2
    have hdis : Disjoint S1 S2 := by
      rw [Set.disjoint_left]; intro j h1 h2; simp only [hS1, hS2, Set.mem_ofPred_eq] at h1 h2; omega
    have hI := indep_iSup_of_disjoint h_le hiInd hdis
    have hX1 : ∀ j ∈ S1, Measurable[⨆ j ∈ S1, m j] (X j) := fun j hj =>
      Measurable.mono (comap_measurable (X j)) (le_iSup₂ (f := fun j (_ : j ∈ S1) => m j) j hj) le_rfl
    have hX2 : ∀ j ∈ S2, Measurable[⨆ j ∈ S2, m j] (X j) := fun j hj =>
      Measurable.mono (comap_measurable (X j)) (le_iSup₂ (f := fun j (_ : j ∈ S2) => m j) j hj) le_rfl
    have hD1 : ∀ i ≤ k, Measurable[⨆ j ∈ S1, m j] (D i) := fun i hi =>
      Finset.measurable_sum _ fun j hj => hX1 j (by simp only [hS1, Set.mem_ofPred_eq]; simp at hj; omega)
    have hD1a : ∀ i ≤ k, Measurable[⨆ j ∈ S1, m j] (fun ω => |D i ω|) := fun i hi =>
      continuous_abs.measurable.comp (hD1 i hi)
    have hA' : MeasurableSet[⨆ j ∈ S1, m j] (A k) := by
      refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun i => MeasurableSet.iInter fun (hi : i < k) => ?_)
      · exact measurableSet_le (@measurable_const _ _ _ (⨆ j ∈ S1, m j) _) (hD1a k le_rfl)
      · exact measurableSet_lt (hD1a i hi.le) (@measurable_const _ _ _ (⨆ j ∈ S1, m j) _)
    have hS2m : Measurable[⨆ j ∈ S2, m j] (fun ω => ∑ j ∈ Finset.Ico k n, X j ω) :=
      Finset.measurable_sum _ fun j hj =>
        hX2 j (by simp only [hS2, Set.mem_ofPred_eq]; simp at hj; omega)
    have hC' : MeasurableSet[⨆ j ∈ S2, m j] (C k) := by
      exact measurableSet_lt (continuous_abs.measurable.comp hS2m)
        (@measurable_const _ _ _ (⨆ j ∈ S2, m j) _)
    have hAC : P (A k ∩ C k) = P (A k) * P (C k) := (Indep_iff _ _ P).mp hI (A k) (C k) hA' hC'
    have hCm : MeasurableSet (C k) := measurableSet_lt
      (Finset.measurable_sum _ fun j _ => hXm j).abs measurable_const
    have hChalf : 2⁻¹ ≤ P (C k) := by
      have hc : C k = {ω | x ≤ |∑ j ∈ Finset.Ico k n, X j ω|}ᶜ := by
        ext ω; simp [hC, not_le]
      rw [hc, prob_compl_eq_one_sub (measurableSet_le measurable_const
        (Finset.measurable_sum _ fun j _ => hXm j).abs)]
      have := hhalf k hk
      calc (2 : ENNReal)⁻¹ = 1 - 2⁻¹ := by rw [ENNReal.one_sub_inv_two]
        _ ≤ 1 - P {ω | x ≤ |∑ j ∈ Finset.Ico k n, X j ω|} := tsub_le_tsub_left this 1
    have hsub : A k ∩ C k ⊆ A k ∩ B := by
      rintro ω ⟨hAω, hCω⟩
      refine ⟨hAω, ?_⟩
      simp only [hB, hC, Set.mem_ofPred_eq] at hCω ⊢
      have hsplit : D n ω = D k ω + ∑ j ∈ Finset.Ico k n, X j ω := by
        simp only [hD]; rw [Finset.sum_range_add_sum_Ico _ hk]
      rw [hsplit]
      have := hAω.1
      simp only [Set.mem_ofPred_eq] at this
      have h4 := abs_sub_abs_le_abs_sub (D k ω) (-(∑ j ∈ Finset.Ico k n, X j ω))
      rw [abs_neg, sub_neg_eq_add] at h4
      linarith
    have hmain : P (A k) * 2⁻¹ ≤ P (A k ∩ B) :=
      calc P (A k) * 2⁻¹ ≤ P (A k) * P (C k) := by gcongr
        _ = P (A k ∩ C k) := hAC.symm
        _ ≤ P (A k ∩ B) := measure_mono hsub
    calc P (A k) = 2 * (P (A k) * 2⁻¹) := by
          rw [mul_comm (P (A k)), ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
            one_mul]
      _ ≤ 2 * P (A k ∩ B) := by gcongr
  calc P {ω | 2 * x ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => |∑ j ∈ Finset.range k, X j ω|)}
      ≤ P (⋃ k ∈ Finset.range (n + 1), A k) := measure_mono h1
    _ ≤ ∑ k ∈ Finset.range (n + 1), P (A k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1), 2 * P (A k ∩ B) := by
        apply Finset.sum_le_sum; intro k hk
        exact hkey k (by simp at hk; omega)
    _ = 2 * P (⋃ k ∈ Finset.range (n + 1), A k ∩ B) := by
        rw [← Finset.mul_sum, measure_biUnion_finset hdisj (fun k _ => (hAm k).inter hBm)]
    _ ≤ 2 * P B := by
        gcongr
        exact Set.iUnion₂_subset fun k _ => Set.inter_subset_right

end ott

end MaxAux
end GIGnBounds.Tail

open GIGnBounds.Tail GIGnBounds.Tail.MaxAux in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hid : ∀ i, P.map (X i) = P.map (X 0)) (hint : ∀ i, Integrable (X i) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (r : ℝ) (hr : 2 ≤ r)
    (hmom : ∫⁻ ω, ENNReal.ofReal (|X 0 ω| ^ r) ∂P < ⊤) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => |∑ j ∈ Finset.range k, X j ω|)) ^ r) ∂P ≤
      ENNReal.ofReal (4 * (86 / 10 * r ^ ((1 : ℝ) / 2)) ^ r * (n : ℝ) ^ (r / 2)) *
        ∫⁻ ω, ENNReal.ofReal (|X 0 ω| ^ r) ∂P := by
  have hr0 : 0 < r := by linarith
  set m := ∫⁻ ω, ENNReal.ofReal (|X 0 ω| ^ r) ∂P with hmdef
  set mR := m.toReal with hmR
  have hm : m = ENNReal.ofReal mR := (ENNReal.ofReal_toReal hmom.ne).symm
  have hmR0 : 0 ≤ mR := ENNReal.toReal_nonneg
  set c := (43 / 10 * r ^ ((1 : ℝ) / 2)) ^ r with hc
  have hc0 : 0 ≤ c := by positivity
  set Q := c * (n : ℝ) ^ (r / 2) * mR with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set x0 := (2 * Q) ^ (1 / r) with hx0
  have hx00 : 0 ≤ x0 := by positivity
  have hx0r : x0 ^ r = 2 * Q := by
    rw [hx0, ← rpow_mul (by positivity), one_div_mul_cancel hr0.ne', rpow_one]
  set M : Ω → ℝ := fun ω => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
    (fun k => |∑ j ∈ Finset.range k, X j ω|) with hMdef
  have hMm : Measurable M := Finset.measurable_range_sup'' fun k _ =>
    (Finset.measurable_sum _ fun j _ => hXm j).abs
  have hM0 : ∀ ω, 0 ≤ M ω := fun ω =>
    le_trans (abs_nonneg _) (Finset.le_sup' (fun k => |∑ j ∈ Finset.range k, X j ω|)
      (Finset.mem_range.mpr (Nat.succ_pos n)))
  set Dn : Ω → ℝ := fun ω => |∑ j ∈ Finset.range n, X j ω| with hDn
  have hDnm : Measurable Dn := (Finset.measurable_sum _ fun j _ => hXm j).abs
  -- the tail comparison
  have htail : ∀ y : ℝ, 0 < y → 2 * x0 ≤ y → P {ω | y ≤ M ω} ≤ 2 * P {ω | y ≤ 2 * Dn ω} := by
    intro y hy hy0
    have hx : 0 < y / 2 := by positivity
    have hhalf : ∀ k ≤ n, P {ω | y / 2 ≤ |∑ j ∈ Finset.Ico k n, X j ω|} ≤ 2⁻¹ := by
      intro k hk
      refine (markov_sum X hXm hind hid hint hmean r hr hmom (Finset.Ico k n) (y / 2) hx).trans ?_
      have h2inv : (2 : ENNReal)⁻¹ = ENNReal.ofReal 2⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      rw [Nat.card_Ico, ← hmdef, hm, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_div_of_pos (rpow_pos_of_pos hx r), h2inv]
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ (rpow_pos_of_pos hx r)]
      have h1 : c * (((n - k : ℕ) : ℝ) ^ (r / 2)) * mR ≤ Q := by
        rw [hQ]; gcongr; exact_mod_cast Nat.sub_le n k
      have h2 : x0 ^ r ≤ (y / 2) ^ r := rpow_le_rpow hx00 (by linarith) hr0.le
      rw [hx0r] at h2
      linarith
    have := ottaviani X hXm hind n (y / 2) hx hhalf
    rw [show 2 * (y / 2) = y by ring] at this
    refine this.trans (le_of_eq ?_)
    congr 2; ext ω; simp only [Set.mem_ofPred_eq, hDn]; constructor <;> intro h <;> linarith
  -- layer cake
  have hlc : ∫⁻ ω, ENNReal.ofReal (M ω ^ r) ∂P = ∫⁻ u in Set.Ioi 0, P {ω | u ≤ M ω ^ r} :=
    lintegral_eq_lintegral_meas_le P (Filter.Eventually.of_forall fun ω => by
      have := hM0 ω; positivity) (hMm.pow_const r).aemeasurable
  have hlc2 : ∫⁻ ω, ENNReal.ofReal ((2 * Dn ω) ^ r) ∂P =
      ∫⁻ u in Set.Ioi 0, P {ω | u ≤ (2 * Dn ω) ^ r} :=
    lintegral_eq_lintegral_meas_le P (Filter.Eventually.of_forall fun ω => by
      have : 0 ≤ Dn ω := abs_nonneg _; positivity) ((hDnm.const_mul 2).pow_const r).aemeasurable
  have hpt : ∀ u ∈ Set.Ioi (0 : ℝ), P {ω | u ≤ M ω ^ r} ≤
      (Set.Iic ((2 * x0) ^ r)).indicator 1 u + 2 * P {ω | u ≤ (2 * Dn ω) ^ r} := by
    intro u hu
    simp only [Set.mem_Ioi] at hu
    by_cases hle : u ≤ (2 * x0) ^ r
    · rw [Set.indicator_of_mem (by exact hle), Pi.one_apply]
      exact le_trans prob_le_one le_self_add
    · push Not at hle
      set y := u ^ (1 / r) with hy
      have hy0 : 0 < y := rpow_pos_of_pos hu _
      have hyr : y ^ r = u := by
        rw [hy, ← rpow_mul hu.le, one_div_mul_cancel hr0.ne', rpow_one]
      have hy1 : 2 * x0 ≤ y := by
        have : (2 * x0) ^ r ≤ y ^ r := by rw [hyr]; exact hle.le
        exact (rpow_le_rpow_iff (by positivity) hy0.le hr0).mp this
      have e1 : {ω | u ≤ M ω ^ r} = {ω | y ≤ M ω} := by
        ext ω; simp only [Set.mem_ofPred_eq]
        rw [← hyr, rpow_le_rpow_iff hy0.le (hM0 ω) hr0]
      have e2 : {ω | u ≤ (2 * Dn ω) ^ r} = {ω | y ≤ 2 * Dn ω} := by
        ext ω; simp only [Set.mem_ofPred_eq]
        have : 0 ≤ 2 * Dn ω := by have : 0 ≤ Dn ω := abs_nonneg _; positivity
        rw [← hyr, rpow_le_rpow_iff hy0.le this hr0]
      rw [e1, e2]
      exact le_add_left (htail y hy0 hy1)
  have hDmom : ∫⁻ ω, ENNReal.ofReal ((2 * Dn ω) ^ r) ∂P ≤
      ENNReal.ofReal (2 ^ r) * ENNReal.ofReal Q := by
    calc ∫⁻ ω, ENNReal.ofReal ((2 * Dn ω) ^ r) ∂P
        = ∫⁻ ω, ENNReal.ofReal (2 ^ r) * ENNReal.ofReal (|∑ j ∈ Finset.range n, X j ω| ^ r) ∂P := by
          congr 1; funext ω
          rw [← ENNReal.ofReal_mul (by positivity), mul_rpow (by norm_num) (abs_nonneg _)]
      _ = ENNReal.ofReal (2 ^ r) * ∫⁻ ω, ENNReal.ofReal (|∑ j ∈ Finset.range n, X j ω| ^ r) ∂P :=
          lintegral_const_mul _ (by fun_prop)
      _ ≤ ENNReal.ofReal (2 ^ r) * ENNReal.ofReal Q := by
          gcongr
          refine (sum_moment X hXm hind hid hint hmean r hr hmom (Finset.range n)).trans (le_of_eq ?_)
          rw [Finset.card_range, ← hmdef, hm, ← ENNReal.ofReal_mul (by positivity)]
  calc ∫⁻ ω, ENNReal.ofReal (M ω ^ r) ∂P
      = ∫⁻ u in Set.Ioi 0, P {ω | u ≤ M ω ^ r} := hlc
    _ ≤ ∫⁻ u in Set.Ioi 0, ((Set.Iic ((2 * x0) ^ r)).indicator 1 u +
          2 * P {ω | u ≤ (2 * Dn ω) ^ r}) := setLIntegral_mono' measurableSet_Ioi hpt
    _ = (∫⁻ u in Set.Ioi 0, (Set.Iic ((2 * x0) ^ r)).indicator 1 u) +
          2 * ∫⁻ u in Set.Ioi 0, P {ω | u ≤ (2 * Dn ω) ^ r} := by
        rw [lintegral_add_left (measurable_one.indicator measurableSet_Iic),
          lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ ENNReal.ofReal ((2 * x0) ^ r) + 2 * (ENNReal.ofReal (2 ^ r) * ENNReal.ofReal Q) := by
        rw [← hlc2]
        have hind1 : ∫⁻ u in Set.Ioi 0, (Set.Iic ((2 * x0) ^ r)).indicator 1 u =
            ENNReal.ofReal ((2 * x0) ^ r) := by
          rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
          simp only [Pi.one_apply, setLIntegral_one]
          rw [show Set.Iic ((2 * x0) ^ r) ∩ Set.Ioi (0:ℝ) = Set.Ioc 0 ((2 * x0) ^ r) by
            ext; simp [and_comm]]
          simp
        rw [hind1]
        gcongr
    _ = ENNReal.ofReal (4 * (86 / 10 * r ^ ((1 : ℝ) / 2)) ^ r * (n : ℝ) ^ (r / 2)) * m := by
        have e : ENNReal.ofReal ((2 * x0) ^ r) + 2 * (ENNReal.ofReal (2 ^ r) * ENNReal.ofReal Q) =
            ENNReal.ofReal ((2 * x0) ^ r + 2 * (2 ^ r * Q)) := by
          rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2 ^ r)]
          rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
        rw [e, hm, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h86 : (86 / 10 * r ^ ((1 : ℝ) / 2)) ^ r = 2 ^ r * c := by
          rw [hc, ← mul_rpow (by norm_num) (by positivity)]; ring_nf
        rw [mul_rpow (by norm_num) hx00, hx0r, h86, hQ]
        ring

