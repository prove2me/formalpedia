-- Prove2me | solution 1 for MetricTesting.Characterization.tester_removal_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:52:56.437188+00:00
-- url     : https://prove2.me/submissions/af6ec455-3682-4601-b86f-bc77ac5d094d

import Theorems.hex_82.hex_b7.Thm_MetricTesting_Characterization_canonical_rejection_le_submatrix
import Theorems.hex_88.hex_e4.Thm_MetricTesting_Characterization_submatrix_violation_bound

set_option autoImplicit false

noncomputable section

open MetricTesting.Characterization MeasureTheory

attribute [local instance] Classical.propDecidable Classical.decEq

namespace CNVBound

theorem restrict_restrict {Λ : Set NNReal} {a b c : ℕ} (D : Array Λ c) (g : Fin b ↪ Fin c)
    (f : Fin a ↪ Fin b) :
    restrictArray (restrictArray D g) f = restrictArray D (f.trans g) := by
  funext e
  unfold restrictArray
  congr 1
  apply Subtype.ext
  simp [edgeMap, Finset.map_map]

theorem valid_restrict (F : LocalData) {n : ℕ} (B : Array F.values n) (hB : Valid F B)
    (σ : Equiv.Perm (Fin n)) : Valid F (restrictArray B σ.toEmbedding) := by
  intro f
  rw [restrict_restrict]
  exact hB _

theorem edgeMap_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) :
    edgeMap σ.toEmbedding (edgeMap σ.symm.toEmbedding e) = e := by
  apply Subtype.ext
  simp [edgeMap, Finset.map_map]

theorem edgeMap_symm' {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) :
    edgeMap σ.symm.toEmbedding (edgeMap σ.toEmbedding e) = e := by
  apply Subtype.ext
  simp [edgeMap, Finset.map_map]

theorem discrepancy_restrict {Λ : Set NNReal} {n : ℕ} (D B : Array Λ n)
    (σ : Equiv.Perm (Fin n)) :
    discrepancy (restrictArray D σ.toEmbedding) (restrictArray B σ.toEmbedding) =
      discrepancy D B := by
  unfold discrepancy restrictArray
  refine Finset.card_bij' (fun e _ => edgeMap σ.toEmbedding e)
    (fun e _ => edgeMap σ.symm.toEmbedding e) ?_ ?_ ?_ ?_
  · intro e he
    simpa using he
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rwa [edgeMap_symm]
  · intro e _; exact edgeMap_symm' σ e
  · intro e _; exact edgeMap_symm σ e

theorem minimumEdits_le (F : LocalData) (hP : TargetsNonempty F) {n : ℕ} (hn : F.k ≤ n)
    (D : Array F.values n) (σ : Equiv.Perm (Fin n)) :
    minimumEdits F (restrictArray D σ.toEmbedding) ≤ minimumEdits F D := by
  obtain ⟨B0, hB0⟩ := hP n hn
  have h : ∃ m : ℕ, ∃ B : Array F.values n, Valid F B ∧ discrepancy D B = m :=
    ⟨_, B0, hB0, rfl⟩
  have h' : ∃ m : ℕ, ∃ B : Array F.values n,
      Valid F B ∧ discrepancy (restrictArray D σ.toEmbedding) B = m :=
    ⟨_, B0, hB0, rfl⟩
  unfold minimumEdits
  rw [dif_pos h, dif_pos h']
  obtain ⟨B, hB, hBm⟩ := Nat.find_spec h
  apply Nat.find_min'
  exact ⟨restrictArray B σ.toEmbedding, valid_restrict F B hB σ,
    by rw [discrepancy_restrict, hBm]⟩

theorem restrict_symm {Λ : Set NNReal} {n : ℕ} (D : Array Λ n) (σ : Equiv.Perm (Fin n)) :
    restrictArray (restrictArray D σ.toEmbedding) σ.symm.toEmbedding = D := by
  funext e
  unfold restrictArray
  rw [edgeMap_symm]

theorem repairDistance_restrict (F : LocalData) (hP : TargetsNonempty F) {n : ℕ}
    (hn : F.k ≤ n) (D : Array F.values n) (σ : Equiv.Perm (Fin n)) :
    repairDistance F (restrictArray D σ.toEmbedding) = repairDistance F D := by
  unfold repairDistance
  have h1 := minimumEdits_le F hP hn D σ
  have h2 := minimumEdits_le F hP hn (restrictArray D σ.toEmbedding) σ.symm
  rw [restrict_symm] at h2
  rw [le_antisymm h1 h2]

theorem minimumEdits_valid (F : LocalData) {n : ℕ} (D : Array F.values n) (hD : Valid F D) :
    minimumEdits F D = 0 := by
  have h : ∃ m : ℕ, ∃ B : Array F.values n, Valid F B ∧ discrepancy D B = m :=
    ⟨0, D, hD, by simp [discrepancy]⟩
  unfold minimumEdits
  rw [dif_pos h]
  exact (Nat.find_eq_zero h).mpr ⟨D, hD, by simp [discrepancy]⟩

theorem not_valid_of_far (F : LocalData) {n : ℕ} (ε : ℝ) (hε : 0 < ε) (D : Array F.values n)
    (hD : ε < repairDistance F D) : ¬ Valid F D := by
  intro hv
  unfold repairDistance at hD
  rw [minimumEdits_valid F D hv] at hD
  simp at hD
  linarith

theorem viol_pos_bound (F : LocalData) {n : ℕ} (hn : F.k ≤ n) (D : Array F.values n)
    (hD : ¬ Valid F D) : 1 / (Nat.choose n F.k : ℝ) ≤ violationDensity F D := by
  unfold Valid at hD
  push Not at hD
  obtain ⟨f, hf⟩ := hD
  have hmem : Finset.univ.map f ∈ Violations F D := by
    unfold Violations
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by simp, f, rfl, hf⟩
  have hc : 1 ≤ (Violations F D).card := Finset.card_pos.mpr ⟨_, hmem⟩
  unfold violationDensity
  have hC : (0 : ℝ) < Nat.choose n F.k := by exact_mod_cast Nat.choose_pos hn
  apply div_le_div_of_nonneg_right _ hC.le
  exact_mod_cast hc

end CNVBound

open CNVBound

theorem solution (F : LocalData) (hP : TargetsNonempty F) (hext : Extendable F)
    (ε : ℝ) (hε : 0 < ε) (q : ℕ) (hq : HasTester F ε q) :
    ENNReal.ofReal (2 / (3 * (Nat.choose (max F.k (2*q)) F.k : ℝ))) ≤
      removalModulus F ε := by
  set r := max F.k (2*q) with hr
  have hkr : F.k ≤ r := le_max_left _ _
  have hCr : (0 : ℝ) < Nat.choose r F.k := by exact_mod_cast Nat.choose_pos hkr
  unfold removalModulus
  refine le_iInf fun n => le_iInf fun hn => le_iInf fun D => le_iInf fun hD => ?_
  apply ENNReal.ofReal_le_ofReal
  have hnv := not_valid_of_far F ε hε D hD
  by_cases hnr : n < r
  · have h1 := viol_pos_bound F hn D hnv
    have hCn : (0 : ℝ) < Nat.choose n F.k := by exact_mod_cast Nat.choose_pos hn
    have hle : (Nat.choose n F.k : ℝ) ≤ Nat.choose r F.k := by
      exact_mod_cast Nat.choose_le_choose F.k hnr.le
    have h2 : 2 / (3 * (Nat.choose r F.k : ℝ)) ≤ 1 / (Nat.choose r F.k : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hCr]; nlinarith
    have h3 : 1 / (Nat.choose r F.k : ℝ) ≤ 1 / (Nat.choose n F.k : ℝ) :=
      one_div_le_one_div_of_le hCn hle
    linarith
  · push Not at hnr
    have hn1 : 1 ≤ n := le_trans (le_trans (by have := F.arity; omega) hkr) hnr
    obtain ⟨A, hA⟩ := hq n hn1
    have hsym : (2 / 3 : ENNReal) ≤ symmetrizedRejection F A q D := by
      unfold symmetrizedRejection uniformAverage
      have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ENNReal) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero
      have hcard' : (Fintype.card (Equiv.Perm (Fin n)) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [ENNReal.le_div_iff_mul_le (Or.inl hcard) (Or.inl hcard')]
      calc (2 / 3 : ENNReal) * (Fintype.card (Equiv.Perm (Fin n)) : ENNReal)
          = ∑ _σ : Equiv.Perm (Fin n), (2 / 3 : ENNReal) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        _ ≤ _ := by
            apply Finset.sum_le_sum
            intro σ _
            apply hA.2.2.2
            rw [repairDistance_restrict F hP hn D σ]
            exact hD
    have h1 := canonical_rejection_le_submatrix F hext ε q n hnr A hA D
    have h2 := submatrix_violation_bound F n r hkr hnr D
    have hchain : (2 / 3 : ENNReal) ≤ (Nat.choose r F.k : ENNReal) *
        ENNReal.ofReal (violationDensity F D) := hsym.trans (h1.trans h2)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at hchain
    have h23 : (2 / 3 : ENNReal) = ENNReal.ofReal (2 / 3) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    rw [h23] at hchain
    have hv0 : 0 ≤ violationDensity F D := by unfold violationDensity; positivity
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hchain
    rw [div_le_iff₀ (by positivity)]
    nlinarith
