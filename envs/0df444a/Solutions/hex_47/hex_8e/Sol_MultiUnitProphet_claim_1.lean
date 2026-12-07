-- Prove2me | solution 1 for MultiUnitProphet.claim_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:00:36.713583+00:00
-- url     : https://prove2.me/submissions/fd3c0585-8f5e-4b0d-8234-3d76152bf979

import Mathlib
import Definitions.hex_3d.hex_92.Def_MultiUnitProphet_PoissonBinomial
import Definitions.hex_3c.hex_69.Def_MultiUnitProphet_MinRevenue

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace MultiUnitProphet.ClaimOne

open CommitteeVoting.SingleVoter

theorem pmf_insert_succ {ι : Type*} [DecidableEq ι] (q : ι → ℝ) (S : Finset ι) (a : ι)
    (ha : a ∉ S) (ℓ : ℕ) :
    pbPMF q (insert a S) (ℓ + 1) = (1 - q a) * pbPMF q S (ℓ + 1) + q a * pbPMF q S ℓ := by
  unfold pbPMF
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union, Finset.sum_image,
    Finset.mul_sum, Finset.mul_sum]
  · congr 1
    · refine Finset.sum_congr rfl fun A hA => ?_
      have hAS := (Finset.mem_powersetCard.1 hA).1
      have haA : a ∉ A := fun h => ha (hAS h)
      unfold pbWeight
      rw [Finset.insert_sdiff_of_notMem _ haA, Finset.prod_insert (by simp [ha])]
      ring
    · refine Finset.sum_congr rfl fun A hA => ?_
      have hAS := (Finset.mem_powersetCard.1 hA).1
      have haA : a ∉ A := fun h => ha (hAS h)
      unfold pbWeight
      rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem ha, Finset.prod_insert haA]
      ring
  · intro A hA B hB hAB
    have haA : a ∉ A := fun h => ha ((Finset.mem_powersetCard.1 hA).1 h)
    have haB : a ∉ B := fun h => ha ((Finset.mem_powersetCard.1 hB).1 h)
    rw [← Finset.erase_insert haA, ← Finset.erase_insert haB]
    exact congrArg (fun s => Finset.erase s a) hAB
  · rw [Finset.disjoint_left]
    intro A hA hA'
    obtain ⟨B, -, rfl⟩ := Finset.mem_image.1 hA'
    exact ha ((Finset.mem_powersetCard.1 hA).1 (Finset.mem_insert_self a B))

theorem pmf_insert_zero {ι : Type*} [DecidableEq ι] (q : ι → ℝ) (S : Finset ι) (a : ι)
    (ha : a ∉ S) : pbPMF q (insert a S) 0 = (1 - q a) * pbPMF q S 0 := by
  simp [pbPMF, pbWeight, Finset.prod_insert ha]

theorem pmf_map {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (q : κ → ℝ) (e : ι ↪ κ)
    (S : Finset ι) (ℓ : ℕ) : pbPMF q (S.map e) ℓ = pbPMF (q ∘ e) S ℓ := by
  unfold pbPMF
  rw [Finset.powersetCard_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp [pbWeight, ← Finset.map_sdiff, Finset.prod_map]

theorem pmf_large {n : ℕ} (q : Fin n → ℝ) (j : ℕ) (hj : n < j) : pbPMF q Finset.univ j = 0 := by
  unfold pbPMF
  rw [Finset.powersetCard_eq_empty.2 (by simpa using hj), Finset.sum_empty]

theorem univ_eq {n : ℕ} :
    (Finset.univ : Finset (Fin (n + 1))) =
      insert (Fin.last n) ((Finset.univ : Finset (Fin n)).map Fin.castSuccEmb) := by
  rw [Fin.univ_castSuccEmb, Finset.cons_eq_insert]

theorem last_notMem {n : ℕ} : Fin.last n ∉ (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb := by
  simp [Fin.castSucc_ne_last]

theorem pmf_snoc_succ {n : ℕ} (q : Fin (n + 1) → ℝ) (ℓ : ℕ) :
    pbPMF q Finset.univ (ℓ + 1) =
      (1 - q (Fin.last n)) * pbPMF (fun i : Fin n => q i.castSucc) Finset.univ (ℓ + 1) +
        q (Fin.last n) * pbPMF (fun i : Fin n => q i.castSucc) Finset.univ ℓ := by
  rw [univ_eq, pmf_insert_succ _ _ _ last_notMem, pmf_map, pmf_map]
  rfl

theorem pmf_snoc_zero {n : ℕ} (q : Fin (n + 1) → ℝ) :
    pbPMF q Finset.univ 0 = (1 - q (Fin.last n)) * pbPMF (fun i : Fin n => q i.castSucc) Finset.univ 0 := by
  rw [univ_eq, pmf_insert_zero _ _ _ last_notMem, pmf_map]
  rfl

/-- `P[X < k]`. -/
noncomputable def cdf {n : ℕ} (q : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, pbPMF q Finset.univ j

theorem cdf_snoc {n : ℕ} (q : Fin (n + 1) → ℝ) (k : ℕ) :
    cdf q (k + 1) = cdf (fun i : Fin n => q i.castSucc) k +
      (1 - q (Fin.last n)) * pbPMF (fun i : Fin n => q i.castSucc) Finset.univ k := by
  induction k with
  | zero => simp [cdf, pmf_snoc_zero]
  | succ k ih =>
    rw [cdf, Finset.sum_range_succ, ← cdf, ih, pmf_snoc_succ, cdf, cdf, Finset.sum_range_succ]
    ring

/-- `E[min(X, k)]`, summed over a range `N ≥ n + 1`. -/
noncomputable def emin {n : ℕ} (q : Fin n → ℝ) (k N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, ((min j k : ℕ) : ℝ) * pbPMF q Finset.univ j

theorem emin_ext {n : ℕ} (q : Fin n → ℝ) (k N : ℕ) (hN : n + 1 ≤ N) :
    emin q k (n + 1) = emin q k N := by
  unfold emin
  refine Finset.sum_subset (Finset.range_subset_range.2 hN) fun j _ hj => ?_
  rw [pmf_large q j (by simp at hj; omega), mul_zero]

theorem emin_snoc {n : ℕ} (q : Fin (n + 1) → ℝ) (k N : ℕ) (hk : k ≤ N) (hN : n + 1 ≤ N) :
    emin q k (N + 1) = emin (fun i : Fin n => q i.castSucc) k (N + 1) +
      q (Fin.last n) * cdf (fun i : Fin n => q i.castSucc) k := by
  set q' : Fin n → ℝ := fun i : Fin n => q i.castSucc
  set a := q (Fin.last n)
  have h1 : emin q k (N + 1) = (1 - a) * ∑ j ∈ Finset.range N,
      ((min (j + 1) k : ℕ) : ℝ) * pbPMF q' Finset.univ (j + 1) +
      a * ∑ j ∈ Finset.range N, ((min (j + 1) k : ℕ) : ℝ) * pbPMF q' Finset.univ j := by
    rw [emin, Finset.sum_range_succ', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [pmf_snoc_succ]
    simp only [Nat.zero_min, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 : ∑ j ∈ Finset.range N, ((min (j + 1) k : ℕ) : ℝ) * pbPMF q' Finset.univ (j + 1) =
      emin q' k (N + 1) := by
    rw [emin, Finset.sum_range_succ']
    simp
  have h3 : ∑ j ∈ Finset.range N, ((min (j + 1) k : ℕ) : ℝ) * pbPMF q' Finset.univ j =
      ∑ j ∈ Finset.range N, ((min j k : ℕ) : ℝ) * pbPMF q' Finset.univ j + cdf q' k := by
    have hc : cdf q' k = ∑ j ∈ Finset.range N, if j < k then pbPMF q' Finset.univ j else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, cdf]
      congr 1
      ext j
      simp only [Finset.mem_range, Finset.mem_filter]
      omega
    rw [hc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
      push_cast; ring
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
      ring
  have h4 : emin q' k (N + 1) =
      ∑ j ∈ Finset.range N, ((min j k : ℕ) : ℝ) * pbPMF q' Finset.univ j +
        ((min N k : ℕ) : ℝ) * pbPMF q' Finset.univ N := by
    rw [emin, Finset.sum_range_succ]
  rw [h1, h2, h3, h4, pmf_large q' N (by omega)]
  ring


theorem ext_facts {m : ℕ} (b' : Fin m → ℝ) (r1 r2 : ℝ) :
    twoBiasExtend b' r1 r2 (Fin.last (m + 1)) = 1 - r2 ∧
    twoBiasExtend b' r1 r2 (Fin.last m).castSucc = 1 - r1 ∧
    (fun i : Fin m => twoBiasExtend b' r1 r2 i.castSucc.castSucc) = b' := by
  refine ⟨?_, ?_, ?_⟩
  · exact Fin.append_right b' ![1 - r1, 1 - r2] 1
  · exact Fin.append_right b' ![1 - r1, 1 - r2] 0
  · funext i; exact Fin.append_left b' ![1 - r1, 1 - r2] i

theorem parts12 (k m : ℕ) (hk : 1 ≤ k) (b' : Fin m → ℝ) (r1 r2 : ℝ) :
    deltaPB k (twoBiasExtend b' r1 r2) =
        Qge3 k b' + Qtwo k b' * (r1 + r2 - r1 * r2) + Qone k b' * r1 * r2 ∧
    (k : ℝ) * muPB k (twoBiasExtend b' r1 r2) =
        (k : ℝ) * muPB k b' + (Qone k b' + 2 * Qtwo k b' + 2 * Qge3 k b')
          - minRevObj (Qone k b') (Qtwo k b') (Qge3 k b') (r1, r2) := by
  obtain ⟨h1, h2, h3⟩ := ext_facts b' r1 r2
  set X := twoBiasExtend b' r1 r2
  set Y : Fin (m + 1) → ℝ := fun i => X i.castSucc with hY
  have hYl : Y (Fin.last m) = 1 - r1 := h2
  have hYc : (fun i : Fin m => Y i.castSucc) = b' := h3
  have hcX : ∀ K, cdf X (K + 1) = cdf Y K + r2 * pbPMF Y Finset.univ K := by
    intro K; rw [cdf_snoc, h1]; ring
  have hcY : ∀ K, cdf Y (K + 1) = cdf b' K + r1 * pbPMF b' Finset.univ K := by
    intro K; rw [cdf_snoc, hYl, hYc]; ring
  have hpY : ∀ K, pbPMF Y Finset.univ (K + 1) =
      r1 * pbPMF b' Finset.univ (K + 1) + (1 - r1) * pbPMF b' Finset.univ K := by
    intro K; rw [pmf_snoc_succ, hYl, hYc]; ring
  have hpY0 : pbPMF Y Finset.univ 0 = r1 * pbPMF b' Finset.univ 0 := by
    rw [pmf_snoc_zero, hYl, hYc]; ring
  have hδ : deltaPB k X = cdf X k := rfl
  have hkpos : (k : ℝ) ≠ 0 := by positivity
  have hμ : ∀ {n : ℕ} (q : Fin n → ℝ), (k : ℝ) * muPB k q = emin q k (n + 1) := by
    intro n q
    rw [muPB, emin, ← mul_assoc, mul_one_div_cancel hkpos, one_mul]
  have hμX : (k : ℝ) * muPB k X = (k : ℝ) * muPB k b' + (1 - r1) * cdf b' k +
      (1 - r2) * cdf Y k := by
    rw [hμ, hμ, emin_ext X k (m + k + 3) (by omega), emin_ext b' k (m + k + 3) (by omega),
      emin_snoc X k (m + k + 2) (by omega) (by omega), h1,
      emin_snoc Y k (m + k + 2) (by omega) (by omega), hYl, hYc]
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  rw [hδ, hμX, hcX]
  rcases K with _ | L
  · simp [Qone, Qtwo, Qge3, minRevObj, cdf, hpY0]
    constructor <;> ring
  · rw [hcY, hpY, hcY]
    simp only [cdf, Qone, Qtwo, Qge3, minRevObj, Finset.sum_range_succ,
      show L + 1 + 1 - 2 = L by omega, show L + 1 + 1 - 1 = L + 1 by omega,
      if_pos (show 2 ≤ L + 1 + 1 by omega)]
    constructor <;> ring

end MultiUnitProphet.ClaimOne

open MultiUnitProphet MultiUnitProphet.ClaimOne CommitteeVoting.SingleVoter in
theorem solution (k m : ℕ) (hk : 1 ≤ k) (b' : Fin m → ℝ) (hb' : ∀ t, b' t ∈ Set.Icc (0 : ℝ) 1)
    (r1 r2 : ℝ) (hr1 : r1 ∈ Set.Icc (0 : ℝ) 1) (hr2 : r2 ∈ Set.Icc (0 : ℝ) 1) :
    deltaPB k (twoBiasExtend b' r1 r2) =
        Qge3 k b' + Qtwo k b' * (r1 + r2 - r1 * r2) + Qone k b' * r1 * r2 ∧
    (k : ℝ) * muPB k (twoBiasExtend b' r1 r2) =
        (k : ℝ) * muPB k b' + (Qone k b' + 2 * Qtwo k b' + 2 * Qge3 k b')
          - minRevObj (Qone k b') (Qtwo k b') (Qge3 k b') (r1, r2) ∧
    (∀ φ : ℝ, deltaPB k (twoBiasExtend b' r1 r2) = φ ↔
        (r1, r2) ∈ minRevFeasible (Qone k b') (Qtwo k b') (Qge3 k b') φ) ∧
    (∀ φ : ℝ, ∀ s : ℝ × ℝ,
        (r1, r2) ∈ minRevFeasible (Qone k b') (Qtwo k b') (Qge3 k b') φ →
        s ∈ minRevFeasible (Qone k b') (Qtwo k b') (Qge3 k b') φ →
        (muPB k (twoBiasExtend b' r1 r2) ≤ muPB k (twoBiasExtend b' s.1 s.2) ↔
          minRevObj (Qone k b') (Qtwo k b') (Qge3 k b') s ≤
            minRevObj (Qone k b') (Qtwo k b') (Qge3 k b') (r1, r2))) := by
  obtain ⟨hδ, hμ⟩ := parts12 k m hk b' r1 r2
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨hδ, hμ, fun φ => ?_, fun φ s _ hs => ?_⟩
  · simp only [minRevFeasible, Set.mem_ofPred_eq, hδ]
    constructor
    · intro h; exact ⟨hr1, hr2, by linarith⟩
    · rintro ⟨-, -, h⟩; linarith
  · have hμs := (parts12 k m hk b' s.1 s.2).2
    rw [← mul_le_mul_iff_of_pos_left hkpos, hμ, hμs]
    constructor <;> intro h <;> linarith
