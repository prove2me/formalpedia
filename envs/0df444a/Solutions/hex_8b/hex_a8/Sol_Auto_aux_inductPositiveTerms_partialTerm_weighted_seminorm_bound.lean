-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.partialTerm_weighted_seminorm_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:37:10.537623+00:00
-- url     : https://prove2.me/submissions/c0854c84-18c7-4b54-bf57-55e802da30c5

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_52.hex_e1.Thm_Auto_aux_inductPositiveTerms_augmentedDeltaRpowLe
public import Theorems.hex_cc.hex_0f.Thm_Auto_aux_inductPositiveTerms_partialTerm_seminorm_le_branch_sum
public import Theorems.hex_c7.hex_3b.Thm_Auto_aux_inductPositiveTerms_gaussianWeight_card_factor
public import Theorems.hex_d6.hex_00.Thm_Auto_aux_gaussianDominationWeight_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
open Auto.aux_inductPositiveTerms
namespace Auto.aux_inductPositiveTerms
theorem _root_.solution
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) {C : ℝ}
    (hC : 1 ≤ C)
    (hIPT : InductPositiveTerms n (k + 1) C (by omega) (by omega) hC)
    (γ : GeometricParameters n) (hγ : γ.k = k)
    (i : Fin γ.k) (ι : MultiplierIndex γ)
    (w : aux_GaussianDominationWitness γ (by simpa [hγ] using hkn) i ι
      C_gaussianDominationCombined)
    (N : ℕ) :
    kernelSequenceSeminorm n (γ.k + 1) (by omega) (by omega)
      (fun j => tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
        (gaussianPartialTerm γ i ι w C_gaussianDominationCombined N j)
        (sigmaMultiplier γ ι i j)) ≤
      ENNReal.ofReal
        (C_inductPositiveTermsImplyIncreaseData * C *
          Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) *
          (1 + (ι.1.1.natAbs : ℝ)) ^ (2 : ℕ) *
          Real.rpow (geometricDelta γ : ℝ)
            (2 - (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 2)) *
          (aux_gaussianDominationWeight (finTwoNatEnum N) *
            (1 + (aux_natPairWeight (finTwoNatEnum N) : ℝ)) ^ (2 : ℕ)) / (2 : ℝ) ^ (10 : ℕ)) := by
  classical
  let m : Fin 2 → ℕ := finTwoNatEnum N
  let c : ℝ := C_gaussianDominationCombined *
    Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) *
    aux_gaussianDominationWeight m
  let a : ℝ := 2 - (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 2)
  let D : ℝ := Real.rpow (geometricDelta γ : ℝ) a
  let H : ℝ := (1 + (ι.1.1.natAbs : ℝ)) ^ (2 : ℕ)
  let A : ℝ := (1 + C_gaussianDominationCombinedDistance : ℝ) ^ (2 : ℕ)
  let W : (Fin 2 → ℕ) → ℝ := fun q =>
    aux_gaussianDominationWeight q *
      (1 + (aux_natPairWeight q : ℝ)) ^ (2 : ℕ)
  have hc : 0 ≤ c := by
    dsimp [c]
    apply mul_nonneg
    · apply mul_nonneg
      · unfold C_gaussianDominationCombined
        positivity
      · exact Real.rpow_nonneg (by norm_num) _
    · exact aux_gaussianDominationWeight_nonneg _
  have hC0 : 0 ≤ C := by linarith
  have hA : 0 ≤ A := by
    dsimp [A]
    norm_num [C_gaussianDominationCombinedDistance]
  have hD : 0 ≤ D := by
    dsimp [D]
    exact Real.rpow_nonneg (by positivity) _
  have hH : 0 ≤ H := by
    dsimp [H]
    positivity
  have hW (q : Fin 2 → ℕ) : 0 ≤ W q := by
    dsimp [W]
    exact mul_nonneg (aux_gaussianDominationWeight_nonneg q) (sq_nonneg _)
  have hbranch := partialTerm_seminorm_le_branch_sum
    hk hkn hC hIPT γ hγ i ι w N
  have hdelta (b : {b // b ∈ w.B}) :
      Real.rpow (geometricDelta
        (aux_augmentedIncreaseParameters γ i ι w b.1 b.2 m) : ℝ) a ≤
        A * D * H * (1 + (aux_natPairWeight m : ℝ)) ^ (2 : ℕ) := by
    dsimp [a, A, D, H]
    simpa [hγ] using
      (augmentedDeltaRpowLe γ i ι w b.1 b.2 m)
  have hreal (b : {b // b ∈ w.B}) :
      C * Real.rpow (geometricDelta
        (aux_augmentedIncreaseParameters γ i ι w b.1 b.2 m) : ℝ) a ≤
      C * (A * D * H * (1 + (aux_natPairWeight m : ℝ)) ^ (2 : ℕ)) :=
    mul_le_mul_of_nonneg_left (hdelta b) hC0
  calc
    _ ≤ ∑ b : {b // b ∈ w.B}, ENNReal.ofReal c *
        ENNReal.ofReal (C * Real.rpow
          (geometricDelta (aux_augmentedIncreaseParameters γ i ι w b.1 b.2 m) : ℝ) a) := by
      simpa [c, m, a] using hbranch
    _ ≤ ∑ b : {b // b ∈ w.B}, ENNReal.ofReal c *
        ENNReal.ofReal (C * (A * D * H *
          (1 + (aux_natPairWeight m : ℝ)) ^ (2 : ℕ))) := by
      apply Finset.sum_le_sum
      intro b _
      exact mul_le_mul_of_nonneg_left
        (ENNReal.ofReal_le_ofReal (hreal b)) bot_le
    _ = ENNReal.ofReal (∑ b : {b // b ∈ w.B},
        c * (C * (A * D * H *
          (1 + (aux_natPairWeight m : ℝ)) ^ (2 : ℕ)))) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_congr rfl
        intro b _
        rw [ENNReal.ofReal_mul hc]
      · intro b _
        exact mul_nonneg hc
          (mul_nonneg hC0
            (mul_nonneg (mul_nonneg (mul_nonneg hA hD) hH) (sq_nonneg _)))
    _ ≤ ENNReal.ofReal
        (C_gaussianDominationCombined *
          Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) * C * A * D * H *
          (C_gaussianDominationCombinedCard * W m)) := by
      apply ENNReal.ofReal_le_ofReal
      have hfactor : 0 ≤ C_gaussianDominationCombined *
          Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) * C * A * D * H := by
        apply mul_nonneg
        · apply mul_nonneg
          · apply mul_nonneg
            · apply mul_nonneg
              · apply mul_nonneg
                · unfold C_gaussianDominationCombined
                  positivity
                · exact Real.rpow_nonneg (by norm_num) _
              · exact hC0
            · exact hA
          · exact hD
        · exact hH
      calc
        (∑ b : {b // b ∈ w.B}, c * (C * (A * D * H *
          (1 + (aux_natPairWeight m : ℝ)) ^ (2 : ℕ)))) =
          (C_gaussianDominationCombined *
            Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) * C * A * D * H) *
            (∑ b : {b // b ∈ w.B}, W m) := by
              dsimp [c, W]
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro b _
              ring
        _ ≤ (C_gaussianDominationCombined *
            Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) * C * A * D * H) *
            (C_gaussianDominationCombinedCard * W m) :=
              mul_le_mul_of_nonneg_left
                (gaussianWeight_card_factor γ i ι w m) hfactor
    _ = _ := by
      unfold C_inductPositiveTermsImplyIncreaseData
      dsimp [A, D, H, W, a, m]
      ring_nf
end Auto.aux_inductPositiveTerms
