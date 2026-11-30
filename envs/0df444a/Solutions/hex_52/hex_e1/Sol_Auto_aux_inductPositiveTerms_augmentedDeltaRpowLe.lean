-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.augmentedDeltaRpowLe
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:33:23.918356+00:00
-- url     : https://prove2.me/submissions/18d63bb3-b952-4b64-bffc-bb56bfae795f

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_e3.hex_42.Thm_Auto_aux_geometricDelta_augmentedIncreaseParameters_le
public import Theorems.hex_91.hex_88.Thm_Auto_aux_inductPositiveTerms_rpowGrowthBound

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
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (b : ℕ) (hb : b ∈ w.B) (m : Fin 2 → ℕ) :
    Real.rpow
        (geometricDelta (aux_augmentedIncreaseParameters γ i ι w b hb m) : ℝ)
        (2 - (2 : ℝ) ^ ((γ.k : ℤ) - (n : ℤ) + 2)) ≤
      (1 + C_gaussianDominationCombinedDistance : ℝ) ^ (2 : ℕ) *
          Real.rpow (geometricDelta γ : ℝ)
            (2 - (2 : ℝ) ^ ((γ.k : ℤ) - (n : ℤ) + 2)) *
          (1 + (ι.1.1.natAbs : ℝ)) ^ (2 : ℕ) *
          (1 + (aux_natPairWeight m : ℝ)) ^ (2 : ℕ) := by
  let a : ℝ := 2 - (2 : ℝ) ^ ((γ.k : ℤ) - (n : ℤ) + 2)
  have hn : 1 ≤ n := γ.one_le_k.trans (hkn.trans (Nat.sub_le _ _))
  have hkn0 : γ.k + 1 ≤ n := (Nat.le_sub_iff_add_le hn).mp hkn
  have hknz : ((γ.k + 1 : ℕ) : ℤ) ≤ (n : ℤ) := by
    exact_mod_cast hkn0
  push_cast at hknz
  have hindex : (γ.k : ℤ) - (n : ℤ) + 2 ≤ 1 := by omega
  have hpow : (2 : ℝ) ^ ((γ.k : ℤ) - (n : ℤ) + 2) ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (1 : ℤ) :=
        zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) hindex
      _ = 2 := by norm_num
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have ha2 : a ≤ 2 := by
    have hpow0 : 0 ≤ (2 : ℝ) ^ ((γ.k : ℤ) - (n : ℤ) + 2) := by positivity
    dsimp [a]
    linarith
  have hA : (1 : ℝ) ≤ 1 + C_gaussianDominationCombinedDistance := by
    norm_num [C_gaussianDominationCombinedDistance]
  have hD_nat : 1 ≤ geometricDelta γ := by
    unfold geometricDelta
    omega
  have hD : (1 : ℝ) ≤ (geometricDelta γ : ℝ) := by exact_mod_cast hD_nat
  have hdelta_nat := aux_geometricDelta_augmentedIncreaseParameters_le γ i ι w b hb m
  have hdelta :
      (geometricDelta (aux_augmentedIncreaseParameters γ i ι w b hb m) : ℝ) ≤
        (1 + C_gaussianDominationCombinedDistance : ℝ) *
          ((geometricDelta γ : ℝ) + (ι.1.1.natAbs : ℝ) +
            (aux_natPairWeight m : ℝ)) := by
    exact_mod_cast hdelta_nat
  change (geometricDelta (aux_augmentedIncreaseParameters γ i ι w b hb m) : ℝ) ^ a ≤ _
  calc
    _ ≤ ((1 + C_gaussianDominationCombinedDistance : ℝ) *
          ((geometricDelta γ : ℝ) + (ι.1.1.natAbs : ℝ) +
            (aux_natPairWeight m : ℝ))) ^ a :=
      Real.rpow_le_rpow (by positivity) hdelta ha0
    _ ≤ (1 + C_gaussianDominationCombinedDistance : ℝ) ^ (2 : ℕ) *
          (geometricDelta γ : ℝ) ^ a * (1 + (ι.1.1.natAbs : ℝ)) ^ (2 : ℕ) *
          (1 + (aux_natPairWeight m : ℝ)) ^ (2 : ℕ) := by
      exact rpowGrowthBound
        (1 + C_gaussianDominationCombinedDistance : ℝ) (geometricDelta γ : ℝ)
        (ι.1.1.natAbs : ℝ) (aux_natPairWeight m : ℝ) a hA hD
        (by positivity) (by positivity) ha0 ha2
end Auto.aux_inductPositiveTerms
