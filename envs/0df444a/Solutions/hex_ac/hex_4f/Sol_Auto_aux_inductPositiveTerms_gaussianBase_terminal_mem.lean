-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.gaussianBase_terminal_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:35:05.632032+00:00
-- url     : https://prove2.me/submissions/10351869-d3a3-4ed3-8cfb-55334e65bad3

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_d2.hex_56.Thm_Auto_aux_sMultiplierTensorSquare_memDoubleSequence
public import Theorems.hex_d5.hex_c7.Thm_Auto_aux_inductPositiveTerms_gaussianBase_tensorSquareExtension_eq_sandwich
public import Theorems.hex_20.hex_f8.Thm_Auto_sandwichKernel_memKernelSequence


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
    MemKernelSequence (γ.k + 1)
      (fun j => tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
        (gaussianBase γ i ι w b m j) (sigmaMultiplier γ ι i j)) := by
  intro j
  change MemW0 (tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
    (gaussianBase γ i ι w b m j) (sigmaMultiplier γ ι i j))
  rw [gaussianBase_tensorSquareExtension_eq_sandwich γ i ι w b hb m j]
  exact sandwichKernel_memKernelSequence
    (aux_augmentedIncreaseParameters γ i ι w b hb m)
    (aux_sMultiplierTensorSquare
      (aux_augmentedIncreaseParameters γ i ι w b hb m))
    (aux_sMultiplierTensorSquare_memDoubleSequence
      (aux_augmentedIncreaseParameters γ i ι w b hb m))
    (Fin.last γ.k) j
end Auto.aux_inductPositiveTerms
