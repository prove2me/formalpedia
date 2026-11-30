-- Prove2me | solution 1 for Auto.aux_nonWhitneyCorrection_frequency_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:13:42.073714+00:00
-- url     : https://prove2.me/submissions/60b77eb5-56c3-4124-8c82-6b18151548d1

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_60.hex_94.Thm_Auto_aux_nonWhitneyCorrection_planeFourier_support
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (a : ℤ → ℝ) (ha : SpacedSequence a) (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1) (j : ℤ) :
    Function.support (aux_planeFourier (aux_nonWhitneyCorrection phi0 phi1 a j)) ⊆
      {z : EuclideanSpace ℝ (Fin 2) |
        |z 0 + z 1| ≤ (2 : ℝ)⁻¹ * (aux_nonWhitneyBase a (j - 1))⁻¹} := by
  have hsource := aux_nonWhitneyCorrection_planeFourier_support a ha phi0 phi1 hpair j
  intro z hz
  have hbound : |z 0 + z 1| ≤ 2 * (a (j - 1))⁻¹ := by
    apply hsource
    exact hz
  calc
    |z 0 + z 1| ≤ 2 * (a (j - 1))⁻¹ := hbound
    _ = (2 : ℝ)⁻¹ * (aux_nonWhitneyBase a (j - 1))⁻¹ := by
      unfold aux_nonWhitneyBase
      field_simp [ne_of_gt (aux_spacedSequence_pos ha (j - 1))]
      ring
end Auto
