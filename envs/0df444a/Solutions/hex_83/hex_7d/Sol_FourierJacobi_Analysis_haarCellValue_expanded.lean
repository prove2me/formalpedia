-- Prove2me | solution 1 for FourierJacobi.Analysis.haarCellValue_expanded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:49:12.601829+00:00
-- url     : https://prove2.me/submissions/f4a2dda5-aec5-4fba-a03e-049ba8186935

import Definitions.hex_c0.hex_b0.Def_FourierJacobi_Analysis_HaarLatticePartition
import Definitions.hex_49.hex_0c.Def_FourierJacobi_Analysis_CoreParameters
import Definitions.hex_b0.hex_31.Def_FourierJacobi_Analysis_HaarCellValue
import Theorems.hex_44.hex_44.Thm_FourierJacobi_Analysis_haar_scale_rpow_coe
import Theorems.hex_f4.hex_90.Thm_FourierJacobi_Analysis_coreCentral_one
import Theorems.hex_23.hex_02.Thm_FourierJacobi_Analysis_coreCentral_two
import Theorems.hex_b7.hex_a2.Thm_FourierJacobi_Analysis_coreCentral_zero
import Theorems.hex_92.hex_4d.Thm_FourierJacobi_Analysis_coreScaleExponent_coe
import Theorems.hex_0f.hex_3b.Thm_FourierJacobi_Analysis_i0NegativeRowEquiv_val
import Theorems.hex_7d.hex_f5.Thm_FourierJacobi_Analysis_masterTerm_zero
import Theorems.hex_0d.hex_00.Thm_FourierJacobi_Analysis_shellMonomial_zero
import Theorems.hex_0e.hex_8d.Thm_FourierJacobi_Analysis_shell_height_eq
import Theorems.hex_26.hex_de.Thm_FourierJacobi_Analysis_weylKernelAtIndices_damping
import Theorems.hex_71.hex_f0.Thm_FourierJacobi_Valuations_actualEntryInteger_coe
import Theorems.hex_d8.hex_52.Thm_FourierJacobi_Valuations_actualMinorInteger_coe
import Theorems.hex_6f.hex_25.Thm_FourierJacobi_Valuations_localFieldValuation_zero
attribute [local simp] FourierJacobi.Analysis.coreCentral_one
attribute [local simp] FourierJacobi.Analysis.coreCentral_two
attribute [local simp] FourierJacobi.Analysis.coreCentral_zero
attribute [local simp] FourierJacobi.Analysis.coreScaleExponent_coe
attribute [local simp] FourierJacobi.Analysis.i0NegativeRowEquiv_val
attribute [local simp] FourierJacobi.Analysis.masterTerm_zero
attribute [local simp] FourierJacobi.Analysis.shellMonomial_zero
attribute [local simp] FourierJacobi.Valuations.actualEntryInteger_coe
attribute [local simp] FourierJacobi.Valuations.actualMinorInteger_coe
attribute [local simp] FourierJacobi.Valuations.localFieldValuation_zero



set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Algebra FourierJacobi.Valuations
set_option maxHeartbeats 2000000
namespace FourierJacobi.Analysis
theorem _root_.solution (q : ℝ) (hq : 0 < q) (a b d : ℂ)
    (T : ℝ) (hT : T ≠ 0) (r : ℤ) (i : LatticeIndex) :
    haarCellValue q a b d T r i =
      d ^ i.1 * (inverseSqrt q : ℂ) ^ (3 * i.1) *
        ((poincare (inverseSqrt q : ℂ))⁻¹ * ∑ w : Fin 8,
          weylWeights (inverseSqrt q : ℂ) a b w *
            (inverseSqrt q : ℂ) ^
              (3 * (cartanIndices r i.1 i.2.1 i.2.2.1 i.2.2.2).1 +
                4 * (cartanIndices r i.1 i.2.1 i.2.2.1 i.2.2.2).2) *
            ((T : ℂ) * weylU a b w) ^
              ((cartanIndices r i.1 i.2.1 i.2.2.1 i.2.2.2).1 / 2) *
            ((T : ℂ) * weylV a b w) ^
              (cartanIndices r i.1 i.2.1 i.2.2.1 i.2.2.2).2) := by
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT
  have hH := (shell_height_eq r i.1 i.2.1 i.2.2.1 i.2.2.2).symm
  have he : 6 * ((cartanIndices r i.1 i.2.1 i.2.2.1 i.2.2.2).1 / 2) =
      3 * (cartanIndices r i.1 i.2.1 i.2.2.1 i.2.2.2).1 := by
    unfold cartanIndices
    dsimp
    omega
  unfold haarCellValue
  rw [haar_scale_rpow_coe q hq, hH, mul_assoc]
  rw [weylKernelAtIndices_damping _ _ _ _ _ _ hT']
  rw [he]
end FourierJacobi.Analysis
