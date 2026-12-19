-- Prove2me | solution 1 for CVQKD.Operator.finiteEnergyOperatorDomination
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:22:47.116959+00:00
-- url     : https://prove2.me/submissions/1602cf4b-d4ca-4388-b120-cc1a00be1316

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_86.hex_33.Def_CVQKD_Operator_RadialPushforward
import Definitions.hex_62.hex_1a.Def_CVQKD_Operator_SectorDefect
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_8e.hex_4f.Thm_CVQKD_Gaussian_scalar_radial_tail
import Theorems.hex_f1.hex_00.Thm_CVQKD_Operator_integrable_coherentRankOne
import Theorems.hex_d0.hex_d3.Thm_CVQKD_Operator_integrable_diagonal_rankOne
import Theorems.hex_3c.hex_f1.Thm_CVQKD_Operator_integral_omitted_normalizedSector_norm_sq
import Theorems.hex_41.hex_6e.Thm_CVQKD_Operator_sector_lower_bound_of_omitted_norm_le
import Theorems.hex_28.hex_dc.Thm_CVQKD_Operator_truncatedOperator_lower_bound_of_sector

noncomputable section

section
/-! Unconditional finite-energy domination for the actual pair cutoff and the
FULL normalized coherent family. Every radial, projected-resolution, trace and
truncated-block premise is discharged by the imported proved results. -/

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

/-- Direct instantiation of the completed scalar radial-tail theorem. -/
private theorem omittedProjectedNorm_le_errorBound (n : ℕ) (hn : 4 ≤ n) (k K : ℕ)
    (hk : k ≤ K) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    (∫ A in (truncatedDomain η)ᶜ, ‖normalizedSector n k A‖ ^ 2
      ∂manuscriptMeasure n) ≤ errorBound n K η := by
  rw [integral_omitted_normalizedSector_norm_sq hn k η]
  exact Gaussian.scalar_radial_tail hn hk hη0 hη1
end CVQKD.Operator
end

/-! Unconditional finite-energy domination for the actual pair cutoff and the
FULL normalized coherent family. Every radial, projected-resolution, trace and
truncated-block premise is discharged by the imported proved results. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem solution (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    (1 - errorBound n K η) • pairCutoffProjection n K ≤ truncatedOperator n η ∧
    ∀ h : PhysicalSpace n,
      Integrable (fun A => ‖inner ℂ (normalizedCoherent n A) h‖ ^ 2)
        (truncatedMeasure n η) ∧
      (1 - errorBound n K η) * ‖pairCutoffProjection n K h‖ ^ 2 ≤
        ∫ A, ‖inner ℂ (normalizedCoherent n A) h‖ ^ 2 ∂truncatedMeasure n η := by
  have hdom := truncatedOperator_lower_bound_of_sector n hn K hη1 (1 - errorBound n K η)
    (fun k hk u hu => sector_lower_bound_of_omitted_norm_le n hn k hη1
      (omittedProjectedNorm_le_errorBound n hn k K hk hη0 hη1) u hu)
  refine ⟨hdom.1, fun h => ⟨?_, hdom.2 h⟩⟩
  have hi := integrable_diagonal_rankOne (ψ := normalizedCoherent n)
    (by convert! integrable_coherentRankOne n (by omega) hη1 using 1) h
  simpa only [norm_inner_symm h] using hi
