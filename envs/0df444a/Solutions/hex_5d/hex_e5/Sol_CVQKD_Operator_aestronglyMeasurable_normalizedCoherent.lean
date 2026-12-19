-- Prove2me | solution 1 for CVQKD.Operator.aestronglyMeasurable_normalizedCoherent
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:54.680162+00:00
-- url     : https://prove2.me/submissions/5c05f671-1502-434a-9657-0c411d1fb90c

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_72.hex_f9.Def_CVQKD_Resolution_Integrability
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_e1.hex_9e.Thm_CVQKD_Operator_ae_mem_matrixBall_truncatedMeasure
import Mathlib.Data.Finsupp.Encodable

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal CVQKD.Resolution Matrix.Norms.Elementwise Topology
open MeasureTheory Filter
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem solution (n : ℕ) (hn : 0 < n)
    {η : ℝ} (hη : η < 1) :
    AEStronglyMeasurable (normalizedCoherent n) (truncatedMeasure n η) := by
  apply aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (f := fun K A => coherentPrefactor n A • ∑ k ∈ Finset.range K, coherentSector n k A)
  · intro K
    have hc : Continuous (fun A : ParameterMatrix =>
        coherentPrefactor n A • ∑ k ∈ Finset.range K, coherentSector n k A) := by
      exact ((continuous_normalizingDeterminant.sqrt).pow n).smul
        (continuous_finsetSum _ (fun k _ => continuous_coherentSector n k))
    exact hc.aestronglyMeasurable
  · filter_upwards [ae_mem_matrixBall_truncatedMeasure n hη] with A hA
    exact (tendsto_unnormalizedCoherent n hn A hA).const_smul (coherentPrefactor n A)
