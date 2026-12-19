-- Prove2me | solution 1 for CVQKD.Operator.tendsto_normalizedCutoff
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:30.983464+00:00
-- url     : https://prove2.me/submissions/2e45bf38-aeae-4ac1-91bd-6c21cb6f342c

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_c2.hex_ab.Thm_CVQKD_Fock_normalizedCoherent_phase_series

noncomputable section

open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise Topology
open MeasureTheory Set Filter
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem solution (n : ℕ) (hn : 0 < n)
    (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    Tendsto (fun K => normalizedCutoff n K A) atTop (𝓝 (normalizedCoherent n A)) := by
  have h := (normalizedCoherent_phase_series n hn A hA 1 (by simp)).tendsto_sum_nat
  have hc := h.comp (tendsto_add_atTop_nat 1)
  simpa only [one_pow, one_smul, coherentPrefactor, normalizedSector,
    normalizedCutoff, Function.comp_def] using hc
