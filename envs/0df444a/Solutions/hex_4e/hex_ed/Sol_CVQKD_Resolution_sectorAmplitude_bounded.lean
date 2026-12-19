-- Prove2me | solution 1 for CVQKD.Resolution.sectorAmplitude_bounded
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:50.30527+00:00
-- url     : https://prove2.me/submissions/75275bd4-665a-40db-8782-dba667e17ec4

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_85.hex_0a.Def_CVQKD_Resolution_AmplitudeAnalysis
import Definitions.hex_18.hex_74.Def_CVQKD_Resolution_SectorSpan
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure
import Theorems.hex_06.hex_19.Thm_CVQKD_Resolution_matrixBall_subset_closedBall

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise CVQKD.Resolution
open MeasureTheory Matrix Set
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (n k : ℕ) (u : PhysicalSpace n) :
    ∃ C : ℝ, ∀ A ∈ matrixBall, ‖inner ℂ u (coherentSector n k A)‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ParameterMatrix) 1).image
    (continuous_sectorAmplitude n k u)).isBounded.exists_norm_le
  exact ⟨C, fun A hA => hC _ (mem_image_of_mem _ (matrixBall_subset_closedBall hA))⟩
