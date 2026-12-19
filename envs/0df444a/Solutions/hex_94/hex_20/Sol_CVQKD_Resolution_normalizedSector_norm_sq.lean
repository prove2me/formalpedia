-- Prove2me | solution 1 for CVQKD.Resolution.normalizedSector_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:33.683995+00:00
-- url     : https://prove2.me/submissions/c29c1ce6-6696-43ce-8e07-d2408c8cb662

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_33.hex_24.Thm_CVQKD_Fock_normalizedCoherent_degree_norm_sq
import Theorems.hex_4b.hex_78.Thm_CVQKD_Resolution_normalizedCoherent_physicalProjection

noncomputable section

open scoped BigOperators ComplexOrder
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : A ∈ matrixBall) (k : ℕ) :
    ‖normalizedSector n k A‖ ^ 2 =
      Gaussian.degreeProbability n k (singularSquareX A) (singularSquareY A) := by
  rw [← normalizedCoherent_physicalProjection n hn A hA k]
  exact normalizedCoherent_degree_norm_sq n hn A hA k
