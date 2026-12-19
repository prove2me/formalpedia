-- Prove2me | solution 1 for CVQKD.Resolution.normalizedCoherent_physicalProjection
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:44.141023+00:00
-- url     : https://prove2.me/submissions/197b5295-8429-4f8f-98ee-5f9cc17e6b71

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_e8.hex_54.Thm_CVQKD_Fock_unnormalizedCoherent_degree

noncomputable section

open scoped BigOperators ComplexOrder
open MvPolynomial
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : A ∈ matrixBall) (k : ℕ) :
    occupationProjection (fun d : Occupation (PhysicalModes n) => d.degree = 2 * k)
      (normalizedCoherent n A) = normalizedSector n k A := by
  rw [normalizedCoherent, ContinuousLinearMap.map_smul_of_tower,
    unnormalizedCoherent_degree n hn A hA k]
  rfl
