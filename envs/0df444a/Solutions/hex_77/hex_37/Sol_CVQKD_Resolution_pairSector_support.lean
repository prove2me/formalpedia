-- Prove2me | solution 1 for CVQKD.Resolution.pairSector_support
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:45.595731+00:00
-- url     : https://prove2.me/submissions/84bd0866-24b4-457f-8498-f880afa86597

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_5a.hex_84.Thm_CVQKD_Resolution_pairSector_le_physicalDegree

noncomputable section

open scoped BigOperators ComplexOrder
open MvPolynomial
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (n k : ℕ) (u : PhysicalSpace n) (hu : u ∈ pairSector n k)
    (d : Occupation (PhysicalModes n)) (hd : d.degree ≠ 2 * k) : u d = 0 :=
  pairSector_le_physicalDegree n k hu d hd
