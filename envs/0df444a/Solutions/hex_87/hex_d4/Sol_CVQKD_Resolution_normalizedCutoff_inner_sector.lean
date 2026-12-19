-- Prove2me | solution 1 for CVQKD.Resolution.normalizedCutoff_inner_sector
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:32.464711+00:00
-- url     : https://prove2.me/submissions/2aa9d27c-8550-4d29-8f6b-2b927fa440e7

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_dc.hex_31.Thm_CVQKD_Resolution_pairSector_inner_eq_zero

noncomputable section

open scoped BigOperators ComplexOrder
open MvPolynomial
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (n K k : ℕ) (A : ParameterMatrix)
    (hk : k ≤ K) (u : PhysicalSpace n) (hu : u ∈ pairSector n k) :
    inner ℂ (normalizedCutoff n K A) u = inner ℂ (normalizedSector n k A) u := by
  classical
  rw [normalizedCutoff, sum_inner]
  apply Finset.sum_eq_single k
  · intro l _ hl
    exact pairSector_inner_eq_zero hl _ _ (normalizedSector_mem_pairSector n l A) hu
  · intro h
    exact (h (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk)).elim
