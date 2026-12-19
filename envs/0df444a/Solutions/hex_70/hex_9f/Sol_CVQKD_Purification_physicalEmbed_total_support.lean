-- Prove2me | solution 1 for CVQKD.Purification.physicalEmbed_total_support
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:56.787939+00:00
-- url     : https://prove2.me/submissions/cae5aa67-6392-4d8e-b0ee-328c85f616e9

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_ef.hex_99.Def_CVQKD_Invariant_PhysicalInterfaces
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_97.hex_09.Def_CVQKD_Purification_PhysicalEmbedding
import Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_f9.hex_2f.Thm_CVQKD_Invariant_separate_cutoffs_imply_total
import Theorems.hex_e9.hex_73.Thm_CVQKD_Purification_physicalEmbed_separate_supports

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical TensorProduct
open CVQKD
open CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.Resolution

theorem solution (n K : ℕ)
    (x : EuclideanSpace ℂ (ABIndex n K × ABIndex n K)) :
    physicalPhotonCutoff n (2 * K) (physicalEmbed n K x) = physicalEmbed n K x := by
  exact separate_cutoffs_imply_total n K _
    (physicalEmbed_separate_supports n K x).1 (physicalEmbed_separate_supports n K x).2
