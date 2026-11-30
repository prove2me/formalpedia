-- Prove2me | solution 1 for SphereOddDegree.not_even_iff_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:41:54.569039+00:00
-- url     : https://prove2.me/submissions/7a6f7e94-4b96-4b79-b285-aa768b5076fa

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (z : ℤ) : ¬ Even z ↔ Odd z :=
  Int.not_even_iff_odd
end SphereOddDegree
