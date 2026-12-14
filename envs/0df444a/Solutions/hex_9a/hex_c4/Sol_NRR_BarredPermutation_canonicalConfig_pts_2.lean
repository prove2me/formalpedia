-- Prove2me | solution 2 for NRR.BarredPermutation.canonicalConfig_pts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:46.934821+00:00
-- url     : https://prove2.me/submissions/e2b4fd54-d480-4d93-b54d-a827edbc012d

import Mathlib
import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
import Definitions.hex_fc.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CanonicalConfiguration
set_option autoImplicit true
open NRR
variable {p : ℕ}
open NRR.BarredPermutation
theorem solution
    (c : BarredPermutation p) (i : Fin p) :
    c.canonicalConfig.pts i = c.canonicalPoint i := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold c.canonicalConfig.pts; try unfold c.canonicalPoint; first | rfl | omega | ring | norm_num | simp_all | grind)
