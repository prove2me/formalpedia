-- Prove2me | solution 1 for NRR.BarredPermutation.canonicalConfig_pts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:15:30.78899+00:00
-- url     : https://prove2.me/submissions/cf8a1fcc-ac7c-4c9e-ab82-46203b315788

import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
import Definitions.hex_fc.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CanonicalConfiguration

set_option autoImplicit true
open NRR
variable {p : ℕ}
open NRR.BarredPermutation
namespace NRR.BarredPermutation
theorem _root_.solution
    (c : BarredPermutation p) (i : Fin p) :
    c.canonicalConfig.pts i = c.canonicalPoint i :=
  rfl
end NRR.BarredPermutation
