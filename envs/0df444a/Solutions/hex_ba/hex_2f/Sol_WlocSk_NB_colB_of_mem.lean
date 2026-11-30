-- Prove2me | solution 1 for WlocSk.NB.colB_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:01:14.809753+00:00
-- url     : https://prove2.me/submissions/7f973285-3c57-476b-b37d-ab73d9d02056

import Definitions.hex_30.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ColOfLeftInv
import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Theorems.hex_0a.hex_af.Thm_WlocSk_NB_colB_of
import Theorems.hex_0b.hex_2d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_nset_iff
import Theorems.hex_ca.hex_30.Thm_WlocSk_UnitaryGroupBasics_nset_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants
noncomputable section
open WlocSk WlocSk.NB
variable {k r : ℕ}
namespace WlocSk.NB
theorem _root_.solution {g : Mx k r} (hg : g ∈ Nset k r) : ColB g :=
  colB_of ((UnitaryGroupBasics.nset_iff g).1 hg).2
end WlocSk.NB
