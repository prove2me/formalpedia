-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.Rt.one_le_nV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:26:50.080431+00:00
-- url     : https://prove2.me/submissions/606ccc42-4361-4edd-9e12-0394db71db53

import Mathlib
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_e8.hex_08.Def_Development_DiscreteGroups_GlobalIrreducibility_LocTypeOfSerParamLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Rt
open Polynomial GlobalTheory.GLq GlobalTheory.GLp Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders GlobalTheory.SerSys
open scoped Classical
attribute [local instance] GlobalTheory.SerSys.factTypePrime
variable {g : ℕ} [Fact g.Prime]
namespace DiscreteGroups.sglob.DzType.Rt
theorem _root_.solution (D : D7) : 1 ≤ D.R.nV := by
  have ht : 0 < D.R.t := D.R.t_odd.pos
  unfold Formalism.BasicNotions.Ranks.nV
  omega
end DiscreteGroups.sglob.DzType.Rt
