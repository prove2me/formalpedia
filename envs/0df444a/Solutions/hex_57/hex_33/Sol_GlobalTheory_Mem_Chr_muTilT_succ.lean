-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.muTilT_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:11:45.478197+00:00
-- url     : https://prove2.me/submissions/90f95afd-85b9-414c-83d1-bc95ba5576a9

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
namespace GlobalTheory.Mem.Chr
theorem _root_.solution (mu : Fin R.m → HChar H.E) (j : Fin R.m) : muTilT H mu (j.1 + 1) = tildeD H (mu j) := by
  unfold muTilT
  rw [dif_pos ⟨Nat.le_add_left 1 j.1, j.2⟩]
  rfl
end GlobalTheory.Mem.Chr
