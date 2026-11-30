-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.isTwist_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:01:39.099669+00:00
-- url     : https://prove2.me/submissions/a9f8b690-9f90-4fea-b1a2-ebc5246f3328

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Theorems.hex_66.hex_e1.Thm_Formalism_L2_Host_isClsF_one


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
theorem _root_.solution (S : Set ℕ) : IsTwist H S 1 :=
  ⟨⟨1, one_pos, one_pow 1⟩, isClsF_one.triv, fun _ _ _ _ => rfl, fun v hv => absurd (isClsF_one.unr v) hv⟩
end GlobalTheory.Mem.Chr
