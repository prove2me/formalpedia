-- Prove2me | solution 1 for UpperTheory.V.Af.isCompact_KLev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:40:01.812481+00:00
-- url     : https://prove2.me/submissions/9f20df22-27c3-4692-b2ac-9ddad18e97a2

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_30.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_KLevTop
import Theorems.hex_30.hex_1d.Thm_UpperTheory_V_Af_KLev_le_integral
import Theorems.hex_30.hex_ff.Thm_UpperTheory_V_Af_isOpen_KLev
import Theorems.hex_6f.hex_db.Thm_GroundTheory_Automorphic_AdelicGLn_isCompact_integralFiniteGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep
open UpperTheory UpperTheory.V UpperTheory.V.Af
variable {F : Type} [Field F] [NumberField F] {n M N : ℕ}
namespace UpperTheory.V.Af
theorem _root_.solution (hM : 1 ≤ M) : IsCompact (KLev F n M : Set (GL (Fin n) (Af F))) :=
  (GroundTheory.Automorphic.AdelicGLn.isCompact_integralFiniteGL F n).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (isOpen_KLev hM)) KLev_le_integral
end UpperTheory.V.Af
