-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.isCompact_Gamma0Level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:49:46.818227+00:00
-- url     : https://prove2.me/submissions/1a2d4766-3104-4309-a75b-505a27542243

import Mathlib
import Definitions.hex_1b.hex_13.Def_GroundTheory_AutomorphicForms_GL2Classical_Adelic
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
import Definitions.hex_44.hex_9d.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeCosets
import Theorems.hex_6f.hex_db.Thm_GroundTheory_Automorphic_AdelicGLn_isCompact_integralFiniteGL
import Theorems.hex_69.hex_e7.Thm_GroundTheory_Automorphic_GL2Classical_Gamma0Level_le_integralFiniteGL
import Theorems.hex_1c.hex_b6.Thm_GroundTheory_Automorphic_GL2Classical_isOpen_Gamma0Level


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GroundTheory.Global
open scoped Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable (N : ℕ) [NeZero N]
variable (p : ℕ) [NeZero p]
variable [Fact p.Prime]
omit [Fact p.Prime]
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution : IsCompact (Gamma0Level N : Set (FiniteAdelicGL ℚ 2)) :=
  (isCompact_integralFiniteGL ℚ 2).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (isOpen_Gamma0Level N)) (Gamma0Level_le_integralFiniteGL N)
end GroundTheory.Automorphic.GL2Classical
