-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.unitEmbedding_range_sup_finiteLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:59:44.37301+00:00
-- url     : https://prove2.me/submissions/ab74011f-6674-4736-bfa6-1c45d1f821eb

import Mathlib
import Definitions.hex_10.hex_2f.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDoubleCoset
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_43.hex_5c.Def_GroundTheory_AutomorphicForms_GL2Classical_ExistsIntOfMemIntegralFiniteAdeles

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable (N : ℕ) [NeZero N]
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution :
    (FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ).range ⊔ finiteLevel 0 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have := RationalIdeles.subsingleton_classGroup
  have h := (finiteQuotientEquivClassGroup ℚ).injective
    (Subsingleton.elim ((finiteQuotientEquivClassGroup ℚ) (QuotientGroup.mk x))
      ((finiteQuotientEquivClassGroup ℚ) 1))
  rwa [QuotientGroup.eq_one_iff] at h
end GroundTheory.Automorphic.GL2Classical
