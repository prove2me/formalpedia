-- Prove2me | solution 1 for GlobalTheory.T.lieMult_iff_finrank_simultaneousEigenSubmodule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T23:28:43.612957+00:00
-- url     : https://prove2.me/submissions/6f53cb87-8274-45cb-a42d-5990dff0dccd

import Mathlib
import Definitions.hex_0e.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieMultIffFinrankSimultaneousEigenSubmodule
import Mathlib
import Definitions.hex_9e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatActApply
import Definitions.hex_5f.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeA
import Definitions.hex_2f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieMultIffFinrankSimultaneousEigenSubmoduleStatement
import Theorems.hex_56.hex_07.Thm_GlobalTheory_UPel_HT_LieLin_lieMult_iff_finrank
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] (S : Scheme.{0}) (G : Over S) [GrpObj G] [IsCommMonObj G]
  (act : ReciprocityTheory.ChartRestriction.G.Geo.Tor.OAct O G) (k : Type) [Field k] (t : Sp k ⟶ S) (τ : O →+* k) (m : ℕ),
    Module.Finite k (ReciprocityTheory.ChartRestriction.G.PullbackSections.TanM t G) →
      (LieMult act t τ m ↔ Module.finrank k (eigSub (ReciprocityTheory.ChartRestriction.G.PullbackSections.actR (x0 := t) (S := k) act) τ) = m) := by
  first | exact @GlobalTheory.UPel.HT.LieLin.lieMult_iff_finrank | exact GlobalTheory.UPel.HT.LieLin.lieMult_iff_finrank | (intros; apply GlobalTheory.UPel.HT.LieLin.lieMult_iff_finrank <;> assumption)
end _root_.GlobalTheory.T
