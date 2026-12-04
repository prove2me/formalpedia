-- Prove2me | solution 1 for Formalism.L2.twInOf_ok_iff_fullRk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:21:55.517204+00:00
-- url     : https://prove2.me/submissions/4b58d69e-ab00-4dbe-b394-2dbe2f5f11a2

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_5c.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGoodPlacesEveryConjugate
import Definitions.hex_b1.hex_91.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_Choice
import Theorems.hex_69.hex_17.Thm_Formalism_L2_twInOf_ok_iff
import Theorems.hex_4b.hex_8d.Thm_Formalism_L2_exists_basisOf_of_fg
import Theorems.hex_e8.hex_e2.Thm_Formalism_L2_theta_span_fg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open Formalism Formalism.L2
variable {D : D7} {C : NChoice D} {I : TwIn D} {Av : TwAv D}
variable (D : D7)
namespace Formalism.L2
theorem _root_.solution (E : IntegralHeckeForms.XD D) (h7 : IntegralHeckeForms.adm7 D E) (N0 : D.ntw.Tw → ℕ) (i : D.ntw.Tw)
    (hi : D.ntw.NonzeroIndexPlace i) :
    (twInOf D E N0).Ok i ↔ ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b : Bool,
      IntegralHeckeForms.FullRk D.nexp E i j b (IntegralHeckeForms.SgJ D.nexp E i j b) := by
  rw [twInOf_ok_iff]
  exact ⟨fun h j hj b => (h j hj b).1,
    fun h j hj b => ⟨h j hj b, exists_basisOf_of_fg D i j b _ (theta_span_fg D E h7 i hi j hj b)⟩⟩
end Formalism.L2
