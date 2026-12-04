-- Prove2me | solution 1 for Formalism.L2.twInAll_ok_iff_fullRk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:38:26.758531+00:00
-- url     : https://prove2.me/submissions/6f04a860-db12-441a-8a69-11cd45a1c53d

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_5c.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGoodPlacesEveryConjugate
import Definitions.hex_b1.hex_91.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_Choice
import Theorems.hex_2d.hex_95.Thm_Formalism_L2_twInAll_ok_iff
import Theorems.hex_7a.hex_a4.Thm_Formalism_L2_exists_basisOf_all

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
theorem _root_.solution (N0 : D.ntw.Tw → ℕ) (i : D.ntw.Tw) :
    (twInAll D N0).Ok i ↔ ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b : Bool,
      IntegralHeckeForms.FullRk D.nexp (IntegralHeckeForms.ExpDat.all D.nexp) i j b ((IntegralHeckeForms.ExpDat.all D.nexp).Dat0 i j b) := by
  rw [twInAll_ok_iff]
  exact ⟨fun h j hj b => (h j hj b).1, fun h j hj b => ⟨h j hj b, exists_basisOf_all D i j b⟩⟩
end Formalism.L2
