-- Prove2me | solution 1 for Formalism.L2.exists_basisOf_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:21:45.367889+00:00
-- url     : https://prove2.me/submissions/5b53488f-7aba-4b1f-a0ce-1755916ec720

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_5c.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGoodPlacesEveryConjugate
import Definitions.hex_b1.hex_91.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_Choice
import Theorems.hex_93.hex_5a.Thm_Formalism_L2_th_all_fg
import Theorems.hex_4b.hex_8d.Thm_Formalism_L2_exists_basisOf_of_fg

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
theorem _root_.solution (i : D.ntw.Tw) (j : ℕ) (b : Bool) :
    ∃ S, IntegralHeckeForms.BasisOf D.nexp i j b ((IntegralHeckeForms.ExpDat.all D.nexp).Dat0 i j b) S := exists_basisOf_of_fg D i j b _ (th_all_fg D i j b)
end Formalism.L2
