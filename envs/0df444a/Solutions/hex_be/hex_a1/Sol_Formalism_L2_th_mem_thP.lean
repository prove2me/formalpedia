-- Prove2me | solution 1 for Formalism.L2.th_mem_thP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:50:12.605771+00:00
-- url     : https://prove2.me/submissions/7d13f965-d043-45f6-b38f-8d0621c46a68

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_5c.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGoodPlacesEveryConjugate
import Definitions.hex_b1.hex_91.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_Choice
import Theorems.hex_c1.hex_83.Thm_Formalism_L2_twOK_triv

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
theorem _root_.solution (i : D.ntw.Tw) (j : ℕ) (b : Bool) (a : D.nexp.Dat i j b)
    (ha : a ∈ (IntegralHeckeForms.ExpDat.all D.nexp).Dat0 i j b) :
    (1 : D.ntw.Ok i 0) ⊗ₜ[D.ntw.O i] D.nexp.th i j b a ∈
      (D.nexp.MtLat i j b 0 ∅ 1).map (D.nexp.thP i j b 0 ∅ 1) := by
  have h := ha.2.2.2 0 ∅ 1 (twOK_triv D i 0)
  rw [D.nexp.thPsi_one] at h
  exact Set.singleton_subset_iff.1 h
end Formalism.L2
