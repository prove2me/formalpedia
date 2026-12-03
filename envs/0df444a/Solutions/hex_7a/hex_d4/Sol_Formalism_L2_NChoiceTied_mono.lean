-- Prove2me | solution 1 for Formalism.L2.NChoiceTied.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:05:49.942828+00:00
-- url     : https://prove2.me/submissions/047b3cd7-67f7-4909-afc2-0a2a9354e4c6

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_5c.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGoodPlacesEveryConjugate
import Definitions.hex_b1.hex_91.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_Choice
import Theorems.hex_24.hex_9f.Thm_Formalism_L2_expGood_anti
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_a6.hex_15.Thm_Formalism_MainNotions_LatticeVariant_Pack_good
import Theorems.hex_b1.hex_af.Thm_Formalism_MainNotions_TwConjAt_twI_conj
import Theorems.hex_b2.hex_9c.Thm_Formalism_MainNotions_TwGoodAll_one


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
namespace Formalism.L2
namespace NChoiceTied
theorem _root_.solution {Av' : TwAv D} (hT : NChoiceTied D C I Av) (h : ∀ i, Av' i ⊆ Av i) : NChoiceTied D C I Av' where
  twI_conj := hT.twI_conj
  sd_place := hT.sd_place
  emb_side := hT.emb_side
  sd_conj := hT.sd_conj
  one := hT.one
  good w hw hE := by
    classical
    refine expGood_anti ?_ (hT.good w hw hE)
    unfold avD
    exact Finset.union_subset_union (subset_refl _) (h _)
  conj := hT.conj
end NChoiceTied
end Formalism.L2
