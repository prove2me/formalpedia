-- Prove2me | solution 1 for GlobalTheory.HeightCounting.ReadingModel.choiceC_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:57:47.230834+00:00
-- url     : https://prove2.me/submissions/845ec1e6-ea31-4970-b76b-78728dbf9ae7

import Mathlib
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_51.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingMemCoefficientField
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.ReadingModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.TwC Formalism.L2.NC NumberField IsDedekindDomain
namespace GlobalTheory.HeightCounting.ReadingModel
theorem _root_.solution {D : D7} {C : NChoice D} (h : ChoiceC D C) (w : D.what₂.places.Pl) (hw : TwistedAt D w) (x : D.LL0) :
    (if C.sd w then D.ntw.emb0 (C.twI w) x else D.ntw.emb0b (C.twI w) x) ∈
        (algebraMap (D.ntw.O0 (C.twI w)) (FractionRing (D.ntw.O0 (C.twI w)))).range ↔
      fracOe D C w (if C.sd w then D.ntw.emb0 (C.twI w) x else D.ntw.emb0b (C.twI w) x) ∈
        (algebraMap (C.Oe w) (FractionRing (C.Oe w))).range := by
  rw [← h.emb_side w hw x, ← C.embW_w, h.sd_place w hw x]
end GlobalTheory.HeightCounting.ReadingModel
