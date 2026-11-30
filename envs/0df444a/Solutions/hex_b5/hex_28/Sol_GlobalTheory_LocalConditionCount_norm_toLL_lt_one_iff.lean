-- Prove2me | solution 1 for GlobalTheory.LocalConditionCount.norm_toLL_lt_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:10:02.018848+00:00
-- url     : https://prove2.me/submissions/47191127-7301-43c4-9822-bdeeac6886b8

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_ea.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteContinuousCocyclesLocalGaloisRep
import Definitions.hex_04.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCastPowNeZero
import Definitions.hex_42.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalGaloisRepInvariantsFromFractionRing
import Definitions.hex_4f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankDdRFinsum
import Definitions.hex_a4.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationLtOneIff
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceEmb
import Definitions.hex_82.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisEmbeddingCount
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongOfCongOnFixed
import Definitions.hex_e5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralNormLe
import Definitions.hex_ac.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCountOfSetup
import Theorems.hex_03.hex_82.Thm_GlobalTheory_EmbThroughCompletion_not_isUnit_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.LocalConditionCount
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (bkP : BKPh X) (i : X.Tw)
namespace GlobalTheory.LocalConditionCount
theorem _root_.solution (v : PlE D.host) (hv : v ∈ placesOver D.host.E (X.l i)) (n : X.O0 i) :
    ‖(((bkP.br i v hv).toLL n : ↥(bkP.br i v hv).LL.1) : PadicAlgCl (X.l i))‖ < 1 ↔ ¬ IsUnit n := by
  refine (GlobalTheory.EmbThroughCompletion.not_isUnit_iff _ ((bkP.br i v hv).eO n)).symm.trans ?_
  rw [MulEquiv.isUnit_map]
end GlobalTheory.LocalConditionCount
