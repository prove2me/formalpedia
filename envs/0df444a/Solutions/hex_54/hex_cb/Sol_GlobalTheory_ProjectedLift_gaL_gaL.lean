-- Prove2me | solution 1 for GlobalTheory.ProjectedLift.gaL_gaL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:20:15.957854+00:00
-- url     : https://prove2.me/submissions/447b9527-f5d7-422f-a9da-1368941e8c7b

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_3b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLiftModelsOn
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent
import Definitions.hex_7b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasTypeOfMemMult
import Definitions.hex_db.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConvIdempotentAct
import Definitions.hex_28.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockDetSingleBlockSecondEqOneOfLe
import Definitions.hex_bf.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupActionPreservesPrincipalFlagMultiplic
import Definitions.hex_d8.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExistStatement
import Definitions.hex_52.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PostOnGaLMemGoodPart
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_b8.hex_4f.Thm_GlobalTheory_FlagAction_convIdempotent_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ProjectedLift
open Formalism.IndefR.Lev
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {θ : InfFam D} {M : DSModel V S} {β : GL (Fin V.rank) (Lev.EAf D)}
  {L : LevDat D.host.E ℂ V.rank} {G : Type} [Group G] [Fintype G]
namespace GlobalTheory.ProjectedLift
theorem _root_.solution (hL : LiftsExist V β L) (eG : G ≃* G0 L.Pg L.r) (c : G → ℂ) (hc : ∀ g, ∑ a, c a * c (a⁻¹ * g) = c g)
    {F : GA D V → ℂ} (hF : HasType V β (flag1L L) F) : gaL V β L eG c (gaL V β L eG c F) = gaL V β L eG c F := by
  letI : Fintype (G0 L.Pg L.r) := Fintype.ofEquiv G eG.toEquiv
  have e : ∀ F, gaL V β L eG c F = ∑ g, c (eG.symm g) • actG0 V β L g F := fun F => by
    unfold gaL
    rw [LinearMap.sum_apply]
    refine Fintype.sum_equiv eG.toEquiv _ _ fun g => ?_
    show c g • actG0 V β L (eG g) F = c (eG.symm (eG g)) • actG0 V β L (eG g) F
    rw [MulEquiv.symm_apply_apply]
  rw [e, e]
  refine GlobalTheory.FlagAction.convIdempotent_act V β L hL (fun g => c (eG.symm g)) (fun g => ?_) F hF
  rw [← hc]
  refine Fintype.sum_equiv eG.symm.toEquiv _ _ fun a => ?_
  show c (eG.symm a) * c (eG.symm (a⁻¹ * g)) = c (eG.symm a) * c ((eG.symm a)⁻¹ * eG.symm g)
  rw [map_mul, map_inv]
end GlobalTheory.ProjectedLift
