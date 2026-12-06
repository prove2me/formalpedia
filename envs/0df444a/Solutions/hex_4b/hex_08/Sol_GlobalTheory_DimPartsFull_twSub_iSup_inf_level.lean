-- Prove2me | solution 1 for GlobalTheory.DimPartsFull.twSub_iSup_inf_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:22:08.212638+00:00
-- url     : https://prove2.me/submissions/bf20fd14-5025-4c92-9455-99abe102b44d

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_f8.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankWEigenpartEqRowsFullHeckeStatement
import Definitions.hex_06.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupStableInfTypeSpace
import Definitions.hex_e7.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankISupEqOfISupIndep
import Definitions.hex_5a.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelRowsEqTypeVectorsOfLevelStatement
import Definitions.hex_e1.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeGoodProjectorBaseLevelTwistedModelStatement
import Definitions.hex_05.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowPartsFullSphericalAlgebraStableFiniteGroupStatement
import Definitions.hex_15.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLabelThetaLiftSpaceIffDualStatement
import Definitions.hex_58.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSphericalOperatorsRowsNormalEigenspacesStatement
import Definitions.hex_55.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalOperatorsFormsOnRankSpaceNormalStatement
import Definitions.hex_3d.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeComplexPointsLevelFormsEqGoodFormsStatement
import Definitions.hex_8c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreClausesOfWeakCharacterisation
import Definitions.hex_82.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodProjectorUnitaryFormsModelLaws
import Definitions.hex_30.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwSubISupInfLevel
import Theorems.hex_bc.hex_c3.Thm_GlobalTheory_DimPartsFull_twSub_iSup
import Theorems.hex_e8.hex_f1.Thm_GlobalTheory_DimPartsFull_twSub_le
import Theorems.hex_00.hex_2c.Thm_GlobalTheory_DimPartsFull_twSub_stable
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_d5.hex_53.Thm_GlobalTheory_iSup_stable_inf_typeSpace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram)
open GlobalTheory GlobalTheory.DimPartsFull
namespace GlobalTheory.DimPartsFull
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (s : Bool) {G : Type} [Group G] [Fintype G]
    (ρ : Representation ℂ G E) (P : Subgroup G) (ψ : P →* ℂˣ) {C : Type} (S : C → Prop) (U : C → Submodule ℂ E)
    (B Lev : Submodule ℂ E) (hUB : ∀ c, U c ≤ B) (hstab : ∀ c g, (U c).map (ρ g) ≤ U c)
    (hLev : Tw.sub s Lev = Tw.sub s B ⊓
      ⨅ h : P, LinearMap.ker (Tw.rep s ρ (h : G) - ((ψ h : ℂˣ) : ℂ) • LinearMap.id)) :
    Tw.sub s (⨆ (c : C) (_ : S c), U c) ⊓ Tw.sub s Lev = Tw.sub s (⨆ (c : C) (_ : S c), U c ⊓ Lev) := by
  rw [twSub_iSup, hLev, ← inf_assoc, inf_eq_left.2 (iSup₂_le fun c _ => twSub_le s (hUB c)),
    GlobalTheory.iSup_stable_inf_typeSpace (Tw.rep s ρ) P ψ _ S (fun c g => twSub_stable s ρ _ (hstab c) g), twSub_iSup]
  refine iSup_congr fun c => iSup_congr fun _ => ?_
  show _ = Tw.sub s (U c) ⊓ Tw.sub s Lev
  rw [hLev, ← inf_assoc, inf_eq_left.2 (twSub_le s (hUB c))]
end GlobalTheory.DimPartsFull
