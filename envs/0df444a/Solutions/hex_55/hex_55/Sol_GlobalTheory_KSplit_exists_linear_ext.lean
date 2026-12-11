-- Prove2me | solution 1 for GlobalTheory.KSplit.exists_linear_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:51:15.254887+00:00
-- url     : https://prove2.me/submissions/d43711f5-3fb4-4638-be2f-e7a1650b5212

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_be.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweDualityGL_c4f3064dc8a43034
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_56.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ComplementaryThetaInert_f980e4d7288fd492
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_af.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSingleAt
import Definitions.hex_2d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaIntegralEquivariantNonzeroStatement
import Definitions.hex_d1.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShellSumEquivariantNonzeroStatement
import Definitions.hex_1d.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCharacterNormalizedEquivariantFunctionStatement
import Definitions.hex_f8.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwiningMapIntoInducedLeftStatement
import Definitions.hex_cc.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwiningMapIntoInducedRightStatement
import Definitions.hex_5c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedRepresentationIrreducibleStatement
import Definitions.hex_3f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedSphericalVanishingAtIdentityStatement
import Definitions.hex_4b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitBasisWittModelLocalStatement
import Definitions.hex_e8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitBasisWittModelEquivariantStatement
import Definitions.hex_0c.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWittModelUnitaryActionStatement
import Definitions.hex_7a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearBarModelUnitaryActionStatement
import Definitions.hex_4b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryMatrixSurjectiveStatement
import Definitions.hex_34.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterComponentSmoothUnitaryConductStatement
import Definitions.hex_31.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteMapsSplitPlace
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_35.hex_a6.Thm_GlobalTheory_AbLaw_CechOne_exists_extend
import Theorems.hex_c4.hex_82.Thm_GlobalTheory_FamIntAt_exists_extend
import Theorems.hex_7b.hex_c4.Thm_GlobalTheory_FinWeilO_exists_extend
import Theorems.hex_64.hex_53.Thm_GlobalTheory_HeckeLiftsCompare_exists_extend
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_5f.hex_bd.Thm_GlobalTheory_Mem_WeilOriented_exists_extend
import Theorems.hex_ca.hex_46.Thm_GlobalTheory_RealWeil_exists_extend
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_09.hex_3f.Thm_P2M_Formalism_FourierDecayAlt_P_S3x8_map_smul__256ab68aac63
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix Filter Topology
open GlobalTheory GlobalTheory.KSplit
namespace GlobalTheory.KSplit
theorem _root_.solution {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] (S : Submodule ℂ U)
    (I : Submodule ℂ V) (f : U → V) (hI : ∀ x ∈ S, f x ∈ I) (hadd : ∀ x ∈ S, ∀ y ∈ S, f (x + y) = f x + f y)
    (hsm : ∀ c : ℂ, ∀ x ∈ S, f (c • x) = c • f x) : ∃ p : U →ₗ[ℂ] I, ∀ x ∈ S, (p x : V) = f x := by
  let q : S →ₗ[ℂ] I :=
    { toFun := fun x => ⟨f x, hI x x.2⟩
      map_add' := fun x y => Subtype.ext (hadd x x.2 y y.2)
      map_smul' := fun c x => Subtype.ext (hsm c x x.2) }
  obtain ⟨p, hp⟩ := LinearMap.exists_extend q
  exact ⟨p, fun x hx => congrArg Subtype.val (LinearMap.congr_fun hp ⟨x, hx⟩)⟩
end GlobalTheory.KSplit
