-- Prove2me | solution 1 for GlobalTheory.Mem.WeilRule.twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:06:03.694471+00:00
-- url     : https://prove2.me/submissions/9d0045d8-2eb4-4758-bf75-5212e21f81c4

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_eb.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ActOMemLatOOfStab
import Definitions.hex_12.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOrientedWeilDatumOfAdelicWeilRepTheta
import Definitions.hex_e5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalVCutIdemOfNotMem
import Definitions.hex_d1.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsDetAtUnram
import Definitions.hex_85.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmEqSelfOfLatticeStable
import Definitions.hex_a5.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsWeilOnSwap
import Definitions.hex_e1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoordSymm
import Definitions.hex_06.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeStabiliserSubgroupOutsidePlaces
import Definitions.hex_ec.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterInfinityExponentGroupLaws
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_b1.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsDetRoot
import Definitions.hex_a0.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumTwistHeckeCharacters
import Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumFixesVacuumNonSplitPlaceUnramifiedStatement
import Definitions.hex_d2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumUniqueOnThetaFunctionsStatement
import Definitions.hex_fb.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilRepresentationRulesHold
import Theorems.hex_cd.hex_3a.Thm_GlobalTheory_Mem_WeilRule_isAdmissibleSplittingCharPair_symm
import Theorems.hex_83.hex_e6.Thm_GlobalTheory_Mem_WeilRule_twist_small
import Theorems.hex_bb.hex_df.Thm_GlobalTheory_Mem_WeilRule_exists_swap
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ee.hex_76.Thm_GlobalTheory_Algebraise_exists_swap
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_69.hex_57.Thm_GlobalTheory_UnitarySwap_exists_swap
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.Mem.Th GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.WeilRule
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.Mem.WeilRule
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) {V W : HSp D} {χ χ' ν ν' : IdC D} (ha : admitted V W χ χ')
    (h1 : IsHC D ν) (h2 : IsHC D ν') (r1 : ResEta D ν 0) (r2 : ResEta D ν' 0)
    {om om' : GA D V × GA D W →* Module.End ℂ (ThS ψ V W)} (H : IsWeilOn ψ V W χ χ' om)
    (H' : IsWeilOn ψ V W (χ * ν) (χ' * ν') om') {g h x y} (hx : IsDetRoot V g x) (hy : IsDetRoot W h y) :
    om' (g, h) = (((if V.rank < W.rank then (ν' x)⁻¹ * ν y else (ν y)⁻¹ * ν' x : Circle) : ℂ)) • om (g, h) := by
  rcases ha.1.lt_or_gt with hr | hr
  · rw [if_pos hr]; exact twist_small hψ ha hr h1 h2 r1 r2 H H' hx hy
  · rw [if_neg hr.not_gt]
    obtain ⟨o, ho, e⟩ := exists_swap hψ ha.1 H
    obtain ⟨o', ho', e'⟩ := exists_swap hψ ha.1 H'
    refine LinearMap.ext fun Φ => (WeilSwap.trEquiv ψ ha.1).injective ?_
    rw [← e', twist_small hψ (isAdmissibleSplittingCharPair_symm ha) hr h2 h1 r2 r1 ho ho' hy hx, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, e]
end GlobalTheory.Mem.WeilRule
