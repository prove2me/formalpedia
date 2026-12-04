-- Prove2me | solution 1 for GlobalTheory.DefiniteOps.exists_normalFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:21:32.229644+00:00
-- url     : https://prove2.me/submissions/4e1806b4-6726-4df6-9499-840ffae05c19

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_38.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsDCOfMemDoubleCoset
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicInnerDoubleCosetOpAdjoint
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_2e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReprMemOfBasisRational
import Definitions.hex_a3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DcOpCommOfCommute
import Definitions.hex_e8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMul
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVectorStatement
import Definitions.hex_39.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalHeckeCombinationsCommuteFixedVectorsStatement
import Definitions.hex_3e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalHeckeConjPlaceEqDualLabelStatement
import Definitions.hex_65.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperators
import Theorems.hex_10.hex_6a.Thm_GlobalTheory_DefiniteOps_exists_lift
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_b6.hex_ef.Thm_GlobalTheory_UnitarySwap_SelfDual_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DefiniteOps
open GlobalTheory.SplitHeckeAdj GlobalTheory.IdemSupport
variable {H G : Type} [Group H] [Group G]
namespace GlobalTheory.DefiniteOps
theorem _root_.solution {D : D7} {X : Type} [AddCommGroup X] [Module ℂ X] (M : HMod X) (U : Submodule ℂ X) (ip : X → X → ℂ)
    (hM : M.Is U ip) (ok : Pl D.host.E → Prop) (O : Pl D.host.E → (List ℤ →₀ ℂ) → Module.End ℂ X)
    (O0 : ∀ P, O P 0 = 0) (Oa : ∀ P c c', O P (c + c') = O P c + O P c')
    (Os : ∀ P d z, O P (Finsupp.single d z) = z • O P (Finsupp.single d 1))
    (Oc : ∀ P P', ok P → ∀ c c', ∀ F ∈ U, O P c (O P' c' F) = O P' c' (O P c F))
    (Om : ∀ P, ok P → ∀ d, ∀ F ∈ U, O P (Finsupp.single d 1) F ∈ U ∧
      ∀ F' ∈ U, ip (O P (Finsupp.single d 1) F) F' = ip F (O P (Finsupp.single (dualLab d) 1) F')) :
    ∃ h : Pl D.host.E → (List ℤ →₀ ℂ) → Module.End ℂ M.H,
      (∀ P, ok P → ∀ c x, M.e (h P c x) = O P c (M.e x)) ∧ NormalFam ok h := by
  have hmem : ∀ x, M.e x ∈ U := fun x => hM.2.1 ▸ LinearMap.mem_range_self _ x
  have hex : ∀ P c, ∃ s : Module.End ℂ M.H, ok P → ∀ x, M.e (s x) = O P c (M.e x) := by
    intro P c
    by_cases hP : ok P
    swap
    · exact ⟨0, fun h => absurd h hP⟩
    refine (exists_lift M _ _ hM (O P c) ?_).imp fun s hs _ => hs
    intro F hF
    induction c using Finsupp.induction_linear with
    | zero => rw [O0]; exact Submodule.zero_mem _
    | add c c' h h' => rw [Oa]; exact Submodule.add_mem _ h h'
    | single d z =>
      rw [Os]
      exact Submodule.smul_mem _ z (Om P hP d F hF).1
  choose h hh using hex
  refine ⟨h, fun P hP c x => hh P c hP x, fun P P' hP hP' c c' => ?_, fun P hP c => ?_⟩
  · refine LinearMap.ext fun x => hM.1 ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, hh P c hP, hh P' c' hP', hh P' c' hP', hh P c hP]
    exact Oc P P' hP c c' _ (hmem x)
  · have h0 : h P 0 = 0 := LinearMap.ext fun x => hM.1 (by
      rw [hh P _ hP, O0, LinearMap.zero_apply, LinearMap.zero_apply, map_zero])
    have ha : ∀ c c', h P (c + c') = h P c + h P c' := fun c c' => LinearMap.ext fun x => hM.1 (by
      rw [LinearMap.add_apply, map_add, hh P _ hP, hh P _ hP, hh P _ hP, Oa, LinearMap.add_apply])
    have hs : ∀ d z, h P (Finsupp.single d z) = z • h P (Finsupp.single d 1) := fun d z => LinearMap.ext fun x => hM.1 (by
      rw [LinearMap.smul_apply, map_smul, hh P _ hP, hh P _ hP, Os, LinearMap.smul_apply])
    induction c using Finsupp.induction_linear with
    | zero => rw [Finsupp.mapRange_zero, dualC, Finsupp.mapDomain_zero, h0, map_zero]
    | add c c' e e' =>
      rw [Finsupp.mapRange_add (star_add), dualC, Finsupp.mapDomain_add, ha, ha, map_add, e, e']
      rfl
    | single d z =>
      rw [Finsupp.mapRange_single, dualC, Finsupp.mapDomain_single, hs d, hs (dualLab d), map_smulₛₗ]
      congr 1
      symm
      rw [LinearMap.eq_adjoint_iff]
      intro x x'
      rw [← inner_conj_symm, ← inner_conj_symm x, hM.2.2, hM.2.2, hh P _ hP, hh P _ hP,
        (Om P hP d _ (hmem x')).2 _ (hmem x)]
end GlobalTheory.DefiniteOps
