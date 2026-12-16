-- Prove2me | solution 1 for GlobalTheory.TensorGlue.exists_factor
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T16:46:32.51368+00:00
-- url     : https://prove2.me/submissions/98afcdcb-7ef9-453d-accd-b810c5406d3b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDblOf
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicWeilRepSchrodingerModelUnique
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_ec.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerRestriction
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_ef.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicProductOperator
import Theorems.hex_41.hex_fa.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_finiteAdele
import Theorems.hex_f6.hex_d1.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_finiteAdele
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField
import Theorems.hex_85.hex_42.Thm_GlobalTheory_DivisibleHom_exists_factor
import Theorems.hex_a8.hex_cb.Thm_GlobalTheory_EndDivisible_exists_factor
import Theorems.hex_db.hex_90.Thm_GlobalTheory_IwahoriInj_exists_factor
import Theorems.hex_1c.hex_68.Thm_GlobalTheory_JHMult_exists_factor
import Theorems.hex_30.hex_99.Thm_GlobalTheory_Mem_SignatureFactor_exists_factor
import Theorems.hex_b9.hex_e0.Thm_GlobalTheory_PlaceDiv_exists_factor
import Theorems.hex_90.hex_91.Thm_GlobalTheory_RestrMeas_IsRestrGroup_exists_factor
import Theorems.hex_c0.hex_32.Thm_GlobalTheory_VacuumCharacter_exists_factor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixXChar GlobalTheory.DblEval
open GlobalTheory.Doubling (absE)
open scoped Classical
attribute [local instance] GlobalTheory.AdelicUnitaryTop.locallyCompact_finiteAdele
  GlobalTheory.AdelicUnitaryTop.secondCountable_finiteAdele GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField
  GlobalTheory.DiagForm.measAf GlobalTheory.DiagForm.borelAf
open GlobalTheory GlobalTheory.TensorGlue
theorem _root_.solution {U M N : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : U →ₗ[ℂ] M) (Q : U →ₗ[ℂ] N) (h : ∀ t, P t = 0 → Q t = 0) :
    ∃ H : M →ₗ[ℂ] N, ∀ t, H (P t) = Q t := by
  have hle : LinearMap.ker P ≤ LinearMap.ker Q := fun t ht => h t ht
  let f0 : LinearMap.range P →ₗ[ℂ] N := ((LinearMap.ker P).liftQ Q hle).comp
    (P.quotKerEquivRange.symm : LinearMap.range P →ₗ[ℂ] _)
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f0
  refine ⟨g, fun t => ?_⟩
  have e1 : g (P t) = f0 ⟨P t, LinearMap.mem_range_self P t⟩ := by
    rw [← hg]; rfl
  rw [e1]
  simp only [f0, LinearMap.comp_apply, LinearEquiv.coe_coe]
  have : P.quotKerEquivRange.symm ⟨P t, LinearMap.mem_range_self P t⟩ = Submodule.Quotient.mk t := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  rw [this, Submodule.liftQ_apply]
