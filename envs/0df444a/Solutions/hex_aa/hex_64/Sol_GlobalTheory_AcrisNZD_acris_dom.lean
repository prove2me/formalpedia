-- Prove2me | solution 1 for GlobalTheory.AcrisNZD.acris_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:49:02.406329+00:00
-- url     : https://prove2.me/submissions/489ef45b-1716-4a6c-8ef4-7f912ab4193d

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_f5.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisToBdRPlusInjective
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_15.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBcrisToBdR
import Definitions.hex_a5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodRingNoZeroDivisors
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_50.hex_cc.Thm_GlobalTheory_MemLoc_BdRField_bdR_isField
import Theorems.hex_95.hex_d8.Thm_GlobalTheory_MemLoc_IsCrisP_on_ainf
import Theorems.hex_b0.hex_29.Thm_GlobalTheory_MemLoc_ainf_isDomain_and_injective
import Theorems.hex_79.hex_ac.Thm_GlobalTheory_MemLoc_crisP_injective
import Theorems.hex_17.hex_bd.Thm_GlobalTheory_MemLoc_nonempty_core
import Theorems.hex_0e.hex_1b.Thm_GlobalTheory_T_algebraMap_ainfInvPrime_bdRPlus_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.BKReal GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.DiscEval GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.AcrisNZD
namespace GlobalTheory.AcrisNZD
theorem _root_.solution (l : ℕ) [Fact l.Prime] : IsDomain (Per.Acris l) ∧ Function.Injective (aC l) := by
  obtain ⟨C⟩ := GlobalTheory.MemLoc.nonempty_core l
  haveI : IsDomain (Per.BdRp l) := (GlobalTheory.MemLoc.BdRField.bdR_isField l).1
  refine ⟨(GlobalTheory.MemLoc.crisP_injective l C.j C.j_cris).isDomain C.j, fun a b h => ?_⟩
  have h1 : C.j (algebraMap (Per.Ainf l) (Per.Acris l) a) =
      C.j (algebraMap (Per.Ainf l) (Per.Acris l) b) := congrArg C.j h
  rw [C.j_cris.on_ainf, C.j_cris.on_ainf] at h1
  exact (GlobalTheory.MemLoc.ainf_isDomain_and_injective l).2.2 (GlobalTheory.T.algebraMap_ainfInvPrime_bdRPlus_injective l h1)
end GlobalTheory.AcrisNZD
