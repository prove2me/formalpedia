-- Prove2me | solution 1 for UpperTheory.V.Cm.capC_mem_center
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:58:07.949205+00:00
-- url     : https://prove2.me/submissions/fc2a6b8a-3837-401d-affc-7d280fe4f3cf

import Definitions.hex_c4.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_GrpEqMemArchCompact
import Definitions.hex_19.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_MultiCentre
import Definitions.hex_9f.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_SLApply
import Definitions.hex_af.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_LieDecomp
import Definitions.hex_5b.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_OneTmulMemCenter
import Theorems.hex_4f.hex_09.Thm_UpperTheory_V_Cm_glRel_genC
import Theorems.hex_bb.hex_b9.Thm_UpperTheory_V_Cm_commute_genC
import Theorems.hex_c5.hex_15.Thm_UpperTheory_V_Cm_adjoin_genC
import Theorems.hex_2e.hex_4a.Thm_Formalism_REAL_qDetCentral
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped TensorProduct
namespace UpperTheory.V.Cm
attribute [local instance 100] LieRing.ofAssociativeRing
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
variable {E a}
private theorem mem_center_of {z : UC E a} (h : ∀ τ i j, genC τ i j * z = z * genC τ i j) :
    z ∈ Subalgebra.center ℂ (UC E a) := by
  have : Algebra.adjoin ℂ {x : UC E a | ∃ τ i j, x = genC τ i j} ≤ Subalgebra.centralizer ℂ {z} := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨τ, i, j, rfl⟩ _ rfl
    exact (h τ i j).symm
  exact Subalgebra.mem_center_iff.2 fun x => (this (adjoin_genC (E := E) (a := a) ▸ Algebra.mem_top) z rfl).symm
end UpperTheory.V.Cm
end
end

set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Cm
attribute [local instance 100] LieRing.ofAssociativeRing
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
variable {E a}
namespace UpperTheory.V.Cm
theorem _root_.solution (τ : E →+* ℂ) (u : ℂ) : capC τ u ∈ Subalgebra.center ℂ (UC E a) := by
  refine mem_center_of fun σ i j => ?_
  by_cases e : σ = τ
  · subst e
    exact (Formalism.REAL.qDetCentral _ a _ (glRel_genC σ) _ i j).symm
  · let S := Subalgebra.centralizer ℂ {genC σ i j}
    have hS : ∀ k l, genC τ k l ∈ S := fun k l => by
      rintro _ rfl
      exact commute_genC e i j k l
    refine (?_ : capC τ u ∈ S) _ rfl
    refine S.sum_mem fun s _ => S.mul_mem (intCast_mem S _) (S.list_prod_mem fun x hx => ?_)
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
    refine S.add_mem ?_ (hS _ _)
    split_ifs
    · exact S.algebraMap_mem _
    · exact S.zero_mem
end UpperTheory.V.Cm
