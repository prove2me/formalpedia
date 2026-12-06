-- Prove2me | solution 1 for UpperTheory.constantTermSpace_centre_of_bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:08:41.215571+00:00
-- url     : https://prove2.me/submissions/51f4b05e-11d5-472c-8479-b8943bec59b7

import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_1c.hex_52.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsAutomorphicFormOfBddSubmodule
import Definitions.hex_ce.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsConstantTermLinearMapEquivariantUniversalE
import Definitions.hex_5e.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ConstantTermSpaceCentreOfBdd
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c1.hex_00.Thm_GlobalTheory_ULie_Before_trans
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_28.hex_53.Thm_GroundTheory_Automorphic_AutomorphicForm_map_aeval_apply_of_intertwine
import Theorems.hex_60.hex_4e.Thm_GroundTheory_Automorphic_AutomorphicForm_mem_automorphicForms
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f2.hex_c8.Thm_UpperTheory_exists_constantTerm_linearMap_equivariant_universalEnveloping
import Theorems.hex_79.hex_34.Thm_UpperTheory_isAutomorphicForm_of_bdd_submodule


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding Matrix MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.V.Af.Fin
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
namespace UpperTheory
theorem _root_.solution :
    ∀ (K : Type) [Field K] [NumberField K] (n r : ℕ) (S : Submodule ℂ (archSmooth K n)), Bdd S → Centre (ctSp r S) := by
  intro K _ _ n r S hS z hz
  obtain ⟨p, hp, hpS⟩ := hS.centre z hz
  obtain ⟨f, hf, hfu⟩ := UpperTheory.exists_constantTerm_linearMap_equivariant_universalEnveloping K n r
  refine ⟨p, hp, fun x hx => ?_⟩
  have hle : ctSp r S ≤ LinearMap.ker (Polynomial.aeval (uAction z : Module.End ℂ (archSmooth K n)) p) := by
    refine Submodule.span_le.2 ?_
    rintro ψ ⟨φ, hφ, hψ⟩
    have hA : φ.1 ∈ automorphicForms K n := mem_automorphicForms.2 (UpperTheory.isAutomorphicForm_of_bdd_submodule K n S hS φ hφ)
    let incl : automorphicForms K n →ₗ[ℂ] archSmooth K n :=
      Submodule.inclusion automorphicForms_le_archSmooth
    have h1 := map_aeval_apply_of_intertwine incl (A := uActionAF K n z) (B := uAction z) (fun _ => rfl) p ⟨φ.1, hA⟩
    have h2 : Polynomial.aeval (uActionAF K n z) p ⟨φ.1, hA⟩ = 0 := by
      apply Submodule.inclusion_injective automorphicForms_le_archSmooth
      rw [map_zero]
      exact h1.trans ((Submodule.mem_bot ℂ).1 (hpS φ hφ))
    have h3 := map_aeval_apply_of_intertwine f (A := uActionAF K n z) (B := uAction z) (hfu z) p ⟨φ.1, hA⟩
    have h4 : ψ = f ⟨φ.1, hA⟩ := Subtype.ext (hψ.trans (hf ⟨φ.1, hA⟩).symm)
    refine LinearMap.mem_ker.2 ?_
    rw [h4, ← h3, h2, map_zero]
  exact (Submodule.mem_bot ℂ).2 (hle hx)
end UpperTheory
