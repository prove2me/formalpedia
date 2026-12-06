-- Prove2me | solution 1 for UpperTheory.V.TR.SS.le_sSup_minimal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:45:47.707349+00:00
-- url     : https://prove2.me/submissions/4c7baf66-00f3-4ad9-b34a-5677d1b7f2f8

import Mathlib
import Definitions.hex_04.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_CuspSemisimpleReal
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_05.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalTwists_Reduce
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.Mem.Chr.CharModel
open UpperTheory UpperTheory.V UpperTheory.V.TR UpperTheory.V.TR.SS
namespace UpperTheory.V.TR.SS
theorem _root_.solution {M O : Type*} [AddCommGroup M] [Module ℂ M] (act : O → Module.End ℂ M) (C : Submodule ℂ M)
    (hC : ∀ o, ∀ x ∈ C, act o x ∈ C)
    (hc : ∀ U ≤ C, (∀ o, ∀ x ∈ U, act o x ∈ U) →
      ∃ D ≤ C, (∀ o, ∀ x ∈ D, act o x ∈ D) ∧ U ⊓ D = ⊥ ∧ U ⊔ D = C) :
    C ≤ sSup {V | V ≤ C ∧ (∀ o, ∀ x ∈ V, act o x ∈ V) ∧ V ≠ ⊥ ∧
      ∀ W ≤ V, (∀ o, ∀ x ∈ W, act o x ∈ W) → W = ⊥ ∨ W = V} := by
  let A := Algebra.adjoin ℂ (Set.range act)
  let up : ∀ U : Submodule ℂ M, (∀ o, ∀ x ∈ U, act o x ∈ U) → Submodule A M := fun U hU =>
    { U.toAddSubmonoid with
      smul_mem' := by
        rintro ⟨z, hz⟩ x hx
        change z x ∈ U
        induction hz using Algebra.adjoin_induction generalizing x with
        | mem z hz => obtain ⟨o, rfl⟩ := hz; exact hU o x hx
        | algebraMap c => exact U.smul_mem c hx
        | add y z _ _ h1 h2 => exact U.add_mem (h1 hx) (h2 hx)
        | mul y z _ _ h1 h2 => exact h1 (h2 hx) }
  have hdown : ∀ N : Submodule A M, ∀ o, ∀ x ∈ N.restrictScalars ℂ, act o x ∈ N.restrictScalars ℂ := fun N o x hx =>
    N.smul_mem (⟨act o, Algebra.subset_adjoin ⟨o, rfl⟩⟩ : A) hx
  have hud : ∀ U hU, (up U hU).restrictScalars ℂ = U := fun U hU => rfl
  let C' := up C hC
  have hI : ComplementedLattice (Set.Iic C') := ⟨fun N => by
    obtain ⟨D, h1, h2, h3, h4⟩ := hc (N.1.restrictScalars ℂ) N.2 (hdown _)
    refine ⟨⟨up D h2, h1⟩, ?_, ?_⟩
    · rw [disjoint_iff]
      refine Subtype.ext (Submodule.restrictScalars_injective ℂ _ _ ?_)
      exact h3
    · rw [codisjoint_iff]
      refine Subtype.ext (Submodule.restrictScalars_injective ℂ _ _ ?_)
      change (N.1 ⊔ up D h2).restrictScalars ℂ = C
      rw [Submodule.restrictScalars_sup]
      exact h4⟩
  have hL : ComplementedLattice (Submodule A C') := (Submodule.mapIic C').complementedLattice_iff.2 hI
  have hat : IsAtomistic (Submodule A C') := isAtomistic_of_complementedLattice
  intro x hx
  have hx' : (⟨x, hx⟩ : C') ∈ sSup {a : Submodule A C' | IsAtom a} := by
    rw [sSup_atoms_eq_top]; trivial
  rw [sSup_eq_iSup'] at hx'
  generalize hS : sSup {V : Submodule ℂ M | V ≤ C ∧ (∀ o, ∀ x ∈ V, act o x ∈ V) ∧ V ≠ ⊥ ∧
      ∀ W ≤ V, (∀ o, ∀ x ∈ W, act o x ∈ W) → W = ⊥ ∨ W = V} = S
  refine Submodule.iSup_induction _ (motive := fun y : C' => y.1 ∈ S) hx' ?_ S.zero_mem fun _ _ => S.add_mem
  rintro ⟨N, hN⟩ y hy
  have hN' : IsAtom (N.map C'.subtype) := (((Submodule.mapIic C').isAtom_iff N).2 hN).of_isAtom_coe_Iic
  have hle : (N.map C'.subtype).restrictScalars ℂ ≤ S := by
    rw [← hS]
    refine le_sSup ⟨C'.map_subtype_le N, hdown _, fun h => hN'.1 (Submodule.restrictScalars_injective ℂ _ _ h), fun W hW hs => ?_⟩
    exact (hN'.le_iff.1 (show up W hs ≤ _ from hW)).imp (congrArg (Submodule.restrictScalars ℂ)) (congrArg (Submodule.restrictScalars ℂ))
  exact hle ⟨y, hy, rfl⟩
end UpperTheory.V.TR.SS
