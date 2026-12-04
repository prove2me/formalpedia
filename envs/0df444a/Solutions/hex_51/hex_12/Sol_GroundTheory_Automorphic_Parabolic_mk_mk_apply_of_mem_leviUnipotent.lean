-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.mk_mk_apply_of_mem_leviUnipotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:49:38.823595+00:00
-- url     : https://prove2.me/submissions/9c8e5c77-2883-4d51-af1f-4db32cf8ea08

import Mathlib
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_f9.hex_82.Def_GroundTheory_AutomorphicForms_LeviStagesInduction
import Definitions.hex_77.hex_de.Def_GroundTheory_AutomorphicForms_LeviStagesExact
import Definitions.hex_74.hex_6b.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviJacquet
import Theorems.hex_33.hex_20.Thm_GroundTheory_Automorphic_Parabolic_sqrtModularLeviPar_of_mem_unipotentRadical
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_36.hex_3b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_leviProj
import Theorems.hex_61.hex_6e.Thm_GroundTheory_Automorphic_Parabolic_Refines_coe_leviIncl
import Theorems.hex_c1.hex_2a.Thm_GroundTheory_Automorphic_Parabolic_leviProj_apply
import Theorems.hex_be.hex_b8.Thm_GroundTheory_Automorphic_Parabolic_leviProj_inv_mul_mem
import Theorems.hex_09.hex_78.Thm_GroundTheory_Automorphic_Parabolic_mem_unipotentRadical
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology MeasureTheory Measure
universe u
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β γ δ : Fin n → ℕ} {U : Type*} [AddCommGroup U] [Module ℂ U]
  {ρ : Representation ℂ (levi F n β) U}
namespace GroundTheory.Automorphic.Parabolic
private theorem _root_.p2mImportedProof (h : Refines β γ) (hγδ : Refines γ δ)
    (u : leviUnipotent F n β δ) (w : U) :
    Representation.Coinvariants.mk ((leviJacquetRep h ρ).comp (leviUnipotent F n γ δ).subtype)
        (Representation.Coinvariants.mk (ρ.comp (leviUnipotent F n β γ).subtype)
          (ρ (u : levi F n β) w)) =
      Representation.Coinvariants.mk _ (Representation.Coinvariants.mk _ w) := by
  have huN : ((u : levi F n β) : GL (Fin n) F) ∈ unipotentRadical F n δ :=
    Subgroup.mem_subgroupOf.1 u.2
  obtain ⟨huP, hu1⟩ := mem_unipotentRadical.1 huN
  set p : blockUpper F n γ := ⟨_, hγδ.blockUpper_le F huP⟩
  set m := leviProj F n γ p
  have hmN : ((m : levi F n γ) : GL (Fin n) F) ∈ unipotentRadical F n δ := by
    refine mem_unipotentRadical.2 ⟨fun i j hij => ?_, fun i j hij => ?_⟩
    · show ((m : levi F n γ) : GL (Fin n) F) i j = 0
      rw [leviProj_apply]
      split_ifs
      · exact huP hij
      · rfl
    · rw [leviProj_apply, if_pos (hγδ.eq_of_eq hij)]
      exact hu1 i j hij
  have hn' := leviProj_inv_mul_mem p
  set n' : levi F n β := (h.leviIncl F m)⁻¹ * (u : levi F n β)
  have hcoe : ((n' : levi F n β) : GL (Fin n) F) =
      (((leviIncl m)⁻¹ * p : blockUpper F n γ) : GL (Fin n) F) := by
    simp only [n', Subgroup.coe_mul, Subgroup.coe_inv, Refines.coe_leviIncl, leviIncl_coe]
    rfl
  have hn'N : ((n' : levi F n β) : GL (Fin n) F) ∈ unipotentRadical F n γ := by
    rw [hcoe]
    exact hn'
  have hu : (u : levi F n β) = h.leviIncl F m * n' := by simp [n']
  have hn'w : Representation.Coinvariants.mk (ρ.comp (leviUnipotent F n β γ).subtype) (ρ n' w) =
      Representation.Coinvariants.mk _ w :=
    Representation.Coinvariants.mk_self_apply (ρ.comp (leviUnipotent F n β γ).subtype)
      ⟨n', Subgroup.mem_subgroupOf.2 hn'N⟩ w
  have hsq : sqrtModularLeviPar F n β γ (h.leviToLeviPar F m) = 1 :=
    sqrtModularLeviPar_of_mem_unipotentRadical _ hmN
  have e1 : ρ (u : levi F n β) w = ρ (h.leviIncl F m) (ρ n' w) := by
    rw [hu, map_mul ρ, Module.End.mul_apply]
  have key : Representation.Coinvariants.mk (ρ.comp (leviUnipotent F n β γ).subtype)
      (ρ (u : levi F n β) w) =
      leviJacquetRep h ρ m (Representation.Coinvariants.mk _ w) :=
    calc _ = Representation.Coinvariants.mk (ρ.comp (leviUnipotent F n β γ).subtype)
          (ρ (h.leviIncl F m) (ρ n' w)) := congrArg _ e1
      _ = sqrtModularLeviPar F n β γ (h.leviToLeviPar F m) •
          leviJacquetRep h ρ m (Representation.Coinvariants.mk _ (ρ n' w)) :=
        mk_leviIncl_apply ρ h m _
      _ = leviJacquetRep h ρ m (Representation.Coinvariants.mk _ w) :=
        (congrArg (· • leviJacquetRep h ρ m (Representation.Coinvariants.mk _ (ρ n' w))) hsq).trans
          ((one_smul ℂ _).trans (congrArg (leviJacquetRep h ρ m) hn'w))
  exact (congrArg _ key).trans (Representation.Coinvariants.mk_self_apply
    ((leviJacquetRep h ρ).comp (leviUnipotent F n γ δ).subtype)
    ⟨m, Subgroup.mem_subgroupOf.2 hmN⟩ _)
end GroundTheory.Automorphic.Parabolic

private abbrev p2mImportedClaim.{p2mUniv0,p2mUniv1} : Prop := type_of% @p2mImportedProof.{p2mUniv0,p2mUniv1}
theorem _root_.solution.{p2mUniv0,p2mUniv1} : p2mImportedClaim.{p2mUniv0,p2mUniv1} := @p2mImportedProof.{p2mUniv0,p2mUniv1}
