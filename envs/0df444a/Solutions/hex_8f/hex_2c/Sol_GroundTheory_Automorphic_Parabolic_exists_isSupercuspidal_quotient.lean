-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.exists_isSupercuspidal_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:28:10.678125+00:00
-- url     : https://prove2.me/submissions/77f669e6-af38-4dac-9922-610014bf8fdd

import Mathlib
import Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock
import Definitions.hex_7e.hex_3a.Def_GroundTheory_AutomorphicForms_FiniteLengthLevi
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_9f.hex_41.Thm_GroundTheory_Automorphic_Parabolic_exact_jacquetMap
import Theorems.hex_5b.hex_cf.Thm_GroundTheory_Automorphic_Parabolic_exists_irreducible_quotient
import Theorems.hex_dd.hex_93.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_quotient
import Theorems.hex_4b.hex_eb.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_toRepresentation
import Theorems.hex_71.hex_17.Thm_GroundTheory_Automorphic_Parabolic_jacquetMap_mk
import Theorems.hex_ba.hex_48.Thm_GroundTheory_Automorphic_Parabolic_quotientMk_surjective
import Theorems.hex_fa.hex_8b.Thm_GroundTheory_Automorphic_Parabolic_subsingleton_coinvariants_of_surjective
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {m : ℕ}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {U : Type*} [AddCommGroup U] [Module ℂ U]
    {τ : Representation ℂ (GL (Fin m) F) U} (hτ : IsSmooth τ)
    (hτc : ∀ ε : Fin m → ℕ, (∃ k l, ε k ≠ ε l) → Subsingleton (JacquetModule F m ε τ))
    {u₀ : U} (hu₀ : u₀ ≠ 0) :
    ∃ (A : Subrepresentation τ) (Y : Submodule ℂ A.toSubmodule)
      (hY : ∀ g, Y ≤ Y.comap (A.toRepresentation g)),
      (Representation.quotient A.toRepresentation Y hY).IsIrreducible ∧
      IsSmooth (Representation.quotient A.toRepresentation Y hY) ∧
      IsSupercuspidal (Representation.quotient A.toRepresentation Y hY) := by
  classical
  let A : Subrepresentation τ :=
    ⟨Submodule.span ℂ (Set.range fun g => τ g u₀), fun g x hx =>
      (Submodule.span_le.2 (by
        rintro _ ⟨h, rfl⟩
        exact Submodule.subset_span ⟨g * h, by simp [map_mul, Module.End.mul_apply]⟩) :
        Submodule.span ℂ (Set.range fun g => τ g u₀) ≤
          (Submodule.span ℂ (Set.range fun g => τ g u₀)).comap (τ g)) hx⟩
  have hu₀A : u₀ ∈ A.toSubmodule := Submodule.subset_span ⟨1, by simp⟩
  let u₀' : A.toSubmodule := ⟨u₀, hu₀A⟩
  have : Nontrivial A.toSubmodule := ⟨⟨u₀', 0, fun h => hu₀ (congrArg Subtype.val h)⟩⟩
  have hspan : Submodule.span ℂ {x | ∃ g, ∃ s ∈ ({u₀'} : Finset A.toSubmodule),
      x = A.toRepresentation g s} = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hy
      exact Submodule.subset_span ⟨g, u₀', Finset.mem_singleton_self _, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add y z hy hz ihy ihz => exact Submodule.add_mem _ ihy ihz
    | smul c y hy ih => exact Submodule.smul_mem _ c ih
  obtain ⟨Y, hY, hirr⟩ := exists_irreducible_quotient (τ := A.toRepresentation) {u₀'} hspan
  have hA : IsSmooth A.toRepresentation := isSmooth_toRepresentation hτ A
  refine ⟨A, Y, hY, hirr, isSmooth_quotient hA Y hY, fun ε hε => ?_⟩
  have h1 := hτc ε hε
  have hex := exact_jacquetMap (β := ε) hA hτ
    (0 : Representation.IntertwiningMap A.toRepresentation A.toRepresentation) (subrepIncl A)
    (fun y => ⟨fun hy => ⟨0, (Subtype.ext hy).symm⟩, by rintro ⟨y', rfl⟩; rfl⟩)
  have hz : ∀ y : JacquetModule F m ε A.toRepresentation, y = 0 := by
    intro y
    obtain ⟨y', hy'⟩ := (hex y).1 (Subsingleton.elim _ _)
    rw [← hy']
    obtain ⟨v, rfl⟩ := Representation.Coinvariants.mk_surjective _ y'
    rw [jacquetMap_mk]
    exact map_zero _
  exact subsingleton_coinvariants_of_surjective (quotientMk Y hY) (quotientMk_surjective Y hY)
    ⟨fun y y' => (hz y).trans (hz y').symm⟩
end GroundTheory.Automorphic.Parabolic
