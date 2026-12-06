-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.PSupp.secs_eq_univ_of_disjoint_badSet
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:36:18.301514+00:00
-- url     : https://prove2.me/submissions/252b2951-2db8-45dc-98a7-44925750e30c

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_61.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsetOfClosedFibre
import Definitions.hex_94.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystem
import Definitions.hex_c5.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionsEqUnivOffBadSupport
import Theorems.hex_bc.hex_4e.Thm_GlobalTheory_CompanionTheory_GE_Comb_secs_eq_univ_of_supportedIn
import Theorems.hex_3d.hex_f3.Thm_GlobalTheory_CompanionTheory_GE_PSupp_badSet_compl_eq
import Theorems.hex_e0.hex_bd.Thm_GlobalTheory_CompanionTheory_GE_PSupp_cokernel_sections_eq_zero
import Theorems.hex_40.hex_32.Thm_GlobalTheory_CompanionTheory_GE_PSupp_eq_zero_of_le_affine
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1

section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GlobalTheory.CompanionTheory.GE.PSupp
noncomputable section
variable {X : Scheme.{0}}
lemma supportedIn_badSet {P : X.Modules} [P.IsQuasicoherent] (S : Subobject P)
    [(S : X.Modules).IsQuasicoherent] :
    Scheme.Modules.SupportedIn (cokernel S.arrow) (badSet S) := by
  intro U hU s
  refine TopCat.Sheaf.eq_of_locally_eq'
    (⟨(cokernel S.arrow).presheaf, (cokernel S.arrow).isSheaf⟩ : TopCat.Sheaf Ab X)
    (fun i : {V : X.affineOpens // secs S (V : X.Opens) = Set.univ} => U ⊓ (i.1 : X.Opens)) U
    (fun i => homOfLE inf_le_left) ?_ s 0 ?_
  · intro x hx
    have hxb : x ∉ badSet S := fun hb => Set.disjoint_left.1 hU hx hb
    have hxc : x ∈ (badSet S)ᶜ := hxb
    rw [badSet_compl_eq] at hxc
    simp only [Set.mem_iUnion, exists_prop] at hxc
    obtain ⟨V, hV, hxV⟩ := hxc
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨V, hV⟩, ⟨hx, hxV⟩⟩
  · intro i
    rw [map_zero]
    exact eq_zero_of_le_affine _ i.1.2 (cokernel_sections_eq_zero S i.1.2 i.2) inf_le_right _
end
end GlobalTheory.CompanionTheory.GE.PSupp
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.PSupp
noncomputable section
variable {X : Scheme.{0}}
theorem solution {X : Scheme.{0}} {P : X.Modules} (hP : P.IsQuasicoherent)
    (S : Subobject P) (hS : (S : X.Modules).IsQuasicoherent) (U : X.Opens) (hU : IsAffineOpen U)
    (hd : Disjoint (U : Set X) (badSet S)) : secs S U = Set.univ := by
  haveI : P.IsQuasicoherent := hP
  haveI : (S : X.Modules).IsQuasicoherent := hS
  exact GlobalTheory.CompanionTheory.GE.Comb.secs_eq_univ_of_supportedIn hP hS (supportedIn_badSet S) hU hd
