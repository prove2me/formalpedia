-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.free_total
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:52:03.123655+00:00
-- url     : https://prove2.me/submissions/917cd79a-67a9-42c6-8f45-094ae1a1d84b

import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Definitions.hex_42.hex_28.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_GlobalGen
import Definitions.hex_06.hex_c4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ModulesAbExact
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Definitions.hex_9b.hex_13.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_SerrePAux
import Definitions.hex_8c.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafH
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable {A : Type u} [CommRing A] {n : ℕ}
theorem _root_.solution {I : Type u} [Fintype I] [DecidableEq I] :
    ∑ i, πP (A := A) (n := n) i ≫ ιP i = 𝟙 (freeP A n I)  := by
  apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan I)
  intro j
  have hfac : ∀ i : I, SheafOfModules.ιFree (R := (projectiveSpace A n).ringCatSheaf) j ≫ πP (A := A) (n := n) i = if j = i then 𝟙 _ else 0 := fun i => by
    unfold πP
    exact Cofan.IsColimit.fac (SheafOfModules.isColimitFreeCofan I) _ j
  change SheafOfModules.ιFree j ≫ ∑ i, πP (A := A) (n := n) i ≫ ιP i = SheafOfModules.ιFree j ≫ 𝟙 _
  have h2 : ∀ i : I, SheafOfModules.ιFree (R := (projectiveSpace A n).ringCatSheaf) j ≫ (πP (A := A) (n := n) i ≫ ιP i) = if j = i then ιP (A := A) (n := n) i else 0 := fun i => by
    have hh := hfac i
    by_cases h : j = i
    · rw [if_pos h] at hh
      rw [if_pos h]
      subst h
      erw [← Category.assoc, hh, Category.id_comp]
    · rw [if_neg h] at hh
      rw [if_neg h]
      erw [← Category.assoc, hh, zero_comp]
      rfl
  rw [Preadditive.comp_sum, Finset.sum_congr rfl (fun i _ => h2 i)]
  have h3 : (∑ i : I, if j = i then ιP (A := A) (n := n) i else 0) = ιP (A := A) (n := n) j := by
    simp [Finset.sum_ite_eq]
  refine h3.trans ?_
  erw [Category.comp_id]
  rfl

