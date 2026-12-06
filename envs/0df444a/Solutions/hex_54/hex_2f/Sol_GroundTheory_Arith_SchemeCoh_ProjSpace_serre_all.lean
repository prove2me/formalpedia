-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.serre_all
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:16:40.207155+00:00
-- url     : https://prove2.me/submissions/5bcac468-698b-42a9-86ec-d85a97c67769

import Mathlib
import Definitions.hex_42.hex_28.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_GlobalGen
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Definitions.hex_06.hex_c4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ModulesAbExact
import Definitions.hex_8c.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafH
import Definitions.hex_9b.hex_13.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_SerrePAux
import Definitions.hex_3f.hex_43.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_SerreP
import Theorems.hex_22.hex_df.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_serre_step
import Theorems.hex_0b.hex_57.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_subsingleton_H_of_lt
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1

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
variable {A : Type u} [CommRing A] [IsNoetherianRing A] {n : ℕ}
  [HasExt.{w'} (Sheaf (Opens.grothendieckTopology (projectiveSpace A n).toTopCat) AddCommGrpCat.{u})]
attribute [local instance] algebraOfOver
theorem solution (d : ℕ) : ∀ p : ℕ, n < p + d →
    ∀ G : (projectiveSpace A n).Modules, IsCoherent G →
      Module.Finite A (Sheaf.H.{w'} (modulesAb G) p) ∧
      (0 < p → ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
        Subsingleton (Sheaf.H.{w'} (modulesAb (twist G q)) p)) := by
  induction d with
  | zero =>
    intro p hp G hG
    have := hG.1
    have : Subsingleton (Sheaf.H.{w'} (modulesAb G) p) := subsingleton_H_of_lt G (by omega)
    exact ⟨Module.Finite.of_finite, fun _ =>
      ⟨0, fun q _ => subsingleton_H_of_lt (twist G q) (by omega)⟩⟩
  | succ d ih =>
    intro p hp G hG
    exact serre_step p (fun R hR => ⟨(ih (p + 1) (by omega) R hR).1,
      (ih (p + 1) (by omega) R hR).2 (Nat.succ_pos p)⟩) G hG
