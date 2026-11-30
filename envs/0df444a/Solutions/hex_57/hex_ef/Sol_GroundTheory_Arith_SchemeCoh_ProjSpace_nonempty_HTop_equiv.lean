-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.nonempty_HTop_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:22:27.26331+00:00
-- url     : https://prove2.me/submissions/30733fb8-e20e-4a39-a1a6-c1f162ca9714

import Mathlib
import Definitions.hex_3f.hex_2e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjCechCompute
import Definitions.hex_06.hex_ec.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjTwistLeray
import Definitions.hex_64.hex_9e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology
import Theorems.hex_f6.hex_97.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_nonempty_cechH_equiv_H
import Theorems.hex_d8.hex_02.Thm_GroundTheory_Arith_SchemeCoh_nonempty_cechH_equiv_H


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
open AlgebraicGeometry TopologicalSpace CategoryTheory Opposite MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable {A : Type u} [CommRing A] {n : ℕ}
  [HasExt.{w'} (Sheaf (Opens.grothendieckTopology (projectiveSpace A n).toTopCat) AddCommGrpCat.{u})]
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
theorem _root_.solution (k : ℤ) (hn : 0 < n) :
    Nonempty (Sheaf.H.{w'} (modulesAb (twistingSheaf (grading A n) k)) n ≃+ (NegMon n k →₀ A)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨e⟩ := nonempty_cechH_equiv_H (A := A) (n := m + 1) k (m + 1)
  exact ⟨e.symm.trans (cechHTopEquiv k m)⟩
end GroundTheory.Arith.SchemeCoh.ProjSpace
