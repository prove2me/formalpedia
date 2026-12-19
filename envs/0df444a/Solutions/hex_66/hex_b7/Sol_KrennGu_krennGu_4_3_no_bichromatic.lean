-- Prove2me | solution 1 for KrennGu.krennGu_4_3_no_bichromatic
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-18T20:29:51.516573+00:00
-- url     : https://prove2.me/submissions/cdc31642-6758-41b7-8e3b-5ce9101a5f74

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finsupp.Lex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_58.hex_ef.Def_KrennGu_EqSystem
import Theorems.hex_47.hex_96.Thm_KrennGu_krennGu_monochromatic_rigidity

open scoped BigOperators
open MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 1600000

open KrennGu in
theorem solution {F : Type*} [Field F]
    (W : WeightsN 4 3 F) (hW : EqSystemN 4 3 W) :
    ∀ u v : Fin 4, u ≠ v → ∀ a b : Fin 3, a ≠ b → W (mkEdge u v a b) = 0 := by
  obtain ⟨c, hrigid, _, _⟩ := krennGu_monochromatic_rigidity (N := 4) (by omega) ⟨2, rfl⟩ W hW
  intro u v huv a b hab
  by_contra hne
  obtain ⟨ha, hb⟩ := hrigid u v huv a b hne
  exact hab (ha.trans hb.symm)
