-- Prove2me | solution 1 for SphereOddDegree.kroneckerFunctional_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:45:33.08089+00:00
-- url     : https://prove2.me/submissions/33db2c26-314e-4056-b8b7-9cf7c55e0bba

import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.RingTheory.Ideal.Lattice
import Definitions.hex_d9.hex_57.Def_NRR_OddSphereDegree_AlgebraicTopology_H1ClassifierZMod2
import Theorems.hex_f4.hex_d9.Thm_SphereOddDegree_homology_hom_ext

set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (X : TopCat.{0}) (n : ℕ)
    (φ ψ : singularCochainGroup (ZMod 2) X n)
    (hφ : cochainCoboundary (ZMod 2) X n φ = 0) (hψ : cochainCoboundary (ZMod 2) X n ψ = 0)
    (hφψ : cochainCoboundary (ZMod 2) X n (φ + ψ) = 0) :
    kroneckerFunctional X n (φ + ψ) hφψ
      = kroneckerFunctional X n φ hφ + kroneckerFunctional X n ψ hψ := by
  apply homology_hom_ext
  have h1 := kroneckerFunctional_homologyπ X n (φ + ψ) hφψ
  have h2 := kroneckerFunctional_homologyπ X n φ hφ
  have h3 := kroneckerFunctional_homologyπ X n ψ hψ
  rw [Preadditive.comp_add, h2, h3, ← Preadditive.comp_add, h1]
end SphereOddDegree
