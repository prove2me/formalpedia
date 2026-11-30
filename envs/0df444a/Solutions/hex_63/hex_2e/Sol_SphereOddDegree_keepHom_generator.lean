-- Prove2me | solution 1 for SphereOddDegree.keepHom_generator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:54:13.780137+00:00
-- url     : https://prove2.me/submissions/256638cb-41e3-4acc-bcf0-50ef59c09077

import Definitions.hex_ee.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubordinateChains
import Mathlib
import Definitions.hex_57.hex_1b.Def_NRR_OddSphereDegree_AlgebraicTopology_CoordinateProjection

set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
set_option linter.deprecated false
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (P : singularSimplices X n → Prop) [DecidablePred P]
    (σ : singularSimplices X n) :
    (keepHom R X P).hom (chainGenerator R X n σ)
      = if P σ then chainGenerator R X n σ else 0 := by
  have h := Sigma.ι_desc (fun σ => if P σ then Sigma.ι (fun (_ : singularSimplices X n) => ModuleCat.of R R) σ else 0) σ
  have h2 := congrArg (fun (m : ModuleCat.of R R ⟶ singularChainGroup R X n) => m.hom (1 : R)) h
  erw [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  have hgen : chainGenerator R X n σ = (Sigma.ι (fun (_ : singularSimplices X n) => ModuleCat.of R R) σ).hom (1 : R) := rfl
  rw [hgen]
  refine h2.trans ?_
  by_cases hP : P σ
  · rw [if_pos hP]
    erw [if_pos hP]
    rfl
  · rw [if_neg hP]
    erw [if_neg hP, ModuleCat.hom_zero, LinearMap.zero_apply]
end SphereOddDegree
