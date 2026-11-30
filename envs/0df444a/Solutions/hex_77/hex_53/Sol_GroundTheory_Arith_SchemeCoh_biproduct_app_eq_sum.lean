-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.biproduct_app_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:53:35.339176+00:00
-- url     : https://prove2.me/submissions/e7779686-b351-4fa2-9a1f-a40b10e81e3d

import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
end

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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
variable {ι : Type} [Fintype ι] [DecidableEq ι] (M : ι → X.Modules)
theorem _root_.solution (U : X.Opens) (m : Γ(⨁ M, U)) :
    m = ∑ j, (biproduct.ι M j).app U ((biproduct.π M j).app U m)  := by
  have h : (∑ j, biproduct.π M j ≫ biproduct.ι M j) = 𝟙 (⨁ M) := biproduct.total
  let φ : ((⨁ M) ⟶ (⨁ M)) →+ (Γ(⨁ M, U) →+ Γ(⨁ M, U)) :=
    AddMonoidHom.mk' (fun f => (f.app U).hom) (fun f g => by
      ext x; rfl)
  have h2 := congrArg (fun f => φ f m) h
  simp only [map_sum, AddMonoidHom.finsetSum_apply] at h2
  exact h2.symm

