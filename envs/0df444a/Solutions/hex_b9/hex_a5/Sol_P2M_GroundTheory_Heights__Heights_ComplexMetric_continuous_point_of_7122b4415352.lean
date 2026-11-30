-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ComplexMetric_continuous_point_of_7122b4415352
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:31:36.684198+00:00
-- url     : https://prove2.me/submissions/303e628d-0739-4e62-87d8-945032ecb7fd

import Mathlib
import Definitions.hex_98.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexMetrics_Statements
import Definitions.hex_de.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_ComplexMetrics_PRegularContinuous
import Theorems.hex_f5.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ProjTopology_continuous_iff_987b241a3e2f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.ComplexMetric
namespace GroundTheory.Heights₂.Heights.ComplexMetric
theorem _root_.solution (h₁ : ProjPointContinuous.Statement.{u}) {A : Type u} [CommRing A]
    {N : ℕ} (X : ProjScheme A N) (ρ : A →+* ℂ) : Continuous (X.point (ρ := ρ)) := by
  rw [X.ι.isClosedEmbedding.isInducing.continuous_iff]
  have e : (X.ι.base ∘ X.point (ρ := ρ)) = projPoint ρ ∘ Subtype.val := funext X.ι_point
  rw [e]
  exact (h₁ A N ρ).comp continuous_subtype_val
end GroundTheory.Heights₂.Heights.ComplexMetric
