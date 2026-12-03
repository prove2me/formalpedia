-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ProjScheme_smul_globalSections_def_e4935dbb8e65
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:28:20.252248+00:00
-- url     : https://prove2.me/submissions/07503357-533d-446d-b3db-9a88f7ee2f34

import Mathlib
import Definitions.hex_52.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HermitianLattice
import Definitions.hex_98.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexMetrics_Statements
import Definitions.hex_89.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPointsBase
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Definitions.hex_5e.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_ReducedTensors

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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MonoidalCategory MeasureTheory
  NumberField NumberField.ComplexEmbedding TensorProduct GroundTheory.Arith.SchemeCoh ComplexAt
open scoped LinearAlgebra.Projectivization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
attribute [instance] NormedBundle.instAddCommGroup NormedBundle.instModule NormedBundle.instFinite
  NormedBundle.instProjective
open GroundTheory.Heights₂.Heights.ProjScheme
variable {A : Type u} [CommRing A] {N : ℕ} (X : ProjScheme A N)
namespace GroundTheory.Heights₂.Heights.ProjScheme
theorem _root_.solution (L : X.X.Modules) (a : A) (s : X.H0 L) : a • s = X.baseHom a • s := rfl
end GroundTheory.Heights₂.Heights.ProjScheme
