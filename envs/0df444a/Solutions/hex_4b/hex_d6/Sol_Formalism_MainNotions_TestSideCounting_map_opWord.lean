-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.map_opWord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T02:11:28.711728+00:00
-- url     : https://prove2.me/submissions/d9854ff9-5653-446c-8079-be9df719142b

import Definitions.hex_23.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_JetMatrixAlgebra
import Definitions.hex_17.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_WspanLeOpCl
import Definitions.hex_c4.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FockRAddRight
import Definitions.hex_4b.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FirstWeightLeConductor
import Theorems.hex_0f.hex_db.Thm_Formalism_MainNotions_G_LatticeSystems_kp_lamAt_antitone
import Theorems.hex_86.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_la_tw_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14
open Formalism.L2.G.Model (Th0 Lin Aa kapR kap thF)
open Formalism.L2.G.Model.TS (fockR)
open Formalism.MainNotions.G.LatticeSystems (la_tw la_tw_det kp_lamAt_antitone)
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') {n' k : ℕ}
    (l : List (Fin n' × (Fin k × Fin k))) (f : MvPolynomial (Fin n' × Fin k) R) :
    map φ (opWord l f) = opWord l (map φ f) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    show map φ (X (y.1, y.2.1) * pderiv (y.1, y.2.2) (opWord l f)) = X (y.1, y.2.1) * pderiv (y.1, y.2.2) (opWord l (map φ f))
    rw [map_mul, map_X, ← ih, pderiv_map]
end Formalism.MainNotions.TestSideCounting
