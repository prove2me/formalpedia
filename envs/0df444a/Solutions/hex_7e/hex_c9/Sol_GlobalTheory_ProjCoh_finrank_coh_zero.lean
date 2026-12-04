-- Prove2me | solution 1 for GlobalTheory.ProjCoh.finrank_coh_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:38:04.447156+00:00
-- url     : https://prove2.me/submissions/6b99f4fd-2ff4-40e5-8a67-ae49f2366e93

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_42.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqSecHomSecToPow
import Definitions.hex_37.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_NonemptyBasisPolyGrading
import Definitions.hex_7b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsIsoGrCechMapPolyToGamma
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_09.hex_b3.Thm_GlobalTheory_ProjCoh_card_natVec
import Theorems.hex_03.hex_9e.Thm_GlobalTheory_ProjCoh_nonempty_basis_polyGrading


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Filter DirectSum
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self)
open GlobalTheory
open GlobalTheory.ProjCoh
open MvPolynomial Twist
open GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable (R : Type) [CommRing R] (N : ℕ)
variable {N}
namespace GlobalTheory.ProjCoh
theorem _root_.solution [Nontrivial R] (hN : 1 ≤ N) (n : ℤ) :
    Module.finrank R (coh (sheafO R N n) 0) = (n + N).toNat.choose N := by
  obtain ⟨b⟩ := nonempty_basis_polyGrading R N n
  rw [Module.finrank_eq_nat_card_basis (b.map (formsEquivCohZero R hN n)), card_natVec N hN]
end GlobalTheory.ProjCoh
