-- Prove2me | solution 1 for GlobalTheory.FlagZ.Plane.exists_pt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:48:07.588993+00:00
-- url     : https://prove2.me/submissions/72e8240e-6086-4b5a-8a28-6802e33d0835

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_34.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedImmersionSurjectiveLine
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix TopologicalSpace MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ArInt
noncomputable section
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Plane
namespace GlobalTheory.FlagZ.Plane
theorem _root_.solution {n : ℕ} (z : PSpace ℤ n) : ∃ (K : Type) (_ : Field K) (v : Fin (n + 1) → K)
    (hv : Ideal.span (Set.range v) = ⊤), pt (Int.castRingHom K) v hv (IsLocalRing.closedPoint K) = z := by
  obtain ⟨v, hv⟩ := projPt_surjective (Int.castRingHom ((PSpace ℤ n).residueField z))
    ⟨(PSpace ℤ n).fromSpecResidueField z, toZ_ext _ _⟩
  refine ⟨_, inferInstance, v.1, v.2, ?_⟩
  exact (congrArg (fun f => f.1 (IsLocalRing.closedPoint _)) hv).trans (Scheme.fromSpecResidueField_apply _ _)
end GlobalTheory.FlagZ.Plane
