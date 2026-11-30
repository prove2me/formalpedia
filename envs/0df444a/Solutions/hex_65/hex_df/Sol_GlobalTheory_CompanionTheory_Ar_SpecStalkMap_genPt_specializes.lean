-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SpecStalkMap.genPt_specializes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:47:53.720703+00:00
-- url     : https://prove2.me/submissions/1fe6aea9-3c41-4dde-b12c-fbcd9f50f49e

import Mathlib
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_5d.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CodimOneGramTwistAgreeStatement
import Definitions.hex_24.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorIffStatement
import Definitions.hex_7d.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EqOfEqGenericProjectiveStatement
import Definitions.hex_4d.hex_89.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwPhiF
import Definitions.hex_0a.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EventuallyOneTmulAdicIntegralCoords
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_b4.hex_cc.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwistedGramMatricesMatch

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SpecStalkMap
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar.SpecStalkMap
theorem _root_.solution {R : CommRingCat} {Ω : Type} [Field Ω] (φ : R ⟶ CommRingCat.of Ω)
    (hφ : Function.Injective φ.hom) (q : Spec R) : genPt (Spec.map φ) ⤳ q := by
  apply (PrimeSpectrum.le_iff_specializes (R := R) _ _).1
  intro a ha
  have e : ((Spec.map φ).base (IsLocalRing.closedPoint Ω)) =
      PrimeSpectrum.comap φ.hom (IsLocalRing.closedPoint Ω) := rfl
  change a ∈ ((Spec.map φ).base (IsLocalRing.closedPoint Ω)).asIdeal at ha
  rw [e] at ha
  have h0 : φ.hom a = 0 := by
    by_contra h
    exact (IsLocalRing.mem_maximalIdeal _).1 ha (isUnit_iff_ne_zero.2 h)
  rw [show a = 0 from hφ (by rw [h0, map_zero])]
  exact q.asIdeal.zero_mem
end GlobalTheory.CompanionTheory.Ar.SpecStalkMap
