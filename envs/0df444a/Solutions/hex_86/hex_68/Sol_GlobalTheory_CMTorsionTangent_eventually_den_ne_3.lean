-- Prove2me | solution 3 for GlobalTheory.CMTorsionTangent.eventually_den_ne
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T05:34:47.378291+00:00
-- url     : https://prove2.me/submissions/7667edd8-53da-4c95-a51c-b6d3d607ddbb

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_23.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnimodularSolCoords
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_10.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealValDifferentEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (upIdele IsLatOf)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory.CMTorsion
open GlobalTheory.WeierstrassCurve (scheme toSpec mapHom)
noncomputable section
open GlobalTheory GlobalTheory.CMTorsionTangent
open Filter Topology
theorem solution (Λ : PeriodPair) :
    ∀ᶠ t in 𝓝 (0 : ℂ), 2 - t ^ 3 * Λ.derivWeierstrassPExcept 0 t ≠ 0 := by
  have hc : ContinuousAt (fun t : ℂ => 2 - t ^ 3 * Λ.derivWeierstrassPExcept 0 t) 0 :=
    continuousAt_const.sub ((continuousAt_id.pow 3).mul
      (Λ.analyticAt_derivWeierstrassPExcept 0).continuousAt)
  have h0 : (fun t : ℂ => 2 - t ^ 3 * Λ.derivWeierstrassPExcept 0 t) 0 ≠ 0 := by norm_num
  exact hc.eventually_ne h0
