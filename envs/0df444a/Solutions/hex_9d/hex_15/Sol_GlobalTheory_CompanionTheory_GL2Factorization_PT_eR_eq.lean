-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2Factorization.PT.eR_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:38:04.200586+00:00
-- url     : https://prove2.me/submissions/ab5c0306-3f60-41b4-82ce-48014d9f66db

import Mathlib
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_47.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorizationPureIntegrand
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md KA lc)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.GL2Factorization
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Factorization GlobalTheory.CompanionTheory.GL2Factorization.PT
namespace GlobalTheory.CompanionTheory.GL2Factorization.PT
theorem _root_.solution (x : InfiniteAdeleRing ℚ) : GP.eR (x GP.wR) = RationalIdeles.realEquiv x := by
  let φ : ℝ →+* ℝ := (GP.eR.toRingHom.comp (Pi.evalRingHom _ GP.wR)).comp
    RationalIdeles.realEquiv.symm.toRingHom
  have hφ : φ = RingHom.id ℝ := Subsingleton.elim _ _
  have h : φ (RationalIdeles.realEquiv x) = RationalIdeles.realEquiv x := by rw [hφ]; rfl
  have h2 : φ (RationalIdeles.realEquiv x) = GP.eR (x GP.wR) := by
    change GP.eR ((RationalIdeles.realEquiv.symm (RationalIdeles.realEquiv x)) GP.wR) = _
    rw [RingEquiv.symm_apply_apply]
  exact h2.symm.trans h
end GlobalTheory.CompanionTheory.GL2Factorization.PT
