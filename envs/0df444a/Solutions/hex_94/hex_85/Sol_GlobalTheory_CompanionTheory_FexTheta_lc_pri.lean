-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.lc_pri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:02:19.911713+00:00
-- url     : https://prove2.me/submissions/b2e29144-211c-4e3a-a605-ed0aec7c6371

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_d1.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalComponentRationalIdele

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta
namespace GlobalTheory.CompanionTheory.FexTheta
theorem _root_.solution (v : Pl) (α : ℚˣ) : ((Ad3.R.lc v (pri α) : (Qv v)ˣ) : Qv v) = (((α : ℚˣ) : ℚ) : Qv v) := by
  have h : ∀ f : ℚ →+* Qv v, f (α : ℚ) = (((α : ℚˣ) : ℚ) : Qv v) := fun f => eq_ratCast f _
  exact h (((GroundTheory.Automorphic.GodementSection.adeleAt v).comp Adele2.finRingHom).comp (algebraMap ℚ 𝔸[ℚ]))
end GlobalTheory.CompanionTheory.FexTheta
