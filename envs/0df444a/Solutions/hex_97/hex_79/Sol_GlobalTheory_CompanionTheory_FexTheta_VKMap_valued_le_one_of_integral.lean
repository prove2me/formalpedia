-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.VKMap.valued_le_one_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:26:53.712371+00:00
-- url     : https://prove2.me/submissions/4bdd0694-f489-4539-8b14-a556e995c2a2

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_2d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceEmbeddingPropertiesStatement
import Definitions.hex_b2.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationVectorHomomorphism
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.VKMap
variable {K : Type} [Field K] [NumberField K] {c : HeckeCharacter K} {v : Pl}
namespace GlobalTheory.CompanionTheory.FexTheta.VKMap
theorem _root_.solution (w : PlK K) [w.asIdeal.LiesOver v.asIdeal] (x : Qv v) (y : K)
    (hy : IsIntegral ℤ y) (h : algebraMap (Qv v) (Kv K w) x = algebraMap K (Kv K w) y) :
    Valued.v x ≤ 1 := by
  obtain ⟨p, hp, hev⟩ := hy
  set φ := algebraMap (Qv v) (Kv K w) with hφ
  set ψ := algebraMap K (Kv K w) with hψ
  have h1 : p.eval₂ (Int.castRingHom (Qv v)) x = 0 := by
    apply φ.injective
    rw [Polynomial.hom_eval₂, h, map_zero]
    have e : φ.comp (Int.castRingHom (Qv v)) = ψ.comp (algebraMap ℤ K) := RingHom.ext_int _ _
    rw [e, ← Polynomial.hom_eval₂, hev, map_zero]
  have h3 : IsIntegral (Valued.v : Valuation (Qv v) _).integer x := by
    refine ⟨p.map (Int.castRingHom _), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have e : (algebraMap (Valued.v : Valuation (Qv v) _).integer (Qv v)).comp (Int.castRingHom _) =
        Int.castRingHom (Qv v) := RingHom.ext_int _ _
    rw [e, h1]
  exact (Valuation.integer.integers _).mem_of_integral h3
end GlobalTheory.CompanionTheory.FexTheta.VKMap
