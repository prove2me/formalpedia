-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.VKMap.firstEmbedding_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:48:26.15934+00:00
-- url     : https://prove2.me/submissions/f01ad1f9-fd78-4c29-ae0a-af1feb5c65b1

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_2d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceEmbeddingPropertiesStatement
import Definitions.hex_b2.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationVectorHomomorphism
import Theorems.hex_16.hex_00.Thm_GlobalTheory_CompanionTheory_FexTheta_VKMap_degreeOneEmbedding_algebraMap_split
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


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
theorem _root_.solution (hK : Module.finrank ℚ K = 2) (L : LM c v) (hL : L.ok) (a b : K) :
    e1 L (a * b) = e1 L a * e1 L b := by
  cases L with
  | @sp w₁ w₂ h₁ h₂ Φ =>
    show dg1 v w₁ (a * b) = dg1 v w₁ a * dg1 v w₁ b
    apply (algebraMap (Qv v) (Kv K w₁)).injective
    rw [map_mul, degreeOneEmbedding_algebraMap_split hK w₁ w₂ hL.1, degreeOneEmbedding_algebraMap_split hK w₁ w₂ hL.1, degreeOneEmbedding_algebraMap_split hK w₁ w₂ hL.1, map_mul]
  | ns w σ η Φ => exact (one_mul 1).symm
end GlobalTheory.CompanionTheory.FexTheta.VKMap
