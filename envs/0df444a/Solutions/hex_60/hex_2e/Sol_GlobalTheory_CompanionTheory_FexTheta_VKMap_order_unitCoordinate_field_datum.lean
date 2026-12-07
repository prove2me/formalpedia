-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.VKMap.order_unitCoordinate_field_datum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:49:37.297682+00:00
-- url     : https://prove2.me/submissions/959b78d8-29dd-4bb0-b2fb-9897fcb22d1a

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_2d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceEmbeddingPropertiesStatement
import Definitions.hex_b2.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationVectorHomomorphism
import Theorems.hex_8d.hex_24.Thm_GlobalTheory_CompanionTheory_FexTheta_VKMap_ord_one_Qv
import Theorems.hex_b6.hex_4c.Thm_GlobalTheory_CompanionTheory_FexTheta_VKMap_unitCoordinate_eq_firstEmbedding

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
theorem _root_.solution (hK : Module.finrank ℚ K = 2) (L : LM c v) (hL : L.ok) (hs : ¬ L.IsSp) (κ : Kˣ) :
    ord ((k1 L κ : (Qv v)ˣ) : Qv v) = 0 := by
  rw [unitCoordinate_eq_firstEmbedding hK L hL]
  cases L with
  | sp w₁ w₂ Φ => exact absurd trivial hs
  | ns w σ η Φ => exact ord_one_Qv
end GlobalTheory.CompanionTheory.FexTheta.VKMap
