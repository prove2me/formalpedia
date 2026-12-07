-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.VKMap.order_unitCoordinate_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:48:14.227696+00:00
-- url     : https://prove2.me/submissions/b6248f52-0684-4faa-a725-7ce81a82dcf9

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_2d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceEmbeddingPropertiesStatement
import Definitions.hex_b2.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationVectorHomomorphism
import Theorems.hex_df.hex_71.Thm_GlobalTheory_CompanionTheory_FexTheta_VKMap_ord_eq_zero_of_valued
import Theorems.hex_8d.hex_24.Thm_GlobalTheory_CompanionTheory_FexTheta_VKMap_ord_one_Qv
import Theorems.hex_97.hex_79.Thm_GlobalTheory_CompanionTheory_FexTheta_VKMap_valued_le_one_of_integral
import Theorems.hex_16.hex_00.Thm_GlobalTheory_CompanionTheory_FexTheta_VKMap_degreeOneEmbedding_algebraMap_split
import Theorems.hex_b6.hex_4c.Thm_GlobalTheory_CompanionTheory_FexTheta_VKMap_unitCoordinate_eq_firstEmbedding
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
theorem _root_.solution (hK : Module.finrank ℚ K = 2) (L : LM c v) (hL : L.ok) (κ : Kˣ) {d e : ℤ}
    (hd : IsIntegral ℤ ((d : K) * (κ : K))) (he : IsIntegral ℤ ((e : K) * ((κ⁻¹ : Kˣ) : K)))
    (hdv : Valued.v (d : Qv v) = 1) (hev : Valued.v (e : Qv v) = 1) :
    ord ((k1 L κ : (Qv v)ˣ) : Qv v) = 0 := by
  rw [unitCoordinate_eq_firstEmbedding hK L hL]
  cases L with
  | @sp w₁ w₂ h₁ h₂ Φ =>
    have hm := degreeOneEmbedding_algebraMap_split (v := v) hK w₁ w₂ hL.1
    show ord (dg1 v w₁ (κ : K)) = 0
    apply ord_eq_zero_of_valued
    have a1 : Valued.v (dg1 v w₁ (κ : K)) ≤ 1 := by
      have := valued_le_one_of_integral w₁ ((d : Qv v) * dg1 v w₁ (κ : K)) _ hd
        (by rw [map_mul, map_mul, hm, map_intCast, map_intCast])
      rwa [map_mul, hdv, one_mul] at this
    have a2 : Valued.v (dg1 v w₁ ((κ⁻¹ : Kˣ) : K)) ≤ 1 := by
      have := valued_le_one_of_integral w₁ ((e : Qv v) * dg1 v w₁ ((κ⁻¹ : Kˣ) : K)) _ he
        (by rw [map_mul, map_mul, hm, map_intCast, map_intCast])
      rwa [map_mul, hev, one_mul] at this
    have a3 : dg1 v w₁ (κ : K) * dg1 v w₁ ((κ⁻¹ : Kˣ) : K) = 1 := by
      apply (algebraMap (Qv v) (Kv K w₁)).injective
      rw [map_mul, hm, hm, ← map_mul, Units.mul_inv, map_one, map_one]
    have a4 : Valued.v (dg1 v w₁ (κ : K)) * Valued.v (dg1 v w₁ ((κ⁻¹ : Kˣ) : K)) = 1 := by
      rw [← map_mul, a3, map_one]
    refine le_antisymm a1 ?_
    calc (1 : _) = Valued.v (dg1 v w₁ (κ : K)) * Valued.v (dg1 v w₁ ((κ⁻¹ : Kˣ) : K)) := a4.symm
      _ ≤ Valued.v (dg1 v w₁ (κ : K)) * 1 := mul_le_mul_right a2 _
      _ = _ := mul_one _
  | ns w σ η Φ => exact ord_one_Qv
end GlobalTheory.CompanionTheory.FexTheta.VKMap
