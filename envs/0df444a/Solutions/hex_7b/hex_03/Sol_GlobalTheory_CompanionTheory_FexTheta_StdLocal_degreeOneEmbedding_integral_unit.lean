-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.StdLocal.degreeOneEmbedding_integral_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:53:17.48562+00:00
-- url     : https://prove2.me/submissions/36f8e7b4-8b52-4536-8457-63ce9d58e9f3

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_2d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceEmbeddingPropertiesStatement
import Definitions.hex_70.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedThetaValueIndicator
import Definitions.hex_11.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionTorusEquivariant
import Definitions.hex_64.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardLocalCoefficientValues
import Theorems.hex_51.hex_db.Thm_GlobalTheory_CompanionTheory_BaseChangeFunctionalEquation_algebraMap_bijective
import Theorems.hex_69.hex_5d.Thm_GlobalTheory_CompanionTheory_StdSphVal_degreeOneEmbedding_mem_integers_iff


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.StdLocal
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.FexTheta.StdLocal
theorem _root_.solution (v : Pl) (w : PlK K) [w.asIdeal.LiesOver v.asIdeal]
    (h1 : Module.finrank (Qv v) (Kv K w) = 1) (κ : Kˣ)
    (h : ((atW w κ : (Kv K w)ˣ) : Kv K w) ∈ 𝒪[Kv K w])
    (h' : (((atW w κ)⁻¹ : (Kv K w)ˣ) : Kv K w) ∈ 𝒪[Kv K w]) :
    dg1 v w (κ : K) ≠ 0 ∧ dg1 v w (κ : K) ∈ 𝒪[Qv v] ∧ (dg1 v w (κ : K))⁻¹ ∈ 𝒪[Qv v] := by
  have hb := GlobalTheory.CompanionTheory.BaseChangeFunctionalEquation.algebraMap_bijective v w h1
  have e : ∀ ξ : K, algebraMap (Qv v) (Kv K w) (dg1 v w ξ) = algebraMap K (Kv K w) ξ :=
    fun ξ => Function.rightInverse_invFun hb.2 _
  have hmul : dg1 v w (κ : K) * dg1 v w ((κ⁻¹ : Kˣ) : K) = 1 := by
    apply hb.1
    rw [map_mul, e, e, map_one, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  refine ⟨left_ne_zero_of_mul_eq_one hmul, (GlobalTheory.CompanionTheory.StdSphVal.degreeOneEmbedding_mem_integers_iff v w h1 _).2 h, ?_⟩
  rw [inv_eq_of_mul_eq_one_right hmul]
  refine (GlobalTheory.CompanionTheory.StdSphVal.degreeOneEmbedding_mem_integers_iff v w h1 _).2 ?_
  have e2 : atW w κ⁻¹ = (atW w κ)⁻¹ := map_inv _ _
  change ((atW w κ⁻¹ : (Kv K w)ˣ) : Kv K w) ∈ 𝒪[Kv K w]
  rw [e2]
  exact h'
end GlobalTheory.CompanionTheory.FexTheta.StdLocal
