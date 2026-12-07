-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.whittaker_diagonal_norm_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:20:51.090515+00:00
-- url     : https://prove2.me/submissions/9371af75-4612-45fe-86bb-5c4f736d9f6c

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_6c.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalComponentRationalIdeleStatement
import Definitions.hex_12.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldWeilActionDiagonalStatement
import Definitions.hex_74.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalNormAtInertPlaceStatement
import Definitions.hex_c6.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldWhittakerDiagonalNorm
import Theorems.hex_e2.hex_cb.Thm_GlobalTheory_CompanionTheory_QuadPlace_finrank_eq_two_of_ne_refl
import Theorems.hex_45.hex_11.Thm_GlobalTheory_CompanionTheory_StdCharQ_stdChar
import Theorems.hex_c4.hex_8f.Thm_GlobalTheory_T_field_weil_action_diagonal
import Theorems.hex_a5.hex_6c.Thm_GlobalTheory_T_local_component_rational_idele
import Theorems.hex_80.hex_49.Thm_GlobalTheory_T_local_norm_at_inert_place
import Theorems.hex_ac.hex_50.Thm_GroundTheory_Automorphic_FourierWhittaker_IsLastRowUnit_inv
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta
namespace GlobalTheory.CompanionTheory.FexTheta
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → ∀ (c : HeckeCharacter K) (v : Pl) (L : LM c v),
  L.ok → ¬ L.IsSp → ∀ (g : GL (Fin 2) (Qv v)) (κ : Kˣ),
    L.W (dg2 (nv v κ) 1 * g) = cW L κ * mp (nv v κ) (1 / 2) * locI L g κ := by
  intro K _ _ h2 c v m hok hsp g κ
  have hstd : IsStd (GP.psiF v) := GlobalTheory.CompanionTheory.StdCharQ.stdChar v
  have hχc : Continuous ((GP.psiF v)⁻¹ : AddChar (Qv v) Circle) := by
    have : (((GP.psiF v)⁻¹ : AddChar (Qv v) Circle) : Qv v → Circle) = fun x => (GP.psiF v x)⁻¹ := by
      funext x; exact AddChar.inv_apply' _ _
    rw [this]
    exact hstd.1.inv
  have hχ1 : (GP.psiF v)⁻¹ ≠ 1 := inv_ne_one.mpr hstd.2.1
  cases m with
  | @sp w₁ w₂ i₁ i₂ Φ => exact absurd trivial hsp
  | @ns w i σ η Φ =>
    haveI := i
    obtain ⟨hu, hσ, hη, hΦ⟩ := hok
    have hN : ((nv v κ : (Qv v)ˣ) : Qv v) = Algebra.norm (Qv v) ((atW w κ : (Kv K w)ˣ) : Kv K w) := by
      have h1 := GlobalTheory.T.local_norm_at_inert_place K h2 v w hu (κ : K)
      have h3 := GlobalTheory.T.local_component_rational_idele v (Units.map (Algebra.norm ℚ : K →* ℚ) κ)
      show ((Ad3.R.lc v (pri (Units.map (Algebra.norm ℚ : K →* ℚ) κ)) : (Qv v)ˣ) : Qv v) = Algebra.norm (Qv v) (algebraMap K (Kv K w) (κ : K))
      rw [h3, h1]
      rfl
    have key := GlobalTheory.T.field_weil_action_diagonal (Qv v) _ hχc hχ1 (Kv K w)
      (GlobalTheory.CompanionTheory.QuadPlace.finrank_eq_two_of_ne_refl K h2 v w i σ hσ)
      (continuous_adicCompletionMap v w) σ hσ η hη _ Φ hΦ (atW w κ) (nv v κ) hN g 1
    rw [one_mul] at key
    have hWc : ∀ h : GL (Fin 2) (Qv v), (LM.ns w σ η Φ : LM c v).W h =
        GL2LocalData.piE (Kv K w) (GP.psiF v)⁻¹ σ η (localChar c w) h Φ 1 := by
      intro h
      rfl
    rw [hWc, key]
    rfl
end GlobalTheory.CompanionTheory.FexTheta
