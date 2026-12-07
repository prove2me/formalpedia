-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GlobalWhittakerPsi.local_whittaker_unipotent_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:49:53.649368+00:00
-- url     : https://prove2.me/submissions/b42597c9-b86b-4dbc-8626-be3203ce01b3

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_1c.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilAdditiveCharacterHypothesis
import Definitions.hex_5c.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitAdditiveCharacterHypothesis
import Definitions.hex_2b.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedThetaSpherical
import Definitions.hex_22.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NontrivialGaloisPlaceDegreeTwo
import Definitions.hex_01.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetFinAtMemIntegralGL
import Definitions.hex_c3.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentIdealRat
import Definitions.hex_70.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SummableUnitBounds_SBoundOf
import Definitions.hex_47.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorizationPureIntegrand
import Definitions.hex_e4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalWhittakerUnipotentCharacter
import Theorems.hex_e2.hex_cb.Thm_GlobalTheory_CompanionTheory_QuadPlace_finrank_eq_two_of_ne_refl
import Theorems.hex_45.hex_11.Thm_GlobalTheory_CompanionTheory_StdCharQ_stdChar
import Theorems.hex_d5.hex_11.Thm_GlobalTheory_CompanionTheory_WeilPsi_wPsi
import Theorems.hex_12.hex_17.Thm_GlobalTheory_CompanionTheory_WeilSplit_SplitAdditiveCharacter_sPsi
import Theorems.hex_ac.hex_50.Thm_GroundTheory_Automorphic_FourierWhittaker_IsLastRowUnit_inv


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
open GroundTheory.Global.AdicLiesOver
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GlobalWhittakerPsi
namespace GlobalTheory.CompanionTheory.GlobalWhittakerPsi
theorem _root_.solution {K : Type} [Field K] [NumberField K] (h2 : Module.finrank ℚ K = 2)
    {c : HeckeCharacter K} {v : Pl} (M : LM c v) (hok : M.ok) (x : Qv v) (g : GL (Fin 2) (Qv v)) :
    M.W (uni2 x * g) = (((GP.psiF v)⁻¹ x : Circle) : ℂ) * M.W g := by
  have hstd : IsStd (GP.psiF v) := GlobalTheory.CompanionTheory.StdCharQ.stdChar v
  have hχc : Continuous ((GP.psiF v)⁻¹ : AddChar (Qv v) Circle) := by
    have : (((GP.psiF v)⁻¹ : AddChar (Qv v) Circle) : Qv v → Circle) = fun x => (GP.psiF v x)⁻¹ := by
      funext x; exact AddChar.inv_apply' _ _
    rw [this]
    exact hstd.1.inv
  have hχ1 : (GP.psiF v)⁻¹ ≠ 1 := inv_ne_one.mpr hstd.2.1
  cases M with
  | @sp w₁ w₂ i₁ i₂ Φ =>
    exact GlobalTheory.CompanionTheory.WeilSplit.SplitAdditiveCharacter.sPsi (Qv v) _ hχc hχ1 _ _ Φ x g
  | @ns w i σ η Φ =>
    haveI := i
    obtain ⟨-, hσ, hη, -⟩ := hok
    exact GlobalTheory.CompanionTheory.WeilPsi.wPsi (Qv v) _ hχc hχ1 (Kv K w)
      (GlobalTheory.CompanionTheory.QuadPlace.finrank_eq_two_of_ne_refl K h2 v w i σ hσ)
      (continuous_adicCompletionMap v w) σ hσ η hη _ Φ x g
end GlobalTheory.CompanionTheory.GlobalWhittakerPsi
