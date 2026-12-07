-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwistCont.val_tw_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:53:12.502478+00:00
-- url     : https://prove2.me/submissions/eeecbcf2-c6cb-4c75-b307-52915aa2ed1d

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_11.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionTorusEquivariant
import Definitions.hex_38.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedRepresentationHypothesis
import Definitions.hex_bd.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsStdInvAndTrivialAndNontrivial
import Definitions.hex_c3.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentIdealRat
import Definitions.hex_c6.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousTwistedLocalThetaInTorus
import Theorems.hex_af.hex_f5.Thm_GlobalTheory_CompanionTheory_PureTensor_LCC_mul
import Theorems.hex_48.hex_cc.Thm_GlobalTheory_CompanionTheory_SplitPi_piS_mem
import Theorems.hex_ab.hex_39.Thm_GlobalTheory_CompanionTheory_SplitRep_Good_mul
import Theorems.hex_1e.hex_4e.Thm_GlobalTheory_CompanionTheory_SplitTorus_piS_torus
import Theorems.hex_7a.hex_53.Thm_GlobalTheory_CompanionTheory_StdAddChar_isStd_inv_and_trivial_and_nontrivial
import Theorems.hex_45.hex_11.Thm_GlobalTheory_CompanionTheory_StdCharQ_stdChar
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwistCont
namespace GlobalTheory.CompanionTheory.TwistCont
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
    ∀ (c : HeckeCharacter K) (v : Pl) (L : LM c v),
    L.ok → ∀ g₀ : GL (Fin 2) (Qv v), L.plus g₀ → ∀ ξ : K,
      Continuous (fun τ : (Qv v)ˣ => (L.tw τ).val g₀ ξ) := by
  intro K _ _ _ c v L hL g₀ _ ξ
  cases L with
  | ns w σ η Φ => exact continuous_const
  | sp w₁ w₂ Φ =>
    obtain ⟨-, hlc, hcs⟩ := hL
    have hψ : IsStd (GP.psiF v) := GlobalTheory.CompanionTheory.StdCharQ.stdChar v
    obtain ⟨hχc, hχ1, -⟩ :=
      (GlobalTheory.CompanionTheory.StdAddChar.isStd_inv_and_trivial_and_nontrivial (Qv v) _ hψ).1
    have hf := (GlobalTheory.CompanionTheory.SplitPi.piS_mem hχc hχ1 (cAt c v w₁)
      (show Φ ∈ GL2LocalData.SBE (Qv v × Qv v) from ⟨hlc, hcs⟩) g₀).1
    have hτ : Continuous (fun τ : (Qv v)ˣ =>
        (dg1 v w₁ ξ, dg1 v w₂ ξ) * ((τ : Qv v), ((τ⁻¹ : (Qv v)ˣ) : Qv v))) :=
      continuous_const.mul (Units.continuous_val.prodMk (Units.continuous_val.comp continuous_inv))
    have e : (fun τ : (Qv v)ˣ => ((LM.sp w₁ w₂ Φ : LM c v).tw τ).val g₀ ξ) = fun τ : (Qv v)ˣ =>
        GL2LocalData.piS (GP.psiF v)⁻¹ (cAt c v w₁) g₀ Φ
          ((dg1 v w₁ ξ, dg1 v w₂ ξ) * ((τ : Qv v), ((τ⁻¹ : (Qv v)ˣ) : Qv v))) := by
      funext τ
      exact GlobalTheory.CompanionTheory.SplitTorus.piS_torus (Qv v) _ hχc hχ1 (cAt c v w₁) g₀ Φ τ _
    rw [e]
    exact hf.continuous.comp hτ
end GlobalTheory.CompanionTheory.TwistCont
