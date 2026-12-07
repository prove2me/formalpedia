-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LamUnr.lamE_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:38:54.872725+00:00
-- url     : https://prove2.me/submissions/8d1607e1-0fb1-41a6-b8c0-5ae786b27f25

import Mathlib
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_db.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorHalfNeZero
import Theorems.hex_53.hex_2d.Thm_GlobalTheory_CompanionTheory_LamUnr_isUnramifiedChar_one
import Theorems.hex_d5.hex_0e.Thm_GlobalTheory_CompanionTheory_LamUnr_gam_half_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LamUnr
namespace GlobalTheory.CompanionTheory.LamUnr
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [MeasurableSpace E] [BorelSpace E] [Algebra F E] (χ : AddChar F Circle) (η : Fˣ →* ℂˣ), Ad3.IsStd χ → Ad3.IsStd (Ad3.K.GL2LocalData.chE E χ) → IsUnramifiedChar η → η * η = 1 → Ad3.K.GL2LocalData.lamE E χ η = 1 := by
  intro F _ _ _ _ _ _ E _ _ _ _ _ _ _ χ η hχ hχE hu hη
  unfold Ad3.K.GL2LocalData.lamE
  rw [gam_half_eq_one hχ.2.2 isUnramifiedChar_one (mul_one 1), gam_half_eq_one hχ.2.2 hu hη,
    gam_half_eq_one hχE.2.2 isUnramifiedChar_one (mul_one 1)]
  norm_num
end GlobalTheory.CompanionTheory.LamUnr
