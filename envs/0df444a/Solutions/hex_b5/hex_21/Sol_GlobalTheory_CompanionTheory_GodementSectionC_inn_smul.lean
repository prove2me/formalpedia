-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementSectionC.inn_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:22.267225+00:00
-- url     : https://prove2.me/submissions/a9eba5a7-a312-4409-a0f5-303d74631ca6

import Mathlib
import Definitions.hex_cd.hex_e8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_StSmooth
import Definitions.hex_05.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzStable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementSectionC
open Ad3.K.LC
namespace GlobalTheory.CompanionTheory.GodementSectionC
theorem _root_.solution (c : ℂ) (Ψ : Sw) (g : GL (Fin 3) ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ) :
    inn (c • Ψ) g M t = c * inn Ψ g M t := by
  unfold inn
  rw [← integral_const_mul]
  congr 1
  funext p
  rw [SchwartzMap.smul_apply, smul_eq_mul]
  ring
end GlobalTheory.CompanionTheory.GodementSectionC
