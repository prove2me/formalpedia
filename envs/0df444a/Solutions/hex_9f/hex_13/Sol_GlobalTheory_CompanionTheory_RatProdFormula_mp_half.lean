-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RatProdFormula.mp_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:05:48.007124+00:00
-- url     : https://prove2.me/submissions/db232193-48fb-47ed-857f-f6f86b8c719d

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_f2.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductFormulaModulusRational
import Theorems.hex_14.hex_23.Thm_GlobalTheory_CompanionTheory_RatProdFormula_nf_pos
import Theorems.hex_ea.hex_10.Thm_GlobalTheory_CompanionTheory_RatProdFormula_mp_eq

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RatProdFormula
namespace GlobalTheory.CompanionTheory.RatProdFormula
theorem _root_.solution (α : ℚˣ) (v : Pl) :
    mp (Ad3.R.lc v (pri α)) (1 / 2) = ((nf α v ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
  rw [mp_eq, Complex.ofReal_cpow (nf_pos α v).le]
  norm_num
end GlobalTheory.CompanionTheory.RatProdFormula
