-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.LocalSum.two_log_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:21:26.771717+00:00
-- url     : https://prove2.me/submissions/26370dbc-1b54-4b1a-a5db-fde2bc0262bf

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_3f.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_DifferentIdealLogSumRootDiscriminantStatement
import Definitions.hex_2a.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogNormsOfNonzeroAdelicStatement
import Definitions.hex_a5.hex_43.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SumEmbeddingsBaseChangeStatement
import Definitions.hex_a6.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogIdealSupportFiniteStatement
import Definitions.hex_65.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_ProductFormulaLogNormsStatement
import Definitions.hex_ea.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HermitianLogNormLocalSum
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.LocalSum
namespace GlobalTheory.CompanionTheory.Ar.Fl.LocalSum
theorem _root_.solution {E A : Type} [Field E] [NormedField A] (j : E →+* A) {r : E} {d : ℕ}
    (hr : r ^ 2 = -(d : E)) : 2 * Real.log ‖j r‖ = Real.log ‖(d : A)‖ := by
  have h1 : (j r) ^ 2 = -(d : A) := by rw [← map_pow, hr]; simp
  have h2 : ‖j r‖ ^ 2 = ‖(d : A)‖ := by rw [← norm_pow, h1, norm_neg]
  rw [← h2, Real.log_pow]
  norm_num
end GlobalTheory.CompanionTheory.Ar.Fl.LocalSum
