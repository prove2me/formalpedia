-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.StdSmoothChart.dualEval_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:37:44.506098+00:00
-- url     : https://prove2.me/submissions/6ce1f1a0-81f0-4236-8d85-96223ad47b2b

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_ac.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ImplicitFunctionHolomorphicStatement
import Definitions.hex_8e.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AnChart
import Definitions.hex_fa.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationDeterminesChart
import Theorems.hex_e2.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_dirDeriv_C
import Theorems.hex_0a.hex_d2.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_dirDeriv_add
import Theorems.hex_76.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_dirDeriv_mul
import Theorems.hex_03.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_dirDeriv_X
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.StdSmoothChart
open MvPolynomial
variable {R ι : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.Ar.StdSmoothChart
theorem _root_.solution [Fintype ι] (ψ : R →+* ℂ) (x v : ι → ℂ) (p : MvPolynomial ι R) :
    (dualEval ψ x v p).fst = eval₂ ψ x p ∧ (dualEval ψ x v p).snd = dirDeriv ψ x v p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [dualEval, dirDeriv_C]
  | add p q hp hq =>
    simp [map_add, hp.1, hp.2, hq.1, hq.2, dirDeriv_add]
  | mul_X p i hp =>
    have hX : dualEval ψ x v (X i) = TrivSqZeroExt.inl (x i) + TrivSqZeroExt.inr (v i) := by
      simp [dualEval]
    rw [map_mul, hX]
    refine ⟨by simp [hp.1], ?_⟩
    rw [dirDeriv_mul, dirDeriv_X]
    simp [hp.1, hp.2, mul_comm]
    ring
end GlobalTheory.CompanionTheory.Ar.StdSmoothChart
