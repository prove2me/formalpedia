-- Prove2me | solution 1 for GlobalTheory.Honda.EvenType.ord_subst_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:11:14.94263+00:00
-- url     : https://prove2.me/submissions/6ba17ca5-dd94-4c21-aa16-45be2745d578

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_56.hex_bc.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_InverseEndoIntegralHolds
import Definitions.hex_ac.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFrobeniusTwistLogAdditiveModPrimeStatement
import Definitions.hex_3e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFrobeniusTwistLogEigenModPrimeStatement
import Definitions.hex_85.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LazardBinomialNormUltrametricStatement
import Definitions.hex_35.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHondaTypeEvenFrobeniusPowers
import Theorems.hex_99.hex_23.Thm_GlobalTheory_Honda_EvenType_ord_mul
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_7f.hex_4d.Thm_Formalism_L2_Th1_C_Pts_hasSubst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
noncomputable section
open GlobalTheory GlobalTheory.Honda
open GlobalTheory.Honda.EvenType
open Formalism.L2.Th1.C
variable {K : Type} [Field K] {ι : Type}
namespace GlobalTheory.Honda.EvenType
theorem _root_.solution {g : K⟦X⟧} (h0 : constantCoeff g = 0) (h1 : coeff 1 g = 1)
    {A : MvPowerSeries ι K} (hA : MvPowerSeries.constantCoeff A = 0) :
    (2 : ℕ∞) ≤ (g.subst A - A).order := by
  obtain ⟨q, hq⟩ : (X : K⟦X⟧) ^ 2 ∣ g - X := by
    rw [X_pow_dvd_iff]
    intro m hm
    interval_cases m
    · simp [h0]
    · simp [h1]
  have hs := Pts.hasSubst hA
  have : g.subst A - A = A ^ 2 * q.subst A := by
    have := congrArg (PowerSeries.subst A) hq
    rwa [subst_sub hs, subst_mul hs, subst_pow hs, subst_X hs] at this
  rw [this]
  simpa using ord_mul (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero 2 hA)
    (zero_le : (0 : ℕ∞) ≤ (q.subst A : MvPowerSeries ι K).order)
end GlobalTheory.Honda.EvenType
