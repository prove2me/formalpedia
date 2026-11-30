-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepBlock.inFlagDomain_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:22:09.645767+00:00
-- url     : https://prove2.me/submissions/3f670fb9-ffbe-40f3-96bf-d021b2305375

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialBlockDecomposition
import Theorems.hex_04.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepBlock_det_eq_sd_mul
import Theorems.hex_76.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepBlock_sub_conj
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepBlock
variable {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.StepBlock
theorem _root_.solution {j : ℕ} {Pi h : Matrix (Fin N) (Fin N) ℂ} (hP : InFlagDomain N j Pi)
    (hh : IsBlockDiag j h) (hd : h.det ≠ 0) : InFlagDomain N j (Pi * h) := by
  refine ⟨by rw [Matrix.det_mul]; exact hP.1.mul (isUnit_iff_ne_zero.2 hd), ?_⟩
  have hz : ∀ a b, ¬ Lt (N := N) (N - j) a → Lt (N := N) (N - j) b → h a b = 0 :=
    fun a b ha hb => hh a b fun e => ha (e.2 hb)
  have hz' : ∀ a, ¬ Lt (N := N) (N - j) a → ∀ b, Lt (N := N) (N - j) b → h a b = 0 :=
    fun a ha b hb => hz a b ha hb
  have hdet : (sq h (Lt (N - j))).det ≠ 0 := by
    intro e
    apply hd
    rw [det_eq_sd_mul h (Lt (N - j)) hz']
    show (sq h (Lt (N - j))).det * _ = 0
    rw [e, zero_mul]
  have hgram : gramOf (sigForm N j) (Pi * h) = hᴴ * gramOf (sigForm N j) Pi * h := by
    simp only [gramOf, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have e1 : gramHead (sigForm N j) (N - j) (Pi * h) =
      (sq h (Lt (N - j)))ᴴ * gramHead (sigForm N j) (N - j) Pi * sq h (Lt (N - j)) := by
    unfold gramHead
    rw [hgram]
    exact sub_conj h _ (Lt (N - j)) hz
  rw [e1]
  have e2 : -((sq h (Lt (N - j)))ᴴ * gramHead (sigForm N j) (N - j) Pi * sq h (Lt (N - j))) =
      (sq h (Lt (N - j)))ᴴ * (-gramHead (sigForm N j) (N - j) Pi) * sq h (Lt (N - j)) := by
    simp only [Matrix.mul_neg, Matrix.neg_mul]
  rw [e2]
  exact hP.2.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)))
end GlobalTheory.CompanionTheory.Ar.PB.StepBlock
