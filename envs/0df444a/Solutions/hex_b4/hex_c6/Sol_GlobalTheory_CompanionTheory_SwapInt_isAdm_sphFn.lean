-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SwapInt.isAdm_sphFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T02:32:15.085324+00:00
-- url     : https://prove2.me/submissions/ef3fdd03-f83c-497d-90b7-ab7adba1eeac

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Definitions.hex_db.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCompactSecondCountable
import Definitions.hex_10.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdmissibleLinearFunctional
import Theorems.hex_52.hex_9c.Thm_GlobalTheory_CompanionTheory_SwapInt_v_le_exp_iff
import Theorems.hex_56.hex_a8.Thm_GlobalTheory_CompanionTheory_SwapInt_sphFn_of_lt
import Theorems.hex_26.hex_1e.Thm_GlobalTheory_CompanionTheory_SwapInt_isLocallyConstant_sphFn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SwapRoot MeasureTheory
open GlobalTheory.BorelUMod GlobalTheory.BorelUMod.UpLatIndex GlobalTheory.LineUMod
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapInt
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.CompanionTheory.SwapInt
theorem _root_.solution {ϖ : L} (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ)) (w : ℂ) :
    IsAdm w (sphFn (L := L) w) := by
  refine ⟨isLocallyConstant_sphFn hϖ w, -1, 1, fun x hx hr => ?_⟩
  have : ¬ Valued.v x ≤ 1 := by
    have := v_le_exp_iff hx 0
    rw [neg_zero, WithZero.exp_zero] at this
    rw [this]; omega
  rw [sphFn_of_lt this, one_mul]
end GlobalTheory.CompanionTheory.SwapInt
