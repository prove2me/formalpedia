-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SwapInt.isAdm_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T01:00:31.759877+00:00
-- url     : https://prove2.me/submissions/eaf44716-a119-4023-aab6-856c98f8abc9

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Definitions.hex_db.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCompactSecondCountable
import Definitions.hex_10.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdmissibleLinearFunctional
import Theorems.hex_91.hex_85.Thm_GlobalTheory_CompanionTheory_SwapInt_ordL_mul_of_ne
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul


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
theorem _root_.solution {w : ℂ} (hw : w ≠ 0) {F : L → ℂ} (hF : IsAdm w F) {c : L} (hc : c ≠ 0) :
    IsAdm w (fun x => F (c * x)) := by
  obtain ⟨h1, R, C, h2⟩ := hF
  refine ⟨h1.comp_continuous (continuous_const.mul continuous_id), R - ordL c, C * w ^ (-ordL c),
    fun x hx hr => ?_⟩
  have ho := ordL_mul_of_ne hc hx
  show F (c * x) = _
  rw [h2 _ (mul_ne_zero hc hx) (by omega), ho, neg_add, zpow_add₀ hw, mul_assoc]
end GlobalTheory.CompanionTheory.SwapInt
