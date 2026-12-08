-- Prove2me | solution 1 for Formalism.L2.KerInert.not_square_of_jacobi_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T03:57:46.886639+00:00
-- url     : https://prove2.me/submissions/aa32144f-a58d-4160-a915-959c7b665e55

import Definitions.hex_a8.hex_5a.Def_Formalism_LocalToGlobal_InertKernelTheory_OneCopyTh1S
import Definitions.hex_e4.hex_74.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ReBase
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_44.hex_fb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_RenameBlockSingleVariableSeries
import Definitions.hex_72.hex_22.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OneLetterGaussTranslateOfCmCase
import Definitions.hex_02.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_LatticeOnly
import Definitions.hex_19.hex_b1.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_IntegralSeriesOneLetter
import Definitions.hex_8f.hex_86.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_NotSquareOfJacobiNegOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
namespace Formalism.L2.KerInert
theorem _root_.solution (p : ℕ) [Fact p.Prime] (d : ℕ) (hj : jacobiSym (-(d : ℤ)) p = -1) :
    ¬ ∃ a : ZMod p, a ^ 2 = -(d : ZMod p) := by
  rintro ⟨a, ha⟩
  have hne : ((-(d : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hl : legendreSym p (-(d : ℤ)) = 0 := (legendreSym.eq_zero_iff p _).2 h0
    rw [jacobiSym.legendreSym.to_jacobiSym] at hl
    rw [hl] at hj; norm_num at hj
  have hsq : IsSquare ((-(d : ℤ) : ℤ) : ZMod p) := ⟨a, by push_cast; rw [← ha]; ring⟩
  have hl : legendreSym p (-(d : ℤ)) = 1 := (legendreSym.eq_one_iff p hne).2 hsq
  rw [jacobiSym.legendreSym.to_jacobiSym] at hl
  rw [hl] at hj; norm_num at hj
end Formalism.L2.KerInert
