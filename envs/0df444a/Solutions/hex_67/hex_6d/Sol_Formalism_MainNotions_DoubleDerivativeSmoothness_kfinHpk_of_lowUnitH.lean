-- Prove2me | solution 1 for Formalism.MainNotions.DoubleDerivativeSmoothness.kfinHpk_of_lowUnitH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:42:32.755578+00:00
-- url     : https://prove2.me/submissions/18ba19cc-bbfa-4bbf-86b6-75ec8730b9af

import Definitions.hex_cd.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PairOfInputs
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_2d.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_SmoothVectorsTranslateUnitary
import Definitions.hex_76.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KfinOfMemLowKSub
import Theorems.hex_33.hex_43.Thm_Formalism_MainNotions_DoubleDerivativeSmoothness_kfin_of_mem_lowKSub
import Theorems.hex_b9.hex_c3.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_kstable_Hpk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.MainNotions Formalism.MainNotions.DoubleDerivativeSmoothness
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BridgeLemma₄
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Formalism.MainNotions.DoubleDerivativeSmoothness
theorem _root_.solution {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ}
    {σ : Mx k r → (H →L[ℂ] H)} {w : H} (hw : IsLowUnitH k r ε lam σ w) : IsKFinHpk (k := k) (r := r) σ w := by
  obtain ⟨P, hP, -, hmem⟩ := hw
  obtain ⟨S, hfd, hwS, hst⟩ := kfin_of_mem_lowKSub hmem
  exact ⟨S, hfd, hwS, Formalism.MainNotions.LowestKTypeMultiplicity.kstable_Hpk hP hst⟩
end Formalism.MainNotions.DoubleDerivativeSmoothness
