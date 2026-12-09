-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ColOpen.vandN_hcSeq_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T00:01:16.284755+00:00
-- url     : https://prove2.me/submissions/f511b86c-d114-4456-a358-3209d0af074d

import Definitions.hex_b6.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_CloudNonneg
import Mathlib
import Definitions.hex_0e.hex_4b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HilbertSchmidtHalfBound
import Definitions.hex_71.hex_a0.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_WeightShiftProduct
import Definitions.hex_fc.hex_95.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_LogRatioLowerBoundOfLogVandermondeGap
import Definitions.hex_94.hex_e4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_IndicatorValueMemUnitInterval
import Definitions.hex_a3.hex_9e.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_UpperPlaceHolds
import Definitions.hex_6e.hex_c2.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_VandNSuccRight
import Definitions.hex_f5.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_VandNHcSeqEq
import Theorems.hex_6c.hex_57.Thm_Formalism_L2_GlobalTheoryTheory_ColOpen_hcSeq_eq_colU
import Theorems.hex_7c.hex_32.Thm_Formalism_L2_Col_vandN_congr
import Theorems.hex_be.hex_8f.Thm_Formalism_LogVandermondeBounds_StandardLattice_vandN_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColOpen
open Formalism.BasicNotions Formalism.L2.Col Formalism.LogVandermondeBounds.StandardLattice Formalism.HermitianLattices.FormalDegreeBoundsAlt Formalism.HermitianLatticesTheory Finset
variable {X : Fields} {Pr : Primes X} {R : Ranks}
variable {W : Wts X Pr.Word R} {Δ S : ℝ} {c : X.Tau → ℝ} {code : Pr.Word → ℕ → ℕ}
namespace Formalism.L2.GlobalTheoryTheory.ColOpen
theorem _root_.solution (G : Grid W Δ S c code) (u : Pr.Word) (τ : X.Tau) :
    vandN (hcSeq W u τ) R.k = vandN (colU R.k (c τ) Δ (code u) (hcSeq W u τ 0) (hcSeq W u τ (R.k - 1))) R.k :=
  Formalism.LogVandermondeBounds.StandardLattice.vandN_congr _ _ _ fun _ hi => hcSeq_eq_colU G u τ hi
end Formalism.L2.GlobalTheoryTheory.ColOpen
