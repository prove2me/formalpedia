-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ColOpen.hcSeq_eq_colU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T17:06:24.852746+00:00
-- url     : https://prove2.me/submissions/b03ba723-705d-49fd-b100-e8159a6ae2e9

import Definitions.hex_b6.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_CloudNonneg
import Mathlib
import Definitions.hex_0e.hex_4b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HilbertSchmidtHalfBound
import Definitions.hex_71.hex_a0.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_WeightShiftProduct
import Definitions.hex_fc.hex_95.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_LogRatioLowerBoundOfLogVandermondeGap
import Definitions.hex_94.hex_e4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_IndicatorValueMemUnitInterval
import Definitions.hex_a3.hex_9e.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_UpperPlaceHolds
import Definitions.hex_6e.hex_c2.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_VandNSuccRight
import Definitions.hex_f5.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_VandNHcSeqEq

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
theorem _root_.solution (G : Grid W Δ S c code) (u : Pr.Word) (τ : X.Tau) {i : ℕ} (hi : i < R.k) :
    hcSeq W u τ i = colU R.k (c τ) Δ (code u) (hcSeq W u τ 0) (hcSeq W u τ (R.k - 1)) i := by
  unfold colU
  by_cases h0 : i = 0
  · rw [if_pos h0, h0]
  · rw [if_neg h0]
    by_cases h1 : i = R.k - 1
    · rw [if_pos h1, h1]
    · rw [if_neg h1]
      have hl : i - 1 < R.k - 2 := by omega
      have h2 := G.word u τ (i - 1) hl
      rw [show i - 1 + 1 = i by omega, G.cloud τ (i - 1) (by omega)] at h2
      rw [h2]
      rfl
end Formalism.L2.GlobalTheoryTheory.ColOpen
