-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.sum_of_meanN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:20:22.32365+00:00
-- url     : https://prove2.me/submissions/f916544e-0b4d-4cc4-993d-cf0993ed6a4c

import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
import Definitions.hex_da.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ColumnSpanNumericalFacts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (Sa Sb : Finset ℕ) (f : (ι → ℕ) → (ι → ℕ) → ℝ) (M : ℝ)
    (ha : 0 < Sa.card) (hb : 0 < Sb.card) (h : meanN Sa Sb f ≤ M) :
    ∑ A ∈ Fintype.piFinset (fun _ : ι => Sa), ∑ B ∈ Fintype.piFinset (fun _ : ι => Sb), f A B ≤
      M * ((Sa.card : ℝ) ^ Fintype.card ι * (Sb.card : ℝ) ^ Fintype.card ι) := by
  have hD : (0 : ℝ) < (Sa.card : ℝ) ^ Fintype.card ι * (Sb.card : ℝ) ^ Fintype.card ι :=
    mul_pos (pow_pos (by exact_mod_cast ha) _) (pow_pos (by exact_mod_cast hb) _)
  unfold meanN at h
  rwa [div_le_iff₀ hD] at h
end Formalism.MainNotions.flipOneThree.Pf
