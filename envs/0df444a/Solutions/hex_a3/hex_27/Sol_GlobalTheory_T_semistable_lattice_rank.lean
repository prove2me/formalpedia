-- Prove2me | solution 1 for GlobalTheory.T.semistable_lattice_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:06:37.696374+00:00
-- url     : https://prove2.me/submissions/f959998b-c85b-4fba-b0bf-83dcb6a48a4d

import Mathlib
import Definitions.hex_60.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemistableLatticeRank
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepIdeal
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemistableLatticeRankStatement
import Theorems.hex_6d.hex_06.Thm_GlobalTheory_LieRead_latRank_stepLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.LieRead
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (O : Setup D) (K : Type) [Field K] [NumberField K] (F : SemiFib K), F.P₀.g = (letters O.S.Dw).length → Full F.lieLat → ∀ (τ : D.host.E →+* ℂ) (k : ℕ), k ≤ O.S.Dw.mult τ → latRank K (stepLat O F τ k) = k := by
  first | exact @GlobalTheory.LieRead.latRank_stepLat | exact GlobalTheory.LieRead.latRank_stepLat | (intros; apply GlobalTheory.LieRead.latRank_stepLat <;> assumption)
end _root_.GlobalTheory.T
