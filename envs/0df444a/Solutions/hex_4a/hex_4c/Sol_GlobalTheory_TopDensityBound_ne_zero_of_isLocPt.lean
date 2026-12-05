-- Prove2me | solution 1 for GlobalTheory.TopDensityBound.ne_zero_of_isLocPt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:27:36.983164+00:00
-- url     : https://prove2.me/submissions/da7b7243-9f66-445d-8118-9113be2d6db8

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_03.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLemB
import Definitions.hex_01.hex_55.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NeZeroOfIsLocPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open GlobalTheory GlobalTheory.TopDensityBound
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
variable {P : M.Par}
theorem solution {r : ℕ} (c : Fin (r + 1) → ℂ) (h : D.IsLocPt (TBB.bigPt r c) (r + 1)) (l : Fin (r + 1)) :
    c l ≠ 0 := by
  have := h.1 (1, c l) (by unfold TBB.bigPt; exact List.mem_ofFn.2 ⟨l, rfl⟩)
  exact this.2
