-- Prove2me | solution 1 for GlobalTheory.IsoCompl.exists_left_inv_of_rank
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:43:24.571528+00:00
-- url     : https://prove2.me/submissions/28f484c7-156a-4000-9cde-2a731adf1184

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_c9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalComplementIsotropicSandwich
import Theorems.hex_f3.hex_49.Thm_GlobalTheory_IsoCompl_exists_left_inv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IsoCompl
variable {E : Type} [Field E]
theorem solution {w a : ℕ} (P : Matrix (Fin w) (Fin a) E) (h : P.rank = a) :
    ∃ L : Matrix (Fin a) (Fin w) E, L * P = 1 := by
  refine exists_left_inv P ?_
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  have e := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  rw [Matrix.rank] at h
  rw [h, Module.finrank_fin_fun] at e
  omega
