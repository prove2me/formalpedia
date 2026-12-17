-- Prove2me | solution 1 for GlobalTheory.T.log_norm_unit_locally_harmonic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:39:16.762059+00:00
-- url     : https://prove2.me/submissions/844e0b2c-853a-4f01-918a-87844372844f

import Mathlib
import Definitions.hex_aa.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormUnitLocallyHarmonic
import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_eb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormUnitLocallyHarmonicStatement
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_8a.hex_1a.Thm_GlobalTheory_Mean4O_log_norm_ratVal_eq_re_holo
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.Mean4O
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (e : ℕ) (M : Man e) (I : ManIs M Y) (a : Fin (M.n + 1)) (h : Y.Fn) (x : M.X a), UnitAt (under (I.pt a x)) h → ∃ W : Set (M.X a), IsOpen W ∧ x ∈ W ∧ ∃ G : M.X a → ℂ, (M.A a).HoloOn W G ∧ ∀ y ∈ W, Real.log ‖ratVal h (I.pt a y)‖ = (G y).re := by
  first | exact @GlobalTheory.Mean4O.log_norm_ratVal_eq_re_holo | exact GlobalTheory.Mean4O.log_norm_ratVal_eq_re_holo | (intros; apply GlobalTheory.Mean4O.log_norm_ratVal_eq_re_holo <;> assumption)
end _root_.GlobalTheory.T
