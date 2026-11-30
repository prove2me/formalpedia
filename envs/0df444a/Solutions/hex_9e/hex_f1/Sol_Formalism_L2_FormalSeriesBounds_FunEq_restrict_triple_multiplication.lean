-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FunEq.restrict_triple_multiplication
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:08:01.058062+00:00
-- url     : https://prove2.me/submissions/93b4bd6c-9603-442e-aaee-1506f84cade0

import Definitions.hex_f5.hex_f4.Def_Formalism_LocalToGlobal_CharacterGerms_IndexRaiseFirst
import Definitions.hex_29.hex_20.Def_Formalism_LocalToGlobal_CharacterGerms_TripleMultiplicationConstantCoeff
import Theorems.hex_f3.hex_8e.Thm_Formalism_L2_FormalSeriesBounds_FunEq_z0p3
import Theorems.hex_f2.hex_7c.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_multiplication_constantCoeff_zero
import Theorems.hex_fe.hex_e4.Thm_Formalism_L2_FormalSeriesBounds_FunEq_constant_zero_restrict_points
import Theorems.hex_0b.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_ev_zero_pt
import Theorems.hex_1e.hex_f9.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_X
import Theorems.hex_0f.hex_34.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_ev
import Theorems.hex_fc.hex_84.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
  MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C} {O : Type} [CommRing O] [StarRing O]
namespace Formalism.L2.FormalSeriesBounds.FunEq
theorem _root_.solution (G : FGLaw C dd) (n : ℕ) (j : Fin dd) : ev (rz 2) (m3 G n j) = 0 := by
  unfold m3
  rw [ev_ev (z0_1 _ (z0p3 0)) (constant_zero_restrict_points 2)]
  have e : (fun k m => ev (rz (C := C) (dd := dd) 2) ((![(p3 0 : Pt C 3 dd)] : Fin 1 → Pt C 3 dd) k m)) =
      ![(0 : Pt C 2 dd)] := by
    funext k m
    fin_cases k
    exact ev_X (constant_zero_restrict_points 2) 0 m
  rw [e, ev_zero_pt, multiplication_constantCoeff_zero, map_zero]
end Formalism.L2.FormalSeriesBounds.FunEq
