-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.MulLFrob.formalGroupLaw_ev_x_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:49:08.968121+00:00
-- url     : https://prove2.me/submissions/6e8831f0-3bfa-499e-85cd-50ffe07717f5

import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Theorems.hex_f1.hex_d5.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_constant_zero_first_then_zero
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_1e.hex_f9.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_X
import Theorems.hex_0f.hex_34.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_ev
import Theorems.hex_59.hex_fb.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pp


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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.MulLFrob
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.MulLFrob
theorem _root_.solution (G : FGLaw C dd) (i : Fin dd) : ev (n := 1) ![pt C dd 0, 0] (G.F i) = X ((0 : Fin 1), i) := by
  rw [← G.comm i, ev_ev (z0_pp 1 0) constant_zero_first_then_zero]
  have e : (fun k j => ev (n := 1) ![pt C dd 0, 0] ((![pt C (n := 2) dd 1, pt C dd 0] : Fin 2 → Pt C 2 dd) k j)) =
      ![0, pt C dd 0] := by
    funext k j
    fin_cases k
    · exact ev_X constant_zero_first_then_zero 1 j
    · exact ev_X constant_zero_first_then_zero 0 j
  rw [e]; exact G.unit i
end Formalism.L2.FormalSeriesBounds.MulLFrob
