-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfAdjointLinearTerm.product_points_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:53:57.410547+00:00
-- url     : https://prove2.me/submissions/30c542a5-cc90-4afb-b614-fb4b9a3459fe

import Definitions.hex_67.hex_c3.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingAt
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartAdd
import Definitions.hex_bf.hex_a9.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroCompCoordinate
import Theorems.hex_47.hex_9f.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointLinearTerm_aux_statement_9
import Theorems.hex_0b.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_ev_zero_pt
import Theorems.hex_7d.hex_09.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_germEval_oneStandardPoint_self
import Theorems.hex_1e.hex_f9.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_X
import Theorems.hex_0f.hex_34.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_ev
import Theorems.hex_fc.hex_84.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_1
import Theorems.hex_55.hex_91.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pt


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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism.L2.FormalSeriesBounds.SelfAdjointLinearTerm
open PartialDerivEval FirstUnitSeriesIntegrality MulLFrob LiftedCoordinateEvaluation MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.SelfAdjointLinearTerm
theorem _root_.solution {A B : Pt C 1 dd} (hB : ∀ i, constantCoeff (B i) = 0) :
    (fun k i => ev (n := 1) ![pt C dd 0, 0] (PAB A B k i)) = (![A, 0] : Fin 2 → Pt C 1 dd) := by
  funext k i
  fin_cases k
  · show ev (n := 1) ![pt C dd 0, 0] (ev ![pt C (n := 2) dd 0] (A i)) = A i
    rw [ev_ev (z0_1 _ fun j => z0_pt 0 j) aux_statement_9]
    have : (fun (k : Fin 1) (i : Fin dd) => ev (n := 1) ![pt C dd 0, 0] ((![pt C (n := 2) dd 0] : Fin 1 → Pt C 2 dd) k i)) =
        ![pt C (n := 1) dd 0] := by
      funext k i
      fin_cases k
      exact ev_X aux_statement_9 0 i
    rw [this, germEval_oneStandardPoint_self]
  · show ev (n := 1) ![pt C dd 0, 0] (ev ![pt C (n := 2) dd 1] (B i)) = 0
    rw [ev_ev (z0_1 _ fun j => z0_pt 1 j) aux_statement_9]
    have : (fun (k : Fin 1) (i : Fin dd) => ev (n := 1) ![pt C dd 0, 0] ((![pt C (n := 2) dd 1] : Fin 1 → Pt C 2 dd) k i)) =
        ![(0 : Pt C 1 dd)] := by
      funext k i
      fin_cases k
      exact ev_X aux_statement_9 1 i
    rw [this, ev_zero_pt, hB i, map_zero]
end Formalism.L2.FormalSeriesBounds.SelfAdjointLinearTerm
