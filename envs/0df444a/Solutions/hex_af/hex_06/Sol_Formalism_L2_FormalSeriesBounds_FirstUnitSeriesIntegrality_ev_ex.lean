-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.ev_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:56:29.390959+00:00
-- url     : https://prove2.me/submissions/647d677f-5ae2-4bd4-ae53-e4630e755dda

import Definitions.hex_5b.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalOfNondegenerateOfUnitSeriesIntegral
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Theorems.hex_d9.hex_7b.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_subst_ex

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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C]
namespace Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
theorem _root_.solution {m n dd : ℕ} {a : Fin m → Pt C n dd} (ha : Z0 a) (f : PS C m dd) (hf : constantCoeff f = 0) :
    ev a (ex f) = ex (ev a f) := by
  unfold ev
  exact subst_ex (fun p : Fin m × Fin dd => a p.1 p.2) (fun p => ha p.1 p.2) f hf
end Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
