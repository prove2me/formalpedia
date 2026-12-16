-- Prove2me | solution 1 for GlobalTheory.FlagEmb.CellClosed.unit_of_pt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:07:02.016157+00:00
-- url     : https://prove2.me/submissions/74b7271c-a775-4870-8139-503d66d2ff20

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_10.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CauchyBinetPluckerAndCellCoordinatesStatement
import Definitions.hex_6d.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagCellIsClosedInLeadingMinorOpen
import Theorems.hex_b3.hex_5a.Thm_GlobalTheory_FlagEmb_CellClosed_sp_inj
import Theorems.hex_e8.hex_ec.Thm_GlobalTheory_CoordChart_sp_inj
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_d7.hex_8d.Thm_GlobalTheory_SS_WeakNeronEx_sp_inj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.FlagEmb GlobalTheory.FlagEmb.CellClosed
namespace GlobalTheory.FlagEmb.CellClosed
theorem _root_.solution {O A : Type} [CommRing O] [CommRing A] {N : ℕ} {b b' : O →+* A} {v v' : Fin (N + 1) → A} {hv hv'}
    (h : pt b v hv = pt b' v' hv') : ∃ u : Aˣ, v' = u • v := by
  have hb : b = b' := sp_inj (by rw [← pt_str b v hv, ← pt_str b' v' hv', h])
  subst hb
  exact (pt_eq_pt_iff b hv hv').1 h
end GlobalTheory.FlagEmb.CellClosed
