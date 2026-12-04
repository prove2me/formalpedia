-- Prove2me | solution 1 for PositivityTheory.Sph.M2.GenC.lev_sc_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:07:25.065386+00:00
-- url     : https://prove2.me/submissions/99d5e158-cf1d-4965-82d7-3435dd9b7706

import Definitions.hex_ce.hex_b4.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocCommSt
import Definitions.hex_94.hex_cb.Def_Development_WeilBound_ThetaLifts_SphericalLattices_DgPerm
import Definitions.hex_15.hex_7a.Def_Development_WeilBound_ThetaLifts_SphericalLattices_MemIntGL
import Definitions.hex_f5.hex_82.Def_Development_WeilBound_ThetaLifts_SphericalLattices_OneAddNe
import Theorems.hex_3b.hex_7b.Thm_PositivityTheory_Sph_M2_GenC_lev_sc_int
import Theorems.hex_4e.hex_a4.Thm_PositivityTheory_Sph_M2_GenB_lev_mem
import Theorems.hex_3d.hex_ee.Thm_PositivityTheory_Sph_M2_GenB_mem_IntGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2
open Matrix Formalism.UG GlobalTheory.CompanionTheory.VacLoc.BigCellLocal
open PositivityTheory.Sph.M2.GenC
open GenA GenB
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {c : L →+* L} {m : ℕ}
namespace PositivityTheory.Sph.M2.GenC
theorem _root_.solution (hc : ∀ x, c (c x) = x) (hv : ∀ x, Valued.v (c x) = Valued.v x) {u : Lˣ}
    (hu : Valued.v (u : L) = 1) : lev L c m (dg fun _ => u) ∈ KPW L c m := by
  refine ⟨lev_mem hc _, (lev_mem hc _).1, mem_IntGL (lev_sc_int hv hu) ?_⟩
  rw [← map_inv, ← map_inv]
  exact lev_sc_int (u := u⁻¹) hv (by rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one])
end PositivityTheory.Sph.M2.GenC
