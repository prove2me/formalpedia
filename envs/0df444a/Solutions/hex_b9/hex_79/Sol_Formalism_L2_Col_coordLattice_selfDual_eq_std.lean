-- Prove2me | solution 1 for Formalism.L2.Col.coordLattice_selfDual_eq_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T20:38:12.043274+00:00
-- url     : https://prove2.me/submissions/4c2bfef8-6281-4194-97ed-8edf1c73e358

import Definitions.hex_e2.hex_64.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneEverywhere
import Definitions.hex_96.hex_c7.Def_Formalism_LocalToGlobal_Columns_TiedHK
import Definitions.hex_17.hex_e1.Def_Formalism_LocalToGlobal_Columns_ThBaseCompanion
import Definitions.hex_65.hex_7c.Def_Formalism_LocalToGlobal_Columns_CoordLatticeSelfDualEqStd
import Theorems.hex_3e.hex_9b.Thm_Formalism_L2_Col_th_map_span_std
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat}
namespace Formalism.L2.Col
theorem _root_.solution (hS : SpStd d.toColBase) (i : ℕ) (hi : i ≤ d.R.m) :
    Formalism.L2.Herm.crdLat (d.sp.X i) (d.sp.X i).L0 = stdLat d.X.E (d.sp.X i).rank := by
  unfold Formalism.L2.Herm.crdLat
  rw [hS.selfDual_span_frame_X i hi]
  refine th_map_span_std (Formalism.L2.Herm.crd (d.sp.X i)) _ (Equiv.refl _) fun a => ?_
  funext j
  show (d.sp.X i).frame.equivFun ((d.sp.X i).frame a) j = _
  rw [Basis.equivFun_self, Pi.single_apply]
  congr 1
  exact propext eq_comm
end Formalism.L2.Col
