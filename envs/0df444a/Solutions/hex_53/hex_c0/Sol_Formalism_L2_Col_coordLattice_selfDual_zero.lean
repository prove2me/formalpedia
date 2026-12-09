-- Prove2me | solution 1 for Formalism.L2.Col.coordLattice_selfDual_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T20:37:12.638532+00:00
-- url     : https://prove2.me/submissions/ec5ef888-12d6-4ef3-bfa9-c6c6746bf29c

import Definitions.hex_e2.hex_64.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneEverywhere
import Definitions.hex_96.hex_c7.Def_Formalism_LocalToGlobal_Columns_TiedHK
import Definitions.hex_17.hex_e1.Def_Formalism_LocalToGlobal_Columns_ThBaseCompanion
import Definitions.hex_65.hex_7c.Def_Formalism_LocalToGlobal_Columns_CoordLatticeSelfDualEqStd
import Theorems.hex_3e.hex_9b.Thm_Formalism_L2_Col_th_map_span_std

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
theorem _root_.solution (hS : SpStd d.toColBase) : d.sp.crdLat0 (d.sp.X 0).L0 = stdLat d.X.E d.R.k := by
  unfold Spaces.crdLat0
  rw [hS.selfDual_span_frame_X 0 (Nat.zero_le _)]
  refine th_map_span_std d.sp.crd0 _ (finCongr d.sp.rank0) fun a => ?_
  funext j
  show (d.sp.X 0).frame.equivFun ((d.sp.X 0).frame a) ((finCongr d.sp.rank0).symm j) = _
  rw [Basis.equivFun_self, Pi.single_apply]
  congr 1
  exact propext ⟨fun h => by rw [h, Equiv.apply_symm_apply], fun h => by rw [h, Equiv.symm_apply_apply]⟩
end Formalism.L2.Col
