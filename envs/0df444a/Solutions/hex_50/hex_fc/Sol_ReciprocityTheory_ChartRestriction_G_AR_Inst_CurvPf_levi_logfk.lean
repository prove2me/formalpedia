-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Inst.CurvPf.levi_logfk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:28:06.102564+00:00
-- url     : https://prove2.me/submissions/85297e93-fda1-48c3-b4f4-064498254f77

import Definitions.hex_ea.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_LeviFinsetSum
import Definitions.hex_63.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_LeviLogfk
import Theorems.hex_26.hex_d3.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_Dsg_ne
import Theorems.hex_4e.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_core_levi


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Inst.CurvPf
open Matrix NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.L2DbarEstimates ReciprocityTheory.AnForm Filter Topology
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
  {x0 b : Frame X.Ψ r} {z u : V (nd X)}
namespace ReciprocityTheory.ChartRestriction.G.AR.Inst.CurvPf
theorem _root_.solution (τ : X.Ψ) (k : Fin (r + 1)) :
    levi (fun v => Real.log |fk X b z u τ k v|) 0 (fun _ => 1) = Ck X b z u τ k :=
  core_levi (Nat.le_of_lt_succ k.isLt) (Dsg X) (Yd X b z u τ) (Dsg_ne X)
end ReciprocityTheory.ChartRestriction.G.AR.Inst.CurvPf
