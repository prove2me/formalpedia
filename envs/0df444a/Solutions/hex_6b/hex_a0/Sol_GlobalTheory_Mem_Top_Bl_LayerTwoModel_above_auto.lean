-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Bl.LayerTwoModel.above_auto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T11:48:47.891959+00:00
-- url     : https://prove2.me/submissions/400d12da-c035-4e77-9e38-64d6509af4c0

import Mathlib
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_92.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTiedOfIsRecG
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.LayerTwoModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.BasicNotions.factResChar
open Formalism.MainNotions.G Formalism.UG Formalism.L2.Forms Formalism.L2.G
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B}
namespace GlobalTheory.Mem.Top.Bl.LayerTwoModel
theorem _root_.solution (w : ColW B f T) (v) : w.I.sel v ∈ aboveF (L := B.host.E) B.host.F v := by
  rw [aboveF, Set.Finite.mem_toFinset]
  exact HeightOneSpectrum.ext (w.ok.sel_ok v)
end GlobalTheory.Mem.Top.Bl.LayerTwoModel
