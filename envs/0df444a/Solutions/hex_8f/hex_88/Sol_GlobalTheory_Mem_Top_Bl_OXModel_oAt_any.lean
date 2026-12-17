-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Bl.OXModel.oAt_any
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:07:01.724802+00:00
-- url     : https://prove2.me/submissions/ab594373-ac09-464b-bd27-1fed1f73abad

import Mathlib
import Definitions.hex_a0.hex_68.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OverIx
import Definitions.hex_a4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotLamAreShift
import Theorems.hex_59.hex_4e.Thm_GlobalTheory_Mem_Top_Bl_OXModel_lamAre_set
import Theorems.hex_49.hex_a5.Thm_GlobalTheory_Mem_Top_Bl_OXModel_overIx_of_via

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.OXModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl}
  {p0 : BaseLevelRowSide (w.D Z)}
namespace GlobalTheory.Mem.Top.Bl.OXModel
theorem _root_.solution (t : RowsT K w Z Wt p0) (h : R3.Lam3 t.r.Z) (X : DivX (w.D Z)) :
    ∃ l, Nonempty (OAt anyGeometry t ((GlobalTheory.ShFam.Pad.SurfSt.of X).put (setLam X l))) := by
  obtain ⟨cOf, h1, -⟩ := h
  exact ⟨_, ⟨trivial, lamAre_set t.r.Z cOf (fun σ _ => overIx_of_via (fun i c => (h1 i c).2) σ) X _⟩⟩
end GlobalTheory.Mem.Top.Bl.OXModel
