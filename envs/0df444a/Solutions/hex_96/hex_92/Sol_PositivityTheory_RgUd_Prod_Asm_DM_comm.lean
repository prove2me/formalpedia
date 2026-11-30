-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Asm.DM_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:35:14.966475+00:00
-- url     : https://prove2.me/submissions/f54f7565-6661-47ea-9640-554a283a6346

import Mathlib
import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_9d.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_IsUnitarisableCast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Asm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Prod.Asm
theorem _root_.solution (ψ : AddChar k Circle) (j : ℕ) {N n : ℕ} (e : N = n + j) {X Y : GRep k N}
    (f : X.ρ.IntertwiningMap Y.ρ) (g : GL (Fin n) k) (x : (derivB ψ j (X.cast e)).V) :
    DM ψ j e f ((derivB ψ j (X.cast e)).ρ g x) = (derivB ψ j (Y.cast e)).ρ g (DM ψ j e f x) :=
  LinearMap.congr_fun ((DM ψ j e f).isIntertwining' g) x
end PositivityTheory.RgUd.Prod.Asm
