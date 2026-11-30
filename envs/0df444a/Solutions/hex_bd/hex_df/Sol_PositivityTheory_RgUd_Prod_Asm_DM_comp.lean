-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Asm.DM_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:52:27.814547+00:00
-- url     : https://prove2.me/submissions/b3bf3980-73b1-4bde-96a0-be0ab0769a9e

import Mathlib
import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_9d.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_IsUnitarisableCast
import Theorems.hex_7d.hex_33.Thm_PositivityTheory_RgUd_Prod_Asm_dHom_comp
import Theorems.hex_c1.hex_b8.Thm_PositivityTheory_RgUd_Prod_Asm_castHom_comp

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
theorem _root_.solution (ψ : AddChar k Circle) (j : ℕ) {N n : ℕ} (e : N = n + j) {X Y Z : GRep k N}
    (f : X.ρ.IntertwiningMap Y.ρ) (g : Y.ρ.IntertwiningMap Z.ρ) (f' : X.ρ.IntertwiningMap Z.ρ)
    (h : ∀ v, f' v = g (f v)) (x : (derivB ψ j (X.cast e)).V) : DM ψ j e f' x = DM ψ j e g (DM ψ j e f x) :=
  dHom_comp ψ j _ _ _ (castHom_comp e f g f' h) x
end PositivityTheory.RgUd.Prod.Asm
