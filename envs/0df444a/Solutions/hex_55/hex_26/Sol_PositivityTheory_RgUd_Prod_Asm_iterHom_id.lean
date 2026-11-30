-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Asm.iterHom_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:19:48.881105+00:00
-- url     : https://prove2.me/submissions/0030caa4-810d-48bd-89a4-b6b805738de5

import Mathlib
import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_9d.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_IsUnitarisableCast
import Theorems.hex_27.hex_38.Thm_PositivityTheory_RgUd_Prod_Asm_twHom_id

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
namespace PositivityTheory.RgUd.Prod.Asm
theorem _root_.solution (ψ : AddChar k Circle) : ∀ (j : ℕ) {n : ℕ} {τ : MRep k (n + j)}
    (f : τ.ρ.IntertwiningMap τ.ρ), (∀ v, f v = v) → ∀ x, iterHom ψ j f x = x
  | 0, _, _, _, h, x => h x
  | j + 1, _, _, f, h, x => solution ψ j (phiHom ψ f) (twHom_id _ _ _ _ f h) x
end PositivityTheory.RgUd.Prod.Asm
