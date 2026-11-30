-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Asm.dHom_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:42:48.187267+00:00
-- url     : https://prove2.me/submissions/92928009-f79e-4d6c-8da5-b1dc3d01314d

import Mathlib
import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_9d.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_IsUnitarisableCast
import Theorems.hex_0f.hex_f0.Thm_PositivityTheory_RgUd_Prod_Asm_twHom_comp
import Theorems.hex_fd.hex_fc.Thm_PositivityTheory_RgUd_Prod_Asm_iterHom_comp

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
theorem _root_.solution (ψ : AddChar k Circle) : ∀ (j : ℕ) {n : ℕ} {A B C : GRep k (n + j)}
    (f : A.ρ.IntertwiningMap B.ρ) (g : B.ρ.IntertwiningMap C.ρ) (f' : A.ρ.IntertwiningMap C.ρ),
    (∀ v, f' v = g (f v)) → ∀ x, dHom ψ j f' x = dHom ψ j g (dHom ψ j f x)
  | 0, _, _, _, _, _, _, _, h, x => h x
  | j + 1, _, _, _, _, f, g, f', h, x =>
    twHom_comp _ _ _ _ _ _ _ (iterHom_comp ψ j (resHom f) (resHom g) (resHom f') h) x
end PositivityTheory.RgUd.Prod.Asm
