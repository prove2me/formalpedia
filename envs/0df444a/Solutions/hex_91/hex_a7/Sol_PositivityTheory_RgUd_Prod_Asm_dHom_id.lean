-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Asm.dHom_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:30:55.298728+00:00
-- url     : https://prove2.me/submissions/d6ff44da-844e-4223-b039-a5e40088f518

import Mathlib
import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_9d.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_IsUnitarisableCast
import Theorems.hex_27.hex_38.Thm_PositivityTheory_RgUd_Prod_Asm_twHom_id
import Theorems.hex_55.hex_26.Thm_PositivityTheory_RgUd_Prod_Asm_iterHom_id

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
theorem _root_.solution (ψ : AddChar k Circle) : ∀ (j : ℕ) {n : ℕ} {A : GRep k (n + j)}
    (f : A.ρ.IntertwiningMap A.ρ), (∀ v, f v = v) → ∀ x, dHom ψ j f x = x
  | 0, _, _, _, h, x => h x
  | j + 1, _, _, f, h, x => twHom_id _ _ _ _ _ (iterHom_id ψ j (resHom f) h) x
end PositivityTheory.RgUd.Prod.Asm
