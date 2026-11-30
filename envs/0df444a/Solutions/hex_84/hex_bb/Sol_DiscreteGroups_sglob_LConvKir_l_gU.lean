-- Prove2me | solution 1 for DiscreteGroups.sglob.LConvKir.l_gU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:38:32.227032+00:00
-- url     : https://prove2.me/submissions/a9e8f4d9-296c-441f-8e35-193bac7f4f45

import Mathlib
import Definitions.hex_0b.hex_d3.Def_Development_DiscreteGroups_GlobalIrreducibility_ContinuousKinv2
import Definitions.hex_3e.hex_13.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvKirC
import Theorems.hex_9d.hex_a0.Thm_DiscreteGroups_sglob_LConvKir_U_mem
import Theorems.hex_04.hex_f1.Thm_DiscreteGroups_sglob_LConvKir_conj_U
import Theorems.hex_be.hex_8f.Thm_DiscreteGroups_sglob_LConvKir_superDiag_U


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.PRep
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvKir
variable {k : Type} [Field k]
namespace DiscreteGroups.sglob.LConvKir
theorem _root_.solution {m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (ψ : AddChar k Circle)
    (ρ : Representation ℂ (GL (Fin (m + 1)) k) V) (l : Module.Dual ℂ V) (hl : IsFunctional ψ ρ l)
    (j : ℕ) (hj : j + 1 < m + 1) (g : GL (Fin (m + 1)) k) (hg : InH (j + 1) g) (x : Fin (m + 1) → k) (w : V) :
    l (ρ g (ρ (U ⟨j + 1, hj⟩ x) w)) =
      (ψ (∑ r, (if r < (⟨j + 1, hj⟩ : Fin (m + 1)) then
        (g : Matrix (Fin (m + 1)) (Fin (m + 1)) k) ⟨j, by omega⟩ r else 0) * x r) : ℂ) * l (ρ g w) := by
  rw [← Module.End.mul_apply, ← map_mul, conj_U j hj g hg x, map_mul, Module.End.mul_apply,
    hl _ (U_mem _ _), superDiag_U]
end DiscreteGroups.sglob.LConvKir
