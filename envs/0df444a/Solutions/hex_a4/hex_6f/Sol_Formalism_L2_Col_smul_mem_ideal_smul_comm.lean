-- Prove2me | solution 1 for Formalism.L2.Col.smul_mem_ideal_smul_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:32:45.400854+00:00
-- url     : https://prove2.me/submissions/a2b183ce-0d4a-4ff8-9bc9-46e37ca6adc9

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_70.hex_19.Def_Formalism_LocalToGlobal_Columns_MemOfSmulMemOfAddEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {I J : Ideal (𝓞 E)} {X : Submodule (𝓞 E) (Sp E n)} {r : 𝓞 E} (hr : r ∈ J) {q : Sp E n}
    (hq : q ∈ I • X) : r • q ∈ I • (J • X) := by
  refine Submodule.smul_induction_on hq (fun s hs x hx => ?_) (fun x y hx hy => ?_)
  · rw [show r • s • x = s • r • x from smul_comm r s x]
    exact Submodule.smul_mem_smul hs (Submodule.smul_mem_smul hr hx)
  · rw [smul_add]
    exact Submodule.add_mem _ hx hy
end Formalism.L2.Col
