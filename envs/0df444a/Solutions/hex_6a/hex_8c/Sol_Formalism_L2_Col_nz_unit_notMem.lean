-- Prove2me | solution 1 for Formalism.L2.Col.nz_unit_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:35:33.438764+00:00
-- url     : https://prove2.me/submissions/42655e22-b33b-46a3-8bbb-6468f58adaab

import Mathlib
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_6a.hex_58.Def_Formalism_LocalToGlobal_Columns_RowFormsNZa
import Theorems.hex_83.hex_8f.Thm_Formalism_L2_Col_nz_exists_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Col
theorem _root_.solution {z : 𝓞 E} (hz : star ((z : 𝓞 E) : E) * ((z : 𝓞 E) : E) = 1) (w : HeightOneSpectrum (𝓞 E)) :
    z ∉ w.asIdeal := by
  intro hw
  obtain ⟨z', h1, -⟩ := nz_exists_inv hz
  have : (1 : 𝓞 E) ∈ w.asIdeal := h1 ▸ w.asIdeal.mul_mem_left z' hw
  exact one_notMem w this
end Formalism.L2.Col
