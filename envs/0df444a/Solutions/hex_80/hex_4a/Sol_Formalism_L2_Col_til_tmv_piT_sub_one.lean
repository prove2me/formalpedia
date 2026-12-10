-- Prove2me | solution 1 for Formalism.L2.Col.til_tmv_piT_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T04:47:03.99311+00:00
-- url     : https://prove2.me/submissions/a4471917-e902-4962-b66d-9b1a7c3e2c47

import Definitions.hex_40.hex_e8.Def_Formalism_LocalToGlobal_Columns_TiedTilA
import Definitions.hex_8b.hex_3b.Def_Formalism_LocalToGlobal_Columns_TiedXpT
import Definitions.hex_e1.hex_8c.Def_Formalism_LocalToGlobal_Columns_TiedTilB
import Theorems.hex_de.hex_cd.Thm_Formalism_L2_Col_exists_g_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X}
namespace Formalism.L2.Col
theorem _root_.solution (hPr : Pr.Ok) (u : Pr.Word) (w : Pr.vGs) : Pr.piT u - 1 ∈ w.1.asIdeal := by
  have hgg : ((Pr.cond * (Pr.g 0 * Pr.g 1) ^ 2 : ℕ) : 𝓞 X.E) ∈ w.1.asIdeal := by
    obtain ⟨i, hi⟩ := exists_g_mem hPr w
    push_cast
    apply Ideal.mul_mem_left
    rw [sq]
    apply Ideal.mul_mem_left
    fin_cases i
    · exact Ideal.mul_mem_right _ _ hi
    · exact Ideal.mul_mem_left _ _ hi
  exact Ideal.mem_of_dvd _ (hPr.piT_cong u) hgg
end Formalism.L2.Col
