-- Prove2me | solution 1 for Formalism.L2.Col.basePi_of_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:28:22.013228+00:00
-- url     : https://prove2.me/submissions/82832ffb-3e68-4ab3-8205-0da55bb8173c

import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs
import Theorems.hex_e7.hex_b6.Thm_Formalism_L2_Col_piT_dvd_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP)
variable {X : Fields} {Pr : Primes X}
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) : BasePi (Pr.vT u) (Pr.piT u) where
  dvd r := by
    have h0 : Pr.piT u ≠ 0 := by
      intro h0
      obtain ⟨a, b, hab⟩ := hPr.piT_cop u
      rw [h0, map_zero, mul_zero, mul_zero, add_zero] at hab
      exact zero_ne_one hab
    constructor
    · intro hr
      exact piT_dvd_of_mem hX hPr u r fun P => hr P.1 P.2
    · rintro ⟨q, rfl⟩ P hP
      exact Ideal.mul_mem_right _ _ ((mem_divs h0 P).1 hP)
  cop := hPr.piT_cop u
end Formalism.L2.Col
