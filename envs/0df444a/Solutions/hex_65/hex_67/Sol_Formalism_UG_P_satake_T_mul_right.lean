-- Prove2me | solution 1 for Formalism.UG.P.satake_T_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T11:39:42.917215+00:00
-- url     : https://prove2.me/submissions/8342e7f1-89cc-47dd-af5b-4dc19f36e08c

import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_d5.hex_cd.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SatakeComb
import Definitions.hex_d4.hex_f5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SatakeMat
import Definitions.hex_06.hex_12.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SatakeRes
import Definitions.hex_b3.hex_9e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_HeckeActMem
import Definitions.hex_d9.hex_8f.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Satake
import Theorems.hex_49.hex_83.Thm_Formalism_UG_P_satake_Tset_right
import Theorems.hex_bc.hex_01.Thm_Formalism_UG_P_satake_Tj_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.UG Formalism.UG.P
open Formalism.UG
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
  {ϖ : v.adicCompletion F} (hϖ : ϖ ∈ Ov F v) (hu : IsUnifV F v ϖ)
namespace Formalism.UG.P
theorem _root_.solution (j : ℕ) (z c : GL (Fin n) (v.adicCompletion F)) (hc : c ∈ GLint (Fin n) (Ov F v)) :
    Tj ℂ n (Ov F v) ϖ j (z * c) = Tj ℂ n (Ov F v) ϖ j z := by
  rw [satake_Tj_eq, satake_Tj_eq]
  by_cases h : z ∈ satakeTset v ϖ j
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (satake_Tset_right v h hc)]; rfl
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem]
    intro h'
    apply h
    have := satake_Tset_right v h' ((GLint (Fin n) (Ov F v)).inv_mem hc)
    rwa [mul_inv_cancel_right] at this
end Formalism.UG.P
