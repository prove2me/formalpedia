-- Prove2me | solution 1 for Formalism.L2.Col.HeckeExHost.unram_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:58:19.842548+00:00
-- url     : https://prove2.me/submissions/938d4a81-5e32-4f34-a31c-2949d816385c

import Mathlib
import Definitions.hex_be.hex_c8.Def_Formalism_LocalToGlobal_Columns_HeckeEx
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_a3.hex_81.Def_Formalism_LocalToGlobal_Columns_HeckeExHost
import Theorems.hex_65.hex_5e.Thm_PI_UnitaryGroupMassFormula_HostPrimeFacts_unram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.HeckeExHost
open Formalism.L2.Host Formalism.L2.Host.CharEx Formalism.L2.Col.HeckeEx Formalism.L2.DIV
open scoped Pointwise
variable {X : Fields}
namespace Formalism.L2.Col.HeckeExHost
theorem _root_.solution (hX : X.AbelianUnramifiedExtensionConditions) (P : HeightOneSpectrum (𝓞 X.E)) : P.asIdeal.ramificationIdx (𝓞 X.F) = 1 := by
  have hne : P.asIdeal.under (𝓞 X.F) ≠ ⊥ := (P.under (𝓞 X.F)).ne_bot
  have := P.isPrime
  have : P.asIdeal.LiesOver (P.asIdeal.under (𝓞 X.F)) := ⟨rfl⟩
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx (P.asIdeal.under (𝓞 X.F)) P.asIdeal hne]
  apply Ideal.ramificationIdx'_spec
  · rw [pow_one]
    exact Ideal.map_comap_le
  · exact hX.unram P
end Formalism.L2.Col.HeckeExHost
