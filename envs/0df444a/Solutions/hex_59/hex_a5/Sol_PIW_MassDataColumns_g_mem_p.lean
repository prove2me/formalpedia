-- Prove2me | solution 1 for PIW.MassDataColumns.g_mem_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:32:57.480232+00:00
-- url     : https://prove2.me/submissions/42e3a76e-9420-4276-81b8-b91c4e73013d

import Definitions.hex_20.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_MemK2HpIffCong
import Definitions.hex_fa.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_MemK2HpIffBeta
import Theorems.hex_fe.hex_69.Thm_Formalism_L2_SG_TypedSets_mem_typSet
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct Matrix
variable {D : D7}
namespace PIW.MassDataColumns
theorem _root_.solution (X : HidaSetting D) (p : TypX X) : ((X.B.g : ℕ) : 𝓞 X.B.I.F) ∈ p.1.asIdeal := by
  have h0 : D.host.g 0 ≠ 0 := (D.host.g_prime 0).ne_zero
  have h1 : D.host.g 1 ≠ 0 := (D.host.g_prime 1).ne_zero
  have hp := (mem_typSet X.B.I.F (D.host.g 0) (D.host.g 1) h0 h1 p.1).1 p.2
  rw [X.g_eq, Nat.cast_mul]
  rcases hp with h | h
  · exact Ideal.mul_mem_right _ _ h
  · exact Ideal.mul_mem_left _ _ h
end PIW.MassDataColumns
