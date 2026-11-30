-- Prove2me | solution 1 for Formalism.IndefR.NX.coprime_d_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:30:37.659529+00:00
-- url     : https://prove2.me/submissions/a55ae855-0384-4522-a273-f43ac46f679e

import Definitions.hex_d4.hex_35.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_XiNeZeroOfIsStdGeneric
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_ac.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_ImaginaryGeneratorMulDenominator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.NX
open Formalism Formalism.IndefR Formalism.IndefR.NX
variable (D : D7)
namespace Formalism.IndefR.NX
theorem _root_.solution (k : Fin 2) : Nat.Coprime D.host.d (D.host.g k) := by
  have h := D.ntypes.g_cond k
  have hdvd : D.host.d ∣ D.host.QS * D.host.q * D.host.d := Dvd.intro_left _ rfl
  have hmod : D.host.g k % D.host.d = 1 % D.host.d := by
    rw [← Nat.mod_mod_of_dvd _ hdvd, h]
  rw [Nat.Coprime, Nat.gcd_rec, hmod, ← Nat.gcd_rec]
  exact Nat.gcd_one_right _
end Formalism.IndefR.NX
