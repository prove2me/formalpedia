-- Prove2me | solution 3 for Formalism.MainNotions.UnitaryThreeHeightBounds.isRi_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:05:50.129483+00:00
-- url     : https://prove2.me/submissions/2c045e6a-2747-4742-8a84-47285bd39a8b

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_78.hex_72.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_InstLocalRingSymplecticCoefficients
import Definitions.hex_1e.hex_5c.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_UnitaryThreeIrreduciblePoints
import Definitions.hex_d1.hex_aa.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_GradedCompletionLemmas
import Definitions.hex_4f.hex_05.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_GradedPowerSeriesLemmas
import Definitions.hex_63.hex_f7.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_UnitaryThreeHeightBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TV
open Formalism Formalism.MainNotions Formalism.MainNotions.UnitaryThreeHeightBounds
variable (D : D7) (V : VData D)
variable {D}
variable (D)
open NumberField IsDedekindDomain
variable {D}
theorem solution {F : Type} [Field F] [NumberField F] [Algebra F QbarQ] {n l : ℕ} [Fact l.Prime]
    (π : (V.spec F n).Rep) (ρ : Formalism.ConjugateSelfDual.G F QbarQ →* GL (Fin n) (QbarL l)) :
    V.IsRi π ρ ↔ IsRiAt V (V.iotaC l) π ρ := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold V.IsRi; try unfold IsRiAt; try unfold V.iotaC; first | tauto | simp_all | grind | aesop)
