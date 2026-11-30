-- Prove2me | solution 1 for GlobalTheory.HeckeVal.inc_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T10:12:33.295069+00:00
-- url     : https://prove2.me/submissions/cb07ac5a-0861-444a-b1d3-07496dd66aca

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Theorems.hex_97.hex_90.Thm_Formalism_UG_P_adelstabL_incl_int
import Theorems.hex_3e.hex_ac.Thm_Formalism_UG_P_csGlob_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.HeckeVal
variable (D : D7)
namespace GlobalTheory.HeckeVal
theorem _root_.solution (e : D.host.E) : inc D e ∈ OhE D ↔ IsIntegral ℤ e :=
  ⟨Formalism.UG.P.csGlob_int e, Formalism.UG.P.adelstabL_incl_int e⟩
end GlobalTheory.HeckeVal
