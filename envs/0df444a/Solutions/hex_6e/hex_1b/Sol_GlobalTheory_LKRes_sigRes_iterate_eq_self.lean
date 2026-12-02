-- Prove2me | solution 1 for GlobalTheory.LKRes.sigRes_iterate_eq_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T15:28:58.879032+00:00
-- url     : https://prove2.me/submissions/5a520129-c5c6-4fd3-ae19-31d99cf813aa

import Mathlib
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Definitions.hex_07.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicTensorUnramifiedFrobTwistIterateDegreeStatement
import Definitions.hex_69.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigResIterateEqSelf
import Theorems.hex_56.hex_dd.Thm_GlobalTheory_LKRes_sigRes_iterate_val
import Theorems.hex_e5.hex_de.Thm_GlobalTheory_T_padicTensorUnramifiedFrobTwist_iterate_degree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix GlobalTheory.LKRes
open GlobalTheory GlobalTheory.LKRes
namespace GlobalTheory.LKRes
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (n r : ℕ), 0 < r → ∀ g : GL (Fin n) (KQ p K r), (⇑(sigRes p K n r))^[r] g = g := by
  intro p _ K n r hr g
  apply Units.ext
  ext i j
  rw [sigRes_iterate_val]
  exact GlobalTheory.T.padicTensorUnramifiedFrobTwist_iterate_degree p K r hr _
end GlobalTheory.LKRes
