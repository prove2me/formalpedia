-- Prove2me | solution 1 for GlobalTheory.T.exists_effective_cartierDivisor_add_effective
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:42:55.467251+00:00
-- url     : https://prove2.me/submissions/cd67595e-0611-4c5b-aa5e-17c450f8727f

import Mathlib
import Definitions.hex_a8.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEffectiveCartierDivisorAddEffective
import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_bb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqMultiDiff
import Definitions.hex_b7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEffectiveCartierDivisorAddEffectiveStatement
import Theorems.hex_8f.hex_20.Thm_GlobalTheory_Cartier_EffDiff_exists_eff_and_add_eff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.FibreProj
set_option maxHeartbeats 1000000
theorem solution : ∀ (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X] (H : LB X), IsAmpleLB H → ∀ D : CartierDiv X, ∃ E : CartierDiv X, E.Eff ∧ (D + E).Eff := by
  first | exact @GlobalTheory.Cartier.EffDiff.exists_eff_and_add_eff | exact GlobalTheory.Cartier.EffDiff.exists_eff_and_add_eff | (intros; apply GlobalTheory.Cartier.EffDiff.exists_eff_and_add_eff <;> assumption)
