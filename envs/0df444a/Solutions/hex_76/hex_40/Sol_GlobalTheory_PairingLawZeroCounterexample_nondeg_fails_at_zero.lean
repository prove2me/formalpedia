-- Prove2me | solution 1 for GlobalTheory.PairingLawZeroCounterexample.nondeg_fails_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:16:58.18399+00:00
-- url     : https://prove2.me/submissions/cc17ce5f-569b-4bac-99de-379019fe1986

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_9e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsOfCubeBundleGenerator
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTheoremAndSectionsFiniteGrowthAbelianVariety
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_ExistsTwoTorsionWeilDegenerate
import Theorems.hex_81.hex_5c.Thm_GlobalTheory_PairingLawZeroCounterexample_weilIs_zero
import Theorems.hex_4c.hex_fc.Thm_GlobalTheory_PairingLawZeroCounterexample_exists_order_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PairingLawZeroCounterexample
open GlobalTheory.WeierstrassCurve GlobalTheory.AddLaw
namespace GlobalTheory.PairingLawZeroCounterexample
theorem _root_.solution :
    ∃ (P : PolAV (Spec (CommRingCat.of ℂ))) (x : baseOver (Spec (CommRingCat.of ℂ)) ⟶ P.A),
      x ^ 0 = 1 ∧ (∀ y : baseOver _ ⟶ P.A, y ^ 0 = 1 → WeilIs P.A P.L ((0 : ℕ) : ℤ) x y 1) ∧ x ≠ 1 := by
  obtain ⟨P, x, -, hx, -⟩ := exists_order_two ℂ (by norm_num)
  exact ⟨P, x, pow_zero x, fun y _ => weilIs_zero P x y, hx⟩
end GlobalTheory.PairingLawZeroCounterexample
