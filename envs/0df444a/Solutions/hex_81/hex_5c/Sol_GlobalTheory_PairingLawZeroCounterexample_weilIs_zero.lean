-- Prove2me | solution 1 for GlobalTheory.PairingLawZeroCounterexample.weilIs_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:29:20.411847+00:00
-- url     : https://prove2.me/submissions/0786a5d3-54ac-4ef9-be48-7b77ef3dd5e2

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_9e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsOfCubeBundleGenerator
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTheoremAndSectionsFiniteGrowthAbelianVariety
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_ExistsTwoTorsionWeilDegenerate
import Theorems.hex_b5.hex_62.Thm_GlobalTheory_PairingLawZeroCounterexample_lifts
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_a2.hex_7d.Thm_GlobalTheory_exists_gen_negLB
import Theorems.hex_63.hex_b4.Thm_GlobalTheory_laws_without_cohomology
import Theorems.hex_67.hex_8d.Thm_GlobalTheory_symLift_odd
import Theorems.hex_21.hex_0c.Thm_GlobalTheory_weilIs_iff_commIsOf_and_lift_subsingleton
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
theorem _root_.solution {S : Scheme.{0}} (P : PolAV S) {T : Over S} (x y : T ⟶ P.A) :
    WeilIs P.A P.L ((0 : ℕ) : ℤ) x y 1 := by
  have g := GlobalTheory.laws_without_cohomology.1
  refine ((GlobalTheory.weilIs_iff_commIsOf_and_lift_subsingleton g lifts
    (GlobalTheory.symLift_odd g lifts (GlobalTheory.exists_gen_negLB g)).1 S P 0 T).1 (zeroLift P x) (zeroLift P y) 1).2 ?_
  intro j j' _ _ _
  have h : ∀ {X : Scheme.{0}} {U V : X.Opens} (h : V ≤ U) {a : Γ(X, U)ˣ}, a = 1 → res h a = 1 :=
    fun h a e => e ▸ map_one _
  have m : ∀ {G : Type} [Monoid G] {a b : G}, a = 1 → b = 1 → a * b = 1 :=
    fun ha hb => by rw [ha, hb, _root_.mul_one]
  refine (h _ (m (h _ rfl) (h _ (h _ (map_one _))))).trans (h _ ?_).symm
  exact m (h _ (m (h _ rfl) (h _ (h _ (map_one _))))) (h _ (h _ (map_one _)))
end GlobalTheory.PairingLawZeroCounterexample
