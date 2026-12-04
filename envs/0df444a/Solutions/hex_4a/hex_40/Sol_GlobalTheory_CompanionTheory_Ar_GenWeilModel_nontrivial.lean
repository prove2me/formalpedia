-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GenWeilModel.nontrivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:06:38.581472+00:00
-- url     : https://prove2.me/submissions/52d75d22-4237-41c9-a393-deb9ba05c33d

import Mathlib
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_ExistsTwoTorsionWeilDegenerate
import Definitions.hex_70.hex_b4.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_ExistsDimOne
import Definitions.hex_5c.hex_39.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_WeilIsUniqueOfLocal
import Definitions.hex_1c.hex_4c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsOfPolAV
import Theorems.hex_9c.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_GenWeilModel_exists_of_polAV
import Theorems.hex_4c.hex_fc.Thm_GlobalTheory_PairingLawZeroCounterexample_exists_order_two
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GenWeilModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.GenWeilModel
theorem _root_.solution : ∃ (P : PolAV (Spec (CommRingCat.of ℂ))) (e : _),
    P.g = 1 ∧ GenWeil P.A P.L (𝟙 (Spec (CommRingCat.of ℂ))) 2 e ∧ ∃ x g, x ^ 2 = 1 ∧ g ^ 2 = 1 ∧ e x g ≠ 1 := by
  obtain ⟨P, g, hP, hg, hg2⟩ := GlobalTheory.PairingLawZeroCounterexample.exists_order_two ℂ (by norm_num)
  obtain ⟨e, he⟩ := exists_of_polAV ℂ P 2 (by norm_num)
  have := mt (he.nondeg g hg2) hg
  push Not at this
  obtain ⟨x, hx, hne⟩ := this
  exact ⟨P, e, hP, he, x, g, hx, hg2, hne⟩
end GlobalTheory.CompanionTheory.Ar.GenWeilModel
