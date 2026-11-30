-- Prove2me | solution 1 for GlobalTheory.CM.CMLat.exists_cyclotomic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:53:06.253156+00:00
-- url     : https://prove2.me/submissions/c24be87a-0620-481c-a721-9e739eb3daa4

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_e1.hex_24.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsIsKroneckerCharOfDiscr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_76.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsCyclotomicExtensionCyclotomicField28
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Theorems.hex_25.hex_cc.Thm_GlobalTheory_CM_CMLat_exists_of_rank_one
import Theorems.hex_d2.hex_83.Thm_GlobalTheory_CM_CyclotomicTwentyEight_exists_datum
import Theorems.hex_b0.hex_f4.Thm_GlobalTheory_PrincipalDatum_exists_datum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CM
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {K : Type} [Field K] [NumberField K]
open GlobalTheory.CM.CMLat
variable {D : Datum H} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {Pe : D.La →+ (Fin g → ℂ)} {hP : IsPeriod D ty Pe} {p q : ℕ}
namespace GlobalTheory.CM.CMLat
theorem _root_.solution (p q : ℕ) (h : p + q = 1) :
    ∃ (D : Datum CyclotomicTwentyEight.host) (g : ℕ) (ty : Fin g → (CyclotomicTwentyEight.CyclotomicFieldTwentyEight →+* ℂ)) (Pe : D.La →+ (Fin g → ℂ))
      (hP : IsPeriod D ty Pe) (Z : CMLat hP D.p D.q), D.p = p ∧ D.q = q ∧ IsTypeFn CyclotomicTwentyEight.host D.p D.q ty ∧
      Nontrivial D.La ∧ ∀ j, Function.Injective (Z.f j) ∧ Z.hh j = 1 := by
  obtain ⟨D, hp, hq⟩ := CyclotomicTwentyEight.exists_datum
  obtain ⟨D', hp', hq'⟩ : ∃ D' : Datum CyclotomicTwentyEight.host, D'.p = p ∧ D'.q = q := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (1 = p ∧ 0 = q) ∨ (0 = p ∧ 1 = q) := by omega
    · exact ⟨D, hp, hq⟩
    · exact ⟨oppDatum D, hq, hp⟩
  obtain ⟨g, ty, Pe, hP, Z, h₁⟩ := exists_of_rank_one D' (by omega)
  exact ⟨D', g, ty, Pe, hP, Z, hp', hq', h₁⟩
end GlobalTheory.CM.CMLat
