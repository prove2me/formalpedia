-- Prove2me | solution 1 for GlobalTheory.Ex.IntVal.le_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:55:08.313267+00:00
-- url     : https://prove2.me/submissions/59514531-877c-41d2-aa42-0a0be64b8242

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBimultiplicativeOfSecondQuotConst
import Definitions.hex_f9.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationValuesIntOfAdmissibleBase
import Theorems.hex_14.hex_82.Thm_GlobalTheory_Ex_IntVal_ext_unique
import Theorems.hex_a7.hex_b8.Thm_GlobalTheory_Ex_IntVal_isSeparated_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.IntVal
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
  {N : NumD F} {ν : NumOf D F N} {S : ValuationSubring F}
namespace GlobalTheory.Ex.IntVal
theorem _root_.solution (hI : ν.Integral S) (x₀ : Sp S ⟶ D.P.A.left)
    (h : (spMap S.subtype ≫ x₀) ≫ D.P.A.hom = (TF (R := R) F).hom) :
    ⊤ ≤ x₀ ⁻¹ᵁ D.P.L.U (ν.J (spMap S.subtype ≫ x₀)) := by
  obtain ⟨x₁, e, h₁⟩ := hI (Over.homMk (spMap S.subtype ≫ x₀) h)
  have := isSeparated_left D
  obtain rfl : x₁ = x₀ := ext_unique S e
  exact h₁
end GlobalTheory.Ex.IntVal
