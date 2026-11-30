-- Prove2me | solution 1 for GlobalTheory.Ex.IntVal.norm_sF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:17:13.505455+00:00
-- url     : https://prove2.me/submissions/0038eec8-b202-4b10-8dc7-3bd43b94285f

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBimultiplicativeOfSecondQuotConst
import Definitions.hex_f9.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationValuesIntOfAdmissibleBase
import Theorems.hex_9a.hex_ba.Thm_GlobalTheory_Ex_IntVal_valF_comp
import Theorems.hex_31.hex_73.Thm_GlobalTheory_Ex_IntVal_le_wchart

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
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {C : Type} [NormedField C] [Algebra (FractionRing R) C]
  {N : NumD C} {ν : NumOf D C N} {S : ValuationSubring C}
namespace GlobalTheory.Ex.IntVal
theorem _root_.solution (hS : ∀ x, x ∈ S ↔ ‖x‖ ≤ 1) (hI : ν.Integral S) {Y : Scheme.{0}} {K : Type} [Fintype K]
    {φ : K → (Y ⟶ D.P.A.left)} {ε : K → ℤ} (s : LB.Sec (LB.LinComb D.P.L φ ε)) (r : Sp C ⟶ Y)
    (r₀ : Sp S ⟶ Y) (e : spMap S.subtype ≫ r₀ = r) (h : ∀ k, r ≫ φ k ≫ D.P.A.hom = (TF (R := R) C).hom) :
    ‖sF s r ν.J‖ ≤ 1 := by
  subst e
  refine (congrArg norm (valF_comp S.subtype r₀ _ (le_wchart hI φ r₀ h) _)).trans_le ?_
  exact (hS _).1 (Subtype.prop _)
end GlobalTheory.Ex.IntVal
