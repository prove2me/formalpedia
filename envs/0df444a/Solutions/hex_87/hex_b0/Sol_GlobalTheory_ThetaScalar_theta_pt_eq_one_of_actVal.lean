-- Prove2me | solution 1 for GlobalTheory.ThetaScalar.theta_pt_eq_one_of_actVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:28:56.751089+00:00
-- url     : https://prove2.me/submissions/f475dc69-e1d9-4293-8f3f-28036a02f914

import Mathlib
import Definitions.hex_bd.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SquareUnits
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Theorems.hex_c7.hex_3c.Thm_GlobalTheory_ThetaScalar_weil_eq_one_of_scalar
import Theorems.hex_1f.hex_ef.Thm_GlobalTheory_ThetaScalar_opens_eq_top
import Theorems.hex_5f.hex_14.Thm_GlobalTheory_ThetaScalar_nontrivial_of_laws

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaScalar
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
  ReciprocityTheory.ChartRestriction.G.H1.SectionArithmetic ReciprocityTheory.ChartRestriction.G.H1.SquareUnits
variable {F : Type} [Field F] [IsAlgClosed F]
namespace GlobalTheory.ThetaScalar
theorem _root_.solution (hW : WeilSt) (hN : WeilNondegSt) (hH : GlobalSectionsRankAlgClosed)
    (P : PolAV (Spec (CommRingCat.of F))) (k : ℕ) (hk : (k : F) ≠ 0)
    (θ : ThetaGrp P.A P.L k (baseOver (Spec (CommRingCat.of F)))) (hd : θ.pt ^ k = 1)
    (a : Γ((baseOver (Spec (CommRingCat.of F))).left, ⊤))
    (hθ : ∀ s s', ActVal θ s s' → ∀ j, s'.f j = liftFun P.A _ a * s.f j) : θ.pt = 1 := by
  haveI := P.isAb.comm
  haveI := nontrivial_of_laws hH P hk
  refine hN F P k hk θ.pt hd fun y hy => ?_
  obtain ⟨c, hc, -⟩ := (hW _ P k _).1 θ.pt y hd hy
  obtain rfl := weil_eq_one_of_scalar P.isLB (T := baseOver (Spec (CommRingCat.of F))) (IsLocalRing.closedPoint F)
    (opens_eq_top (𝟙 _) _)
    ((Scheme.ΓSpecIso (CommRingCat.of F)).commRingCatIsoToRingEquiv.toMulEquiv.isField (Field.toIsField F)) θ a hθ hc
  exact hc
end GlobalTheory.ThetaScalar
