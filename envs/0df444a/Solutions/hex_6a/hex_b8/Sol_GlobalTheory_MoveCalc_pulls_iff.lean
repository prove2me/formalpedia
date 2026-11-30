-- Prove2me | solution 1 for GlobalTheory.MoveCalc.pulls_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:02:31.271805+00:00
-- url     : https://prove2.me/submissions/6fdd3141-7b6b-4a48-ad74-068e222513d0

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_e8.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegPFree
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_c3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointMoveCalculus
import Theorems.hex_a8.hex_bc.Thm_GlobalTheory_MoveCalc_mem_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MoveCalc
variable {X Y Y' Y'' : Scheme.{0}} {L : LB X} {F : X ⟶ X}
namespace GlobalTheory.MoveCalc
theorem _root_.solution {p : Y ⟶ X} {p' : Y' ⟶ X} {q : Y' ⟶ Y} (hq : q ≫ p = p') (a : Fam L p) (b : Fam L p') :
    (∀ (i : Fin 1 → L.ι) (h : LB.wchart L (fun _ : Fin 1 => p') i ≤ q ⁻¹ᵁ LB.wchart L (fun _ : Fin 1 => p) i),
      (q.appLE _ _ h).hom (a i) = b i) ↔ Pulls q a b := by
  constructor
  · intro h Z r z i hi
    have m : LB.wchart L (fun _ : Fin 1 => p') (fun _ => i) ≤
        q ⁻¹ᵁ LB.wchart L (fun _ : Fin 1 => p) (fun _ => i) := fun y hy => mem_chart.2 (by
      have h' : p' y ∈ L.U i := mem_chart.1 hy
      rw [← hq] at h'
      exact h')
    exact (gs_appLE q _ _ m r z (mem_chart.2 hi) _).symm.trans (congrArg (gs r z _) (h _ m))
  · intro h i m
    obtain ⟨k, rfl⟩ : ∃ k, i = fun _ => k := ⟨i 0, funext fun k => by rw [Subsingleton.elim k 0]⟩
    exact fn_ext fun y hy => (gs_appLE q _ _ m (𝟙 _) y hy _).trans (h _ (𝟙 _) y k (mem_chart.1 hy))
end GlobalTheory.MoveCalc
