-- Prove2me | solution 1 for GlobalTheory.LB.SheafModel.exists_gen_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:14:29.436867+00:00
-- url     : https://prove2.me/submissions/72fcea54-9a5e-4b2f-b321-d4f2e12ebb69

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_cc.hex_23.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TwistingSheafQuasicoherentLocallyFree
import Theorems.hex_28.hex_e1.Thm_GlobalTheory_LB_SheafModel_hom_app_eq_smul
import Theorems.hex_48.hex_e5.Thm_GlobalTheory_LB_chartEquiv_apply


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.LB GlobalTheory.LB.SheafModel
variable {X : Scheme.{0}} {L : LB X}
namespace GlobalTheory.LB.SheafModel
theorem _root_.solution (hL : L.IsLB) (e : unitMod X ≅ toMod L) :
    ∃ t : LB.Gen L, t.IsGen := by
  let s : LB.Sec L := globalEquiv L (e.hom.app ⊤ (1 : Γ(X, ⊤)))
  have hu (i : L.ι) : IsUnit (s.f i) := by
    let a : Γ(X, L.U i) := e.inv.app (L.U i) (chartSec hL i)
    have h₁ : e.hom.app (L.U i) a = chartSec hL i := by
      have := congrArg (fun φ => Scheme.Modules.Hom.app φ (L.U i) (chartSec hL i)) e.inv_hom_id
      exact this
    rw [hom_app_eq_smul] at h₁
    have h₂ := congrArg (chartEquiv hL i le_rfl) h₁
    rw [map_smul, chartEquiv_apply, chartEquiv_apply, coord_chartSec, coord_map, resG_resG,
      resG_resG, resG_g_self hL] at h₂
    exact IsUnit.of_mul_eq_one_right a h₂
  exact ⟨⟨fun i => (hu i).unit⟩, fun i j => Units.ext (s.compat i j)⟩
end GlobalTheory.LB.SheafModel
