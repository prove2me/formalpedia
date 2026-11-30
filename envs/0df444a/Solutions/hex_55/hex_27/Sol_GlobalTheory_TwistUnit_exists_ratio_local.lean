-- Prove2me | solution 1 for GlobalTheory.TwistUnit.exists_ratio_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:10:42.58889+00:00
-- url     : https://prove2.me/submissions/ae1c3cb6-1bbe-455f-af14-1c0b5825172a

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_e7.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LiftOUnique
import Definitions.hex_bd.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SquareUnits
import Definitions.hex_af.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralSectionUnitAt
import Theorems.hex_93.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_exists_chart_top
import Theorems.hex_95.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_chart_top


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.TwistUnit
open ReciprocityTheory.ChartRestriction.G.H1.SquareUnits TopologicalSpace
namespace GlobalTheory.TwistUnit
theorem _root_.solution {R : Type} [CommRing R] [IsLocalRing R] {X : Scheme.{0}} {L : LB X} (hL : L.IsLB)
    {I : Type} [Fintype I] {φ : I → (Spec (CommRingCat.of R) ⟶ X)} {ε : I → ℤ}
    (s : LB.Sec (LB.LinComb L φ ε)) (G : LB.Gen (LB.LinComb L φ ε)) (hG : G.IsGen) :
    ∃ x : Γ(Spec (CommRingCat.of R), ⊤), ∀ (Z : Scheme.{0}) (r : Z ⟶ Spec (CommRingCat.of R)) (z : Z) (J),
      Good L z J → sval s r z J = gs r z ⊤ x * (val G r z J).val := by
  obtain ⟨j, hj⟩ := exists_chart_top L hL φ ε
  have le : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ LB.wchart L φ j := hj.ge
  refine ⟨((Spec (CommRingCat.of R)).presheaf.map (homOfLE le).op).hom
    ((show Γ(Spec (CommRingCat.of R), LB.wchart L φ j) from s.f j) *
      (show Γ(Spec (CommRingCat.of R), LB.wchart L φ j)ˣ from G.s j)⁻¹.val), fun Z r z J hJ => ?_⟩
  have hz : r z ∈ LB.wchart L φ j := le trivial
  rw [gs_res r z le trivial, gs_mul r z _ hz, gs_unit r z _ hz, map_inv]
  have e₁ : sval s r z J = _ := sec_trans s r z (hJ.mem φ r) hz
  have e₂ : val G r z J = _ := gen_trans hG r z (hJ.mem φ r) hz
  rw [e₁, e₂, Units.val_mul]
  have := Units.inv_mul (gm r z (LB.wchart L φ j) (G.s j))
  linear_combination (-((trF φ ε r z (fun k => J (r ≫ φ k)) j).val * gs r z (LB.wchart L φ j) (s.f j))) * this
end GlobalTheory.TwistUnit
