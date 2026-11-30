-- Prove2me | solution 1 for GlobalTheory.AmpleSpan.existsUnique_secScal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:38:55.234486+00:00
-- url     : https://prove2.me/submissions/c56a5552-7780-455d-8591-dbb0dc76ba8a

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Theorems.hex_f0.hex_c2.Thm_GlobalTheory_AmpleSpan_secScal_iff_sval
import Theorems.hex_ef.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_sval
import Theorems.hex_60.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_sval_pullSec
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_79.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_ext_val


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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleSpan
open ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' Y Y' Z : Scheme.{0}}
variable {L : LB X} {K K' : Type} [Fintype K] [Fintype K'] {φ : K → (Y ⟶ X)} {ε : K → ℤ}
  {φ' : K' → (Y' ⟶ X)} {ε' : K' → ℤ} {h : Y' ⟶ Y}
namespace GlobalTheory.AmpleSpan
theorem _root_.solution (hL : L.IsLB) (e : FormEq (fun k => h ≫ φ k) ε φ' ε')
    (s : LB.Sec (LB.LinComb L φ ε)) :
    ∃! s' : LB.Sec (LB.LinComb L φ' ε'), GeneratorPullback.SecScal L φ' ε' s' φ ε s h 1 := by
  obtain ⟨s', hs'⟩ := exists_sec hL e (pullSec L φ ε s h)
  have H : GeneratorPullback.SecScal L φ' ε' s' φ ε s h 1 := (secScal_iff_sval hL).2 fun Z r z J hJ =>
    ((hs' Z r z J hJ).trans (SectionScalarValuation.sval_pullSec φ ε s h r z hJ)).symm
  refine ⟨s', H, fun s'' H' => ?_⟩
  have := funext (sec_ext_val hL (s := s'') (s' := s') fun y J hJ =>
    (SectionScalarValuation.secScal_sval H' _ y hJ).symm.trans (SectionScalarValuation.secScal_sval H _ y hJ))
  cases s'; cases s''; cases this; rfl
end GlobalTheory.AmpleSpan
