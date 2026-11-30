-- Prove2me | solution 1 for GlobalTheory.AmpleSpan.InSpan.secScal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:39:28.515951+00:00
-- url     : https://prove2.me/submissions/580650a2-dfa9-4663-a41a-76ec08bd343b

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Theorems.hex_32.hex_b0.Thm_P2M_GlobalTheory_AmpleSpan_gs_sum__9b55f2a6bb42
import Theorems.hex_b3.hex_ff.Thm_GlobalTheory_AmpleSpan_gs_const
import Theorems.hex_ef.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_sval
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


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
namespace InSpan
theorem _root_.solution (hL : L.IsLB) {B B' : Scheme.{0}} {f : Y ⟶ B} {f' : Y' ⟶ B'} {g : B' ⟶ B}
    (w : h ≫ f = f' ≫ g) {ι : Type} [Fintype ι] {t : ι → LB.Sec (LB.LinComb L φ ε)}
    {s : LB.Sec (LB.LinComb L φ ε)} (hs : InSpan f t s) {t' : ι → LB.Sec (LB.LinComb L φ' ε')}
    {s' : LB.Sec (LB.LinComb L φ' ε')} (ht' : ∀ l, GeneratorPullback.SecScal L φ' ε' (t' l) φ ε (t l) h 1)
    (hs' : GeneratorPullback.SecScal L φ' ε' s' φ ε s h 1) : InSpan f' t' s' := by
  obtain ⟨c, hc⟩ := hs
  refine ⟨fun l => g.appTop.hom (c l), fun j => fn_ext fun y hy => ?_⟩
  choose I hI using fun χ : Y' ⟶ X => exists_chart hL (χ y)
  have hI' : Good L y I := hI
  have hm := hI'.mem φ (𝟙 Y' ≫ h)
  refine (sec_trans s' (𝟙 Y') y hy (hI'.mem φ' (𝟙 Y'))).trans ?_
  change _ * sval s' (𝟙 Y') y I = _
  rw [← SectionScalarValuation.secScal_sval hs' _ y hI', sval]
  refine (congrArg _ ((congrArg (gs _ y _) (hc _)).trans (gs_sum' _ y _ hm _))).trans (Eq.trans ?_ (gs_sum' (𝟙 Y') y _ hy _).symm)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine (congrArg _ (gs_mul _ y _ hm _ _)).trans (Eq.trans ?_ (gs_mul (𝟙 Y') y _ hy _ _).symm)
  refine (mul_left_comm _ _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · refine (gs_const f _ _ y hm _).trans (Eq.trans ?_ (gs_const f' _ (𝟙 Y') y hy _).symm)
    rw [Category.assoc, w, ← Category.assoc]
    exact (gs_pull _ g y ⊤ trivial _).symm
  · refine Eq.trans ?_ (sec_trans (t' l) (𝟙 Y') y hy (hI'.mem φ' (𝟙 Y'))).symm
    exact congrArg _ (SectionScalarValuation.secScal_sval (ht' l) _ y hI')
end InSpan
end GlobalTheory.AmpleSpan
