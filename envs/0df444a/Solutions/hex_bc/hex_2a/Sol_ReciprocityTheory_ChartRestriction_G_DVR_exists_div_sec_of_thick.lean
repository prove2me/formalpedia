-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.exists_div_sec_of_thick
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:32:14.240152+00:00
-- url     : https://prove2.me/submissions/643943a7-c48e-483d-973b-dd3cdf9613ca

import Definitions.hex_c5.hex_d2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThickKer
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_fc.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_NuExtA
import Theorems.hex_3c.hex_fe.Thm_ReciprocityTheory_ChartRestriction_G_DVR_isUnit_cst
import Theorems.hex_9f.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_fst_eq
import Theorems.hex_b8.hex_f4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_dvd_germ_of_thick
import Theorems.hex_d4.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_div_sec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  ReciprocityTheory.ChartRestriction.G.Out
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
variable {X : Scheme.{0}}
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution (p : X ⟶ Sp V) [Flat p] (J : Ideal V) {r : V} (hr : r ≠ 0)
    (hJ : J ≤ Ideal.span {r}) {M : LB X} (s : LB.Sec M)
    (h : ∀ j (x' : ↑(pullback p (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))))),
      pullback.fst p (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) x' ∈ M.U j →
      cst (pullback.fst p (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) ≫ p) x' r ∣
        gs (pullback.fst p (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))) x' (M.U j) (s.f j)) :
    ∃ s' : LB.Sec M, ∀ j, s.f j = constFn p _ r * s'.f j := by
  refine exists_div_sec p hr s fun j x hx => ?_
  by_cases hxr : r ∈ (p x).asIdeal
  · obtain ⟨x', rfl⟩ := exists_fst_eq p J hJ x hxr
    exact dvd_germ_of_thick p J hJ (s.f j) x' hx (h j x' hx)
  · exact (isUnit_cst p x hxr).dvd
end ReciprocityTheory.ChartRestriction.G.DVR
