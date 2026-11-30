-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Chart.coords_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:34:17.629771+00:00
-- url     : https://prove2.me/submissions/3cd67311-471f-4658-987b-42ceacef66e7

import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Theorems.hex_ca.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_Chart_comb_iff_coord
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff
import Theorems.hex_6e.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_iff
import Theorems.hex_c1.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_prodPts_tan
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_e3.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_univChartLoc
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Chart
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding spMap spMap_comp
open scoped CategoryTheory.Obj
variable {S : Type} [CommRing S] {X : Scheme.{0}} {x : Sp S ⟶ X} {G : Over X} {G' : Over (Sp S)} [GrpObj G] [GrpObj G']
  {φ : G'.left ⟶ G.left} (h : IsGrpPullback G' G x φ)
include h
omit h
namespace ReciprocityTheory.ChartRestriction.G.Chart
theorem _root_.solution [IsLocalRing S] [Smooth G'.hom] {d n : ℕ} {v : Fin d → (epsR S ⟶ G')} {u : Fin n → (epsR S ⟶ G')}
    (hv : IsLieBasis v) (hu : IsLieBasis u) (U : Fin n → Fin d → S) (hU : ∀ i, IsLieComb (U i) v (u i)) (z : Fin d → S) :
    ∃! a : Fin n → S, ∀ j, ∑ i, a i * U i j = z j := by
  obtain ⟨m, y, hy⟩ := univChartLoc G'
  have tv := fun i => (isTan_iff _).2 (hv.1 i)
  have tu := fun i => (isTan_iff _).2 (hu.1 i)
  obtain ⟨tw, -⟩ := prodPts_tan hy z v tv
  have hz : IsLieComb z v (prodPts z v) := (isLieComb_iff _ _ _).2 rfl
  have key : ∀ a : Fin n → S, IsLieComb a u (prodPts z v) ↔ ∀ j, ∑ i, a i * U i j = z j := fun a => by
    have e : ∑ i, a i • tcoord hy (u i) (tu i) = ∑ j, (∑ i, a i * U i j) • tcoord hy (v j) (tv j) := by
      simp only [(comb_iff_coord hy _ tv (tu _)).1 (hU _), Finset.smul_sum, Finset.sum_smul, smul_smul]
      exact Finset.sum_comm
    rw [comb_iff_coord hy a tu tw, e, ← comb_iff_coord hy _ tv tw, ← funext_iff]
    exact ⟨fun q => (hv.2 _ ((isTan_iff _).1 tw)).unique q hz, fun q => q ▸ hz⟩
  simpa only [key] using hu.2 _ ((isTan_iff _).1 tw)
end ReciprocityTheory.ChartRestriction.G.Chart
