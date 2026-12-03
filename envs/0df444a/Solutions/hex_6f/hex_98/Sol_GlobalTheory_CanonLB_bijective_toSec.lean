-- Prove2me | solution 1 for GlobalTheory.CanonLB.bijective_toSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:30:02.219319+00:00
-- url     : https://prove2.me/submissions/42b3d52d-098c-4821-aae4-d63d543750d7

import Mathlib
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Theorems.hex_86.hex_3d.Thm_GlobalTheory_TopForm_IsFrame_bijective_coeff
import Theorems.hex_8c.hex_fa.Thm_GlobalTheory_CanonLB_chartEquiv_toSec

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory
open TopForm LB CechPic TangentOrigin
variable {k : Type} [CommRing k] {Y : Scheme.{0}}
open GlobalTheory.CanonLB
variable {p : Y ⟶ Sp k} {D : ℕ} [SmoothOfRelativeDimension D p]
variable (K K' : CanonLB p D) {V W : Y.Opens}
namespace GlobalTheory.CanonLB
theorem _root_.solution (i : K.bundle.ι) (hV : IsAffineOpen V) (h : V ≤ K.bundle.U i) :
    Function.Bijective (K.toSec V) := by
  have hc : ⇑(chartEquiv K.isLB i h) ∘ ⇑(K.toSec V) = ⇑(K.coeff i h) := funext fun η => K.chartEquiv_toSec i h η
  have hb : Function.Bijective (⇑(chartEquiv K.isLB i h) ∘ ⇑(K.toSec V)) := by
    rw [hc]
    exact (K.isFrame i).bijective_coeff hV h
  exact ((chartEquiv K.isLB i h).bijective.of_comp_iff' _).1 hb
end GlobalTheory.CanonLB
