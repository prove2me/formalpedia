-- Prove2me | solution 1 for GlobalTheory.CanonLB.jacVal_eq_iso_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:16:52.642575+00:00
-- url     : https://prove2.me/submissions/3999b2bf-95b3-475f-b53e-b1f114e94fcb

import Mathlib
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Theorems.hex_72.hex_2e.Thm_GlobalTheory_CanonLB_coeff_eq_iso_mul
import Theorems.hex_44.hex_4b.Thm_GlobalTheory_TangentOrigin_evalPt_res
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
variable {p : Y ⟶ Sp k} {D : ℕ} [SmoothOfRelativeDimension D p] (K K' : CanonLB p D) {L : LB Y}
  {V W : Y.Opens}
variable {F : Type} [CommRing F]
namespace GlobalTheory.CanonLB
theorem _root_.solution (s : Fin D → LB.Sec L) (y : Sp F ⟶ Y) (a : K'.bundle.ι) (b : K.bundle.ι)
    (j : L.ι) (ha : ⊤ ≤ y ⁻¹ᵁ K'.bundle.U a) (hb : ⊤ ≤ y ⁻¹ᵁ K.bundle.U b)
    (hj : ⊤ ≤ y ⁻¹ᵁ L.U j) :
    K'.jacVal s y a j ha hj =
      evalPt y _ (le_preimage_inf ha hb) ((K'.isFrame a).ratio (K.isFrame b)).val *
        K.jacVal s y b j hb hj := by
  have hV : ⊤ ≤ y ⁻¹ᵁ (K'.bundle.U a ⊓ K.bundle.U b ⊓ L.U j) := le_preimage_inf (le_preimage_inf ha hb) hj
  rw [K'.jacVal_eq s y a j ha hj (inf_le_left.trans inf_le_left) inf_le_right hV,
    K.jacVal_eq s y b j hb hj (inf_le_left.trans inf_le_right) inf_le_right hV,
    ← evalPt_res y inf_le_left (le_preimage_inf ha hb) hV, ← map_mul]
  congr 1
  exact K.coeff_eq_iso_mul K' a b _ _ _
end GlobalTheory.CanonLB
