-- Prove2me | solution 1 for GlobalTheory.CanonLB.isUnit_jacVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:31:34.483486+00:00
-- url     : https://prove2.me/submissions/959142da-de89-4750-94d6-4bfa12aed295

import Mathlib
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Theorems.hex_f9.hex_4c.Thm_GlobalTheory_CanonLB_isUnit_map_jacobian
import Theorems.hex_44.hex_4b.Thm_GlobalTheory_TangentOrigin_evalPt_res
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
theorem _root_.solution (s : Fin D → LB.Sec L) (y : Sp F ⟶ Y) (hs : ∀ a, VanishesAlong (s a) y)
    (i : K.bundle.ι) (j : L.ι) (hi : ⊤ ≤ y ⁻¹ᵁ K.bundle.U i) (hj : ⊤ ≤ y ⁻¹ᵁ L.U j)
    (hV : IsAffineOpen V) (h₁ : V ≤ K.bundle.U i) (h₂ : V ≤ L.U j) (hy : ⊤ ≤ y ⁻¹ᵁ V)
    (hu : ((Ideal.Quotient.mk (Ideal.span (Set.range fun a => resG Y h₂ ((s a).f j)))).comp
      (algX p V)).FormallyUnramified) : IsUnit (K.jacVal s y i j hi hj) := by
  rw [K.jacVal_eq s y i j hi hj h₁ h₂ hy]
  refine K.isUnit_map_jacobian i hV h₁ _ hu _ fun a => ?_
  rw [evalPt_res y h₂ hj hy]
  exact (vanishesAlong_iff_evalPt (s a) y j hj).1 (hs a)
end GlobalTheory.CanonLB
