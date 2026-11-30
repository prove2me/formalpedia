-- Prove2me | solution 1 for GlobalTheory.CanonLB.jacVal_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:51:10.446464+00:00
-- url     : https://prove2.me/submissions/b0097240-36ce-4da9-ab38-98b7b59523e7

import Mathlib
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Theorems.hex_44.hex_4b.Thm_GlobalTheory_TangentOrigin_evalPt_res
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
theorem _root_.solution (s : Fin D → LB.Sec L) (y : Sp F ⟶ Y) (hs : ∀ a, VanishesAlong (s a) y)
    (i i' : K.bundle.ι) (j j' : L.ι) (hi : ⊤ ≤ y ⁻¹ᵁ K.bundle.U i) (hi' : ⊤ ≤ y ⁻¹ᵁ K.bundle.U i')
    (hj : ⊤ ≤ y ⁻¹ᵁ L.U j) (hj' : ⊤ ≤ y ⁻¹ᵁ L.U j') :
    K.jacVal s y i j hi hj =
      evalPt y _ (le_preimage_inf hi hi') (K.bundle.g i i').val *
        evalPt y _ (le_preimage_inf hj hj') (L.g j j').val ^ D * K.jacVal s y i' j' hi' hj' := by
  have hV : ⊤ ≤ y ⁻¹ᵁ (K.bundle.U i ⊓ L.U j ⊓ (K.bundle.U i' ⊓ L.U j')) :=
    le_preimage_inf (le_preimage_inf hi hj) (le_preimage_inf hi' hj')
  have := K.map_jacFun_change s i i' j j' inf_le_left inf_le_right
    (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
    (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)) (evalPt y _ hV) fun a => by
      rw [evalPt_res y _ hj' hV]
      exact (vanishesAlong_iff_evalPt (s a) y j' hj').1 (hs a)
  rw [evalPt_res y _ (le_preimage_inf hi hj) hV, evalPt_res y _ (le_preimage_inf hi hi') hV,
    evalPt_res y _ (le_preimage_inf hj hj') hV, evalPt_res y _ (le_preimage_inf hi' hj') hV] at this
  exact this
end GlobalTheory.CanonLB
