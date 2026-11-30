-- Prove2me | solution 1 for GlobalTheory.CanonLB.evalPt_jacSec_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:59:07.108268+00:00
-- url     : https://prove2.me/submissions/86aa3a95-6ac7-40ef-8db8-0274a60e61fa

import Mathlib
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Theorems.hex_0b.hex_db.Thm_GlobalTheory_CanonLB_map_coeff_jacOn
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
variable {p : Y ⟶ Sp k} {D : ℕ} [SmoothOfRelativeDimension D p] (K : CanonLB p D) {L : LB Y}
  {V : Y.Opens}
namespace GlobalTheory.CanonLB
theorem _root_.solution {F : Type} [CommRing F] (s : Fin (D + 1) → LB.Sec L) (y : Sp F ⟶ Y)
    (hs : ∀ a : Fin D, VanishesAlong (s a.succ) y) (c : (K.adj L (D + 1)).ι)
    (hc : ⊤ ≤ y ⁻¹ᵁ (K.adj L (D + 1)).U c) (hi : ⊤ ≤ y ⁻¹ᵁ K.bundle.U c.1)
    (hj : ⊤ ≤ y ⁻¹ᵁ L.U (c.2 PUnit.unit)) :
    evalPt y _ hc ((K.jacSec s).f c) =
      evalPt y _ hj ((s 0).f (c.2 PUnit.unit)) * K.jacVal (fun a => s a.succ) y _ _ hi hj := by
  have hf : ∀ a : Fin D, evalPt y _ hc (resG Y ((K.adj_U_le _ c).trans inf_le_right)
      ((s a.succ).f (c.2 PUnit.unit))) = 0 := fun a => by
    rw [evalPt_res y _ hj hc]
    exact (vanishesAlong_iff_evalPt _ y _ hj).1 (hs a)
  change evalPt y _ hc (K.coeff c.1 ((K.adj_U_le _ c).trans inf_le_left)
    (jacOn p fun a => resG Y ((K.adj_U_le _ c).trans inf_le_right) ((s a).f (c.2 PUnit.unit)))) = _
  rw [K.map_coeff_jacOn c.1 _ _ _ hf, evalPt_res y _ hj hc,
    K.jacVal_eq (fun a => s a.succ) y _ _ hi hj ((K.adj_U_le _ c).trans inf_le_left)
      ((K.adj_U_le _ c).trans inf_le_right) hc]
end GlobalTheory.CanonLB
