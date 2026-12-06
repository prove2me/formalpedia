-- Prove2me | solution 1 for GlobalTheory.Amb.lbIso_pull_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:38:17.021927+00:00
-- url     : https://prove2.me/submissions/a794f94f-e40f-4ca9-8d7b-84b35861235e

import Mathlib
import Definitions.hex_ca.hex_2d.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_ExistsTwistMap
import Definitions.hex_be.hex_b4.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_IsClosedImmersionLift
import Definitions.hex_1d.hex_23.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_ExtLBAmb
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_39.hex_96.Thm_GlobalTheory_AbLaw_isLB_tw
import Theorems.hex_b1.hex_04.Thm_GlobalTheory_CechPic_cls_div
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_4e.hex_46.Thm_GlobalTheory_EffBound_cls_pw
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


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
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory GlobalTheory.Amb
namespace GlobalTheory.Amb
theorem _root_.solution {k : Type} [CommRing k] {X P : Scheme.{0}} (i : X ⟶ P) {a b : ℕ} (π₁ : P ⟶ PSpace k a)
    (π₀ : P ⟶ PSpace k b) (g : X ⟶ PSpace k a) (e : X ⟶ PSpace k b) (hg : i ≫ π₁ = g) (he : i ≫ π₀ = e) (t : ℕ)
    (M : LB X) (hM : M.IsLB)
    (h : cls ((O1 k a).pull g) (LB.isLB_pull (O1_isLB k a) g) =
      cls M hM + (t : ℤ) • cls ((O1 k b).pull e) (LB.isLB_pull (O1_isLB k b) e)) :
    LBIso ((tw ((O1 k a).pull π₁) ((O1 k b).pull π₀) (-(t : ℤ))).pull i) M := by
  have hA := LB.isLB_pull (O1_isLB k a) π₁
  have hB := LB.isLB_pull (O1_isLB k b) π₀
  have hT := isLB_tw hA hB (-(t : ℤ))
  have hTi := LB.isLB_pull hT i
  rw [← cls_eq_iff hTi hM, cls_pull hT i hTi]
  have hct : cls (tw ((O1 k a).pull π₁) ((O1 k b).pull π₀) (-(t : ℤ))) hT =
      cls ((O1 k a).pull π₁) hA - (-(-(t : ℤ))) • cls ((O1 k b).pull π₀) hB := by
    show cls (((O1 k a).pull π₁).div (AbLaw.pw ((O1 k b).pull π₀) (-(-(t : ℤ))))) hT = _
    rw [cls_div hA (isLB_pw hB _) hT, EffBound.cls_pw hB]
  rw [hct, map_sub, map_zsmul, cls_pull (O1_isLB k a) π₁ hA, cls_pull (O1_isLB k b) π₀ hB,
    ← pull_comp, ← pull_comp, hg, he]
  rw [cls_pull (O1_isLB k a) g, cls_pull (O1_isLB k b) e] at h
  rw [h, neg_neg]
  abel
end GlobalTheory.Amb
