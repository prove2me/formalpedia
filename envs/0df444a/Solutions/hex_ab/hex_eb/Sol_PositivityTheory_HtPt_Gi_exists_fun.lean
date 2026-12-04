-- Prove2me | solution 1 for PositivityTheory.HtPt.Gi.exists_fun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:00:00.447591+00:00
-- url     : https://prove2.me/submissions/aadcb511-3417-476a-84e9-725ba64e88b9

import Definitions.hex_96.hex_ac.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GiResGeo
import Definitions.hex_15.hex_42.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GiResAlg
import Definitions.hex_56.hex_3b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Twpdiv
import Definitions.hex_b8.hex_a4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsIncl
import Theorems.hex_96.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_BT_SubOrder_fromSpec_hom
import Theorems.hex_7a.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_BT_SubOrder_isAffineOpen_of_fin
import Theorems.hex_7e.hex_c1.Thm_GlobalTheory_CompanionTheory_Ar_BT_SubOrder_sec_finite
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_95.hex_99.Thm_PositivityTheory_HtPt_Htat_HopfOrderEqTop_btOrder_eq_top
import Theorems.hex_16.hex_dd.Thm_PositivityTheory_HtPt_Twhopf_btOrder_eq_top
import Theorems.hex_9c.hex_7d.Thm_PositivityTheory_HtPt_Twhopf_mem_order
import Theorems.hex_a8.hex_49.Thm_PositivityTheory_HtPt_Twhopf_reg_iff
import Theorems.hex_86.hex_4e.Thm_PositivityTheory_HtPt_Twhopf_res_ind
import Theorems.hex_01.hex_bb.Thm_PositivityTheory_HtPt_Twhopf_sub_order
import Theorems.hex_a7.hex_1c.Thm_PositivityTheory_HtPt_Unc_reg_iff
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar.BT.SubOrder PositivityTheory.HtPt.Twhopf
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gi
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T] [Finite T] (Γ : QFGroup R T)
  (U : Γ.G.left.Opens)
namespace PositivityTheory.HtPt.Gi
theorem _root_.solution [IsIntegrallyClosed R] [IsLocalRing R]
    (hR : ∀ P : Ideal R, P.IsPrime → P = ⊥ ∨ P = IsLocalRing.maximalIdeal R) (hF : Γ.IsFinOpenSub U)
    (hU : ∀ g : Γ.G.left, Γ.G.hom g = IsLocalRing.closedPoint R → g ∈ U) (s : Γ(Γ.G.left, U)) :
    ∃ f ∈ Γ.btOrder ⊤, ∀ t h, valAt (Γ.pt t).left U h s = algebraMap R _ (f t) := by
  obtain ⟨H, A, hH, hA, hAf⟩ := sub_order R T Γ U hF
  have hV := isAffineOpen_of_fin Γ hF
  letI : Algebra R Γ(Γ.G.left, U) := (secRho Γ hV).toAlgebra
  have hρ : hV.fromSpec ≫ Γ.G.hom = Spec.map (CommRingCat.ofHom (algebraMap R Γ(Γ.G.left, U))) :=
    fromSpec_hom Γ hV
  have hfin := sec_finite hρ hF
  have hval : ∀ t : H, ∃ r : R, algebraMap R (FractionRing R) r = valAlg hρ t ((hH t).1 t.2) s := fun t =>
    IsIntegrallyClosed.isIntegral_iff.1 ((Algebra.IsIntegral.isIntegral (R := R) s).map (valAlg hρ t ((hH t).1 t.2)))
  choose a ha using hval
  have h1 : a ∈ A := (hAf a).2 ⟨s, fun t _ => (ha t).symm⟩
  rw [← res_ind H A hA] at h1
  obtain ⟨f, hf, e⟩ := h1
  refine ⟨f, ?_, fun t h => ?_⟩
  · rw [← btOrder_eq_top hR Γ U hU, mem_order R T Γ U f]
    intro t
    refine (reg_iff R T Γ U _).2 ?_
    obtain ⟨s, hs⟩ := (hAf _).1 (hf t)
    exact ⟨s, fun t' h => hs ⟨t', (hH t').2 h⟩ h⟩
  · exact (ha ⟨t, (hH t).2 h⟩).symm.trans (congrArg _ (congrFun e ⟨t, (hH t).2 h⟩).symm)
end PositivityTheory.HtPt.Gi
