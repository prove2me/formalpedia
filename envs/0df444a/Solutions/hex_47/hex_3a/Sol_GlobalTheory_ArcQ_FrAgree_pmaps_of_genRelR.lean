-- Prove2me | solution 1 for GlobalTheory.ArcQ.FrAgree.pmaps_of_genRelR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:46:36.305602+00:00
-- url     : https://prove2.me/submissions/26af3af2-d4be-47b8-b029-3c823ce1e7d4

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_38.hex_38.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTransport
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_70.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueThetaOfStatement
import Definitions.hex_9e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingThick
import Theorems.hex_f3.hex_59.Thm_GlobalTheory_ArcQ_FrAgree_exists_local
import Theorems.hex_6e.hex_14.Thm_GlobalTheory_ArcQ_FrAgree_stU_injective
import Theorems.hex_41.hex_8c.Thm_GlobalTheory_ArcQ_FrAgree_gm_comp
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_3a.hex_0d.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pullGen__cb55ef02cb78
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_8d.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_up
import Theorems.hex_3c.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_genRelR_iff
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.FrAgree
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR hiding gw
open Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ
open scoped CategoryTheory.Obj
variable {B B' B₀ Y Y' : Scheme.{0}} {M : LB B} {M' : LB B'} {M₀ : LB B₀} {K : Type} [Fintype K] {ε : K → ℤ}
  {Φ : B ⟶ B'} {φ' : B' ⟶ B₀} {w' : LB.Iso M' (M₀.pull φ')} {w₁ : LB.Iso M (M'.pull Φ)}
  {w : LB.Iso M (M₀.pull (Φ ≫ φ'))}
namespace GlobalTheory.ArcQ.FrAgree
theorem _root_.solution (T : Tri w' w₁ w) (hw : PGen w) (hM : M.IsLB) (hM₀ : M₀.IsLB) {ψ : K → (Y ⟶ B)}
    {ψ' : K → (Y' ⟶ B')} (h : Y ⟶ Y') (hc : ∀ k, ψ k ≫ Φ = h ≫ ψ' k) (t : LB.Gen (LB.LinComb M ψ ε)) (ht : t.IsGen)
    (t' : LB.Gen (LB.LinComb M' ψ' ε))
    (H : ∀ (A : Type) [CommRing A] [IsLocalRing A] (v : Sp A ⟶ Y) (pt₀ : K → (Sp A ⟶ B₀))
      (t₀ : LB.Gen (LB.LinComb M₀ pt₀ ε)), t₀.IsGen → GenRelR w (LB.pullGen _ _ _ t v) t₀ →
      GenRelR w' (LB.pullGen _ _ _ t' (v ≫ h)) t₀) : PMaps w₁ ψ ψ' ε t t' h := by
  intro Z r z p q hp hq
  obtain ⟨A, _, _, i, rfl, inj⟩ := exists_local Z z
  apply stU_injective i _ inj
  refine (gm_comp i _ _ _ _).trans (Eq.trans ?_ ((map_mul _ _ _).trans (congrArg₂ (· * ·) ((map_prod _ _ _).trans
    (Finset.prod_congr rfl fun k _ => (map_zpow _ _ _).trans (congrArg (· ^ ε k) (gm_comp i _ _ _ _))))
    (gm_comp i _ _ _ _))).symm)
  obtain ⟨t₀, g₀, hv⟩ := exists_up hw hM₀ hM (LB.pullGen _ _ _ t (i ≫ r)) (pullGen_isGen _ _ _ _ ht _)
  have G := (genRelR_iff _ _ _).1 (H A (i ≫ r) _ t₀ g₀ ((genRelR_iff _ _ _).2 ⟨fun _ => rfl, fun j j₀ h₀ h₁ => by
    have := hv _ (𝟙 _) (cpt A) j₀ j (Set.mem_iInter.2 h₀) (Set.mem_iInter.2 h₁)
    simp only [pw, Category.id_comp] at this
    exact congrArg Units.val this.symm⟩))
  choose j₀ hj₀ using fun k => exists_chart hM₀ (φ' (Φ (ψ k (r (i (cpt A))))))
  have pe := fun k => pt_eq hc k (r (i (cpt A)))
  have a := Units.ext (G.2 p j₀ (fun k => (congrArg (fun y => φ' y ∈ M₀.U (j₀ k)) (pe k)).mpr (hj₀ k))
    (fun k => (congrArg (fun y => y ∈ M'.U (p k)) (pe k)).mpr (hp k)))
  have b := hv _ (𝟙 _) (cpt A) j₀ q (Set.mem_iInter.2 hj₀) (Set.mem_iInter.2 hq)
  have c := T.prod (ε := ε) hc _ (i ≫ r) (cpt A) j₀ p q hj₀ hp hq
  rw [b, gm_pullGen', gm_pullGen'] at a
  simp only [pw, Category.id_comp] at a
  rw [c, _root_.mul_assoc] at a
  have := mul_left_cancel a
  simpa only [gw, Category.assoc] using this
end GlobalTheory.ArcQ.FrAgree
