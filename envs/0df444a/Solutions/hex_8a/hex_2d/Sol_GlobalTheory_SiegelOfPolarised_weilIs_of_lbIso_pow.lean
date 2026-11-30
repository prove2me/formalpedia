-- Prove2me | solution 1 for GlobalTheory.SiegelOfPolarised.weilIs_of_lbIso_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:32:58.833774+00:00
-- url     : https://prove2.me/submissions/5483b383-9925-46c1-8bc0-bcdaac0e3e5c

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_e9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KTrivExternalTensorPowerLineBundle
import Definitions.hex_48.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSiegPreOfPolAV
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_Cartier_SecMaps_isGen
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_85.hex_4c.Thm_GlobalTheory_CommutatorPairing_exists_weilIs
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_79.hex_0b.Thm_GlobalTheory_weilIs_along_hom
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.SiegelOfPolarised
open PrimNorm
namespace GlobalTheory.SiegelOfPolarised
theorem _root_.solution (hG : Out.GlobalFnsSt) {S : Scheme.{0}} {A : Over S} [GrpObj A] (hA : IsAbelianScheme A)
    {L N : LB A.left} (hL : L.IsLB) (hN : N.IsLB) {d : ℕ} (hw : LBIso (lbPow L d) N) {n : ℤ} {T : Over S}
    {x y : T ⟶ A} {c : Γ(T.left, ⊤)ˣ} (h : Out.WeilIs A L n x y c) : Out.WeilIs A N n x y (c ^ d) := by
  have e : CechPic.cls N hN = d • CechPic.cls L hL :=
    ((CechPic.cls_eq_iff (LB.isLB_linComb hL _ _) hN).2 hw).symm.trans (CechPic.cls_lbPow hL d _)
  have up : ∀ {Z : Over S} (θ : Out.ThetaGrp A L n Z), ∃ θ' : Out.ThetaGrp A N n Z, θ'.pt = θ.pt := fun {Z} θ => by
    have z := (CechPic.cls_eq_zero_iff (N := Out.thetaLB A L n θ.pt) (LB.isLB_linComb hL _ _)).2 ⟨θ.φ, θ.isGen⟩
    have z' := (CechPic.cls_linComb hL _ _ _).symm.trans z
    obtain ⟨t, ht⟩ := (CechPic.cls_eq_zero_iff (N := Out.thetaLB A N n θ.pt) (LB.isLB_linComb hN _ _)).1
      ((CechPic.cls_linComb hN _ _ _).trans (by
        simp only [e, map_nsmul, smul_comm _ d]
        rw [← Finset.smul_sum, z', smul_zero]))
    exact ⟨⟨θ.pt, t, ht⟩, rfl⟩
  obtain ⟨c', hc'⟩ := CommutatorPairing.exists_weilIs (k := n) (x := x) (y := y) hG hA hN
    (fun p => by
      obtain ⟨V, hV, ⟨θ, -, eθ, -⟩, -⟩ := h p
      obtain ⟨θ', e'⟩ := up θ
      exact ⟨V, hV, θ', e'.trans eθ⟩)
    (fun p => by
      obtain ⟨V, hV, ⟨θ₀, θ, -, eθ⟩, -⟩ := h p
      obtain ⟨θ', e'⟩ := up θ
      exact ⟨V, hV, θ', e'.trans eθ⟩)
  have hw' : LBIso (lbPow L d) (N.pull (𝟙 A : A ⟶ A).left) :=
    (CechPic.cls_eq_iff (LB.isLB_linComb hL _ _) (LB.isLB_linComb hN _ _)).1
      (((CechPic.cls_eq_iff _ hN).2 hw).trans (CechPic.pull_id _).symm)
  have := (weilIs_along_hom hG S A A (𝟙 A) L N d n T x y c c' hA hA hL hN inferInstance hw'
    (by rwa [Category.comp_id, Category.comp_id])).2 h
  rwa [← this]
end GlobalTheory.SiegelOfPolarised
