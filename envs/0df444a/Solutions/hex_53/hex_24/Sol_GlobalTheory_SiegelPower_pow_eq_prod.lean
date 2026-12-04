-- Prove2me | solution 1 for GlobalTheory.SiegelPower.pow_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:03:43.104643+00:00
-- url     : https://prove2.me/submissions/c23ce153-84ce-4665-b6c6-1be03f14685c

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_e7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaOfTranslDiff
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_2c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxesStatement
import Definitions.hex_38.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleFormBundlePowerOfPosDefStatement
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_02.hex_84.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaObjectEighthPowerPrincipalSiegel
import Theorems.hex_59.hex_d8.Thm_GlobalTheory_SiegelPower_mem_pairGroup
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_ab.hex_8c.Thm_GlobalTheory_CommutatorPairing_weilIs_unique
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.SiegelPower
open GlobalTheory.CechPic GlobalTheory.CommutatorPairing
variable {S : Scheme.{0}} {G A : Over S} [GrpObj G] [GrpObj A]
namespace GlobalTheory.SiegelPower
theorem _root_.solution (hG : Out.GlobalFnsSt) (hA : IsAbelianScheme G) {L : LB G.left} (hL : L.IsLB) {D : LB A.left}
    (hD : D.IsLB) {K : Type} [Fintype K] (f : K → (G ⟶ A)) (hf : ∀ i, IsMonHom (f i)) (ε : K → ℤ) (m : ℤ)
    (e : m • cls L hL = ∑ i, ε i • pull (f i).left (cls D hD)) {n : ℤ} {T : Over S} {x y : T ⟶ G}
    {c : Γ(T.left, ⊤)ˣ} (h : Out.WeilIs G L n x y c) {d : K → Γ(T.left, ⊤)ˣ}
    (hd : ∀ i, Out.WeilIs A D n (x ≫ f i) (y ≫ f i) (d i)) : c ^ m = ∏ i, d i ^ ε i := by
  have h₁ := (pairGroup hG hA n x y hL h).zsmul_mem
    ((mem_pairGroup hG hA n x y hL h _ (Additive.ofMul c)).2 ⟨L, hL, rfl, h⟩) m
  have h₂ := (pairGroup hG hA n x y hL h).sum_mem (t := Finset.univ) fun i _ => (pairGroup hG hA n x y hL h).zsmul_mem
    ((mem_pairGroup hG hA n x y hL h (pull (f i).left (cls D hD)) (Additive.ofMul (d i))).2
      ⟨D.pull (f i).left, pull_isLB hD _, cls_pull hD _ _,
        weilIs_of_cls hG hA (pull_isLB hD _) hD (f i) (cls_pull hD _ _) (hd i)⟩) (ε i)
  have e₀ : ∑ i, ε i • (pull (f i).left (cls D hD), Additive.ofMul (d i)) =
      (m • cls L hL, Additive.ofMul (∏ i, d i ^ ε i)) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      exact e.symm
    · rw [Prod.snd_sum, ofMul_prod]
      rfl
  rw [e₀, mem_pairGroup] at h₂
  rw [Prod.smul_mk, mem_pairGroup] at h₁
  obtain ⟨M, hM, e₁, w₁⟩ := h₁
  obtain ⟨M', hM', e₂, w₂⟩ := h₂
  have w₃ := weilIs_of_cls hG hA hM hM' (𝟙 G) ((e₁.trans e₂.symm).trans (pull_id _).symm) (x := x) (y := y)
    (by rw [Category.comp_id, Category.comp_id]; exact w₂)
  exact weilIs_unique hG hA hM w₁ w₃
end GlobalTheory.SiegelPower
