-- Prove2me | solution 1 for GlobalTheory.PairingOfForm.const_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:19:11.258841+00:00
-- url     : https://prove2.me/submissions/e2328fe5-73d5-4d3d-99da-d089b4ee7ef1

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_58.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoCubeLBOfWeilIsAdjoint
import Definitions.hex_0c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilPairingOfPolarisationFormLinComb
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_95.hex_b0.Thm_GlobalTheory_QCoh_res_res
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_cc.hex_ef.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_rp__4da20663a66f
import Theorems.hex_13.hex_c8.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_rp__e27165827f88
import Theorems.hex_bb.hex_3d.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullU_res__268497da66fb
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_e1.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_id_pull
import Theorems.hex_bd.hex_47.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_trF_trans
import Theorems.hex_5c.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_mem_of_cover
import Theorems.hex_d3.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_res_res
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


section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
namespace GlobalTheory.PairingOfForm
open ReciprocityTheory.ChartRestriction.G.Out CommutatorPairing DescentPairing PrimNorm AdjointOfPairing
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable {L : LB A.left} (hL : L.IsLB) {T : Over S} (x : T ⟶ A)
private theorem gm_res_pullU_eq_gm_comp' {X Y Z : Scheme.{0}} (r : Z ⟶ Y) (a : Y ⟶ X) (z : Z) (U : X.Opens)
    (W : Y.Opens) (h : W ≤ a ⁻¹ᵁ U) (hz : r z ∈ W) (u : Γ(X, U)ˣ) :
    gm r z W (res h (pullU a U u)) = gm (r ≫ a) z U u := by
  rw [← gm_id_pull r z W hz, pullU_res₂, gm_rp₂ r a z U _ _ hz]
variable [IsCommMonObj A]
end GlobalTheory.PairingOfForm
namespace GlobalTheory
end GlobalTheory
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
open GlobalTheory GlobalTheory.PairingOfForm
open ReciprocityTheory.ChartRestriction.G.Out CommutatorPairing DescentPairing PrimNorm AdjointOfPairing
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable {L : LB A.left} (hL : L.IsLB) {T : Over S} (x : T ⟶ A)
namespace GlobalTheory.PairingOfForm
theorem _root_.solution (p₀ : T.left) (hT : ∀ p : T.left, p = p₀) (a : T ⟶ A) :
    (fr (fst T A ≫ a).left, 1) ∈ charSums L hL x := by
  obtain ⟨j₀, hj₀⟩ := LB.mem_of_cover hL (a.left p₀)
  set ψ := (fst T A ≫ a).left with hψ_def
  have hψ : ∀ y, ψ y ∈ L.U j₀ := fun y => by
    have e : (fst T A).left y = p₀ := hT _
    show a.left ((fst T A).left y) ∈ L.U j₀
    rw [e]
    exact hj₀
  have hle : ∀ i : PUnit → L.ι,
      (LB.LinComb L (fun _ : PUnit => ψ) (fun _ => (1 : ℤ))).U i ≤ ψ ⁻¹ᵁ (L.U (i PUnit.unit) ⊓ L.U j₀) :=
    fun i y hy => ⟨Set.mem_iInter.1 hy PUnit.unit, hψ y⟩
  have h0 : ∀ y, y ∈ LB.wchart L (fun _ : PUnit => ψ) (fun _ => j₀) :=
    fun y => Set.mem_iInter.2 fun _ => hψ y
  refine ⟨PUnit, inferInstance, fun _ => ψ, fun _ => 1,
    ⟨fun i => res (hle i) (pullU ψ _ (L.g (i PUnit.unit) j₀))⟩, ?_, by simp, ?_⟩
  · intro i i'
    apply Units.ext
    apply fn_ext
    intro y hy
    rw [gs_unit _ y _ hy, gs_unit _ y _ hy]
    congr 1
    rw [map_mul]
    dsimp only
    rw [LB.res_res, LB.res_res, gm_rp₁ _ _ _ _ _ hy, gm_rp₁ _ _ _ _ _ hy]
    have g : gm (𝟙 _) y ((LB.LinComb L (fun _ : PUnit => ψ) (fun _ => (1 : ℤ))).U i ⊓
        (LB.LinComb L (fun _ : PUnit => ψ) (fun _ => (1 : ℤ))).U i')
        ((LB.LinComb L (fun _ : PUnit => ψ) (fun _ => (1 : ℤ))).g i i') =
        ∏ k : PUnit, gm (𝟙 _ ≫ ψ) y (L.U (i k) ⊓ L.U (i' k)) (L.g (i k) (i' k)) ^ (1 : ℤ) :=
      gm_linComb L _ _ (𝟙 _) y i i' hy.1 hy.2
    rw [g]
    have e := trF_trans hL (fun _ : PUnit => ψ) (fun _ => (1 : ℤ)) (𝟙 _) y hy.1 hy.2 (h0 y)
    simp only [trF, Finset.univ_unique, Finset.prod_singleton, zpow_one, Category.id_comp] at e ⊢
    exact e.symm
  · intro Z t' w z J hJ
    have key : ∀ r : Z.left ⟶ (T ⊗ A).left,
        val (⟨fun i => res (hle i) (pullU ψ _ (L.g (i PUnit.unit) j₀))⟩ :
          LB.Gen (LB.LinComb L (fun _ : PUnit => ψ) (fun _ => 1))) r z J =
        gm (r ≫ ψ) z (L.U (J (r ≫ ψ)) ⊓ L.U j₀) (L.g (J (r ≫ ψ)) j₀) := by
      intro r
      unfold val
      exact gm_res_pullU_eq_gm_comp' r ψ z _ _ _ (Good.mem hJ (fun _ : PUnit => ψ) r) _
    rw [key, key]
    have e : ∀ v : Z ⟶ A, (lift t' v).left ≫ ψ = (t' ≫ a).left := fun v => by
      rw [hψ_def, ← Over.comp_left, lift_fst_assoc]
    rw [e, e]
    simp
end GlobalTheory.PairingOfForm
