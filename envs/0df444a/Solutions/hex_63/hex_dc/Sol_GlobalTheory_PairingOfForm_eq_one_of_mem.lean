-- Prove2me | solution 1 for GlobalTheory.PairingOfForm.eq_one_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:19:12.781118+00:00
-- url     : https://prove2.me/submissions/81cee17b-4247-40b9-8561-aff5cfc531dd

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_58.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoCubeLBOfWeilIsAdjoint
import Definitions.hex_0c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilPairingOfPolarisationFormLinComb
import Theorems.hex_59.hex_fb.Thm_GlobalTheory_CommPairing_surj_fst
import Theorems.hex_3c.hex_de.Thm_GlobalTheory_CommutatorPairing_surj_fst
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_fb.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_unique
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_1b.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_pullGen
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
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) {c : Γ(T.left, ⊤)ˣ}
    (h : (1, c) ∈ charSums L hL x) : c = 1 := by
  obtain ⟨K, _, φ, ε, u, hu, hs, ht⟩ := h
  have key : ∀ (U : Type) [CommGroup U] (f : ((T ⊗ A).left ⟶ A.left) → U), ∏ k, f (φ k) ^ ε k = 1 := by
    intro U _ f
    have e := congrArg (Abelianization.lift (FreeGroup.lift f)) hs
    simpa [map_prod, map_zpow] using e
  set p := (fst T A).left with hp_def
  set e := (lift (𝟙 T) (1 : T ⟶ A)).left with he_def
  have hl : ∀ w : T ⟶ A, (lift (𝟙 T) w).left ≫ p = 𝟙 _ := fun w => by
    rw [hp_def, ← Over.comp_left, lift_fst, Over.id_left]
  have hfe : FormEq (fun k => (p ≫ e) ≫ φ k) ε φ ε := by
    intro U _ f
    rw [key U f]
    simpa using key U (fun ψ => f ((p ≫ e) ≫ ψ))
  obtain ⟨u', hu', hv⟩ := exists_gen hL hfe (LB.pullGen L φ ε u (p ≫ e)) (LB.isGen_pullGen L φ ε u hu _)
  have hall : ∀ (Z : Scheme.{0}) (r : Z ⟶ (T ⊗ A).left) (z : Z) (J : (Z ⟶ A.left) → L.ι), Good L z J →
      val u r z J = val u (r ≫ p ≫ e) z J := by
    intro Z r z J hJ
    rw [gen_unique hL p e (hl 1) (GlobalTheory.CommutatorPairing.surj_fst hG hA T) hu hu' ?_ Z r z J hJ,
      hv Z r z J hJ, val_pull hJ]
    intro y J' hJ'
    rw [hv _ e y J' hJ', val_pull hJ', ← Category.assoc, hl 1, Category.id_comp]
  have hz : ∀ z : T.left, gm (𝟙 T.left) z ⊤ c = 1 := by
    intro z
    obtain ⟨J, hJ, -⟩ := exists_good L hL z (K := PEmpty) PEmpty.elim PEmpty.elim (fun a => a.elim) (fun a => a.elim)
    have h1 := ht T (𝟙 T) 1 z J hJ
    rw [hall _ _ z J hJ, hall _ (lift (𝟙 T) 1).left z J hJ, ← Category.assoc, hl, ← Category.assoc, hl,
      Over.id_left] at h1
    exact mul_left_cancel (h1.symm.trans (_root_.mul_one _).symm)
  apply Units.ext
  apply fn_ext
  intro z _
  rw [gs_unit _ z ⊤ (by simp) c, gs_unit _ z ⊤ (by simp) 1, hz z, map_one]
end GlobalTheory.PairingOfForm
