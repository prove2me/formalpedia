-- Prove2me | solution 1 for GlobalTheory.PairingOfForm.diff_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:39:23.392126+00:00
-- url     : https://prove2.me/submissions/b5608dfc-5e50-483c-83f9-79146c9fb460

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_58.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoCubeLBOfWeilIsAdjoint
import Definitions.hex_0c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilPairingOfPolarisationFormLinComb
import Theorems.hex_8c.hex_c0.Thm_GlobalTheory_PairingOfForm_pull_mem
import Theorems.hex_aa.hex_3a.Thm_GlobalTheory_PairingOfForm_const_mem
import Theorems.hex_39.hex_12.Thm_GlobalTheory_AdjointOfPairing_exists_gen_pairing
import Theorems.hex_17.hex_b6.Thm_GlobalTheory_AdjointOfPairing_prod_mulT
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
variable [IsCommMonObj A]
namespace GlobalTheory.PairingOfForm
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) {L : RigLB A} (cb : CubicalStr A L)
    (p₀ : T.left) (hT : ∀ p : T.left, p = p₀) (n : ℕ) (hx : x ^ n = 1) (f : A ⟶ A) [IsMonHom f] (b : T ⟶ A)
    (hb : b ^ n = 1) (c : Γ(T.left, ⊤)ˣ) (hc : WeilIs A L.L n b (x ≫ f) c) :
    (diff₂ (fun q : T ⊗ A ⟶ A => fr q.left) ((snd T A ^ n) ≫ f) (fst T A ≫ b), c) ∈ charSums L.L L.isLB x := by
  obtain ⟨u, hu, hU⟩ := AdjointOfPairing.exists_gen_pairing hG hA cb p₀ hT n b hb
  have hxf : (x ≫ f) ^ n = 1 := by
    rw [← show postHom f T x = x ≫ f from rfl, ← map_pow, hx, map_one]
  have h1 := pull_mem L.isLB x u hu (lift (fst T A) (snd T A ≫ f)) c (fun Z t w z J hJ => by
    have e := hU (x ≫ f) c hxf hc Z t (w ≫ f) z J hJ
    have l : ∀ v : Z ⟶ A, lift t v ≫ lift (fst T A) (snd T A ≫ f) = lift t (v ≫ f) := fun v => by
      rw [comp_lift, lift_fst, lift_snd_assoc]
    rw [l, l, MonObj.mul_comp, Category.assoc]
    exact e)
  have h2 := const_mem L.isLB x p₀ hT 1
  have h3 := const_mem L.isLB x p₀ hT b
  have h4 := (charSums L.L L.isLB x).mul_mem ((charSums L.L L.isLB x).mul_mem h1 h2)
    ((charSums L.L L.isLB x).inv_mem h3)
  convert h4 using 1
  refine Prod.ext ?_ (by simp)
  have hp : (snd T A ≫ f) ^ n = (snd T A ^ n) ≫ f := (map_pow (postHom f (T ⊗ A)) (snd T A) n).symm
  have h1' : fst T A ≫ (1 : T ⟶ A) = 1 := by simp
  simp only [Prod.fst_mul, Prod.fst_inv]
  rw [AdjointOfPairing.prod_mulT n b (fst T A) (snd T A ≫ f) (h := fr), hp, h1', mul_comm (fst T A ≫ b)]
  simp only [diff₂]
  exact mul_right_comm _ _ _
end GlobalTheory.PairingOfForm
