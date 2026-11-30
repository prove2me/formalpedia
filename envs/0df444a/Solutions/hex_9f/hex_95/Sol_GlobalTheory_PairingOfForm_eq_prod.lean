-- Prove2me | solution 1 for GlobalTheory.PairingOfForm.eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:53:43.327129+00:00
-- url     : https://prove2.me/submissions/fb883f61-a0bd-4a2e-a9d0-25a91d31b18d

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_58.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoCubeLBOfWeilIsAdjoint
import Definitions.hex_0c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilPairingOfPolarisationFormLinComb
import Theorems.hex_96.hex_fb.Thm_GlobalTheory_PairingOfForm_weilIs_swap
import Theorems.hex_63.hex_dc.Thm_GlobalTheory_PairingOfForm_eq_one_of_mem
import Theorems.hex_8c.hex_c0.Thm_GlobalTheory_PairingOfForm_pull_mem
import Theorems.hex_5e.hex_de.Thm_GlobalTheory_PairingOfForm_diff_mem
import Theorems.hex_43.hex_46.Thm_GlobalTheory_NormRos_exists_gen_of_lbIso
import Theorems.hex_b2.hex_96.Thm_GlobalTheory_NormRos_prod_square
import Theorems.hex_15.hex_ca.Thm_GlobalTheory_PrimNorm_lbIso_nested
import Theorems.hex_dc.hex_a6.Thm_GlobalTheory_PrimNorm_prod_flat
import Theorems.hex_45.hex_9e.Thm_GlobalTheory_PrimNorm_prod_square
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
    (p₀ : T.left) (hT : ∀ p : T.left, p = p₀) (n : ℕ) (hx : x ^ n = 1) (y : T ⟶ A) (hy : y ^ n = 1)
    {I : Type} [Fintype I] (φ : I → (A ⟶ A)) (hφ : ∀ i, IsMonHom (φ i)) (ε : I → ℤ) (s : A ⟶ A) [IsMonHom s]
    (hs : LBIso (abelian₂ A (LB.LinComb L.L (fun i => (φ i).left) ε)) (cubeLB A ![fst A A, snd A A ≫ s] L.L))
    (c : I → Γ(T.left, ⊤)ˣ) (hc : ∀ i, WeilIs A L.L n (x ≫ φ i) (y ≫ φ i) (c i)) (d : Γ(T.left, ⊤)ˣ)
    (hd : WeilIs A L.L n x (y ≫ s) d) : d = ∏ i, c i ^ ε i := by
  have hE : ∀ i, (diff₂ (fun q : T ⊗ A ⟶ A => fr q.left) ((snd T A ^ n) ≫ φ i) (fst T A ≫ y ≫ φ i), (c i)⁻¹) ∈
      charSums L.L L.isLB x := by
    intro i
    haveI := hφ i
    have hb : (y ≫ φ i) ^ n = 1 := by
      rw [← show postHom (φ i) T y = y ≫ φ i from rfl, ← map_pow, hy, map_one]
    exact diff_mem x hG hA cb p₀ hT n hx (φ i) (y ≫ φ i) hb (c i)⁻¹ (weilIs_swap L.isLB (hc i))
  have hEd : (diff₂ (fun q : T ⊗ A ⟶ A => fr q.left) ((snd T A ^ n) ≫ 𝟙 A) (fst T A ≫ y ≫ s), d⁻¹) ∈
      charSums L.L L.isLB x := by
    have hb : (y ≫ s) ^ n = 1 := by
      rw [← show postHom s T y = y ≫ s from rfl, ← map_pow, hy, map_one]
    have hw := weilIs_swap L.isLB hd
    rw [← Category.comp_id x] at hw
    exact diff_mem x hG hA cb p₀ hT n hx (𝟙 A) (y ≫ s) hb d⁻¹ hw
  have hflat : LBIso (LB.LinComb L.L (fun p : ULift.{0} (Finset (Fin 2)) × I =>
        (psum A (x2 A) p.1.down).left ≫ (φ p.2).left) (fun p => ε p.2 * (-1) ^ (2 - p.1.down.card)))
      (LB.LinComb L.L (fun J : ULift.{0} (Finset (Fin 2)) => (psum A ![fst A A, snd A A ≫ s] J.down).left)
        (fun J => (-1) ^ (2 - J.down.card))) := by
    have hN : LBIso (abelian₂ A (LB.LinComb L.L (fun i => (φ i).left) ε))
        (LB.LinComb L.L (fun p : ULift.{0} (Finset (Fin 2)) × I =>
          (psum A (x2 A) p.1.down).left ≫ (φ p.2).left) (fun p => ε p.2 * (-1) ^ (2 - p.1.down.card))) :=
      lbIso_nested L.isLB _ _ _ _ _ _ (prod_flat _ _ _ _).symm
    exact LBIso.trans (LB.isLB_linComb L.isLB _ _) (LB.isLB_linComb (LB.isLB_linComb L.isLB _ _) _ _)
      (LB.isLB_linComb L.isLB _ _) hN.symm hs
  obtain ⟨u, hu⟩ := NormRos.exists_gen_of_lbIso hflat
  have hF := pull_mem L.isLB x u hu (lift (snd T A ^ n) (fst T A ≫ y)) 1 (fun Z t w z J hJ => by
    have e : ∀ v : Z ⟶ A, lift t v ≫ lift (snd T A ^ n) (fst T A ≫ y) = lift (v ^ n) (t ≫ y) := fun v => by
      rw [comp_lift, lift_fst_assoc, comp_pow, lift_snd]
    have c1 : t ≫ (1 : T ⟶ A) = 1 := by simpa using comp_pow (1 : T ⟶ A) 0 t
    rw [e, e, mul_pow, ← comp_pow, hx, c1, _root_.one_mul, map_one, _root_.mul_one])
  have cubeP : ∏ J : ULift.{0} (Finset (Fin 2)), fr ((lift (snd T A ^ n) (fst T A ≫ y)).left ≫
      (psum A ![fst A A, snd A A ≫ s] J.down).left) ^ ((-1 : ℤ) ^ (2 - J.down.card)) =
      diff₂ (fun q : T ⊗ A ⟶ A => fr q.left) ((snd T A ^ n) ≫ 𝟙 A) (fst T A ≫ y ≫ s) := by
    rw [prod_square (lift (snd T A ^ n) (fst T A ≫ y)) (fst A A) (snd A A ≫ s) (h := fr), lift_fst,
      lift_snd_assoc, Category.comp_id, Category.assoc]
  have flatP : ∀ i, ∏ J : ULift.{0} (Finset (Fin 2)), fr ((lift (snd T A ^ n) (fst T A ≫ y)).left ≫
      (psum A (x2 A) J.down).left ≫ (φ i).left) ^ ((-1 : ℤ) ^ (2 - J.down.card)) =
      diff₂ (fun q : T ⊗ A ⟶ A => fr q.left) ((snd T A ^ n) ≫ φ i) (fst T A ≫ y ≫ φ i) := by
    intro i
    have := hφ i
    have e := prod_square (lift (snd T A ^ n) (fst T A ≫ y)) (fst A A) (snd A A)
      (h := fun ψ => fr (ψ ≫ (φ i).left))
    simp only [Category.assoc] at e
    rw [show x2 A = ![fst A A, snd A A] from rfl, e, lift_fst, lift_snd]
    simp only [diff₂, ← Over.comp_left, MonObj.mul_comp, one_comp, Category.assoc]
  have hQ := (charSums L.L L.isLB x).mul_mem ((charSums L.L L.isLB x).mul_mem hEd
    ((charSums L.L L.isLB x).inv_mem ((charSums L.L L.isLB x).prod_mem
      (fun i (_ : i ∈ (Finset.univ : Finset I)) => (charSums L.L L.isLB x).zpow_mem (hE i) (ε i))))) ((charSums L.L L.isLB x).inv_mem hF)
  have hz1 : ∀ (a : Abelianization (FreeGroup ((T ⊗ A).left ⟶ A.left)) × (Γ(T.left, ⊤))ˣ) (m : ℤ),
      (a ^ m).1 = a.1 ^ m := fun _ _ => rfl
  have h1 := eq_one_of_mem L.isLB x hG hA (c := d⁻¹ * ∏ i, c i ^ ε i) (by
    convert hQ using 1
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_mul, Prod.fst_inv, Prod.fst_prod, hz1]
      rw [Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [cubeP, Fintype.prod_prod_type, Finset.prod_comm]
      simp only [zpow_neg, Finset.prod_inv_distrib, zpow_mul', Finset.prod_zpow, flatP]
      exact (mul_inv_cancel _).symm
    · simp [Prod.snd_prod, Finset.prod_inv_distrib])
  rw [inv_mul_eq_one] at h1
  exact h1
end GlobalTheory.PairingOfForm
