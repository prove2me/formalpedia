-- Prove2me | solution 1 for GlobalTheory.SymLiftMul.trans_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:22:42.02637+00:00
-- url     : https://prove2.me/submissions/83ebdea1-5853-4039-8972-6293a176ee13

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocallyNoetherian
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_75.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalSymLiftMulOdd
import Theorems.hex_0e.hex_cf.Thm_GlobalTheory_SymLiftMul_lift_translT
import Theorems.hex_16.hex_b4.Thm_GlobalTheory_SymLiftMul_tval_trans
import Theorems.hex_b5.hex_b0.Thm_GlobalTheory_CommutatorPairing_lift_translT
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c8.hex_c1.Thm_GlobalTheory_GlobalLift_val_powGen
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.restrictPoints_val


section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SymLiftMul
section Alg
variable {G U : Type} [CommGroup G] [CommGroup U] {a b : G} {fa fb fc ν : G → U} {ρ ε : U}
end Alg
open GlobalTheory.CommPairing GlobalTheory.ThetaAct GlobalTheory.GlobalLift
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {k : ℤ} {T T' : Over S}
private theorem prod_range_mul_inv_succ {U : Type} [CommGroup U] (f : ℕ → U) (n : ℕ) :
    ∏ i ∈ Finset.range n, f i * (f (i + 1))⁻¹ = f 0 * (f n)⁻¹ := by
  induction n with
  | zero => rw [Finset.prod_range_zero, _root_.mul_inv_cancel]
  | succ n ih => rw [Finset.prod_range_succ, ih, _root_.mul_assoc, inv_mul_cancel_left]
end GlobalTheory.SymLiftMul
namespace GlobalTheory
end GlobalTheory
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SymLiftMul
open GlobalTheory.CommPairing GlobalTheory.ThetaAct GlobalTheory.GlobalLift
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {k : ℤ} {T T' : Over S}
namespace GlobalTheory.SymLiftMul
theorem _root_.solution (hL : L.IsLB) {θ : ThetaGrp A L k T} {n : ℕ}
    (h : LB.Gen.Corr L _ _ _ _ (powGen A L k θ n) (LB.oneGen L)) (hn : θ.pt ^ n ≠ 1) (y : T ⊗ A ⟶ A)
    (z : (T ⊗ A).left) {i i' : L.ι}
    (hi : y.left z ∈ L.U i) (hi' : y.left z ∈ L.U i') :
    gm y.left z (L.U i ⊓ L.U i') (L.g i i') ^ k = 1 := by
  classical
  let J0 : ((T ⊗ A).left ⟶ A.left) → L.ι := fun ψ => (exists_chart hL (ψ z)).choose
  have hJ0 : ∀ ψ, ψ z ∈ L.U (J0 ψ) := fun ψ => (exists_chart hL (ψ z)).choose_spec
  set J := Function.update J0 y.left i with hJeq
  set J' := Function.update J0 y.left i' with hJ'eq
  have hJy : J y.left = i := by simp [hJeq]
  have hJy' : J' y.left = i' := by simp [hJ'eq]
  have hJn : ∀ ψ, ψ ≠ y.left → J ψ = J' ψ := fun ψ hψ => by simp [hJeq, hJ'eq, hψ]
  have hJ : Good L z J := fun ψ => by
    by_cases hψ : ψ = y.left
    · rw [hψ, hJy]; exact hi
    · rw [hJeq, Function.update_of_ne hψ]; exact hJ0 ψ
  have hJ' : Good L z J' := fun ψ => by
    by_cases hψ : ψ = y.left
    · rw [hψ, hJy']; exact hi'
    · rw [hJ'eq, Function.update_of_ne hψ]; exact hJ0 ψ
  set r : (T ⊗ A).left ⟶ (T ⊗ A).left := (lift (fst T A) y).left with hr
  have v1 := val_corr hJ h r
  have v2 := val_corr hJ' h r
  rw [val_one, val_powGen θ n r hJ] at v1
  rw [val_one, val_powGen θ n r hJ'] at v2
  set G : ℕ → (((T ⊗ A).left).presheaf.stalk z)ˣ := fun m =>
    gm ((fst T A ≫ θ.pt ^ m) * y).left z (L.U (J ((fst T A ≫ θ.pt ^ m) * y).left) ⊓
      L.U (J' ((fst T A ≫ θ.pt ^ m) * y).left)) (L.g _ _) ^ k with hGe
  have et : ∀ m : ℕ, r ≫ (translT A (θ.pt ^ m)).left = (lift (fst T A) ((fst T A ≫ θ.pt ^ m) * y)).left :=
    fun m => by rw [hr, lift_translT]
  have em : ∀ m : ℕ, (fst T A ≫ θ.pt) * ((fst T A ≫ θ.pt ^ m) * y) = (fst T A ≫ θ.pt ^ (m + 1)) * y :=
    fun m => by rw [← _root_.mul_assoc, ← MonObj.comp_mul, pow_succ']
  have step : ∀ m : ℕ, tval θ (r ≫ (translT A (θ.pt ^ m)).left) z J =
      G m * (G (m + 1))⁻¹ * tval θ (r ≫ (translT A (θ.pt ^ m)).left) z J' := fun m => by
    rw [hGe, et, tval_trans θ (fst T A) hJ hJ' ((fst T A ≫ θ.pt ^ m) * y), em]
  have hprod : ∏ i ∈ Finset.range n, G i * (G (i + 1))⁻¹ = 1 := by
    rw [← Fin.prod_univ_eq_prod_range (fun m => G m * (G (m + 1))⁻¹) n]
    calc ∏ i : Fin n, G i * (G (i + 1))⁻¹
        = (∏ i : Fin n, G i * (G (i + 1))⁻¹) * ∏ i : Fin n, tval θ (r ≫ (translT A (θ.pt ^ (i : ℕ))).left) z J' := by
          rw [v2, _root_.mul_one]
      _ = ∏ i : Fin n, tval θ (r ≫ (translT A (θ.pt ^ (i : ℕ))).left) z J := by
          rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => (step i).symm
      _ = 1 := v1
  rw [prod_range_mul_inv_succ] at hprod
  have e00 : (fst T A ≫ θ.pt ^ 0) * y = y := by rw [pow_zero, MonObj.comp_one, _root_.one_mul]
  have q0 : G 0 = gm y.left z (L.U i ⊓ L.U i') (L.g i i') ^ k := by
    rw [hGe]; dsimp only; rw [e00, hJy, hJy']
  have qn : G n = 1 := by
    by_cases hq : ((fst T A ≫ θ.pt ^ n) * y).left = y.left
    · exfalso
      refine hn ?_
      have h2 : (fst T A ≫ θ.pt ^ n) * y = y := Over.OverMorphism.ext hq
      have h3 : fst T A ≫ θ.pt ^ n = 1 := mul_right_cancel (h2.trans (_root_.one_mul y).symm)
      have h4 := congrArg (fun w => lift (𝟙 T) (1 : T ⟶ A) ≫ w) h3
      simpa [MonObj.comp_one] using h4
    · rw [hGe]; dsimp only; rw [hJn _ hq, gm_self hL _ z (hJ' _), one_zpow]
  rw [q0, qn, inv_one, _root_.mul_one] at hprod
  exact hprod
end GlobalTheory.SymLiftMul
