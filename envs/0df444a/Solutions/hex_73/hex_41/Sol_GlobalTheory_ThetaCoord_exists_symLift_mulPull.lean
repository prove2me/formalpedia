-- Prove2me | solution 1 for GlobalTheory.ThetaCoord.exists_symLift_mulPull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T13:16:09.784936+00:00
-- url     : https://prove2.me/submissions/f946349b-0211-42eb-b6b7-944e87aca150

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfLocalOnBase
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ExistsGeneratorOfIsField
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Theorems.hex_eb.hex_2a.Thm_GlobalTheory_ThetaCoord_lift_translT
import Theorems.hex_0c.hex_ed.Thm_GlobalTheory_ThetaCoord_lift_negT
import Theorems.hex_7c.hex_ba.Thm_GlobalTheory_ThetaCoord_lift_mulT
import Theorems.hex_bb.hex_c0.Thm_GlobalTheory_ThetaCoord_prod_tval
import Theorems.hex_2d.hex_59.Thm_GlobalTheory_ThetaCoord_symLift_of_tval
import Theorems.hex_26.hex_89.Thm_GlobalTheory_ThetaCoord_exists_conj
import Theorems.hex_b9.hex_97.Thm_GlobalTheory_CommutatorPairing_lift_translPt
import Theorems.hex_b5.hex_b0.Thm_GlobalTheory_CommutatorPairing_lift_translT
import Theorems.hex_36.hex_d7.Thm_GlobalTheory_GlobalLift_val_symGen
import Theorems.hex_d5.hex_08.Thm_GlobalTheory_SymLiftOdd_lift_negT
import Theorems.hex_98.hex_9e.Thm_GlobalTheory_SymLiftOdd_lift_translPt
import Theorems.hex_73.hex_2b.Thm_GlobalTheory_SymLiftOdd_lift_translT
import Theorems.hex_45.hex_a2.Thm_GlobalTheory_SymLiftOdd_val_symGen
import Theorems.hex_31.hex_21.Thm_GlobalTheory_WeilMul_lift_translPt
import Theorems.hex_04.hex_91.Thm_GlobalTheory_WeilMul_lift_translT
import Theorems.hex_c9.hex_d0.Thm_P2M_GlobalTheory_SymLiftOdd_comp_pow__fae19791c0f2
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaCoord
open CommPairing GlobalLift VVRank
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {T T' : Over S} {k : ℤ}
namespace GlobalTheory.ThetaCoord
theorem _root_.solution (hA : IsAbelianScheme A) (hL : L.IsLB) {a b : ℤ} {r q q' : ℕ} (hq : q ∣ q')
    {β : LB.Gen (LB.LinComb L (K := Fin 2) ![(snd T A).left, (snd T A ^ r).left] ![a, -b])} (hβ : β.IsGen)
    {y : T ⟶ A} (hy : y ^ q' = 1) {θ : ThetaGrp A L b T} (H : SymLift A L b q (y ^ r) θ) :
    ∃ θ' : ThetaGrp A L a T, SymLift A L a q' y θ' ∧
      ∀ (T' : Over S) (π : T' ⟶ T) (z : T'.left) (J), Good L z J → ∀ p : T' ⟶ A,
        tval θ' (lift π p).left z J = bval β (lift π p).left z J * tval θ (lift π (p ^ r)).left z J *
          (bval β (lift π ((π ≫ y) * p)).left z J)⁻¹ := by
  have := hA.comm
  obtain ⟨ν, hν, hs⟩ := H.sym
  obtain ⟨u, hu, hv⟩ := exists_conj hL hβ (translT A y) (m := translPt A θ.pt) (m' := translPt A y) (lift_snd _ _)
    (by
      rw [mulT, SymLiftOdd.lift_translPt, H.pt_eq, MonObj.comp_pow, ← mul_pow]; rfl) θ.isGen
  obtain ⟨ν', hν', hw⟩ := exists_conj hL hβ (negT A T) (m := snd T A ≫ (GrpObj.inv : A ⟶ A))
    (m' := snd T A ≫ (GrpObj.inv : A ⟶ A)) (lift_snd _ _)
    (by
      rw [mulT, lift_snd_assoc]
      exact (inv_pow (snd T A) r).symm) hν
  have hv' : ∀ (T' : Over S) (π : T' ⟶ T) (z : T'.left) (J), Good L z J → ∀ p : T' ⟶ A,
      tval (⟨y, u, hu⟩ : ThetaGrp A L a T) (lift π p).left z J =
        bval β (lift π p).left z J * tval θ (lift π (p ^ r)).left z J *
          (bval β (lift π ((π ≫ y) * p)).left z J)⁻¹ := fun T' π z J hJ p => by
    rw [← lift_mulT, ← lift_translT]; exact hv _ _ z J hJ
  have hw' : ∀ (T' : Over S) (π : T' ⟶ T) (z : T'.left) (J), Good L z J → ∀ p : T' ⟶ A,
      nval ν' (lift π p).left z J = bval β (lift π p).left z J * nval ν (lift π (p ^ r)).left z J *
          (bval β (lift π p⁻¹).left z J)⁻¹ := fun T' π z J hJ p => by
    rw [← lift_mulT, ← lift_negT]; exact hw _ _ z J hJ
  refine ⟨⟨y, u, hu⟩, symLift_of_tval hL rfl hν' (fun T' π z J hJ p => ?_) (fun T' π z J hJ p => ?_), hv'⟩
  · let B : ℕ → (T'.left.presheaf.stalk z)ˣ := fun j => (bval β (lift π ((π ≫ y) ^ j * p)).left z J)⁻¹
    have e : ∀ j ∈ Finset.range q', tval (⟨y, u, hu⟩ : ThetaGrp A L a T) (lift π ((π ≫ y) ^ j * p)).left z J =
        tval θ (lift π ((π ≫ y ^ r) ^ j * p ^ r)).left z J * (B (j + 1) / B j) := fun j _ => by
      rw [hv' _ _ z J hJ, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, SymLiftOdd.comp_pow' π y r, ← _root_.mul_assoc (π ≫ y),
        ← pow_succ', div_inv_eq_mul]
      exact (fun x t w : (T'.left.presheaf.stalk z)ˣ => (by ac_rfl : x * t * w = t * (w * x))) _ _ _
    rw [Finset.prod_congr rfl e, Finset.prod_mul_distrib, Finset.prod_range_div]
    have e₂ : B q' = B 0 := by
      simp only [B]
      rw [← MonObj.comp_pow, hy, MonObj.comp_one, pow_zero]
    rw [e₂, div_self', _root_.mul_one]
    obtain ⟨n, rfl⟩ := hq
    clear e e₂ hy
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Finset.prod_range_add, ih, _root_.one_mul]
      refine Eq.trans (Finset.prod_congr rfl fun j _ => ?_) (prod_tval H π hJ ((π ≫ y ^ r) ^ (q * n) * p ^ r))
      rw [pow_add, mul_comm (_ ^ (q * n)), _root_.mul_assoc]
  · have s := val_corr hJ hs (lift π (p ^ r)).left
    rw [GlobalLift.val_symGen _ _ _ hJ, val_one, lift_translT, lift_negT, H.pt_eq, GrpObj.comp_inv] at s
    rw [hv' _ _ z J hJ, hv' _ _ z J hJ, hw' _ _ z J hJ, hw' _ _ z J hJ, mul_inv_cancel_left, mul_pow, inv_pow, inv_pow,
      ← MonObj.comp_pow, mul_inv (π ≫ y)⁻¹, inv_inv]
    apply Additive.ofMul.injective
    replace s := congrArg Additive.ofMul s
    simp only [ofMul_mul, ofMul_inv, ofMul_one] at s ⊢
    linear_combination (norm := abel) s
end GlobalTheory.ThetaCoord
