-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.det_endTate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:18:45.784008+00:00
-- url     : https://prove2.me/submissions/07f53e86-a037-4778-804c-169908f5c0cc

import Mathlib
import Definitions.hex_83.hex_96.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualQuadratic
import Definitions.hex_a6.hex_7b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairingTate
import Definitions.hex_98.hex_0a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TateCharpoly
import Theorems.hex_c1.hex_a2.Thm_GroundTheory_Arith_Abelian_TateCharpoly_homDeg_nonneg
import Theorems.hex_1f.hex_3a.Thm_GroundTheory_Arith_Abelian_endTate_apply
import Theorems.hex_ff.hex_d0.Thm_GroundTheory_Arith_Abelian_weilPairing_homPt_homPt
import Theorems.hex_15.hex_c9.Thm_GroundTheory_Arith_Abelian_TateModule_basis_apply_one_ne_zero
import Theorems.hex_eb.hex_64.Thm_GroundTheory_Arith_Abelian_TateModule_pow_nsmul_add
import Theorems.hex_10.hex_4e.Thm_GroundTheory_Arith_Abelian_card_nsmul_pow_eq_zero
import Theorems.hex_fd.hex_81.Thm_GroundTheory_Arith_Abelian_exists_tateModule_apply_eq
import Theorems.hex_37.hex_20.Thm_GroundTheory_Arith_Abelian_nsmul_nsmul_eq_zero
import Theorems.hex_df.hex_7a.Thm_GroundTheory_Arith_Abelian_pairing_comb
import Theorems.hex_35.hex_d9.Thm_GroundTheory_Arith_Abelian_pairing_nsmul_left
import Theorems.hex_aa.hex_23.Thm_GroundTheory_Arith_Abelian_pairing_nsmul_right
import Theorems.hex_23.hex_52.Thm_GroundTheory_Arith_Abelian_tateModule_basis
import Theorems.hex_9c.hex_0c.Thm_GroundTheory_Arith_Abelian_weilPairing_self
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_8b.hex_33.Thm_P2M_GroundTheory_Arith_Abelian_eq_zero_of_forall_weilPairing_eq_one__09f9586de385
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve PadicInt
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F]
open TateCharpoly
variable {E : WeierstrassCurve F} [E.IsElliptic] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
variable {ℓ}
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (hℓF : (ℓ : F) ≠ 0) (a : isogEnd E) :
    LinearMap.det (endTate ℓ a) = ((homDeg a : ℤ) : ℤ_[ℓ]) := by
  classical
  have hkF : ∀ k : ℕ, ((ℓ ^ k : ℕ) : F) ≠ 0 := fun k => by push_cast; exact pow_ne_zero k hℓF
  obtain ⟨b⟩ := tateModule_basis E ℓ hℓF
  have hcard := card_nsmul_pow_eq_zero E ℓ hℓF
  set A := E.toAffine.Point
  set e : ℕ → A → A → F := fun k => weilPairing E (ℓ ^ k) with he
  have hl : ∀ k P Q R, ℓ ^ k • P = 0 → ℓ ^ k • Q = 0 → ℓ ^ k • R = 0 →
      e k (P + Q) R = e k P R * e k Q R :=
    fun k _ _ _ hP hQ hR => weilPairing_add_left (hkF k) hP hQ hR
  have hr : ∀ k P Q R, ℓ ^ k • P = 0 → ℓ ^ k • Q = 0 → ℓ ^ k • R = 0 →
      e k P (Q + R) = e k P Q * e k P R :=
    fun k _ _ _ hP hQ hR => weilPairing_add_right (hkF k) hP hQ hR
  have hself : ∀ k P, ℓ ^ k • P = 0 → e k P P = 1 := fun k _ hP => weilPairing_self (hkF k) hP
  have hpow : ∀ k P Q, ℓ ^ k • P = 0 → ℓ ^ k • Q = 0 → e k P Q ^ ℓ ^ k = 1 :=
    fun k _ _ hP hQ => weilPairing_pow_eq_one (hkF k) hP hQ
  have hnd : ∀ k P, ℓ ^ k • P = 0 → (∀ Q, ℓ ^ k • Q = 0 → e k P Q = 1) → P = 0 :=
    fun k _ hP h => eq_zero_of_forall_weilPairing_eq_one' (hkF k) hP h
  set m := (homDeg a).toNat with hmdef
  have hm : homDeg a = (m : ℤ) := (Int.toNat_of_nonneg (homDeg_nonneg a)).symm
  set M := LinearMap.toMatrix b b (endTate ℓ a) with hM
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]

  have hcomp : ∀ (x y : ℤ_[ℓ]) k, ((x • b 0 + y • b 1 : TateModule ℓ A) : ℕ → A) k =
      (toZModPow k x).val • ((b 0 : TateModule ℓ A) : ℕ → A) k +
        (toZModPow k y).val • ((b 1 : TateModule ℓ A) : ℕ → A) k := by
    intro x y k
    rw [AddSubgroup.coe_add, Pi.add_apply, TateModule.smul_apply, TateModule.smul_apply]

  have hcol : ∀ j, endTate ℓ a (b j) = M 0 j • b 0 + M 1 j • b 1 := by
    intro j
    conv_lhs => rw [← b.sum_repr (endTate ℓ a (b j))]
    rw [Fin.sum_univ_two, hM, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]

  have hgen : ∀ k R, ℓ ^ k • R = 0 → ∃ x y : ℤ_[ℓ],
      R = (toZModPow k x).val • ((b 0 : TateModule ℓ A) : ℕ → A) k +
        (toZModPow k y).val • ((b 1 : TateModule ℓ A) : ℕ → A) k := by
    intro k R hR
    obtain ⟨t, ht⟩ := exists_tateModule_apply_eq hcard k R hR
    refine ⟨b.repr t 0, b.repr t 1, ?_⟩
    rw [← ht, ← hcomp]
    conv_lhs => rw [← b.sum_repr t]
    rw [Fin.sum_univ_two]
  refine PadicInt.ext_of_toZModPow.mp fun k => ?_
  set P := ((b 0 : TateModule ℓ A) : ℕ → A) k with hPdef
  set Q := ((b 1 : TateModule ℓ A) : ℕ → A) k with hQdef
  have hP : ℓ ^ k • P = 0 := TateModule.pow_nsmul (b 0) k
  have hQ : ℓ ^ k • Q = 0 := TateModule.pow_nsmul (b 1) k
  have hN : ℓ ^ k ≠ 0 := pow_ne_zero k hℓ.out.ne_zero
  set ζ := e k P Q with hζ
  have hz : ζ ^ ℓ ^ k = 1 := hpow k P Q hP hQ

  have hφ : ∀ j, homPt a (((b j : TateModule ℓ A) : ℕ → A) k) =
      (toZModPow k (M 0 j)).val • P + (toZModPow k (M 1 j)).val • Q := by
    intro j
    rw [← endTate_apply ℓ a (b j) k, hcol j, hcomp]
  have hφP := hφ 0
  have hφQ := hφ 1
  have hdeg : e k (homPt a P) (homPt a Q) = ζ ^ m :=
    weilPairing_homPt_homPt (hkF k) a hP hQ
  have hcomb := pairing_comb (ℓ ^ k) (e k) (hl k) (hr k) (hpow k) (hself k) hN hP hQ
    (toZModPow k (M 0 0)).val (toZModPow k (M 1 0)).val (toZModPow k (M 0 1)).val
    (toZModPow k (M 1 1)).val
  rw [← hφP, ← hφQ, hdeg, ← pow_add] at hcomb

  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨ℓ ^ k, Nat.pos_of_ne_zero hN, hz⟩
  have hord : orderOf ζ = ℓ ^ k := by
    cases k with
    | zero => simpa using hz
    | succ n =>
      refine orderOf_eq_prime_pow ?_ hz
      intro hn
      have hX : ℓ ^ (n + 1) • (ℓ ^ n • P) = 0 := nsmul_nsmul_eq_zero _ hP _
      have hXP : e (n + 1) (ℓ ^ n • P) P = 1 := by
        rw [pairing_nsmul_left _ (e (n + 1)) (hl _) (hpow _) hN hP hP, hself _ P hP, one_pow]
      have hXQ : e (n + 1) (ℓ ^ n • P) Q = 1 := by
        rw [pairing_nsmul_left _ (e (n + 1)) (hl _) (hpow _) hN hP hQ]
        exact hn
      have h0 : ℓ ^ n • P = 0 := by
        refine hnd (n + 1) _ hX fun R hR => ?_
        obtain ⟨x, y, rfl⟩ := hgen (n + 1) R hR
        rw [hr _ _ _ _ hX (nsmul_nsmul_eq_zero _ hP _) (nsmul_nsmul_eq_zero _ hQ _),
          pairing_nsmul_right _ (e (n + 1)) (hr _) (hpow _) hN hX hP,
          pairing_nsmul_right _ (e (n + 1)) (hr _) (hpow _) hN hX hQ, hXP, hXQ, one_pow,
          one_pow, one_mul]
      have h1 : ((b 0 : TateModule ℓ A) : ℕ → A) 1 = 0 := by
        rw [← TateModule.pow_nsmul_add (b 0) 1 n, add_comm]
        exact h0
      exact TateModule.basis_apply_one_ne_zero b 0 h1
  have hmod := (hfin.pow_eq_pow_iff_modEq).mp hcomb
  rw [hord] at hmod
  have hz' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  push_cast [ZMod.natCast_zmod_val] at hz'
  rw [map_sub, map_mul, map_mul, hm, Int.cast_natCast, map_natCast]
  linear_combination -hz'
end GroundTheory.Arith.Abelian
