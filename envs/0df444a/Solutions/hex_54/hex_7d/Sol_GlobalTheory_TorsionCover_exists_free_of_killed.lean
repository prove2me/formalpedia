-- Prove2me | solution 1 for GlobalTheory.TorsionCover.exists_free_of_killed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:23.89528+00:00
-- url     : https://prove2.me/submissions/d04acfb3-7e32-41f1-aefa-10554d6e4a6b

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_83.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsUnconditional
import Definitions.hex_bb.hex_66.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsFiniteEtaleCoverConstantTorsion
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.TorsionCover
namespace GlobalTheory.TorsionCover
theorem _root_.solution {H : Type} [CommGroup H] {n r : ℕ} (hn : n ≠ 0) (hk : ∀ x : H, x ^ n = 1)
    (hc : ∀ d, d ∣ n → Nat.card {x : H // x ^ d = 1} = d ^ r) :
    ∀ s, s ≤ r → ∃ v : Fin s → H, ∀ c : Fin s → ℤ, ∏ i, v i ^ c i = 1 → ∀ i, (n : ℤ) ∣ c i := by
  have hH : Nat.card H = n ^ r := by
    rw [← hc n dvd_rfl]
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv hk)).symm
  have hfin : Finite H := Nat.finite_of_card_ne_zero (by rw [hH]; exact pow_ne_zero _ hn)
  intro s
  induction s with
  | zero => exact fun _ => ⟨Fin.elim0, fun _ _ i => i.elim0⟩
  | succ s ih =>
    intro hs
    obtain ⟨v, hv⟩ := ih (by omega)
    let ψ : Multiplicative (Fin s → ℤ) →* H := MonoidHom.mk' (fun c => ∏ i, v i ^ c.toAdd i) fun a b => by
      simp only [toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
    let T := ψ.range
    obtain ⟨q, hq⟩ : Monoid.exponent (H ⧸ T) ∣ n := Monoid.exponent_dvd_of_forall_pow_eq_one fun y => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      rw [← QuotientGroup.mk_pow, hk, QuotientGroup.mk_one]
    set m := Monoid.exponent (H ⧸ T) with hm
    have hm0 : m ≠ 0 := fun e => hn (by rw [hq, e, zero_mul])
    have hq0 : q ≠ 0 := fun e => hn (by rw [hq, e, mul_zero])
    have hq1 : q = 1 := by
      let φ : H →* H := powMonoidHom m
      have h1 : Nat.card φ.ker = m ^ r := hc m ⟨q, hq⟩
      have h2 : Nat.card φ.range = q ^ r := by
        have := Subgroup.card_mul_index φ.ker
        rw [Subgroup.index_ker, h1, hH, hq, mul_pow] at this
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (pow_ne_zero _ hm0)) this
      have : NeZero q := ⟨hq0⟩
      let F : (Fin s → ZMod q) → φ.range := fun d => ⟨φ (∏ i, v i ^ (d i).val), _, rfl⟩
      have hF : Function.Surjective F := by
        rintro ⟨_, x, rfl⟩
        have hx : φ x ∈ T := by
          rw [← QuotientGroup.eq_one_iff]
          exact (QuotientGroup.mk_pow T x m).trans (Monoid.pow_exponent_eq_one _)
        obtain ⟨c, hc⟩ := hx
        have hc' : ∏ i, v i ^ c.toAdd i = x ^ m := hc
        have h3 : ∀ i, (m : ℤ) ∣ c.toAdd i := fun i => by
          have := hv (fun i => c.toAdd i * q) (by
            simp only [zpow_mul, zpow_natCast]
            rw [Finset.prod_pow, hc', ← pow_mul, ← hq, hk]) i
          rw [hq, Nat.cast_mul] at this
          exact Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast hq0) this
        choose e he using h3
        refine ⟨fun i => (e i : ZMod q), Subtype.ext ?_⟩
        show (∏ i, v i ^ ((e i : ZMod q)).val) ^ m = x ^ m
        rw [← hc', ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [he, zpow_mul, zpow_natCast, ← pow_mul, mul_comm, pow_mul, ← zpow_natCast,
          ZMod.val_intCast, ← zpow_eq_zpow_emod' _ (by rw [← pow_mul, ← hq, hk])]
      have h4 := Nat.card_le_card_of_surjective F hF
      rw [h2, Nat.card_fun, Nat.card_zmod, Nat.card_fin] at h4
      by_contra h5
      exact absurd h4 (not_le.2 (Nat.pow_lt_pow_right (by omega) (by omega)))
    rw [hq1, _root_.mul_one] at hq
    obtain ⟨y, hy⟩ := Monoid.exists_orderOf_eq_exponent (G := H ⧸ T) Monoid.ExponentExists.of_finite
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    refine ⟨Fin.cons x v, fun c h => ?_⟩
    rw [Fin.prod_univ_succ] at h
    simp only [Fin.cons_zero, Fin.cons_succ] at h
    have h0 : (n : ℤ) ∣ c 0 := by
      rw [hq, hm, ← hy, orderOf_dvd_iff_zpow_eq_one, ← QuotientGroup.mk_zpow, QuotientGroup.eq_one_iff,
        eq_inv_of_mul_eq_one_left h]
      exact T.inv_mem ⟨Multiplicative.ofAdd fun i => c i.succ, rfl⟩
    have h1 : x ^ c 0 = 1 := by
      obtain ⟨e, he⟩ := h0
      rw [he, zpow_mul, zpow_natCast, hk, one_zpow]
    rw [h1, _root_.one_mul] at h
    exact Fin.cases h0 (hv _ h)
end GlobalTheory.TorsionCover
