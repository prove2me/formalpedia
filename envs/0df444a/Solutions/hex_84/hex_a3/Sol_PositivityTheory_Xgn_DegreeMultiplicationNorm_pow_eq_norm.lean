-- Prove2me | solution 1 for PositivityTheory.Xgn.DegreeMultiplicationNorm.pow_eq_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:41:26.444939+00:00
-- url     : https://prove2.me/submissions/b81f20f3-de50-41e2-a775-664069e7db62

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_a1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsAbelianVariety
import Definitions.hex_98.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankSecPullSandwich
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_5e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHighTwistSectionNeZeroStatement
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_95.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPositiveDefiniteQuadraticFormEndomorphisms
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_e0.hex_d2.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_DegreeMultiplicationNorm
import Theorems.hex_75.hex_71.Thm_PositivityTheory_Xgn_DegreeMultiplicationNorm_le_of_pow_le
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_b3.hex_c4.Thm_GlobalTheory_DegreeGrowth_upper
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_aa.hex_27.Thm_GlobalTheory_Descent_linearIndependent_iff
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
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
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.DegreeMultiplicationNorm
open NumberField
namespace PositivityTheory.Xgn.DegreeMultiplicationNorm
theorem _root_.solution {E : Type} [Field E] [NumberField E] (deg : 𝓞 E → ℕ) (e C : ℕ)
    (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → deg (a * b) = deg a * deg b) (hpos : ∀ a, a ≠ 0 → 1 ≤ deg a)
    (hnat : ∀ n : ℕ, n ≠ 0 → deg n = n ^ e)
    (hb : ∀ (T : ℕ) (c : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → ℤ), (∀ i, (c i).natAbs ≤ T) →
      ∑ i, c i • RingOfIntegers.basis E i ≠ 0 → deg (∑ i, c i • RingOfIntegers.basis E i) ≤ C * T ^ e)
    (a : 𝓞 E) (ha : a ≠ 0) : deg a ^ Module.finrank ℚ E = (Algebra.norm ℤ a).natAbs ^ e := by
  classical
  set m := Module.finrank ℚ E with hm
  have hm0 : m ≠ 0 := Module.finrank_pos.ne'
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) = m := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank]
  have hN : ∀ a : 𝓞 E, a ≠ 0 → (Algebra.norm ℤ a).natAbs ≠ 0 := fun a ha =>
    Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 ha)
  have hpow : ∀ a : 𝓞 E, a ≠ 0 → ∀ k, deg (a ^ k) = deg a ^ k := fun a ha k => by
    induction k with
    | zero => simpa using hnat 1 one_ne_zero
    | succ k ih => rw [pow_succ, hmul _ _ (pow_ne_zero _ ha) ha, ih, pow_succ]
  have upper : ∀ a : 𝓞 E, a ≠ 0 → deg a ^ m ≤ (Algebra.norm ℤ a).natAbs ^ e := by
    intro a ha
    refine le_of_pow_le (K := C ^ m) (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (hN a ha))) fun k => ?_
    set N := (Algebra.norm ℤ a).natAbs ^ k with hNk
    have hex : ∃ T : ℕ, N < (T + 1) ^ m := ⟨N, (Nat.lt_succ_self N).trans_le (Nat.le_self_pow hm0 _)⟩
    obtain ⟨T, hT, hT'⟩ : ∃ T : ℕ, N < (T + 1) ^ m ∧ T ^ m ≤ N := by
      refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
      rcases h : Nat.find hex with _ | T
      · rw [zero_pow hm0]; exact Nat.zero_le _
      · exact not_lt.1 (Nat.find_min hex (by omega : T < Nat.find hex))
    let I : Ideal (𝓞 E) := Ideal.span {a ^ k}
    have hI : Nat.card (𝓞 E ⧸ I) = N := by
      rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton, map_pow, Int.natAbs_pow]
    haveI : Finite (𝓞 E ⧸ I) := Nat.finite_of_card_ne_zero (hI ▸ pow_ne_zero _ (hN a ha))
    haveI := Fintype.ofFinite (𝓞 E ⧸ I)
    obtain ⟨u, v, huv, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun u : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → Fin (T + 1) =>
        Ideal.Quotient.mk I (∑ i, ((u i : ℕ) : ℤ) • RingOfIntegers.basis E i)) (by
        rw [← Nat.card_eq_fintype_card, hI, Fintype.card_fun, hcard, Fintype.card_fin]; exact hT)
    have hmem := Ideal.Quotient.eq.1 he
    simp only [← Finset.sum_sub_distrib, ← sub_smul] at hmem
    have hx : ∑ i, (((u i : ℕ) : ℤ) - ((v i : ℕ) : ℤ)) • RingOfIntegers.basis E i ≠ 0 := fun h0 => huv (by
      funext i
      have := Fintype.linearIndependent_iff.1 (RingOfIntegers.basis E).linearIndependent _ h0 i
      exact Fin.ext (by omega))
    have hle := hb T _ (fun i => by have := (u i).2; have := (v i).2; omega) hx
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hmem
    have hy0 : y ≠ 0 := by rintro rfl; exact hx (by rw [← hy, zero_mul])
    rw [← hy, hmul _ _ hy0 (pow_ne_zero _ ha), hpow a ha] at hle
    have h2 : deg a ^ k ≤ C * T ^ e := (Nat.le_mul_of_pos_left _ (hpos y hy0)).trans hle
    calc (deg a ^ m) ^ k = (deg a ^ k) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (C * T ^ e) ^ m := Nat.pow_le_pow_left h2 _
      _ = C ^ m * (T ^ m) ^ e := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm e]
      _ ≤ C ^ m * N ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT' _)
      _ = _ := by rw [hNk, ← pow_mul, ← pow_mul, mul_comm k]
  obtain ⟨b, hb'⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {a}))
  rw [Ideal.absNorm_span_singleton] at hb'
  set N := (Algebra.norm ℤ a).natAbs with hNa
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hb'
    exact hN a ha (Nat.cast_eq_zero.1 hb'.symm)
  have e1 : deg b * deg a = N ^ e := by rw [← hmul _ _ hb0 ha, hb', hnat _ (hN a ha)]
  have e2 : (Algebra.norm ℤ b).natAbs * N = N ^ m := by
    rw [hNa, ← Int.natAbs_mul, ← map_mul, hb', ← hNa, ← map_natCast (algebraMap ℤ (𝓞 E)),
      Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]
  have e3 : deg b ^ m * deg a ^ m = (Algebra.norm ℤ b).natAbs ^ e * N ^ e := by
    rw [← mul_pow, ← mul_pow, e1, e2, ← pow_mul, ← pow_mul, mul_comm]
  refine le_antisymm (upper a ha) (Nat.le_of_mul_le_mul_left ?_
    (Nat.pos_of_ne_zero (pow_ne_zero e (hN b hb0))))
  rw [← e3]
  exact Nat.mul_le_mul_right _ (upper b hb0)
end PositivityTheory.Xgn.DegreeMultiplicationNorm
