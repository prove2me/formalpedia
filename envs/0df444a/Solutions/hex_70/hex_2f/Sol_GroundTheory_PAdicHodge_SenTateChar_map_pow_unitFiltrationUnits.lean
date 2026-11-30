-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.map_pow_unitFiltrationUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:51:16.954895+00:00
-- url     : https://prove2.me/submissions/87757691-02dd-42a7-b61c-c09c06682b89

import Mathlib
import Definitions.hex_0b.hex_99.Def_GroundTheory_LocalFields_PadicExp
import Definitions.hex_82.hex_f9.Def_GroundTheory_LocalFields_UnitsPowers
import Definitions.hex_71.hex_39.Def_GroundTheory_LocalFields_PrincipalUnitsModule
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_8c.hex_41.Def_GroundTheory_LocalFields_Examples
import Definitions.hex_03.hex_75.Def_GroundTheory_PAdicHodge_SenTateCharUnitPow
import Theorems.hex_96.hex_52.Thm_GroundTheory_PAdicHodge_SenTateChar_natCast_prime_mem_valBall
import Theorems.hex_e4.hex_dd.Thm_GroundTheory_PAdicHodge_SenTateChar_div_natCast_prime_mem_valBall
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_54.hex_36.Thm_GroundTheory_LocalField_coe_integerAlgEquivOfAlgEquiv_apply
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_ad.hex_df.Thm_GroundTheory_LocalField_expSeries_logSeries
import Theorems.hex_69.hex_d9.Thm_GroundTheory_LocalField_expSeries_sub_one_mem
import Theorems.hex_6e.hex_c4.Thm_GroundTheory_LocalField_herbrandPhiOrderIso_apply
import Theorems.hex_d7.hex_10.Thm_GroundTheory_LocalField_herbrandPhi_herbrandPsi
import Theorems.hex_a8.hex_04.Thm_GroundTheory_LocalField_herbrandPsi_herbrandPhi
import Theorems.hex_9c.hex_68.Thm_GroundTheory_LocalField_herbrandPsi_zero
import Theorems.hex_aa.hex_eb.Thm_GroundTheory_LocalField_logSeries_mem_valBall
import Theorems.hex_41.hex_1c.Thm_GroundTheory_LocalField_lowerIndex_inv
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_62.hex_66.Thm_GroundTheory_LocalField_mul_mem_valBall
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_40.hex_4f.Thm_GroundTheory_LocalField_ramificationQuotientToUnits_mk
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_bd.hex_6a.Thm_GroundTheory_LocalField_unitFiltrationUnits_antitone
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_54.hex_03.Thm_GroundTheory_LocalField_upperRamificationGroup_herbrandPhi
import Theorems.hex_d8.hex_72.Thm_GroundTheory_LocalField_upperRamificationGroup_zero
import Theorems.hex_7e.hex_26.Thm_GroundTheory_PAdicHodge_NormTower_N_one
import Theorems.hex_4e.hex_a8.Thm_GroundTheory_PAdicHodge_NormTower_N_zero
import Theorems.hex_8c.hex_ba.Thm_GroundTheory_PAdicHodge_nrm_eq_zero
import Theorems.hex_3e.hex_d6.Thm_GroundTheory_PAdicHodge_nrm_neg
import Theorems.hex_37.hex_38.Thm_GroundTheory_PAdicHodge_nrm_one
import Theorems.hex_7c.hex_36.Thm_GroundTheory_PAdicHodge_nrm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_integerAlgEquivOfAlgEquiv_apply
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.herbrandPhiOrderIso_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhi_herbrandPsi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_herbrandPhi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_zero
attribute [local simp] GroundTheory.LocalField.lowerIndex_inv
attribute [local simp] GroundTheory.LocalField.lowerIndex_one
attribute [local simp] GroundTheory.LocalField.lowerIndex_restrictScalars
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.ramificationQuotientToUnits_mk
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_herbrandPhi
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_zero
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_one
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_eq_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_neg
attribute [local simp] GroundTheory.PAdicHodge.nrm_one
attribute [local simp] GroundTheory.PAdicHodge.nrm_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.SenTateChar
open GroundTheory.LocalField ValuativeRel IsLocalRing
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP 𝓀[K] p] [CharZero K]
namespace GroundTheory.PAdicHodge.SenTateChar
theorem _root_.solution {n : ℕ}
    (hn : (absRamificationIndex K : ℤ) < (p - 1 : ℤ) * n) :
    (unitFiltrationUnits K n).map (powMonoidHom p) =
      unitFiltrationUnits K (n + absRamificationIndex K) := by
  set e := absRamificationIndex K
  have hn1 : 1 ≤ n := one_le_of_lt_sub_one_mul_nat p hn
  have hp1 : (1 : ℤ) ≤ (p - 1 : ℤ) := by have := hp.out.two_le; omega
  have hn' : (e : ℤ) < (p - 1 : ℤ) * ((n + e : ℕ) : ℤ) := by
    have : (p - 1 : ℤ) * n ≤ (p - 1 : ℤ) * ((n + e : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left (by push_cast; omega) (by omega)
    omega
  have hne : (n : ℤ) + e = ((n + e : ℕ) : ℤ) := by push_cast; ring

  have hlogpow : ∀ u : unitFiltrationUnits K n,
      logSeries (((u ^ p : unitFiltrationUnits K n) : Kˣ) - 1 : K) =
        p * logSeries ((((u : unitFiltrationUnits K n) : Kˣ) : K) - 1) := by
    intro u
    have h := map_nsmul (logValBallHom p n hn) p (Additive.ofMul u)
    have h' := congrArg Subtype.val h
    rw [← ofMul_pow] at h'
    rw [coe_logValBallHom] at h'
    simpa [coe_logValBallHom, nsmul_eq_mul] using h'
  apply le_antisymm
  · rintro _ ⟨u, hu, rfl⟩
    set U : unitFiltrationUnits K n := ⟨u, hu⟩
    have hU : ((U ^ p : unitFiltrationUnits K n) : Kˣ) = powMonoidHom p u := rfl

    have hlog : logSeries ((((U ^ p : unitFiltrationUnits K n) : Kˣ) : K) - 1) ∈
        valBall K ((n + e : ℕ) : ℤ) := by
      rw [hlogpow U, ← hne, add_comm]
      exact mul_mem_valBall (natCast_prime_mem_valBall p)
        (logSeries_mem_valBall p (sub_one_mem_valBall_of_mem hn1 U) hn)
    have hexp := expSeries_logSeries p hn (U ^ p)
    have hmem := expSeries_sub_one_mem p hlog hn'
    rw [hexp] at hmem
    rw [← hU]
    exact (mem_unitFiltrationUnits_iff_valBall (by omega)).2 hmem
  · intro w hw
    have hwn : w ∈ unitFiltrationUnits K n := unitFiltrationUnits_antitone (by omega) hw
    set W : unitFiltrationUnits K n := ⟨w, hwn⟩
    have hy : logSeries (((w : Kˣ) : K) - 1) ∈ valBall K (n + e) := by
      rw [hne]
      exact logSeries_mem_valBall p ((mem_unitFiltrationUnits_iff_valBall (by omega)).1 hw) hn'
    have hz : logSeries (((w : Kˣ) : K) - 1) / p ∈ valBall K n := div_natCast_prime_mem_valBall p hy
    set u := expUnit p n hn ⟨_, hz⟩
    refine ⟨(u : Kˣ), u.2, ?_⟩
    have hinj := logValBallHom_injective p n hn
    have key : logValBallHom p n hn (Additive.ofMul (u ^ p)) =
        logValBallHom p n hn (Additive.ofMul W) := by
      apply Subtype.ext
      rw [coe_logValBallHom, coe_logValBallHom]
      change logSeries (((u ^ p : unitFiltrationUnits K n) : Kˣ) - 1 : K) = _
      rw [hlogpow u]
      have hu := congrArg Subtype.val (logValBallHom_expUnit p n hn ⟨_, hz⟩)
      rw [coe_logValBallHom, toMul_ofMul] at hu
      have hu' : logSeries ((((u : unitFiltrationUnits K n) : Kˣ) : K) - 1) =
          logSeries (((w : Kˣ) : K) - 1) / p := hu
      rw [hu', toMul_ofMul]
      have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
      field_simp
      rfl
    have := congrArg (fun v => ((Additive.toMul v : unitFiltrationUnits K n) : Kˣ)) (hinj key)
    exact this
end GroundTheory.PAdicHodge.SenTateChar
