-- Prove2me | solution 1 for UpperTheory.exists_pow_locK_mul_inf_eq_one_of_levelLe_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:21:32.5636+00:00
-- url     : https://prove2.me/submissions/17edd29d-9100-4a0f-990d-0b0949b594b7

import Mathlib
import Definitions.hex_d3.hex_84.Def_Formalism_LocalToGlobal_UnitaryNorms_CharProd
import Definitions.hex_2b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPowLocKMulInf
import Definitions.hex_3a.hex_5a.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsPowLocKMulInfEqOneOfLevelLeTwo
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_20.hex_15.Thm_Formalism_L2_Host_HChar_productRule
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_23.Thm_GlobalTheory_CharVal_intAt_iff
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_b2.hex_dc.Thm_GlobalTheory_TamePow_exists_gen
import Theorems.hex_ff.hex_8c.Thm_PI_HeckeProdW_productRule
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open NumberField IsDedekindDomain
section
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.CharVal GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation Formalism.L2.Host
variable {L : Type} [Field L] [NumberField L]
private theorem locK_eq_one_of_two (χ : HChar L) {v : HeightOneSpectrum (𝓞 L)} (h : χ.LevelLe v 2) (y : Lˣ)
    (h2 : v.valuation L (y : L) = 1) (h1 : v.valuation L ((y : L) - 1) ≤ WithZero.exp (-2 : ℤ)) :
    χ.locK v y = 1 := by
  have hval : ∀ k : L, Valued.v (algebraMap L (v.adicCompletion L) k) = v.valuation L k := fun k =>
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v k
  refine h (atFin v y) ((hval _).trans h2) ?_
  have : ((atFin v y : (v.adicCompletion L)ˣ) : v.adicCompletion L) - 1 =
      algebraMap L (v.adicCompletion L) ((y : L) - 1) := by
    rw [map_sub, map_one]; rfl
  rw [this, hval]
  simpa using h1
private theorem exists_pow_sub_one_mem_two (v : HeightOneSpectrum (𝓞 L)) :
    ∃ m : ℕ, 0 < m ∧ ∀ r : 𝓞 L, r ∉ v.asIdeal → r ^ m - 1 ∈ v.asIdeal ^ 2 := by
  have hfin : Finite (𝓞 L ⧸ v.asIdeal ^ 2) := Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero 2 v.ne_bot)
  have hmax := v.isMaximal
  refine ⟨Nat.card (𝓞 L ⧸ v.asIdeal ^ 2)ˣ, Nat.card_pos, fun r hr => ?_⟩
  have h0 : IsUnit (Ideal.Quotient.mk (v.asIdeal ^ 2) r) := by
    obtain ⟨y, i, hi, e⟩ := hmax.exists_inv hr
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk (v.asIdeal ^ 2) (y * (1 + i))) ?_
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (v.asIdeal ^ 2)), Ideal.Quotient.eq]
    have : r * (y * (1 + i)) - 1 = -(i ^ 2) := by
      linear_combination (1 + i) * e
    rw [this]
    exact neg_mem (Ideal.pow_mem_pow hi 2)
  have h1 := congrArg Units.val (pow_card_eq_one' (x := h0.unit))
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, sub_eq_zero]
  rwa [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at h1
private theorem exists_pow_locK_two (χ : HChar L) {v : HeightOneSpectrum (𝓞 L)} (h : χ.LevelLe v 2) :
    ∃ m : ℕ, 0 < m ∧ ∀ u : Lˣ, v.valuation L (u : L) = 1 → χ.locK v u ^ m = 1 := by
  obtain ⟨m, hm, hpow⟩ := exists_pow_sub_one_mem_two v
  refine ⟨m, hm, fun u hu => ?_⟩
  obtain ⟨r, s, hs, hsr⟩ := (intAt_iff (P := v) (u : L)).2 hu.le
  have hsv : v.valuation L (algebraMap (𝓞 L) L s) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff.2 hs]
  have hr : r ∉ v.asIdeal := by
    rw [← HeightOneSpectrum.intValuation_eq_one_iff, ← HeightOneSpectrum.valuation_of_algebraMap (K := L)]
    show v.valuation L (algebraMap (𝓞 L) L r) = 1
    rw [← hsr, map_mul, hsv, hu, one_mul]
  have hs0 : algebraMap (𝓞 L) L s ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hsv
    exact zero_ne_one hsv
  have hle : ∀ t : 𝓞 L, t ∉ v.asIdeal →
      v.valuation L (algebraMap (𝓞 L) L (t ^ m - 1)) ≤ WithZero.exp (-2 : ℤ) := by
    intro t ht
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    have h2 := (HeightOneSpectrum.intValuation_le_pow_iff_mem v _ 2).2 (hpow t ht)
    simpa using h2
  rw [← map_pow]
  apply locK_eq_one_of_two χ h
  · rw [Units.val_pow_eq_pow_val, map_pow, hu, one_pow]
  · have hu' : ((u ^ m : Lˣ) : L) - 1 = (algebraMap (𝓞 L) L (r ^ m - 1) -
        algebraMap (𝓞 L) L (s ^ m - 1)) / (algebraMap (𝓞 L) L s) ^ m := by
      simp only [map_sub, map_pow, map_one, Units.val_pow_eq_pow_val]
      rw [eq_div_iff (pow_ne_zero _ hs0), ← hsr]
      ring
    rw [hu', map_div₀, map_pow, hsv, one_pow, div_one]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (hle r hr) (hle s hs))
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.L2.Host
namespace UpperTheory
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] (χ : Formalism.L2.Host.HChar E) (S : Finset (HeightOneSpectrum (𝓞 E))), (∀ v, v ∉ S → χ.UnrAt v) → (∀ v, χ.LevelLe v 2) → ∀ (P : HeightOneSpectrum (𝓞 E)) (k : Eˣ), ∃ (M : ℕ) (z : Eˣ), 0 < M ∧ P.valuation E (z : E) = P.valuation E (k : E) ^ M ∧ (∀ Q : HeightOneSpectrum (𝓞 E), Q ≠ P → Q.valuation E (z : E) = 1) ∧ χ.locK P k ^ M * χ.inf z = 1 := by
  intro E _ _ χ S hS hlev P k
  classical
  obtain ⟨h, a, hh, haP, haQ⟩ := GlobalTheory.TamePow.exists_gen P
  obtain ⟨c, hc⟩ : ∃ c : ℤ, P.valuation E (k : E) = WithZero.exp c :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 k.ne_zero)).symm⟩
  choose mf hmf hmu using fun v => exists_pow_locK_two χ (hlev v)
  have hPS : P ∈ S ∪ {P} := by simp
  obtain ⟨N, hN⟩ : ∃ N, N = ∏ v ∈ (S ∪ {P}).erase P, mf v := ⟨_, rfl⟩
  have hNpos : 0 < N := by
    rw [hN]
    exact Finset.prod_pos (fun v _ => hmf v)
  have hrule := Formalism.L2.Host.HChar.productRule χ (S ∪ {P})
    (fun v hv => hS v (fun h' => hv (Finset.mem_union_left _ h'))) a
  have hfin : ∏ᶠ (v) (_ : v ∉ S ∪ {P}), χ.val v ^ ordF v a = 1 := by
    apply finprod_eq_one_of_forall_eq_one
    intro v
    rw [finprod_eq_if]
    split_ifs with hv
    · rfl
    · have hvP : v ≠ P := fun e => hv (by simp [e])
      have h0 : ordF v a = 0 := by
        simp [Formalism.L2.Host.ordF, haQ v hvP]
      rw [h0, zpow_zero]
  rw [hfin, mul_one, ← Finset.mul_prod_erase (S ∪ {P}) (fun v => χ.locK v a) hPS, ← mul_assoc] at hrule
  have hrest : (∏ v ∈ (S ∪ {P}).erase P, χ.locK v a) ^ N = 1 := by
    rw [← Finset.prod_pow]
    apply Finset.prod_eq_one
    intro v hv
    obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem mf hv
    rw [hN, hd, pow_mul, hmu v a (haQ v (Finset.ne_of_mem_erase hv)), one_pow]
  have hA : (χ.inf a * χ.locK P a) ^ N = 1 := by
    have hp := congrArg (fun z => z ^ N) hrule
    rw [mul_pow, hrest, mul_one, one_pow] at hp
    exact hp
  have hw : P.valuation E ((k ^ h * a ^ c : Eˣ) : E) = 1 := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val, map_mul, map_pow,
      map_zpow₀, hc, haP, ← WithZero.exp_nsmul, ← WithZero.exp_zsmul, ← WithZero.exp_add,
      WithZero.exp_eq_one]
    simp only [nsmul_eq_mul, smul_eq_mul]
    ring
  have hwm := hmu P _ hw
  rw [map_mul, map_pow, map_zpow] at hwm
  have htpos : 0 < mf P * N := Nat.mul_pos (hmf P) hNpos
  refine ⟨h * (mf P * N), a ^ (-(c * ((mf P * N : ℕ) : ℤ))), Nat.mul_pos hh htpos, ?_, ?_, ?_⟩
  · rw [Units.val_zpow_eq_zpow_val, map_zpow₀, haP, hc, ← WithZero.exp_zsmul, ← WithZero.exp_nsmul,
      WithZero.exp_inj]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  · intro Q hQ
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, haQ Q hQ, one_zpow]
  · rw [map_zpow]
    have e1 : χ.locK P k ^ (((h * (mf P * N) : ℕ)) : ℤ) * χ.locK P a ^ (c * ((mf P * N : ℕ) : ℤ)) = 1 := by
      have hp := congrArg (fun z => z ^ N) hwm
      simp only [one_pow] at hp
      rw [← hp, ← pow_mul, ← zpow_natCast, mul_zpow, ← zpow_natCast (χ.locK P k) h, ← zpow_mul,
        ← zpow_mul]
      congr 2 <;> push_cast <;> ring
    have e2 : χ.inf a ^ (c * ((mf P * N : ℕ) : ℤ)) * χ.locK P a ^ (c * ((mf P * N : ℕ) : ℤ)) = 1 := by
      rw [← mul_zpow, show c * ((mf P * N : ℕ) : ℤ) = (N : ℤ) * (c * mf P) by push_cast; ring,
        zpow_mul, zpow_natCast, hA, one_zpow]
    rw [← zpow_natCast, eq_inv_of_mul_eq_one_left e1, zpow_neg, eq_inv_of_mul_eq_one_left e2,
      inv_inv, inv_mul_cancel]
end UpperTheory
