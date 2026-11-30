-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.finiteTestFun_mul_toIdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:07:40.202038+00:00
-- url     : https://prove2.me/submissions/db8ed6d3-005f-4f40-85f2-7af9bc68d8fd

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite
import Theorems.hex_48.hex_fc.Thm_GroundTheory_Global_HeckeCharacter_finiteTest_eq_zero_of_dvd
import Theorems.hex_76.hex_e3.Thm_GroundTheory_Global_HeckeCharacter_finiteTest_eq_one
import Theorems.hex_3b.hex_1e.Thm_GroundTheory_Global_HeckeCharacter_finiteTest_of_dvd
import Theorems.hex_f0.hex_1e.Thm_GroundTheory_Global_HeckeCharacter_hasFiniteMulSupport_finiteTest
import Theorems.hex_bb.hex_df.Thm_GroundTheory_Global_HeckeCharacter_finiteTestFun_eq_zero
import Theorems.hex_83.hex_32.Thm_GroundTheory_Global_HeckeCharacter_mem_conductorPrimes
import Theorems.hex_89.hex_1a.Thm_GroundTheory_Global_HeckeCharacter_finiteComponent_conductorPart
import Theorems.hex_ff.hex_4a.Thm_GroundTheory_Global_HeckeCharacter_toIdele_ofFinite_conductorPart
import Theorems.hex_b9.hex_3a.Thm_GroundTheory_Global_HeckeCharacter_ord_ofFinite
import Theorems.hex_55.hex_61.Thm_GroundTheory_Global_HeckeCharacter_valued_eq_exp_ord
import Theorems.hex_91.hex_8e.Thm_GroundTheory_Global_HeckeCharacter_isCoprime_of_count_eq_zero
import Theorems.hex_8f.hex_3b.Thm_GroundTheory_Global_HeckeCharacter_idealOfExponents_ne_bot
import Theorems.hex_01.hex_a9.Thm_GroundTheory_Global_HeckeCharacter_count_idealOfExponents
import Theorems.hex_76.hex_14.Thm_GroundTheory_Global_HeckeCharacter_coeff_of_mem
import Theorems.hex_01.hex_2c.Thm_GroundTheory_Global_HeckeCharacter_idealCharacter_apply
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_b3.hex_42.Thm_GroundTheory_Global_IdeleGroup_conductor_ne_bot
import Theorems.hex_2c.hex_27.Thm_GroundTheory_Global_IdeleGroup_toFinite_ofFinite
import Theorems.hex_be.hex_54.Thm_GroundTheory_Global_IdeleGroup_toInfinite_ofFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent
attribute [local simp] GroundTheory.Global.IdeleGroup.toFinite_ofFinite
attribute [local simp] GroundTheory.Global.IdeleGroup.toInfinite_ofFinite



set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology Filter
  MeasureTheory WithZero
open scoped NumberField.AdeleRing nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
open Classical
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution (b : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    χ.finiteTestFun b * (χ.toIdele (ofFinite b) : ℂ) =
      if ∀ v, 0 ≤ ord v (ofFinite b) then χ.coeff (idealOfExponents (ordFinsupp K (ofFinite b)))
      else 0 := by
  have hval := valued_eq_exp_ord b
  by_cases hpos : ∀ v, 0 ≤ ord v (ofFinite b)
  · rw [if_pos hpos]
    set n := ordFinsupp K (ofFinite b) with hn_def
    have hn : ∀ v, n v = ord v (ofFinite b) := fun v ↦ rfl
    have hn0 : ∀ v, 0 ≤ n v := fun v ↦ (hn v).symm ▸ hpos v
    by_cases hcop : ∀ v, v.asIdeal ∣ χ.conductor → ord v (ofFinite b) = 0
    ·
      have hI0 := idealOfExponents_ne_bot hn0
      have hIc : IsCoprime (idealOfExponents n) χ.conductor :=
        isCoprime_of_count_eq_zero χ.conductor_ne_bot hI0 fun v hv ↦ by
          rw [count_idealOfExponents hn0, hn, hcop v hv]
      set u := χ.conductorPart b
      set b' := b * u⁻¹
      have hcomp : ∀ v, finiteComponent v b' =
          if v.asIdeal ∣ χ.conductor then 1 else finiteComponent v b := by
        intro v
        rw [map_mul, map_inv, χ.finiteComponent_conductorPart]
        split_ifs
        · exact mul_inv_cancel _
        · rw [inv_one, mul_one]
      have hord : ∀ v, ord v (ofFinite b') = ord v (ofFinite b) := by
        intro v
        rw [ord_ofFinite, hcomp]
        split_ifs with hv
        · rw [Units.val_one, map_one, log_one, neg_zero, hcop v hv]
        · rfl
      have hfrac : toFractionalIdeal (ofFinite b') =
          idealUnit (idealOfExponents n) hI0 := by
        rw [toFractionalIdeal_eq_iff]
        intro v
        rw [hord, ← hn]
        exact (count_idealOfExponents hn0 v).symm
      have hmem : ofFinite b' ∈ primeToLevel χ.conductor := by
        refine mem_primeToLevel.2 ⟨toInfinite_ofFinite _, fun v hv ↦ ?_⟩
        rw [← finiteComponent_toFinite, toFinite_ofFinite, hcomp, if_pos hv]
        exact one_mem _
      have hchar : χ.coeff (idealOfExponents n) = χ.toIdele (ofFinite b') := by
        rw [χ.coeff_of_mem ⟨hI0, hIc⟩]
        exact congrArg (fun z : Circle ↦ (z : ℂ)) (χ.idealCharacter_apply hmem _ hfrac)
      have htest : χ.finiteTestFun b =
          ∏ v ∈ χ.conductorPrimes, ((χ.localComponent v (finiteComponent v b) : ℂ))⁻¹ := by
        rw [finiteTestFun, finprod_eq_prod_of_mulSupport_subset _ (s := χ.conductorPrimes)]
        · refine Finset.prod_congr rfl fun v hv ↦ ?_
          have hv' := χ.mem_conductorPrimes.1 hv
          have h1 : Valued.v (((finiteComponent v b : (v.adicCompletion K)ˣ)) :
              v.adicCompletion K) = 1 := by
            rw [coe_finiteComponent, hval, hcop v hv', neg_zero, exp_zero]
          rw [← χ.finiteTest_of_dvd hv' _ h1, coe_finiteComponent]
        · intro v hv
          by_contra hvD
          have hv' : ¬ v.asIdeal ∣ χ.conductor := fun h ↦ hvD (χ.mem_conductorPrimes.2 h)
          refine hv (χ.finiteTest_eq_one hv' ?_)
          rw [hval, ← exp_zero, exp_le_exp]
          linarith [hpos v]
      have hne : ∏ v ∈ χ.conductorPrimes, (χ.localComponent v (finiteComponent v b) : ℂ) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun v _ ↦ Circle.coe_ne_zero _
      have hsplit : (χ.toIdele (ofFinite b) : ℂ) = (χ.toIdele (ofFinite b') : ℂ) *
          ∏ v ∈ χ.conductorPrimes, (χ.localComponent v (finiteComponent v b) : ℂ) := by
        rw [← toIdele_ofFinite_conductorPart, ← Circle.coe_mul, ← map_mul, ← map_mul,
          inv_mul_cancel_right]
      rw [hsplit, htest, hchar, Finset.prod_inv_distrib]
      field_simp
    ·
      push Not at hcop
      obtain ⟨v, hv, hv0⟩ := hcop
      have hvpos : 0 < ord v (ofFinite b) := lt_of_le_of_ne (hpos v) (Ne.symm hv0)
      have h1 : χ.finiteTestFun b = 0 := by
        refine finprod_eq_zero _ v (χ.finiteTest_eq_zero_of_dvd hv ?_)
          (χ.hasFiniteMulSupport_finiteTest b)
        rw [hval, ← exp_zero]
        intro h
        exact hv0 (by have := exp_injective h; omega)
      have hdvd : v.asIdeal ∣ idealOfExponents n := by
        have hsupp : v ∈ n.support := Finsupp.mem_support_iff.2 (by rw [hn]; omega)
        refine (dvd_pow_self v.asIdeal ?_).trans
          (Finset.dvd_prod_of_mem (fun w ↦ w.asIdeal ^ (n w).toNat) hsupp)
        rw [hn]
        omega
      have h2 : χ.coeff (idealOfExponents n) = 0 :=
        χ.coeff_of_not fun h ↦ not_dvd_of_isCoprime h.2 hv hdvd
      rw [h1, zero_mul, h2]
  · rw [if_neg hpos]
    push Not at hpos
    obtain ⟨v, hv⟩ := hpos
    rw [χ.finiteTestFun_eq_zero (v := v) (by rw [hval, ← exp_zero, exp_lt_exp]; omega), zero_mul]
end GroundTheory.Global.HeckeCharacter
