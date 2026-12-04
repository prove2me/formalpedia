-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.finiteFourier_finiteTestFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:53:11.970153+00:00
-- url     : https://prove2.me/submissions/f98f4d2a-7aa6-4d5c-9683-82a63f853810

import Mathlib
import Definitions.hex_d8.hex_ae.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInverse
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
import Theorems.hex_20.hex_e5.Thm_GroundTheory_Global_le_exp_neg_one_of_lt_one
import Theorems.hex_7d.hex_82.Thm_GroundTheory_Global_HeckeCharacter_condExp_eq_zero
import Theorems.hex_6d.hex_67.Thm_GroundTheory_Global_HeckeCharacter_finiteFourier_add
import Theorems.hex_1a.hex_46.Thm_GroundTheory_Global_HeckeCharacter_finiteFourier_eq_zero_of_not_le
import Theorems.hex_45.hex_d4.Thm_GroundTheory_Global_HeckeCharacter_finiteFourier_units_mul
import Theorems.hex_e4.hex_1b.Thm_GroundTheory_Global_HeckeCharacter_finiteFourier_eq_zero_of_le
import Theorems.hex_99.hex_5d.Thm_GroundTheory_Global_HeckeCharacter_coe_unitOrOne
import Theorems.hex_1a.hex_a8.Thm_GroundTheory_Global_HeckeCharacter_finiteTestFun_eq_zero_of_dvd
import Theorems.hex_1c.hex_ad.Thm_GroundTheory_Global_HeckeCharacter_conductor_inv
import Theorems.hex_bb.hex_df.Thm_GroundTheory_Global_HeckeCharacter_finiteTestFun_eq_zero
import Theorems.hex_76.hex_e3.Thm_GroundTheory_Global_HeckeCharacter_finiteTest_eq_one
import Theorems.hex_3b.hex_1e.Thm_GroundTheory_Global_HeckeCharacter_finiteTest_of_dvd
import Theorems.hex_5e.hex_07.Thm_GroundTheory_Global_HeckeCharacter_localComponent_inv
import Theorems.hex_83.hex_32.Thm_GroundTheory_Global_HeckeCharacter_mem_conductorPrimes
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_0a.hex_c8.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle_of_ne
import Theorems.hex_f8.hex_38.Thm_GroundTheory_Global_finiteFourier_add
import Theorems.hex_bc.hex_9c.Thm_GroundTheory_Global_units_mul_inv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle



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
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution (δ : (FiniteAdeleRing (𝓞 K) K)ˣ)
    (hδ : ∀ v, Valued.v ((δ : FiniteAdeleRing (𝓞 K) K) v) = exp (-(χ.condExp v + differentExp v)))
    (y : FiniteAdeleRing (𝓞 K) K) :
    finiteFourier K χ.finiteTestFun y =
      finiteFourier K χ.finiteTestFun ((δ⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) *
        (χ⁻¹).finiteTestFun ((δ : FiniteAdeleRing (𝓞 K) K) * y) := by
  classical
  set z := (δ : FiniteAdeleRing (𝓞 K) K) * y with hz_def
  have hz : ∀ v, Valued.v (z v) = exp (-(χ.condExp v + differentExp v)) * Valued.v (y v) :=
    fun v ↦ by
      change Valued.v ((δ : FiniteAdeleRing (𝓞 K) K) v * y v) = _
      rw [map_mul, hδ]
  have hyz : ∀ v, Valued.v (y v) = exp (χ.condExp v + differentExp v) * Valued.v (z v) := fun v ↦ by
    rw [hz, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have hcond : (χ⁻¹).conductor = χ.conductor := χ.conductor_inv
  by_cases ha : ∃ v, 1 < Valued.v (z v)
  ·
    obtain ⟨v, hv⟩ := ha
    rw [(χ⁻¹).finiteTestFun_eq_zero hv, mul_zero]
    refine χ.finiteFourier_eq_zero_of_not_le (v := v) fun hle ↦ ?_
    have h1 : Valued.v (z v) ≤ 1 := by
      rw [hz]
      calc exp (-(χ.condExp v + differentExp v)) * Valued.v (y v)
          ≤ exp (-(χ.condExp v + differentExp v)) * exp (χ.condExp v + differentExp v) :=
            mul_le_mul' le_rfl hle
        _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    exact absurd h1 (not_le.2 hv)
  push Not at ha
  by_cases hb : ∃ v, v.asIdeal ∣ χ.conductor ∧ Valued.v (z v) ≠ 1
  ·
    obtain ⟨v, hv, hzv⟩ := hb
    rw [(χ⁻¹).finiteTestFun_eq_zero_of_dvd (by rw [hcond]; exact hv) hzv, mul_zero]
    refine χ.finiteFourier_eq_zero_of_le hv ?_
    rw [hyz]
    calc exp (χ.condExp v + differentExp v) * Valued.v (z v)
        ≤ exp (χ.condExp v + differentExp v) * exp (-1) :=
          mul_le_mul' le_rfl (le_exp_neg_one_of_lt_one (lt_of_le_of_ne (ha v) hzv))
      _ = exp (χ.condExp v + differentExp v - 1) := by rw [← exp_add]; rfl
  push Not at hb

  set D := χ.conductorPrimes
  set u : (FiniteAdeleRing (𝓞 K) K)ˣ := ∏ v ∈ D, finiteUnitsSingle v (unitOrOne (z v)) with hu_def
  have hz0 : ∀ v ∈ D, z v ≠ 0 := fun v hv h0 ↦ by
    have := hb v (χ.mem_conductorPrimes.1 hv)
    rw [h0, map_zero] at this
    exact zero_ne_one this
  have hcomp : ∀ w, finiteComponent w u = if w ∈ D then unitOrOne (z w) else 1 := by
    intro w
    rw [hu_def, map_prod]
    split_ifs with hw
    · rw [Finset.prod_eq_single w (fun x _ hxw ↦ finiteComponent_finiteUnitsSingle_of_ne
        (Ne.symm hxw) _) (fun h ↦ absurd hw h), finiteComponent_finiteUnitsSingle]
    · refine Finset.prod_eq_one fun x hx ↦ finiteComponent_finiteUnitsSingle_of_ne ?_ _
      rintro rfl
      exact hw hx
  have hcoe : ∀ w, ((u : FiniteAdeleRing (𝓞 K) K) w) = if w ∈ D then z w else 1 := by
    intro w
    rw [← coe_finiteComponent, hcomp]
    split_ifs with hw
    · exact coe_unitOrOne (hz0 w hw)
    · rfl
  have hu : ∀ w, Valued.v ((u : FiniteAdeleRing (𝓞 K) K) w) = 1 := by
    intro w
    rw [hcoe]
    split_ifs with hw
    · exact hb w (χ.mem_conductorPrimes.1 hw)
    · exact map_one _

  set h : FiniteAdeleRing (𝓞 K) K :=
    ((δ⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) *
      ((u : FiniteAdeleRing (𝓞 K) K) - z) with hh_def
  have hyh : y + h = ((δ⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) *
      (u : FiniteAdeleRing (𝓞 K) K) := by
    rw [hh_def, mul_sub, hz_def, Units.inv_mul_cancel_left]
    ring
  have hδinv : ∀ w, Valued.v (((δ⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) w) =
      exp (χ.condExp w + differentExp w) := fun w ↦ by
    have := congrArg Valued.v (units_mul_inv_apply δ w)
    rw [map_mul, hδ, map_one] at this
    calc _ = exp (χ.condExp w + differentExp w) *
          (exp (-(χ.condExp w + differentExp w)) *
            Valued.v (((δ⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) w)) := by
          rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
      _ = _ := by rw [this, mul_one]
  have hhle : ∀ w, Valued.v (h w) ≤ exp (differentExp w) := by
    intro w
    change Valued.v (((δ⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) w *
      ((u : FiniteAdeleRing (𝓞 K) K) w - z w)) ≤ _
    rw [map_mul, hδinv, hcoe]
    split_ifs with hw
    · rw [sub_self, map_zero, mul_zero]
      exact zero_le
    · have hw' : ¬ w.asIdeal ∣ χ.conductor := fun h ↦ hw (χ.mem_conductorPrimes.2 h)
      rw [χ.condExp_eq_zero hw', zero_add]
      calc exp (differentExp w) * Valued.v (1 - z w) ≤ exp (differentExp w) * 1 :=
            mul_le_mul' le_rfl ((Valuation.map_sub _ _ _).trans
              (max_le (by rw [map_one]) (ha w)))
        _ = _ := mul_one _
  have hF : finiteFourier K χ.finiteTestFun y =
      χ.conductorChar u * finiteFourier K χ.finiteTestFun
        ((δ⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) := by
    rw [← χ.finiteFourier_add hhle, hyh, mul_comm, χ.finiteFourier_units_mul u hu]

  have htest : (χ⁻¹).finiteTestFun z = χ.conductorChar u := by
    rw [finiteTestFun, finprod_eq_prod_of_mulSupport_subset _ (s := D), conductorChar]
    · refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hv' := χ.mem_conductorPrimes.1 hv
      have h1 : Valued.v (((unitOrOne (z v) : (v.adicCompletion K)ˣ)) : v.adicCompletion K) = 1 := by
        rw [coe_unitOrOne (hz0 v hv)]
        exact hb v hv'
      have e := (χ⁻¹).finiteTest_of_dvd (by rw [hcond]; exact hv') _ h1
      rw [coe_unitOrOne (hz0 v hv)] at e
      rw [e, localComponent_inv, Circle.coe_inv, inv_inv, hcomp, if_pos hv]
    · intro v hv
      by_contra hvD
      have hv' : ¬ v.asIdeal ∣ (χ⁻¹).conductor := by
        rw [hcond]
        exact fun h ↦ hvD (χ.mem_conductorPrimes.2 h)
      exact hv ((χ⁻¹).finiteTest_eq_one hv' (ha v))
  rw [hF, htest, mul_comm]
end GroundTheory.Global.HeckeCharacter
