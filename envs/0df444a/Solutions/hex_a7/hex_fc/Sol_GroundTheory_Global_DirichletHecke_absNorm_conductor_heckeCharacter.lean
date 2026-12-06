-- Prove2me | solution 1 for GroundTheory.Global.DirichletHecke.absNorm_conductor_heckeCharacter
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:56:15.379418+00:00
-- url     : https://prove2.me/submissions/83fd3ba8-4923-4abc-8065-b25578f346a1

import Mathlib
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
import Definitions.hex_ef.hex_47.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor
import Theorems.hex_9d.hex_d9.Thm_GroundTheory_Global_Circle_noSmallSubgroups
import Theorems.hex_6b.hex_66.Thm_GroundTheory_Global_Cyclotomic_toZModPow_toPadicInt
import Theorems.hex_2c.hex_8d.Thm_GroundTheory_Global_DirichletHecke_absNorm_span_natCast
import Theorems.hex_03.hex_a4.Thm_GroundTheory_Global_DirichletHecke_asIdeal_pow_dvd_span_iff
import Theorems.hex_c6.hex_86.Thm_GroundTheory_Global_DirichletHecke_coe_heckeCharacter_apply
import Theorems.hex_cc.hex_1d.Thm_GroundTheory_Global_DirichletHecke_coe_heckeCharacter_finiteEmbedding_inv_val
import Theorems.hex_0c.hex_1f.Thm_GroundTheory_Global_DirichletHecke_coe_units_inv
import Theorems.hex_dc.hex_8e.Thm_GroundTheory_Global_DirichletHecke_continuous_localComponent
import Theorems.hex_82.hex_32.Thm_GroundTheory_Global_DirichletHecke_exists_eq_span_natCast
import Theorems.hex_ff.hex_f1.Thm_GroundTheory_Global_DirichletHecke_mem_units_of_norm_padicRingEquiv_eq_one
import Theorems.hex_b9.hex_cc.Thm_GroundTheory_Global_DirichletHecke_norm_inv_sub_one
import Theorems.hex_e7.hex_77.Thm_GroundTheory_Global_DirichletHecke_padicRingEquiv_uniformizer
import Theorems.hex_99.hex_4a.Thm_GroundTheory_Global_DirichletHecke_span_natCast_dvd_span_iff
import Theorems.hex_39.hex_f9.Thm_GroundTheory_Global_DirichletHecke_toZModPow_eq_one_of_norm_le
import Theorems.hex_e4.hex_bc.Thm_GroundTheory_Global_DirichletHecke_valued_uniformizer
import Theorems.hex_18.hex_76.Thm_GroundTheory_Global_HeckeCharacter_localComponent_apply
import Theorems.hex_fa.hex_9f.Thm_GroundTheory_Global_HeckeCharacter_toIdele_apply
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_b3.hex_42.Thm_GroundTheory_Global_IdeleGroup_conductor_ne_bot
import Theorems.hex_98.hex_aa.Thm_GroundTheory_Global_IdeleGroup_continuous_ofFinite
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_17.hex_b3.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding_of_ne
import Theorems.hex_14.hex_55.Thm_GroundTheory_Global_IdeleGroup_finite_support_conductorExponentAt
import Theorems.hex_76.hex_44.Thm_GroundTheory_Global_IdeleGroup_mem_standardOpenSubgroup
import Theorems.hex_ff.hex_59.Thm_GroundTheory_Global_RationalSymbol_padicRingEquiv_finiteProj
import Theorems.hex_7b.hex_59.Thm_GroundTheory_Global_RationalSymbol_prime_placeOf
import Theorems.hex_9a.hex_c3.Thm_GroundTheory_Global_RationalSymbol_toPadicInt_unitPart_mk
import Theorems.hex_6a.hex_c8.Thm_GroundTheory_Global_finprod_asIdeal_pow_dvd_iff
import Theorems.hex_24.hex_cb.Thm_GroundTheory_Global_mem_unitsLevel
import Theorems.hex_64.hex_e2.Thm_GroundTheory_Global_unitsLevel_le_ker_iff
import Theorems.hex_9b.hex_48.Thm_GroundTheory_Global_unitsLevel_zero
import Theorems.hex_1c.hex_5a.Thm_GroundTheory_LocalField_Abstract_ProfiniteInteger_castHom_proj
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option autoImplicit false
set_option maxSynthPendingDepth 1

section
open scoped GroundTheory.LocalField.Abstract
namespace GroundTheory.Global
namespace Cyclotomic
open GroundTheory.LocalField.Abstract
section CRT
end CRT
end Cyclotomic
end GroundTheory.Global
end
section
open scoped GroundTheory.LocalField.Abstract
namespace GroundTheory.Global
namespace Cyclotomic
open GroundTheory.LocalField.Abstract
section CRT
end CRT
end Cyclotomic
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
end DirichletHecke
end
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
end DirichletHecke
end
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
end DirichletHecke
end
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
end DirichletHecke
end
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
end DirichletHecke
end
end GroundTheory.Global
end
section
namespace GroundTheory.Global
open NumberField IsDedekindDomain Topology
open scoped NumberField.AdeleRing
noncomputable section
local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩
namespace RationalIdeles
open IdeleGroup
end RationalIdeles
end
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
end DirichletHecke
end
end GroundTheory.Global
end
section
open Topology Filter NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
  FractionalIdeal Function
open scoped NumberField.AdeleRing nonZeroDivisors
namespace GroundTheory.Global
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}
namespace IdeleGroup
end IdeleGroup
end
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
end DirichletHecke
end
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
end DirichletHecke
end
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
end DirichletHecke
end
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
section Norm
variable {v : HeightOneSpectrum (𝓞 ℚ)}
theorem mem_adicCompletionIntegers_iff_norm_le (x : v.adicCompletion ℚ) :
    x ∈ v.adicCompletionIntegers ℚ ↔ ‖padicRingEquiv v x‖ ≤ 1 :=
  ⟨fun h ↦ (PadicInt.mem_subring_iff _).1
    ((Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn v).mapsTo h),
    mem_adicCompletionIntegers_of_norm_le v⟩
end Norm
end DirichletHecke
end
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
section Norm
variable {v : HeightOneSpectrum (𝓞 ℚ)}
theorem valued_le_exp_neg_iff (x : v.adicCompletion ℚ) (n : ℕ) :
    Valued.v x ≤ exp (-(n : ℤ)) ↔ ‖padicRingEquiv v x‖ ≤ ((prime v : ℝ) ^ n)⁻¹ := by
  set u : v.adicCompletion ℚ := (uniformizer v : v.adicCompletion ℚ)
  have hval : Valued.v (x * (u ^ n)⁻¹) = Valued.v x * exp (n : ℤ) := by
    rw [map_mul, map_inv₀, map_pow, valued_uniformizer, ← exp_nsmul, ← exp_neg]
    congr 2
    simp
  have hnorm : ‖padicRingEquiv v (x * (u ^ n)⁻¹)‖ = ‖padicRingEquiv v x‖ * (prime v : ℝ) ^ n := by
    rw [map_mul, map_inv₀, map_pow, padicRingEquiv_uniformizer, norm_mul, norm_inv, norm_pow,
      Padic.norm_p, inv_pow, inv_inv]
  have h1 := mem_adicCompletionIntegers_iff_norm_le (x * (u ^ n)⁻¹)
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, hval, hnorm] at h1
  have hp : (0 : ℝ) < (prime v : ℝ) ^ n := by
    have := (Fact.out : (prime v).Prime).pos
    positivity
  have hexp : Valued.v x ≤ exp (-(n : ℤ)) ↔ Valued.v x * exp (n : ℤ) ≤ 1 := by
    have e : exp (-(n : ℤ)) * exp (n : ℤ) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    constructor
    · intro h
      calc Valued.v x * exp (n : ℤ) ≤ exp (-(n : ℤ)) * exp (n : ℤ) := by gcongr
        _ = 1 := e
    · intro h
      calc Valued.v x = Valued.v x * exp (n : ℤ) * exp (-(n : ℤ)) := by
            rw [mul_assoc, mul_comm (exp _), e, mul_one]
        _ ≤ 1 * exp (-(n : ℤ)) := by gcongr
        _ = exp (-(n : ℤ)) := one_mul _
  rw [hexp, h1, inv_eq_one_div, le_div_iff₀ hp]
end Norm
end DirichletHecke
end
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
section Norm
variable {v : HeightOneSpectrum (𝓞 ℚ)}
theorem mem_unitsLevel_iff (a : (v.adicCompletion ℚ)ˣ) (n : ℕ) :
    a ∈ unitsLevel v n ↔ ‖padicRingEquiv v (a : v.adicCompletion ℚ)‖ = 1 ∧
      ‖padicRingEquiv v (a : v.adicCompletion ℚ) - 1‖ ≤ ((prime v : ℝ) ^ n)⁻¹ := by
  rw [mem_unitsLevel, ← map_one (padicRingEquiv v), ← map_sub, ← valued_le_exp_neg_iff]
  refine and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine norm_padicRingEquiv_eq_one ?_
    rw [← unitsLevel_zero, mem_unitsLevel]
    refine ⟨h, ?_⟩
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [h, map_one, max_self]
    simp
  · have h0 := mem_units_of_norm_padicRingEquiv_eq_one h
    rw [← unitsLevel_zero, mem_unitsLevel] at h0
    exact h0.1
end Norm
end DirichletHecke
end
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
end DirichletHecke
end
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
section Local
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
theorem localComponent_heckeCharacter_eq_one (v : HeightOneSpectrum (𝓞 ℚ))
    {a : (v.adicCompletion ℚ)ˣ} (ha : a ∈ unitsLevel v (N.factorization (prime v))) :
    (heckeCharacter χ).localComponent v a = 1 := by
  rw [mem_unitsLevel_iff] at ha
  obtain ⟨ha1, ha2⟩ := ha
  rw [HeckeCharacter.localComponent_apply, HeckeCharacter.toIdele_apply]
  refine Circle.ext ?_
  rw [Circle.coe_one, ← map_one χ]
  refine coe_heckeCharacter_mk_of_forall χ ⟨_, finiteEmbedding_mem_positiveSubgroup ha1⟩
    fun w hw ↦ ?_
  rw [map_one]
  by_cases hwv : w = v
  · subst hwv
    have hu : (((unitAt ⟨_, finiteEmbedding_mem_positiveSubgroup ha1⟩ w : ℤ_[prime w]ˣ) :
        ℤ_[prime w]) : ℚ_[prime w]) = padicRingEquiv w (a : w.adicCompletion ℚ) := by
      rw [coe_unitAt]
      change padicRingEquiv w (finiteProj w (finiteEmbedding w a) : w.adicCompletion ℚ) = _
      rw [finiteProj_finiteEmbedding]
    apply toZModPow_eq_one_of_norm_le
    rw [coe_units_inv, hu, norm_inv_sub_one ha1]
    exact ha2
  · rw [unitAt_eq_one (finiteProj_finiteEmbedding_of_ne hwv a), inv_one, Units.val_one, map_one]
end Local
end DirichletHecke
end
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
section Local
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
theorem conductorExponent_localComponent_le (v : HeightOneSpectrum (𝓞 ℚ)) :
    conductorExponent v ((heckeCharacter χ).localComponent v : (v.adicCompletion ℚ)ˣ →* Circle) ≤
      N.factorization (prime v) :=
  (unitsLevel_le_ker_iff v Circle.noSmallSubgroups _ (continuous_localComponent χ v)).1
    fun _ ha ↦ localComponent_heckeCharacter_eq_one χ v ha
end Local
end DirichletHecke
end
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
section Local
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
theorem le_conductorExponent_localComponent (hχ : χ.IsPrimitive) (v : HeightOneSpectrum (𝓞 ℚ)) :
    N.factorization (prime v) ≤
      conductorExponent v ((heckeCharacter χ).localComponent v : (v.adicCompletion ℚ)ˣ →* Circle) := by
  set p := prime v with hp
  set k := N.factorization p with hk
  have hpp : p.Prime := Fact.out
  by_cases hv : p ∣ N
  swap
  · rw [hk, Nat.factorization_eq_zero_of_not_dvd hv]
    exact Nat.zero_le _
  have hk1 : 1 ≤ k := hpp.factorization_pos_of_dvd (NeZero.ne N) hv
  by_contra hlt
  push Not at hlt
  have hker : unitsLevel v (k - 1) ≤
      ((heckeCharacter χ).localComponent v : (v.adicCompletion ℚ)ˣ →* Circle).ker :=
    (unitsLevel_le_ker_iff v Circle.noSmallSubgroups _ (continuous_localComponent χ v)).2 (by omega)
  have hdvd : N / p ∣ N := Nat.div_dvd_of_dvd hv
  have hpow : p ^ k = p * p ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk1]
  have he : N / p = p ^ (k - 1) * (N / p ^ k) := by
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self N p]
    rw [← hk, hpow, mul_assoc, Nat.mul_div_cancel_left _ hpp.pos]
  have hpk : p ^ (k - 1) ∣ N / p := he ▸ dvd_mul_right _ _
  have hcompl : N / p ^ k ∣ N / p := he ▸ dvd_mul_left _ _
  have hf : χ.FactorsThrough (N / p) := by
    refine (DirichletCharacter.factorsThrough_iff_ker_unitsMap hdvd).2 fun b hb ↦ ?_
    have hbN : ZMod.castHom hdvd (ZMod (N / p)) (b : ZMod N) = 1 := congrArg Units.val hb
    set m : ℕ := (b : ZMod N).val with hm
    have hcop : p.Coprime m :=
      (Nat.Coprime.coprime_dvd_right hv (ZMod.val_coe_unit_coprime b)).symm
    have hnm : ‖(m : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 hcop
    have hm0 : (m : ℚ_[p]) ≠ 0 := norm_ne_zero_iff.1 (by rw [hnm]; exact one_ne_zero)
    have hmN : ((N / p : ℕ) : ℤ) ∣ (m : ℤ) - 1 := by
      refine (ZMod.intCast_eq_intCast_iff_dvd_sub 1 m (N / p)).1 ?_
      rw [Int.cast_one, Int.cast_natCast, hm, ← map_natCast (ZMod.castHom hdvd (ZMod (N / p))),
        ZMod.natCast_zmod_val, hbN]
    have hb' : ZMod.unitsMap (Nat.ordCompl_dvd N p) b = 1 := by
      refine Units.ext ?_
      change ZMod.castHom (Nat.ordCompl_dvd N p) (ZMod (N / p ^ k)) (b : ZMod N) = 1
      rw [← ZMod.natCast_zmod_val (b : ZMod N), map_natCast, ← hm]
      have h := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (m : ℤ) (N / p ^ k)).2
        ((Int.natCast_dvd_natCast.2 hcompl).trans hmN)
      rw [Int.cast_one, Int.cast_natCast] at h
      exact h.symm
    have hmp : ((p : ℤ) ^ (k - 1)) ∣ (m : ℤ) - 1 :=
      (Int.natCast_dvd_natCast.2 hpk).trans (by exact_mod_cast hmN)
    have hnorm1 : ‖(m : ℚ_[p]) - 1‖ ≤ ((p : ℝ) ^ (k - 1))⁻¹ := by
      have h := (Padic.norm_int_le_pow_iff_dvd ((m : ℤ) - 1) (k - 1)).2 hmp
      rw [zpow_neg, zpow_natCast] at h
      exact_mod_cast h
    let a : (v.adicCompletion ℚ)ˣ :=
      Units.map (padicRingEquiv v).symm.toMonoidHom (Units.mk0 (m : ℚ_[p]) hm0)⁻¹
    have ha : padicRingEquiv v (a : v.adicCompletion ℚ) = (m : ℚ_[p])⁻¹ := by
      simp only [a, Units.coe_map, Units.val_inv_eq_inv_val, Units.val_mk0]
      exact RingEquiv.apply_symm_apply _ _
    obtain ⟨-, hval⟩ := coe_heckeCharacter_finiteEmbedding_inv_val χ hv b hb' ha
    have hmem : a ∈ unitsLevel v (k - 1) := by
      rw [mem_unitsLevel_iff, ha, norm_inv, hnm, inv_one, norm_inv_sub_one hnm]
      exact ⟨rfl, hnorm1⟩
    have h1 : (heckeCharacter χ).localComponent v a = 1 := hker hmem
    rw [HeckeCharacter.localComponent_apply, HeckeCharacter.toIdele_apply] at h1
    rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one, ← hval, h1,
      Circle.coe_one]
  have hc := χ.conductor_dvd_of_mem_conductorSet hf
  rw [hχ] at hc
  have hle := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_neZero N) hv) hpp.pos) hc
  have hlt' := Nat.div_lt_self (Nat.pos_of_neZero N) hpp.one_lt
  omega
end Local
end DirichletHecke
end
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
section Local
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
theorem conductorExponent_localComponent_heckeCharacter (hχ : χ.IsPrimitive)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    conductorExponent v ((heckeCharacter χ).localComponent v : (v.adicCompletion ℚ)ˣ →* Circle) =
      N.factorization (prime v) :=
  le_antisymm (conductorExponent_localComponent_le χ v) (le_conductorExponent_localComponent χ hχ v)
end Local
end DirichletHecke
end
end GroundTheory.Global
end
section
open Topology Filter NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
  FractionalIdeal Function
open scoped NumberField.AdeleRing nonZeroDivisors
namespace GroundTheory.Global
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}
namespace IdeleGroup
end IdeleGroup
end
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
section Local
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
theorem conductorExponentAt_heckeCharacter (hχ : χ.IsPrimitive) (v : HeightOneSpectrum (𝓞 ℚ)) :
    conductorExponentAt ((heckeCharacter χ).toIdele.comp ofFinite) v = N.factorization (prime v) := by
  have h : ((heckeCharacter χ).toIdele.comp ofFinite).comp (finiteUnitsSingle v) =
      ((heckeCharacter χ).localComponent v : (v.adicCompletion ℚ)ˣ →* Circle) := by
    ext a
    simp only [MonoidHom.comp_apply, ofFinite_finiteUnitsSingle]
    rfl
  rw [conductorExponentAt, h, conductorExponent_localComponent_heckeCharacter χ hχ]
end Local
end DirichletHecke
end
end GroundTheory.Global
end
section
open Topology Filter NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
  FractionalIdeal Function
open scoped NumberField.AdeleRing nonZeroDivisors
namespace GroundTheory.Global
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}
namespace HeckeCharacter
open IdeleGroup
variable (χ : HeckeCharacter K)
end HeckeCharacter
end
end GroundTheory.Global
end
section
namespace GroundTheory.Global
open NumberField IsDedekindDomain Topology
open scoped NumberField.AdeleRing RestrictedProduct
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
namespace IdeleClassGroup
end IdeleClassGroup
end
end GroundTheory.Global
end
section
open Topology Filter NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
  FractionalIdeal Function
open scoped NumberField.AdeleRing nonZeroDivisors
namespace GroundTheory.Global
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}
namespace HeckeCharacter
open IdeleGroup
variable (χ : HeckeCharacter K)
end HeckeCharacter
end
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
theorem conductor_heckeCharacter (hχ : χ.IsPrimitive) :
    (heckeCharacter χ).conductor = Ideal.span {(N : 𝓞 ℚ)} := by
  have hcont : Continuous ((heckeCharacter χ).toIdele.comp ofFinite) :=
    (heckeCharacter χ).continuous_toIdele.comp continuous_ofFinite
  have hfun : conductorExponentAt ((heckeCharacter χ).toIdele.comp ofFinite) =
      fun v ↦ N.factorization (prime v) :=
    funext (conductorExponentAt_heckeCharacter χ hχ)
  have hsupp : (Function.support fun v : HeightOneSpectrum (𝓞 ℚ) ↦ N.factorization (prime v)).Finite := by
    rw [← hfun]
    exact finite_support_conductorExponentAt Circle.noSmallSubgroups _ hcont
  have hcond : (heckeCharacter χ).conductor =
      ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ), v.asIdeal ^ N.factorization (prime v) := by
    rw [HeckeCharacter.conductor, IdeleGroup.conductor, hfun]
  obtain ⟨m, hm⟩ := exists_eq_span_natCast (heckeCharacter χ).conductor
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply (heckeCharacter χ).conductor_ne_bot
    rw [hm, Nat.cast_zero, Ideal.span_singleton_eq_bot]
  have hN0 : Ideal.span {(N : 𝓞 ℚ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
    exact NeZero.ne N

  have hle := (finprod_asIdeal_pow_dvd_iff hsupp (heckeCharacter χ).conductor_ne_bot).1
    (hcond ▸ dvd_rfl)
  have hNm : N ∣ m := by
    refine (Nat.factorization_le_iff_dvd (NeZero.ne N) hm0).1 fun q ↦ ?_
    by_cases hq : q.Prime
    · have hv := prime_placeOf (⟨q, hq⟩ : Nat.Primes)
      have h1 := pow_dvd_of_le_multiplicity (hle (placeOf ⟨q, hq⟩))
      rw [hm, asIdeal_pow_dvd_span_iff, hv] at h1
      exact (hq.pow_dvd_iff_le_factorization hm0).1 h1
    · rw [Nat.factorization_eq_zero_of_not_prime N hq]
      exact Nat.zero_le _

  have hdvd : (heckeCharacter χ).conductor ∣ Ideal.span {(N : 𝓞 ℚ)} := by
    rw [hcond]
    refine (finprod_asIdeal_pow_dvd_iff hsupp hN0).2 fun v ↦ ?_
    refine (FiniteMultiplicity.of_prime_left (HeightOneSpectrum.prime v) hN0).le_multiplicity_of_pow_dvd ?_
    rw [asIdeal_pow_dvd_span_iff]
    exact Nat.ordProj_dvd N (prime v)
  rw [hm, span_natCast_dvd_span_iff] at hdvd
  rw [hm, Nat.dvd_antisymm hdvd hNm]
end DirichletHecke
end
end GroundTheory.Global
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
theorem solution (hχ : χ.IsPrimitive) :
    Ideal.absNorm (heckeCharacter χ).conductor = N := by
  rw [conductor_heckeCharacter χ hχ, absNorm_span_natCast]
