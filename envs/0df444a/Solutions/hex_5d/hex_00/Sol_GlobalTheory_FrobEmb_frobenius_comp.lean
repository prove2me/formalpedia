-- Prove2me | solution 1 for GlobalTheory.FrobEmb.frobenius_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:33:12.58147+00:00
-- url     : https://prove2.me/submissions/31ed5b2c-f1a2-4386-b825-10669f60bcd2

import Mathlib
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_d4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfInertCore
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowerEmbedding
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_6e.hex_14.Thm_GlobalTheory_GO_PlWitt_eq_of_cong
import Theorems.hex_e7.hex_60.Thm_GlobalTheory_GO_PlWitt_exists_intHom
import Theorems.hex_26.hex_63.Thm_GlobalTheory_SqrtUnif_fractionRing_frobenius_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula
set_option linter.style.haveILetI false
open GlobalTheory GlobalTheory.FrobEmb
namespace GlobalTheory.FrobEmb
theorem _root_.solution (E : Type) [Field E] [NumberField E] (p : ℕ) [hp : Fact p.Prime]
    (k : Type) [Field k] [CharP k p] [PerfectRing k p] (hu : ¬ p ∣ (discr E).natAbs) (σ : E ≃ₐ[ℚ] E)
    (hσ : ∀ (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})], IsArithFrobAt ℤ σ P)
    (τ : E →+* FractionRing (WittVector p k)) (x : E) :
    WittVector.FractionRing.frobenius p k (τ x) = τ (σ x) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out
  have hirr : Irreducible (p : WittVector p k) := WittVector.irreducible p
  have hm : ∀ y : WittVector p k, y ∈ maximalIdeal (WittVector p k) ↔ WittVector.constantCoeff y = 0 := fun y => by
    rw [hirr.maximalIdeal_eq, ← RingHom.mem_ker, WittVector.ker_constantCoeff]
  obtain ⟨g, hg⟩ := GO.PlWitt.exists_intHom (O := WittVector p k) τ
  have h : (p : 𝓞 E) ∈ (maximalIdeal (WittVector p k)).comap g := by
    rw [Ideal.mem_comap, map_natCast, hm, map_natCast, CharP.cast_eq_zero]
  let Q : HeightOneSpectrum (𝓞 E) := ⟨(maximalIdeal (WittVector p k)).comap g, inferInstance, fun e => by
    rw [e, Ideal.mem_bot] at h
    exact hp.out.ne_zero (Nat.cast_eq_zero.1 h)⟩
  have hQ : ∀ y, y ∈ Q.asIdeal ↔ WittVector.constantCoeff (g y) = 0 := fun y => hm _
  haveI hl : Q.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨by
    haveI : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
    refine this.eq_of_le (Ideal.comap_ne_top _ Q.isPrime.ne_top) ?_
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    exact h⟩
  haveI : Algebra.IsUnramifiedAt ℤ Q.asIdeal :=
    (NumberField.not_dvd_discr_iff_forall_liesOver E (𝓞 E) hpZ).1
      (fun hd => hu (Int.natCast_dvd.1 hd)) Q.asIdeal Q.isMaximal hl
  have e : ∀ y : WittVector p k, WittVector.constantCoeff (WittVector.frobenius y) = WittVector.constantCoeff y ^ p :=
    fun y => WittVector.coeff_frobenius_charP p y 0
  let s : 𝓞 E →+* 𝓞 E := (MulSemiringAction.toAlgHom ℤ (𝓞 E) σ).toRingHom
  have key : WittVector.frobenius.comp g = g.comp s := GO.PlWitt.eq_of_cong Q _ _
    (fun y => by rw [hQ, hm, RingHom.comp_apply, e, pow_eq_zero_iff hp.out.ne_zero]) fun y => by
      have h1 := hσ Q.asIdeal y
      rw [← Ideal.LiesOver.over (P := Q.asIdeal) (p := Ideal.span {(p : ℤ)}), Int.card_ideal_quot, hQ, map_sub,
        map_sub, map_pow, map_pow, sub_eq_zero] at h1
      rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, hm, map_sub, RingHom.comp_apply, e, sub_eq_zero]
      exact h1.symm
  have h2 : (WittVector.FractionRing.frobenius p k : _ →+* _).comp τ = τ.comp (σ : E →+* E) :=
    IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 E)) (RingHom.ext fun y => by
      have h3 := congrArg (algebraMap _ (FractionRing (WittVector p k))) (RingHom.congr_fun key y)
      rw [RingHom.comp_apply, RingHom.comp_apply, ← SqrtUnif.fractionRing_frobenius_algebraMap, hg, hg] at h3
      exact h3)
  exact RingHom.congr_fun h2 x
end GlobalTheory.FrobEmb
