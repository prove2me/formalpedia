-- Prove2me | solution 1 for GlobalTheory.T.nonempty_coefficient_field_embedding_padic_complex
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:38:48.473966+00:00
-- url     : https://prove2.me/submissions/4b18b93f-c8de-4c78-a497-b0c9a4881b68

import Mathlib
import Definitions.hex_f8.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyCoefficientFieldEmbeddingPadicComplex
import Definitions.hex_9a.hex_b8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceIffAdditiveMapsExist
import Definitions.hex_85.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyPadicIntRingHomOfIsAdicComplete
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_7f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyCoefficientFieldEmbeddingPadicComplexStatement
import Theorems.hex_1b.hex_06.Thm_GlobalTheory_finite_of_isHausdorff_of_finite_quotient
import Theorems.hex_88.hex_91.Thm_GlobalTheory_mem_integralClosure_padicInt_iff
import Theorems.hex_36.hex_fe.Thm_GlobalTheory_mem_maximalIdeal_integralClosure_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
namespace GlobalTheory
open IsLocalRing TensorProduct
section Integers
variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K] [Algebra ℤ_[p] K]
  [IsScalarTower ℤ_[p] ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
variable {p K}
variable {L : Type*} [Field L] [Algebra ℚ_[p] L] [Algebra ℤ_[p] L]
  [IsScalarTower ℤ_[p] ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
end Integers
end GlobalTheory
end
section
namespace GlobalTheory
open IsLocalRing
section
variable {B : Type*} [CommRing B] [IsDomain B]
variable [IsNoetherianRing B] [IsLocalRing B]
theorem prime_eq_bot_or_maximalIdeal_of_forall_mem {f : B} (hf : f ≠ 0)
    (H : ∀ p : Ideal B, p.IsPrime → p ≠ ⊥ → f ∈ p) {p : Ideal B} (hp : p.IsPrime) :
    p = ⊥ ∨ p = maximalIdeal B := by
  classical
  refine or_iff_not_imp_left.mpr fun hp0 => ?_
  have hfin := (Ideal.span {f}).finite_minimalPrimes_of_isNoetherianRing
  have hmin : ∀ q : Ideal B, q.IsPrime → q ≠ ⊥ →
      ∃ P ∈ (Ideal.span {f}).minimalPrimes, P ≤ q := fun q hq hq0 =>
    Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem q).mpr (H q hq hq0))

  have hcover : ((maximalIdeal B : Ideal B) : Set B) ⊆
      ⋃ P ∈ (hfin.toFinset : Set (Ideal B)), ((id P : Ideal B) : Set B) := by
    intro x hx
    simp only [Set.Finite.coe_toFinset, id, Set.mem_iUnion, SetLike.mem_coe, exists_prop]
    by_cases hx0 : x = 0
    · obtain ⟨P, hP, -⟩ := hmin p hp hp0
      exact ⟨P, hP, hx0 ▸ P.zero_mem⟩
    obtain ⟨Q, hQ, -⟩ := Ideal.exists_minimalPrimes_le
      ((Ideal.span_singleton_le_iff_mem (maximalIdeal B)).mpr hx)
    haveI hQp : Q.IsPrime := hQ.1.1
    have hxQ : x ∈ Q := (Ideal.span_singleton_le_iff_mem Q).mp hQ.1.2
    have hQ0 : Q ≠ ⊥ := fun h => hx0 (by simpa [h] using hxQ)
    have hQ1 : Q.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Q hQ
    obtain ⟨P, hP, hPQ⟩ := hmin Q hQp hQ0
    haveI hPp : P.IsPrime := hP.1.1
    have hfP : f ∈ P := (Ideal.span_singleton_le_iff_mem P).mp hP.1.2
    refine ⟨P, hP, ?_⟩
    rcases hPQ.eq_or_lt with h | h
    · exact h ▸ hxQ
    · have h1 : P.height < 1 := (Ideal.height_strict_mono_of_isPrime h).trans_le hQ1
      rw [ENat.lt_one_iff_eq_zero, Ideal.height_eq_zero_iff_eq_bot] at h1
      exact absurd (by simpa [h1] using hfP) hf
  obtain ⟨P, hP, hmP⟩ := (Ideal.subset_union_prime (⊥ : Ideal B) ⊥ fun P hP _ _ =>
    ((Set.Finite.mem_toFinset hfin).mp hP).1.1).mp hcover
  have hP' := (Set.Finite.mem_toFinset hfin).mp hP
  have hpm : p ≤ maximalIdeal B := le_maximalIdeal hp.ne_top
  exact le_antisymm hpm (hmP.trans (hP'.2
    ⟨hp, (Ideal.span_singleton_le_iff_mem p).mpr (H p hp hp0)⟩ (hpm.trans hmP)))
end
end GlobalTheory
end
section
namespace GlobalTheory
open IsLocalRing TensorProduct
section Nakayama
theorem finite_of_forall_prime_mem {R B : Type*} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] [CommRing B] [IsDomain B] [IsNoetherianRing B]
    [IsLocalRing B] [Algebra R B] [Finite (B ⧸ maximalIdeal B)] {f : B} (hf : f ≠ 0)
    (H : ∀ P : Ideal B, P.IsPrime → P ≠ ⊥ → f ∈ P)
    (h0 : (maximalIdeal R).map (algebraMap R B) ≠ ⊥)
    (h1 : (maximalIdeal R).map (algebraMap R B) ≠ ⊤) : Module.Finite R B := by
  set J := (maximalIdeal R).map (algebraMap R B) with hJ
  have hrad : maximalIdeal B ≤ J.radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun q hq => ?_
    rcases prime_eq_bot_or_maximalIdeal_of_forall_mem hf H hq.2 with h | h
    · exact absurd (le_bot_iff.mp (h ▸ hq.1)) h0
    · exact h.ge
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  haveI := Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal B)) n
  haveI : Finite (B ⧸ J) := Finite.of_surjective _ (Ideal.Quotient.factor_surjective hn)
  haveI : IsHausdorff J B := IsHausdorff.of_isLocalRing _ _ h1
  haveI : IsHausdorff (maximalIdeal R) B := IsHausdorff.map_algebraMap_iff.mp this
  haveI : Finite (B ⧸ (maximalIdeal R • ⊤ : Submodule R B)) := by
    rw [Ideal.smul_top_eq_map]
    exact ‹Finite (B ⧸ J)›
  exact finite_of_isHausdorff_of_finite_quotient (maximalIdeal R) B
end Nakayama
end GlobalTheory
end
section
open IsLocalRing
namespace GlobalTheory
open IsLocalRing
theorem _root_.GlobalTheory.nonempty_padicInt_ringHom_of_isAdicComplete {V : Type*} [CommRing V] (I : Ideal V)
    [IsAdicComplete I V] (p : ℕ) [Fact p.Prime] (hp : (p : V) ∈ I) : Nonempty (ℤ_[p] →+* V) := by
  have hzero : ∀ n : ℕ, ∀ a ∈ Ideal.span {((p ^ n : ℕ) : ℤ)}, (Int.castRingHom (V ⧸ I ^ n)) a = 0 := by
    intro n a ha
    obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    have h : ((p ^ n : ℕ) : V ⧸ I ^ n) = 0 := by
      rw [show ((p ^ n : ℕ) : V ⧸ I ^ n) = Ideal.Quotient.mk _ ((p : V) ^ n) by simp,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow hp n
    rw [map_mul, map_natCast, h, mul_zero]
  let g : (n : ℕ) → ZMod (p ^ n) →+* V ⧸ I ^ n := fun n =>
    (Ideal.Quotient.lift _ (Int.castRingHom _) (hzero n)).comp
      (Int.quotientSpanNatEquivZMod (p ^ n)).symm.toRingHom
  refine ⟨IsAdicComplete.liftRingHom I (fun n => (g n).comp (PadicInt.toZModPow n)) ?_⟩
  intro m n hle
  have hg : (Ideal.Quotient.factorPow I hle).comp (g n) =
      (g m).comp (ZMod.castHom (pow_dvd_pow p hle) _) := Subsingleton.elim _ _
  ext x
  have hx := RingHom.congr_fun hg (PadicInt.toZModPow n x)
  rw [← PadicInt.zmod_cast_comp_toZModPow m n hle]
  exact hx
end GlobalTheory
end
section
open IsLocalRing
namespace GlobalTheory
open IsLocalRing
theorem _root_.GlobalTheory.exists_padicInt_algebra_finite (V : Type*) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
    [Finite (ResidueField V)] :
    ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra ℤ_[p] V), Module.Finite ℤ_[p] V := by
  obtain ⟨q, hq⟩ := CharP.exists (ResidueField V)
  have hprime : q.Prime := CharP.char_is_prime (ResidueField V) q
  haveI hfact : Fact q.Prime := ⟨hprime⟩
  have hmem : (q : V) ∈ maximalIdeal V := by
    rw [← residue_eq_zero_iff, map_natCast]
    exact CharP.cast_eq_zero _ q
  obtain ⟨φ⟩ := _root_.GlobalTheory.nonempty_padicInt_ringHom_of_isAdicComplete (maximalIdeal V) q hmem
  letI : Algebra ℤ_[q] V := φ.toAlgebra
  refine ⟨q, hfact, this, ?_⟩
  haveI : Finite (V ⧸ maximalIdeal V) := ‹Finite (ResidueField V)›
  have hne : (q : V) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
  have himage : algebraMap ℤ_[q] V (q : ℤ_[q]) = (q : V) := map_natCast _ q
  refine _root_.GlobalTheory.finite_of_forall_prime_mem hne ?_ ?_ ?_
  · intro P hP hPne
    have hmax : P.IsMaximal := hP.isMaximal hPne
    rw [IsLocalRing.eq_maximalIdeal hmax]
    exact hmem
  · intro hbot
    apply hne
    rw [← himage, ← Ideal.mem_bot, ← hbot]
    apply Ideal.mem_map_of_mem
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  · apply ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal V).ne_top
    rw [Ideal.map_le_iff_le_comap, PadicInt.maximalIdeal_eq_span_p, Ideal.span_le,
      Set.singleton_subset_iff]
    change algebraMap ℤ_[q] V (q : ℤ_[q]) ∈ maximalIdeal V
    rw [himage]
    exact hmem
end GlobalTheory
end
section
namespace GlobalTheory
open IsLocalRing TensorProduct
section Integers
variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K] [Algebra ℤ_[p] K]
  [IsScalarTower ℤ_[p] ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
variable {p K}
omit [Algebra ℚ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
theorem isLocalHom_of_injective_integralClosure {B : Type*} [CommRing B] [Algebra ℤ_[p] B]
    (g : B →ₐ[ℤ_[p]] integralClosure ℤ_[p] K) (hg : Function.Injective g) :
    IsLocalHom (g : B →+* integralClosure ℤ_[p] K) := by
  refine RingHom.IsIntegral.isLocalHom ?_ hg
  refine RingHom.IsIntegral.tower_top (algebraMap ℤ_[p] B) _ ?_
  rw [g.comp_algebraMap]
  exact fun x => (Algebra.IsIntegral.isIntegral x : IsIntegral ℤ_[p] x)
end Integers
end GlobalTheory
end
section
open IsLocalRing
namespace GlobalTheory
open IsLocalRing
theorem _root_.GlobalTheory.exists_ringEquiv_integralClosure_padicInt (V K : Type*) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [Field K] [CharZero K]
    [Algebra V K] [IsFractionRing V K] [Finite (ResidueField V)] :
    ∃ (p : ℕ) (_ : Fact p.Prime) (K₀ : IntermediateField ℚ_[p] (PadicAlgCl p)) (e : K ≃+* K₀)
      (e₀ : V ≃+* integralClosure ℤ_[p] K₀), FiniteDimensional ℚ_[p] K₀ ∧
      ∀ x, e (algebraMap V K x) = ((e₀ x : integralClosure ℤ_[p] K₀) : K₀) := by
  haveI : CharZero V := (algebraMap V K).charZero
  obtain ⟨p, hfact, _, hfin⟩ := _root_.GlobalTheory.exists_padicInt_algebra_finite V
  have hp : (p : V) ≠ 0 := Nat.cast_ne_zero.mpr hfact.out.ne_zero
  obtain ⟨L, hL, g, hg⟩ := _root_.GlobalTheory.exists_injective_algHom_integralClosure V hp
  let ψ : V →+* PadicAlgCl p :=
    L.val.toRingHom.comp ((integralClosure ℤ_[p] L).val.toRingHom.comp g.toRingHom)
  have hψ : ∀ v, ψ v = ((g v : L) : PadicAlgCl p) := fun v => rfl
  have hψinj : Function.Injective ψ := fun a b h => hg (Subtype.ext (Subtype.ext h))
  let f : K →+* PadicAlgCl p := IsFractionRing.lift hψinj
  have hf : ∀ v, f (algebraMap V K v) = ψ v := IsFractionRing.lift_algebraMap hψinj
  have hψZ : ∀ x : ℤ_[p], ψ (algebraMap ℤ_[p] V x) = algebraMap ℤ_[p] (PadicAlgCl p) x := by
    intro x
    rw [hψ, g.commutes]
    rfl
  let K₀ : IntermediateField ℚ_[p] (PadicAlgCl p) :=
    { f.fieldRange with
      algebraMap_mem' := by
        intro r
        obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := ℤ_[p]) r
        rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
          ← hψZ, ← hψZ, ← hf, ← hf, ← map_div₀]
        exact ⟨_, rfl⟩ }
  have hK₀ : ∀ y, y ∈ K₀ ↔ ∃ x, f x = y := fun y => Iff.rfl
  have hle : K₀ ≤ L := by
    intro y hy
    obtain ⟨x, rfl⟩ := (hK₀ y).mp hy
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := V) x
    rw [map_div₀, hf, hf, hψ, hψ]
    exact div_mem (g a : L).2 (g b : L).2
  haveI : FiniteDimensional ℚ_[p] K₀ := FiniteDimensional.of_injective
    (IntermediateField.inclusion hle).toLinearMap (IntermediateField.inclusion_injective hle)
  let e : K ≃+* K₀ := RingEquiv.ofBijective (f.codRestrict K₀ fun x => (hK₀ _).mpr ⟨x, rfl⟩)
    ⟨fun a b h => f.injective (congrArg Subtype.val h), fun y => by
      obtain ⟨x, hx⟩ := (hK₀ y).mp y.2
      exact ⟨x, Subtype.ext hx⟩⟩
  have he : ∀ x, ((e x : K₀) : PadicAlgCl p) = f x := fun x => rfl
  have hint : ∀ v, e (algebraMap V K v) ∈ integralClosure ℤ_[p] K₀ := by
    intro v
    rw [_root_.GlobalTheory.mem_integralClosure_padicInt_iff, he, hf, hψ]
    exact (_root_.GlobalTheory.mem_integralClosure_padicInt_iff L _).mp (g v).2
  let φ : V →+* integralClosure ℤ_[p] K₀ :=
    (e.toRingHom.comp (algebraMap V K)).codRestrict (integralClosure ℤ_[p] K₀) hint
  have hφ : ∀ v, ((φ v : integralClosure ℤ_[p] K₀) : K₀) = e (algebraMap V K v) := fun v => rfl
  haveI : IsLocalHom (g : V →+* integralClosure ℤ_[p] L) :=
    _root_.GlobalTheory.isLocalHom_of_injective_integralClosure g hg
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b h => IsFractionRing.injective V K (e.injective ?_), fun y => ?_⟩
    · rw [← hφ, ← hφ, h]
    obtain ⟨x, hx⟩ := e.surjective (y : K₀)
    have hy : ‖f x‖ ≤ 1 := by
      rw [← he, hx]
      exact (_root_.GlobalTheory.mem_integralClosure_padicInt_iff K₀ _).mp y.2
    have hpre : ∀ v, algebraMap V K v = x → ∃ w, φ w = y := fun v hv =>
      ⟨v, Subtype.ext (by rw [hφ, hv, hx])⟩
    by_cases hx0 : x = 0
    · exact hpre 0 (by rw [map_zero, hx0])
    rcases ValuationRing.isInteger_or_isInteger V x with ⟨v, hv⟩ | ⟨v, hv⟩
    · exact hpre v hv
    by_cases hu : IsUnit v
    · refine hpre (↑hu.unit⁻¹) ?_
      rw [map_units_inv, IsUnit.unit_spec, hv, inv_inv]
    · exfalso
      have hgv : g v ∈ maximalIdeal (integralClosure ℤ_[p] L) := by
        rw [mem_maximalIdeal, mem_nonunits_iff]
        exact fun h => hu (isUnit_of_map_unit (g : V →+* integralClosure ℤ_[p] L) v h)
      have hlt : ‖ψ v‖ < 1 := by
        rw [hψ]
        exact (_root_.GlobalTheory.mem_maximalIdeal_integralClosure_iff L _).mp hgv
      have hone : f x * ψ v = 1 := by
        rw [← hf, hv, ← map_mul, mul_inv_cancel₀ hx0, map_one]
      have h1 : ‖f x * ψ v‖ < 1 := by
        rw [norm_mul]
        calc ‖f x‖ * ‖ψ v‖ ≤ 1 * ‖ψ v‖ := mul_le_mul_of_nonneg_right hy (norm_nonneg _)
          _ < 1 := by rw [one_mul]; exact hlt
      rw [hone, norm_one] at h1
      exact lt_irrefl _ h1
  exact ⟨p, hfact, K₀, e, RingEquiv.ofBijective φ hbij, inferInstance, fun x => rfl⟩
end GlobalTheory
end
section
open IsLocalRing
namespace GlobalTheory
theorem nonempty_cEmb_of_pos_nV : ∀ (p : ℕ) [Fact p.Prime] (G : Formalism.MainNotions.G.GAtP p), 0 < G.P.nV →
    Nonempty (Formalism.L2.G.Pend.CEmb G) := by
  intro p _ G hV
  let v : Fin G.P.nV := ⟨0, hV⟩
  have S := G.P.setting v
  haveI := S.frac_alt
  haveI := S.frac_O
  haveI : IsAdicComplete (maximalIdeal G.O) G.O := S.complete_O

  haveI hW0 : CharZero (G.P.W v) := by
    obtain ⟨l, hl⟩ := CharP.exists (G.P.W v)
    rcases CharP.char_is_prime_or_zero (G.P.W v) l with hlp | hl0
    · exfalso
      by_cases hlpe : l = p
      · subst hlpe
        exact S.p_unif.ne_zero (CharP.cast_eq_zero _ l)
      · have hcop : Nat.Coprime p l := (Nat.coprime_primes (Fact.out) hlp).2 (Ne.symm hlpe)
        have h := Nat.gcd_eq_gcd_ab p l
        rw [hcop] at h
        have h' := congrArg (fun z : ℤ => (z : G.P.W v)) h
        simp only [Nat.cast_one, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
          CharP.cast_eq_zero, zero_mul, add_zero] at h'
        exact S.p_unif.not_isUnit (IsUnit.of_mul_eq_one _ h'.symm)
    · subst hl0
      exact CharP.charP_to_charZero _
  haveI : CharZero (G.P.Qq v) :=
    (RingHom.charZero_iff (IsFractionRing.injective (G.P.W v) (G.P.Qq v))).1 hW0
  haveI : CharZero G.Kf := (RingHom.charZero_iff (G.P.ι v).injective).1 inferInstance

  letI : Algebra (G.P.W v) G.O := (G.P.j v).toAlgebra
  haveI : Module.Finite (G.P.W v) G.O := S.finite
  have hcomap : (maximalIdeal G.O).comap (algebraMap (G.P.W v) G.O) = Ideal.span {(p : G.P.W v)} := by
    have hmax : ((maximalIdeal G.O).comap (algebraMap (G.P.W v) G.O)).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _
    rw [IsLocalRing.eq_maximalIdeal hmax, S.p_unif.maximalIdeal_eq]
  have hpO : (p : G.O) ∈ maximalIdeal G.O := by
    have : (p : G.P.W v) ∈ (maximalIdeal G.O).comap (algebraMap (G.P.W v) G.O) :=
      hcomap ▸ Ideal.subset_span rfl
    simpa using this

  haveI : Finite (ResidueField (G.P.W v)) := by
    have h := S.res_card
    rw [← S.p_unif.maximalIdeal_eq] at h
    exact Nat.finite_of_card_ne_zero (h ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  haveI : Finite (ResidueField G.O) := by
    haveI : Module.Finite (G.P.W v) (ResidueField G.O) := inferInstance
    haveI : Algebra.IsIntegral (G.P.W v) (ResidueField G.O) := inferInstance
    exact Module.finite_of_finite (ResidueField (G.P.W v))

  obtain ⟨p', hp', K₀, e, e₀, hfd, he⟩ := exists_ringEquiv_integralClosure_padicInt G.O G.Kf
  have hpp : p' = p := by
    have h1 : e₀ (p : G.O) ∈ maximalIdeal (integralClosure ℤ_[p'] K₀) := by
      rw [mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact (mem_maximalIdeal _).1 hpO (by simpa using hu.map e₀.symm)
    rw [mem_maximalIdeal_integralClosure_iff, map_natCast] at h1
    have h2 : (((p : integralClosure ℤ_[p'] K₀) : K₀) : PadicAlgCl p') =
        algebraMap ℚ_[p'] (PadicAlgCl p') p := by simp
    rw [h2, PadicAlgCl.norm_extends, Padic.norm_natCast_lt_one_iff] at h1
    exact (Nat.prime_dvd_prime_iff_eq hp'.out Fact.out).1 h1
  subst hpp

  refine ⟨⟨(algebraMap (PadicAlgCl p') ℂ_[p']).comp (K₀.val.toRingHom.comp e.toRingHom), fun x => ?_⟩⟩
  have hx : ((e (algebraMap G.O G.Kf x) : K₀) : PadicAlgCl p') = (((e₀ x : integralClosure ℤ_[p'] K₀) : K₀) : PadicAlgCl p') := by
    rw [he x]
  simp only [RingHom.comp_apply]
  show ‖algebraMap (PadicAlgCl p') ℂ_[p'] ((e (algebraMap G.O G.Kf x) : K₀) : PadicAlgCl p')‖ ≤ 1
  rw [hx, ← PadicComplex.coe_eq, PadicComplex.norm_extends]
  exact (mem_integralClosure_padicInt_iff K₀ _).1 (e₀ x).2
end GlobalTheory
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
theorem solution : ∀ (p : ℕ) [Fact p.Prime] (G : Formalism.MainNotions.G.GAtP p), 0 < G.P.nV → Nonempty (Formalism.L2.G.Pend.CEmb G) := by
  first | exact @GlobalTheory.nonempty_cEmb_of_pos_nV | exact GlobalTheory.nonempty_cEmb_of_pos_nV | (intros; apply GlobalTheory.nonempty_cEmb_of_pos_nV <;> assumption)
