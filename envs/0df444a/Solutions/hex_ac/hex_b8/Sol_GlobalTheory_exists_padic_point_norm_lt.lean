-- Prove2me | solution 1 for GlobalTheory.exists_padic_point_norm_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:13:47.097725+00:00
-- url     : https://prove2.me/submissions/132884d6-4cdb-4f0f-aee7-12ae1b085781

import Mathlib
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueExtensionOfForallNormLeOne
import Theorems.hex_b1.hex_7d.Thm_GlobalTheory_finiteType_int_of_finiteType
import Theorems.hex_72.hex_1c.Thm_GlobalTheory_exists_padic_point_forall_ge
import Theorems.hex_36.hex_fe.Thm_GlobalTheory_mem_maximalIdeal_integralClosure_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open IsLocalRing
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
  [Algebra.FiniteType ℤ A]
namespace GlobalTheory
theorem _root_.solution (m : Ideal A) [m.IsMaximal] (hp : (p : A) ∈ m)
    (L : Type*) [CommRing L] [Algebra A L] [IsLocalization.AtPrime L m] [IsIntegrallyClosed L]
    {b c f : A} (hc : c ≠ 0) (hf : f ≠ 0) (h : ∀ s ∉ m, ¬ c ∣ s * b) :
    ∃ K₀ : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] K₀ ∧
      ∀ (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K], K₀ ≤ K →
        ∃ y : A →+* integralClosure ℤ_[p] K,
          (maximalIdeal (integralClosure ℤ_[p] K)).comap y = m ∧ y f ≠ 0 ∧
            ‖((y c : K) : PadicAlgCl p)‖ < ‖((y b : K) : PadicAlgCl p)‖ := by
  have hm := (inferInstance : m.IsMaximal).ne_top
  have h1m : (1 : A) ∉ m := (Ideal.ne_top_iff_one m).mp hm
  have hb : b ≠ 0 := by
    rintro rfl
    exact h 1 h1m (by simp)
  haveI : IsDomain L := IsLocalization.isDomain_of_atPrime L m
  let F := FractionRing L
  have hinj : Function.Injective (algebraMap A F) := by
    rw [IsScalarTower.algebraMap_eq A L F]
    exact (IsFractionRing.injective L F).comp
      (IsLocalization.injective L m.primeCompl_le_nonZeroDivisors)
  have hne : ∀ {x : A}, x ≠ 0 → algebraMap A F x ≠ 0 := fun hx h0 =>
    hx (hinj (h0.trans (map_zero _).symm))
  set ψ : F := algebraMap A F c / algebraMap A F b with hψ
  have hψ0 : ψ ≠ 0 := div_ne_zero (hne hc) (hne hb)
  let B := Algebra.adjoin A {ψ}
  let ψ' : B := ⟨ψ, Algebra.subset_adjoin rfl⟩
  have hJ : m.map (algebraMap A B) ⊔ Ideal.span {ψ'} ≠ ⊤ := by
    intro heq
    letI := invertibleOfNonzero hψ0
    obtain ⟨q, hq, hqx⟩ :=
      Algebra.exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top ψ _ hm heq
    have hs : q.leadingCoeff ∉ m := fun h' => h1m (by simpa using sub_mem h' hq)
    have hint : IsIntegral L (q.leadingCoeff • ⅟ψ) :=
      (isIntegral_leadingCoeff_smul q _ hqx).tower_top
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
    obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.surj m.primeCompl z
    refine h (t * q.leadingCoeff) (m.primeCompl.mul_mem t.2 hs) ⟨a, hinj ?_⟩
    have e := congrArg (algebraMap L F) hat
    rw [map_mul, hz, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      invOf_eq_inv, hψ, inv_div, Algebra.smul_def] at e
    simp only [map_mul] at e ⊢
    rw [div_eq_mul_inv] at e
    linear_combination algebraMap A F c * e - algebraMap A F t * algebraMap A F q.leadingCoeff *
      algebraMap A F b * mul_inv_cancel₀ (hne hc)
  obtain ⟨m₁, hm₁, hle⟩ := Ideal.exists_le_maximal _ hJ
  have hinjB : Function.Injective (algebraMap A B) := fun x x' e => hinj (congrArg Subtype.val e)
  haveI : CharZero B := charZero_of_injective_algebraMap hinjB
  haveI : Algebra.FiniteType A B := .adjoin_of_finite (Set.finite_singleton ψ)
  haveI := finiteType_int_of_finiteType A B
  have hcom : m₁.comap (algebraMap A B) = m :=
    ((inferInstance : m.IsMaximal).eq_of_le (Ideal.comap_ne_top _ hm₁.ne_top)
      (Ideal.map_le_iff_le_comap.mp (le_sup_left.trans hle))).symm
  obtain ⟨K₀, hK₀, H⟩ := exists_padic_point_forall_ge (p := p) m₁
    (by rw [← map_natCast (algebraMap A B), ← Ideal.mem_comap, hcom]; exact hp)
    (f := algebraMap A B (f * b))
    (fun h0 => mul_ne_zero hf hb (hinjB (h0.trans (map_zero _).symm)))
  refine ⟨K₀, hK₀, fun K _ hK => ?_⟩
  obtain ⟨y, hy, hyf⟩ := H K hK
  rw [map_mul, map_mul] at hyf
  refine ⟨y.comp (algebraMap A B), by rw [← Ideal.comap_comap, hy, hcom],
    left_ne_zero_of_mul hyf, ?_⟩
  have hψm : y ψ' ∈ maximalIdeal (integralClosure ℤ_[p] K) := by
    rw [← Ideal.mem_comap, hy]
    exact hle (Ideal.mem_sup_right (Ideal.subset_span rfl))
  rw [mem_maximalIdeal_integralClosure_iff] at hψm
  have e : algebraMap A B c = ψ' * algebraMap A B b :=
    Subtype.ext (div_mul_cancel₀ _ (hne hb)).symm
  have hb' : ((y (algebraMap A B b) : K) : PadicAlgCl p) ≠ 0 := by
    exact_mod_cast right_ne_zero_of_mul hyf
  simp only [RingHom.comp_apply]
  rw [e, map_mul]
  push_cast
  rw [norm_mul]
  exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hb') hψm
end GlobalTheory
