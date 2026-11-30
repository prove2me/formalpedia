-- Prove2me | solution 1 for GlobalTheory.Published.PoitouTate.Model.exists_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:01:26.948107+00:00
-- url     : https://prove2.me/submissions/ca85ab92-bcff-4145-8d7e-700c2559e2f1

import Mathlib
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_0a.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CardH2GaussianField_d26bba19cb1ae273
import Theorems.hex_70.hex_1b.Thm_GlobalTheory_Published_PoitouTate_Model_exists_pow_normV
import Theorems.hex_63.hex_f1.Thm_ReciprocityTheory_Gal_eq_of_pow_eq_one
import Theorems.hex_2f.hex_31.Thm_ReciprocityTheory_Gal_isOpen_setOf_apply
import Theorems.hex_86.hex_ea.Thm_ReciprocityTheory_Gal_valuation_eq_one_of_pow_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.PoitouTate GlobalTheory.Published.PoitouTate.Model
namespace GlobalTheory.Published.PoitouTate.Model
theorem _root_.solution {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)}
    (hA : IsPlaceOver A v) {n : ℕ} (hn : 2 ≤ n) :
    ∃ χ : Dec (F := F) A → ZMod n, (∀ g h, χ (g * h) = χ g + χ h) ∧ Continuous χ ∧
      (∀ g : Dec (F := F) A, (g : G F Ω) ∈ Ine (F := F) A → χ g = 0) ∧
      ∀ g : Dec (F := F) A, IsFrob (F := F) A (normV v) (g : G F Ω) → χ g = 1 := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have : NeZero n := ⟨by omega⟩
  haveI : Finite (𝓞 F ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  haveI : Nontrivial (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.nontrivial_iff.2 v.isPrime.ne_top
  set q := normV v with hq
  have hq2 : 2 ≤ q := Finite.one_lt_card (α := 𝓞 F ⧸ v.asIdeal)
  have hqv : A.valuation (q : Ω) < 1 := by
    have : ((q : ℕ) : 𝓞 F) ∈ v.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
      letI : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
      have : q = Fintype.card (𝓞 F ⧸ v.asIdeal) := Nat.card_eq_fintype_card
      rw [this]; exact Nat.cast_card_eq_zero _
    simpa using (hA _).2 this
  have hlt : ∀ i < n, q ^ i < q ^ n - 1 := fun i hi => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 : q ^ i ≤ q ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : q ^ 1 ≤ q ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : q ^ m * 2 ≤ q ^ (m + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hq2
    rw [pow_one] at h2; omega
  obtain ⟨N, hN⟩ : ∃ N, q ^ n = N + 1 := ⟨q ^ n - 1, by have := hlt 0 (by omega); omega⟩
  have hN0 : N ≠ 0 := by have := hlt 0 (by omega); omega
  have hNv : ¬ A.valuation (N : Ω) < 1 := fun h => by
    have e : (1 : Ω) = (q : Ω) ^ n - N := by
      rw [← Nat.cast_pow, hN]; push_cast; ring
    have h2 : A.valuation ((q : Ω) ^ n) < 1 := by
      rw [map_pow]; exact pow_lt_one₀ zero_le hqv (by omega)
    have := Valuation.map_sub_lt _ h2 h
    rw [← e, map_one] at this
    exact lt_irrefl _ this
  have : NeZero N := ⟨hN0⟩
  have : NeZero ((N : ℕ) : Ω) := ⟨Nat.cast_ne_zero.mpr hN0⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω N
  have hpw : ∀ m : ℕ, (ξ ^ m) ^ N = 1 := fun m => by
    rw [← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow]
  have hg : ∀ g : G F Ω, g ξ ^ N = 1 := fun g => by rw [← map_pow, hξ.pow_eq_one, map_one]
  have hper : ∀ a : ℕ, ξ ^ (q ^ (n * a)) = ξ := fun a => by
    induction a with
    | zero => simp
    | succ a ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hN, pow_succ, hξ.pow_eq_one, one_mul]
  have hval : ∀ m : ℕ, ξ ^ (q ^ (m : ZMod n).val) = ξ ^ (q ^ m) := fun m => by
    rw [ZMod.val_natCast]
    conv_rhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, hper]
  have inj : ∀ a b : ZMod n, ξ ^ (q ^ a.val) = ξ ^ (q ^ b.val) → a = b := fun a b e => by
    have ha := hlt _ (ZMod.val_lt a)
    have hb := hlt _ (ZMod.val_lt b)
    exact ZMod.val_injective _ (Nat.pow_right_injective hq2
      (hξ.pow_inj (show q ^ a.val < N by omega) (show q ^ b.val < N by omega) e))
  have ex : ∀ g : Dec (F := F) A, ∃ k : ZMod n, (g : G F Ω) ξ = ξ ^ (q ^ k.val) := fun g => by
    obtain ⟨i, hi⟩ := exists_pow_normV hA g hN0 hξ.pow_eq_one
    exact ⟨i, by rw [hval]; exact eq_of_pow_eq_one A hNv (hg _) (hpw _) hi⟩
  choose χ hχ using ex
  have hξA : A.valuation ξ ≤ 1 := (valuation_eq_one_of_pow_eq_one A hN0 hξ.pow_eq_one).le
  refine ⟨χ, fun g h => inj _ _ ?_, ?_, fun g hg' => inj _ _ ?_, fun g hg' => inj _ _ ?_⟩
  · rw [← hχ, Subgroup.coe_mul, AlgEquiv.mul_apply, hχ h, map_pow, hχ g, ← pow_mul, ← pow_add,
      ← hval (_ + _)]
    congr 3
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
  · refine (IsLocallyConstant.iff_eventually_eq χ).2 (fun g => ?_) |>.continuous
    have ho := (isOpen_setOf_apply (F := F) ξ (fun t => t = (g : G F Ω) ξ)).preimage
      (continuous_subtype_val (p := fun σ => σ ∈ Dec (F := F) A))
    filter_upwards [ho.mem_nhds (x := g) rfl] with σ hσ
    apply inj
    rw [← hχ, ← hχ]; exact hσ
  · rw [← hχ, ZMod.val_zero, pow_zero, pow_one]
    exact eq_of_pow_eq_one A hNv (hg _) hξ.pow_eq_one (hg'.2 ξ hξA)
  · rw [← hχ, ← Nat.cast_one, hval, pow_one]
    exact eq_of_pow_eq_one A hNv (hg _) (hpw _) (hg'.2 ξ hξA)
end GlobalTheory.Published.PoitouTate.Model
