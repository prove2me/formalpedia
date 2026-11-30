-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormOnto.local_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:37:50.050873+00:00
-- url     : https://prove2.me/submissions/642b1664-eb5a-4814-ba7b-8f2a2680ace4

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_0a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapFirstProperty
import Theorems.hex_84.hex_52.Thm_GlobalTheory_CompanionTheory_NormOnto_field_norm_onto
import Theorems.hex_c2.hex_92.Thm_GlobalTheory_CompanionTheory_NormOnto_prod_range_stride
import Theorems.hex_f3.hex_bb.Thm_GlobalTheory_CompanionTheory_NormOnto_mem_pull_iter
import Theorems.hex_e6.hex_1e.Thm_GlobalTheory_CompanionTheory_NormOnto_pull_iter_period

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormOnto
variable {B : Type*} [CommRing B]
namespace GlobalTheory.CompanionTheory.NormOnto
theorem _root_.solution [Finite B] (T : RingAut B) (ℓ : ℕ) (hℓ : 0 < ℓ) (hT : T ^ ℓ = 1)
    (n : ℕ) (x y : Fin n → B)
    (hxy : ∀ j < ℓ, ∑ i, x i * (T ^ j) (y i) = if j = 0 then 1 else 0)
    (a : B) (ha : IsUnit a) (hfix : T a = a) (m : Ideal B) (hm : m.IsMaximal) :
    ∃ w : B, w ∉ m ∧ ∀ c : B, c - w ∈ m →
      (∀ i, ¬ Function.minimalPeriod (pull T) m ∣ i → c - 1 ∈ (pull T)^[i] m) →
      ∏ i ∈ range ℓ, (T ^ i) c - a ∈ m := by
  classical
  letI : Field (B ⧸ m) := Ideal.Quotient.field m
  haveI : Finite (B ⧸ m) := Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := m))
  set d := Function.minimalPeriod (pull T) m with hd
  have hper : Function.IsPeriodicPt (pull T) ℓ m := pull_iter_period T ℓ hT m
  have hdpos : 0 < d := Function.minimalPeriod_pos_of_mem_periodicPts ⟨ℓ, hℓ, hper⟩
  obtain ⟨e, he⟩ : d ∣ ℓ := hper.minimalPeriod_dvd
  have hepos : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h; omega
    · exact h
  have hdm : ∀ b, (T ^ d) b ∈ m ↔ b ∈ m := fun b => by
    rw [← mem_pull_iter, Function.iterate_minimalPeriod]
  have hmap : m = Ideal.map ((T ^ d : RingAut B) : B ≃+* B) m := by
    ext b
    rw [Ideal.mem_map_of_equiv]
    constructor
    · intro hb
      refine ⟨((T ^ d : RingAut B) : B ≃+* B).symm b, ?_, by simp⟩
      rw [← hdm]
      simpa using hb
    · rintro ⟨z, hz, rfl⟩
      exact (hdm z).2 hz
  let ρ : RingAut (B ⧸ m) := Ideal.quotientEquiv m m ((T ^ d : RingAut B) : B ≃+* B) hmap
  have hρ : ∀ (j : ℕ) (b : B), (ρ ^ j) (Ideal.Quotient.mk m b) =
      Ideal.Quotient.mk m ((T ^ (d * j)) b) := by
    intro j
    induction j with
    | zero => intro b; simp
    | succ j ih =>
      intro b
      rw [pow_succ', Nat.mul_succ, Nat.add_comm, pow_add]
      show ρ ((ρ ^ j) _) = _
      rw [ih]
      rfl
  have hρ1 : ρ ^ e = 1 := by
    ext z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [hρ, ← he, hT]
    rfl
  have hne : ∀ j, 0 < j → j < e → ρ ^ j ≠ 1 := by
    intro j hj0 hje h1
    have hlt : d * j < ℓ := by rw [he]; exact Nat.mul_lt_mul_of_pos_left hje hdpos
    have h0 := hxy (d * j) hlt
    rw [if_neg (Nat.mul_ne_zero hdpos.ne' hj0.ne')] at h0
    have h1' := hxy 0 hℓ
    rw [if_pos rfl] at h1'
    have hy : ∀ b, Ideal.Quotient.mk m ((T ^ (d * j)) b) = Ideal.Quotient.mk m b := by
      intro b
      rw [← hρ, h1]
      rfl
    have := congrArg (Ideal.Quotient.mk m) h0
    simp only [map_sum, map_mul, hy, map_zero] at this
    have h2 := congrArg (Ideal.Quotient.mk m) h1'
    simp only [map_sum, map_mul, pow_zero, map_one] at h2
    have h3 : ∀ i, Ideal.Quotient.mk m (((1 : RingAut B)) (y i)) = Ideal.Quotient.mk m (y i) :=
      fun i => rfl
    simp only [h3] at h2
    rw [this] at h2
    exact zero_ne_one h2
  have ha0 : Ideal.Quotient.mk m a ≠ 0 := by
    intro h
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.Quotient.eq_zero_iff_mem.1 h) ha)
  have hafix : ρ (Ideal.Quotient.mk m a) = Ideal.Quotient.mk m a := by
    have : (T ^ d) a = a := by
      have : ∀ k : ℕ, (T ^ k) a = a := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ']
          show T ((T ^ k) a) = a
          rw [ih, hfix]
      exact this d
    show Ideal.Quotient.mk m ((T ^ d) a) = _
    rw [this]
  obtain ⟨wb, hw0, hw⟩ := field_norm_onto ρ e hepos hρ1 hne _ ha0 hafix
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective wb
  refine ⟨w, fun h => hw0 (Ideal.Quotient.eq_zero_iff_mem.2 h), ?_⟩
  intro c hcw hc1
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_prod, he,
    prod_range_stride (fun i => Ideal.Quotient.mk m ((T ^ i) c)) d e hdpos, ← hw]
  · apply prod_congr rfl
    intro j _
    rw [← hρ, Ideal.Quotient.eq.2 hcw]
  · intro i hi
    have := (mem_pull_iter T i m (c - 1)).1 (hc1 i hi)
    rw [map_sub, map_one] at this
    have h := Ideal.Quotient.eq.2 this
    simpa using h
end GlobalTheory.CompanionTheory.NormOnto
