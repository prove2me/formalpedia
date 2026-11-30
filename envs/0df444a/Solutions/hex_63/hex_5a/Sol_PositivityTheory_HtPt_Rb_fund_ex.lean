-- Prove2me | solution 1 for PositivityTheory.HtPt.Rb.fund_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:51:01.18546+00:00
-- url     : https://prove2.me/submissions/480213a5-fa60-4188-ae4c-3c93bf6be9d9

import Mathlib
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
import Definitions.hex_d3.hex_15.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbFund
import Theorems.hex_cc.hex_f1.Thm_PositivityTheory_HtPt_Rb_exists_root_near
import Theorems.hex_c3.hex_5e.Thm_PositivityTheory_HtPt_Rb_exists_embedding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rb
open GlobalTheory.CompanionTheory.Ar.GR.FundGen Polynomial
namespace PositivityTheory.HtPt.Rb
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p] (f : ℕ), Fintype.card F = p ^ f → ∃ σ : MulChar F R, (∀ a b, σ (a + b) - σ a - σ b ∈ Ideal.span {(p : R)}) := by
  intro p _ C _ _ _ v R _ _ hv hp F _ _ _ _ f hc
  obtain ⟨φ⟩ := exists_embedding p v R hv hp F
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (φ (g : F))
  have hN : Fintype.card Fˣ ≠ 0 := Fintype.card_ne_zero
  have hgN : (g : F) ^ Fintype.card Fˣ = 1 := by
    rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
  have hsm : r ^ Fintype.card Fˣ - 1 ∈ mIdeal v R hv := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hr, ← map_pow, hgN, map_one, map_one,
      sub_self]
  obtain ⟨z, hz, hrz⟩ := exists_root_near v (X ^ Fintype.card Fˣ - Polynomial.C 1)
    (monic_X_pow_sub_C 1 hN) (algebraMap R C r) (by
      rw [mem_mIdeal] at hsm
      simpa using hsm)
  have hz1 : v z ≤ 1 := by
    have : z = algebraMap R C r - (algebraMap R C r - z) := by ring
    rw [this]
    exact v.map_sub_le (hv.map_le_one r) hrz.le
  obtain ⟨ζ, rfl⟩ := hv.exists_of_le_one hz1
  have hζ : ζ ^ Fintype.card Fˣ = 1 := by
    apply hv.hom_inj
    have := hz
    simp only [eval_sub, eval_pow, eval_X, eval_C] at this
    rw [map_pow, map_one]
    exact sub_eq_zero.1 this
  have hζg : Ideal.Quotient.mk (mIdeal v R hv) ζ = φ (g : F) := by
    rw [← hr]
    symm
    rw [Ideal.Quotient.eq, mem_mIdeal, map_sub]
    exact hrz
  let ζu : Rˣ := Units.ofPowEqOne ζ _ hζ hN
  have hζu : ζu ∈ rootsOfUnity (Fintype.card Fˣ) R := by
    rw [mem_rootsOfUnity]
    exact Units.pow_ofPowEqOne hζ hN
  let σ : MulChar F R := MulChar.ofRootOfUnity hζu hg
  have hσg : σ (g : F) = ζ := MulChar.ofRootOfUnity_spec hζu hg
  have hσφ : ∀ a, Ideal.Quotient.mk (mIdeal v R hv) (σ a) = φ a := by
    intro a
    by_cases ha : a = 0
    · rw [ha, MulChar.map_zero, map_zero, map_zero]
    · obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers.2 (hg (Units.mk0 a ha)))
      have hk' : (g : F) ^ k = a := by
        have := congrArg Units.val hk
        simpa using this
      rw [← hk', map_pow, map_pow, hσg, hζg, map_pow]
  refine ⟨σ, fun a b => ?_⟩
  set μ := σ (a + b) - σ a - σ b with hμ
  have hμm : v (algebraMap R C μ) < 1 := by
    rw [← mem_mIdeal v R hv, ← Ideal.Quotient.eq_zero_iff_mem, hμ, map_sub, map_sub, hσφ, hσφ,
      hσφ, map_add]
    ring
  have hp0 : 0 < v (p : C) := by
    rw [pos_iff_ne_zero, v.ne_zero_iff]
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hp0 hμm
  have hf : f ≠ 0 := by
    rintro rfl
    have := Fintype.one_lt_card (α := F)
    simp [hc] at this
  have hkle : k ≤ p ^ (f * k) :=
    (Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hf)).trans
      (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have hdvd : (p : R) ∣ μ ^ p ^ (f * k) := by
    rw [hv.dvd_iff_le, map_pow, map_pow, map_natCast]
    exact (pow_le_pow_right_of_le_one' hμm.le hkle).trans hk.le
  have hfix : ∀ c : F, σ c ^ p ^ (f * k) = σ c := by
    intro c
    rw [← map_pow, pow_mul, ← hc, FiniteField.pow_card_pow]
  haveI : CharP (R ⧸ Ideal.span {(p : R)}) p := CharP.quotient R p (by
    intro hu
    have := hv.one_of_isUnit hu
    rw [map_natCast] at this
    exact hp.ne this)
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have h0 : Ideal.Quotient.mk (Ideal.span {(p : R)}) μ ^ p ^ (f * k) = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact hdvd
  have hfix' : ∀ c : F, Ideal.Quotient.mk (Ideal.span {(p : R)}) (σ c) ^ p ^ (f * k) =
      Ideal.Quotient.mk (Ideal.span {(p : R)}) (σ c) := fun c => by rw [← map_pow, hfix]
  rw [hμ, map_sub, map_sub, sub_pow_char_pow, sub_pow_char_pow, hfix', hfix', hfix'] at h0
  rw [hμ, map_sub, map_sub]
  exact h0
end PositivityTheory.HtPt.Rb
