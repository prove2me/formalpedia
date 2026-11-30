-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.DesignMultiplication.bridge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:17:20.305766+00:00
-- url     : https://prove2.me/submissions/61ee1aba-3fbd-4ee5-861a-1c567cd7ee60

import Mathlib
import Definitions.hex_30.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AEConst
import Definitions.hex_5d.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PDesign
import Theorems.hex_a8.hex_43.Thm_PositivityTheory_KB_SpectralGap_DesignMultiplication_rel_out

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.DesignMultiplication
open Finset
namespace PositivityTheory.KB.SpectralGap.DesignMultiplication
theorem _root_.solution {Γ : Type*} [Group Γ] (H N : Subgroup Γ) [N.Normal] (hNH : N ≤ H) (hH : H.index ≠ 0)
    [Fintype (Γ ⧸ N)] (φ : Γ → ℝ) (hφ : ∀ h ∈ H, ∀ k, φ (h * k) = φ k) :
    (H.index : ℝ)⁻¹ * ∑ᶠ c : Quotient (QuotientGroup.rightRel H), φ c.out =
      (Fintype.card (Γ ⧸ N) : ℝ)⁻¹ * ∑ q : Γ ⧸ N, φ q.out := by
  classical
  let π : (Γ ⧸ N) → Quotient (QuotientGroup.rightRel H) :=
    fun q => Quotient.mk (QuotientGroup.rightRel H) q.out
  have hrel : ∀ a b : Γ, (Quotient.mk (QuotientGroup.rightRel H) a = Quotient.mk _ b) ↔ b * a⁻¹ ∈ H := by
    intro a b
    rw [Quotient.eq]
    exact QuotientGroup.rightRel_apply
  have hπ : ∀ g : Γ, π (g : Γ ⧸ N) = Quotient.mk _ g := by
    intro g
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N g
    show Quotient.mk _ (g : Γ ⧸ N).out = _
    rw [hn, hrel, show g * (g * (n : Γ))⁻¹ = g * (n : Γ)⁻¹ * g⁻¹ by group]
    exact hNH (‹N.Normal›.conj_mem _ (N.inv_mem n.2) g)
  have hsurj : Function.Surjective π := fun c =>
    ⟨(c.out : Γ ⧸ N), by rw [hπ]; exact Quotient.out_eq c⟩
  haveI : Fintype (Quotient (QuotientGroup.rightRel H)) := Fintype.ofSurjective π hsurj
  have hψ : ∀ q : Γ ⧸ N, φ q.out = φ (π q).out := fun q => (rel_out H φ hφ q.out).symm
  have hπmul : ∀ q t x : Γ ⧸ N, π q = π x → π (q * t) = π (x * t) := by
    intro q t x h
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective t
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hπ, hπ]
    rw [hπ, hπ, hrel] at h
    rw [hrel, show d * b * (a * b)⁻¹ = d * a⁻¹ by group]
    exact h
  set r := (Finset.univ.filter (fun q : Γ ⧸ N => π q = π 1)).card with hr
  have hfib : ∀ c, (Finset.univ.filter (fun q : Γ ⧸ N => π q = c)).card = r := by
    intro c
    obtain ⟨t, rfl⟩ := hsurj c
    symm
    refine Finset.card_nbij' (fun q => q * t) (fun q => q * t⁻¹) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hq ⊢
      simpa using hπmul q t 1 hq
    · intro q hq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hq ⊢
      simpa using hπmul q t⁻¹ t hq
    · intro q _
      simp
    · intro q _
      simp
  have hsum : ∑ q : Γ ⧸ N, φ q.out
      = r * ∑ c : Quotient (QuotientGroup.rightRel H), φ c.out := by
    calc ∑ q : Γ ⧸ N, φ q.out = ∑ q : Γ ⧸ N, φ (π q).out := Finset.sum_congr rfl fun q _ => hψ q
      _ = ∑ c : Quotient (QuotientGroup.rightRel H),
            ∑ q ∈ Finset.univ.filter (fun q : Γ ⧸ N => π q = c), φ (π q).out :=
          (Finset.sum_fiberwise _ π _).symm
      _ = ∑ c : Quotient (QuotientGroup.rightRel H),
            ∑ q ∈ Finset.univ.filter (fun q : Γ ⧸ N => π q = c), φ c.out :=
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun q hq => by
            rw [(Finset.mem_filter.1 hq).2]
      _ = ∑ c : Quotient (QuotientGroup.rightRel H), (r : ℝ) * φ c.out := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_const, hfib c, nsmul_eq_mul]
      _ = r * ∑ c : Quotient (QuotientGroup.rightRel H), φ c.out := (Finset.mul_sum _ _ _).symm
  have hcard : Fintype.card (Γ ⧸ N) = r * Fintype.card (Quotient (QuotientGroup.rightRel H)) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hindex : H.index = Fintype.card (Quotient (QuotientGroup.rightRel H)) := by
    rw [Subgroup.index_eq_card, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm
  have hr0 : (r : ℝ) ≠ 0 := by
    have h1 : (1 : Γ ⧸ N) ∈ Finset.univ.filter (fun q : Γ ⧸ N => π q = π 1) := by simp
    exact_mod_cast (Finset.card_pos.2 ⟨1, h1⟩).ne'
  rw [finsum_eq_sum_of_fintype, hsum, hcard, hindex]
  push_cast
  field_simp
end PositivityTheory.KB.SpectralGap.DesignMultiplication
