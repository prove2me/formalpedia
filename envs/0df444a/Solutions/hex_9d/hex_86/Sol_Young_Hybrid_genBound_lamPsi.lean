-- Prove2me | solution 1 for Young.Hybrid.genBound_lamPsi
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:45:50.717979+00:00
-- url     : https://prove2.me/submissions/305de877-d790-4ab7-adea-c79d32a6209e

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_84.hex_37.Thm_Young_Hybrid_isPrimitive_prodChar
import Theorems.hex_e5.hex_d8.Thm_Young_Hybrid_mem_moduli
import Theorems.hex_8d.hex_da.Thm_Young_Hybrid_prodChar_injective_left
import Theorems.hex_b7.hex_92.Thm_Young_Hybrid_youngBound_iff
import Mathlib

/-!
# Monotonicity of `Δ` in `Q` (Young's Lemma 2.2)

If `Ps` is a set of primes `p ≥ P > 2`, none dividing `k`, with
`|Ps| log P ≥ 2 (log N + 2 log Q)`, and `Δ(Qp, k, T, N) ≤ D` for every `p ∈ Ps`, then
`Δ(Q, k, T, N) ≤ 4D` (`youngBound_of_mul_prime_Q`).

The proof is Young's, in the dual form: average over `p ∈ Ps`; the pairs with `p ∣ ab` and the
moduli with `p ∣ q` are rare and cost at most `Δ(Q, k, T, N)/2`; for the rest, fix one primitive
`ψ` mod `p`.  Multiplying by `ψ(a) \bar ψ(b)` (of modulus `1` when `p ∤ ab`) turns `λ_{χθ}` into
`λ_{(χψ)θ}`, and `(q, χ) ↦ (qp, χψ)` maps the family at level `Q` injectively into the family at
level `Qp` (`isPrimitive_prodChar`, `prodChar_injective_left`).  Unlike Young, we need only one
`ψ` for each `p`.
-/

open Finset MeasureTheory

namespace Young.Hybrid

variable {k : ℕ} {Θ : ThetaSel}

/-! ### Generalities on the family -/













/-! ### Twisting by `ψ` mod `p` -/











theorem mem_moduli_mul {Q : ℝ} {p q : ℕ} (hp : p.Prime) (hpk : ¬ p ∣ k) (hq : q ∈ moduli Q k) :
    q * p ∈ moduli (Q * p) k := by
  obtain ⟨hq1, hqQ, hQq, hqk⟩ := mem_moduli hq
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  unfold moduli
  rw [mem_filter, mem_Icc]
  refine ⟨⟨Nat.one_le_iff_ne_zero.2 (mul_ne_zero (by omega) hp.ne_zero), Nat.le_floor ?_⟩, ?_, ?_⟩
  · push_cast; exact mul_le_mul_of_nonneg_right hqQ hp0.le
  · push_cast
    have := mul_lt_mul_of_pos_right hQq hp0
    linarith
  · exact Nat.coprime_mul_iff_left.2 ⟨hqk, (Nat.Prime.coprime_iff_not_dvd hp).2 hpk⟩



/-! ### The argument -/





end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid
variable {k : ℕ} {Θ : ThetaSel}

/-- The twisted family at level `Q` sits inside the family at level `Qp`. -/
theorem solution {Q T N D : ℝ} {p : ℕ} (hp : p.Prime) (hpk : ¬ p ∣ k)
    {ψ : DirichletCharacter ℂ p} (hψ : ψ.IsPrimitive) (h : YoungBound Θ (Q * p) k T N D) :
    GenBound ((moduli Q k).filter (fun q ↦ ¬ p ∣ q)) k T N (lamPsi Θ ψ) D := by
  classical
  intro α
  refine le_trans ?_ (youngBound_iff.1 h α)
  have : NeZero p := ⟨hp.ne_zero⟩
  set g : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ :=
    fun q χ θ ↦ ∫ t in dyadic T, ‖primalSum N α (lamK Θ k) q χ θ t‖ ^ 2 with hg
  have hg0 : ∀ q χ θ, 0 ≤ g q χ θ := fun _ _ _ ↦ setIntegral_nonneg_of_ae_restrict
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  set G : ℕ → ℝ := fun q ↦ ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
    ∑ θ : DirichletCharacter ℂ k, g q χ θ with hG
  have hG0 : ∀ q, 0 ≤ G q := fun q ↦ sum_nonneg fun χ _ ↦ sum_nonneg fun θ _ ↦ hg0 q χ θ
  have e : genSum (moduli (Q * p) k) k T N (lamK Θ k) α = ∑ q ∈ moduli (Q * p) k, G q := rfl
  rw [e]
  unfold genSum fam
  set S := (moduli Q k).filter (fun q ↦ ¬ p ∣ q)
  have step1 : ∀ q ∈ S, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
      ∑ θ : DirichletCharacter ℂ k,
        ∫ t in dyadic T, ‖primalSum N α (lamPsi Θ ψ) q χ θ t‖ ^ 2 ≤ G (q * p) := by
    intro q hq
    rw [mem_filter] at hq
    have hq1 := (mem_moduli hq.1).1
    have : NeZero q := ⟨by omega⟩
    have hqp : Nat.Coprime q p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hq.2).symm
    have hinj : Set.InjOn (fun χ : DirichletCharacter ℂ q ↦ prodChar χ ψ)
        ((univ.filter (·.IsPrimitive) : Finset (DirichletCharacter ℂ q)) : Set _) :=
      fun χ _ χ' _ h ↦ prodChar_injective_left hqp ψ h
    calc ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, ∑ θ : DirichletCharacter ℂ k,
          ∫ t in dyadic T, ‖primalSum N α (lamPsi Θ ψ) q χ θ t‖ ^ 2
        = ∑ χ' ∈ (univ.filter (·.IsPrimitive) : Finset (DirichletCharacter ℂ q)).image
            (fun χ ↦ prodChar χ ψ), ∑ θ : DirichletCharacter ℂ k, g (q * p) χ' θ := by
          rw [sum_image hinj]; rfl
      _ ≤ G (q * p) := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun χ' _ _ ↦
            sum_nonneg fun θ _ ↦ hg0 _ χ' θ
          intro χ' hχ'
          obtain ⟨χ, hχ, rfl⟩ := mem_image.1 hχ'
          exact mem_filter.2 ⟨mem_univ _, isPrimitive_prodChar hqp (mem_filter.1 hχ).2 hψ⟩
  refine (sum_le_sum step1).trans ?_
  have hinj : Set.InjOn (fun q ↦ q * p) (S : Set ℕ) :=
    fun a _ b _ h ↦ Nat.eq_of_mul_eq_mul_right hp.pos h
  rw [← sum_image (f := G) hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ ↦ hG0 q
  intro q' hq'
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hq'
  exact mem_moduli_mul hp hpk (mem_filter.1 hq).1
