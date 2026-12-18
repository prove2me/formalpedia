-- Prove2me | solution 1 for SteeringCondExp.corollary_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:29:08.115729+00:00
-- url     : https://prove2.me/submissions/a8350a46-64ae-41d0-b5df-f557be03a826

import Mathlib
import Definitions.hex_c2.hex_02.Def_SteeringCondExp_Operators
import Theorems.hex_d8.hex_d6.Thm_SteeringCondExp_lemma_7

open scoped InnerProductSpace ComplexOrder

open SteeringCondExp
/-- Corollary 8 (arXiv:2608.10783v1, p. 14): let `A, B ⊂ B(H)` be commuting von Neumann
algebras, `Ω ∈ H` a state vector and `{ω_{A,x}}` an ensemble on `A` with `Σ_x ω_{A,x} = ω_A`.
Then `B` can steer `{ω_{A,x}}` relative to `Ω` iff the ensemble extends to an ensemble
`{ω_{B′,x}}` on `B′` with `ω_{B′,x}|_A = ω_{A,x}` and `Σ_x ω_{B′,x} = ω_{B′}`. -/
theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (A B : VonNeumannAlgebra H) (hAB : A ≤ B.commutant) (Ω : H) (hΩ : ‖Ω‖ = 1)
    {ι : Type} [Countable ι] (ωA : ι → (H →L[ℂ] H) → ℂ)
    (hωA : IsEnsembleOn (A : Set (H →L[ℂ] H)) ωA (vecState Ω)) :
    SteersEnsemble (B : Set (H →L[ℂ] H)) (A : Set (H →L[ℂ] H)) 1 (vecState Ω) ωA ↔
      ∃ ωB : ι → (H →L[ℂ] H) → ℂ,
        IsEnsembleOn (B.commutant : Set (H →L[ℂ] H)) ωB (vecState Ω) ∧
          ∀ x, ∀ a ∈ A, ωB x a = ωA x a := by
  constructor
  · -- a steering POVM gives the extension `ω_{B',x} = ω((·) b_x)`
    rintro ⟨b, ⟨hbmem, hbsum⟩, hb⟩
    refine ⟨fun x c => vecState Ω (c * b x), ⟨fun x => ?_, fun c hc => ?_⟩,
      fun x a ha => (hb x a ha).symm⟩
    · -- normality: `ω(c b_x) = ⟨√b_x Ω, c √b_x Ω⟩` for `c ∈ B'`
      set s : H →L[ℂ] H := CFC.sqrt (b x) with hsdef
      have hsa : IsSelfAdjoint s := (CFC.sqrt_nonneg (b x)).isSelfAdjoint
      have hss : s * s = b x := CFC.sqrt_mul_sqrt_self (b x) (hbmem x).2
      refine ⟨fun n => if n = 0 then s Ω else 0, ?_, fun c hc => ?_⟩
      · apply summable_of_ne_finset_zero (s := {0})
        intro n hn
        simp only [Finset.mem_singleton] at hn
        simp [hn]
      · have hcomm : Commute (b x) c := by
          have := VonNeumannAlgebra.mem_commutant_iff.mp hc (b x) (hbmem x).1
          exact this
        have hsc : Commute s c := by
          rw [hsdef]
          exact hcomm.cfcₙ_nnreal NNReal.sqrt
        have hval : ⟪s Ω, c (s Ω)⟫_ℂ = vecState Ω (c * b x) := by
          rw [vecState, ← hsa.star_eq, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
            hsa.star_eq, ← hss]
          congr 1
          show (s * c) (s Ω) = (c * (s * s)) Ω
          rw [hsc.eq]
          rfl
        beta_reduce
        rw [← hval]
        convert hasSum_ite_eq 0 (⟪s Ω, c (s Ω)⟫_ℂ) using 1
        funext n
        split_ifs with h <;> simp
    · -- the sum: `Σ_x ω(c b_x) = ω(c)` by strong convergence of the POVM
      have h := (hbsum Ω).mapL ((innerSL ℂ Ω).comp c)
      simpa [vecState] using h
  · -- an extension gives steering, by Lemma 7 applied to `B'` (whose commutant is `B`)
    rintro ⟨ωB, hωB, hext⟩
    have h7 := SteeringCondExp.lemma_7 B.commutant Ω hΩ
    rw [VonNeumannAlgebra.commutant_commutant] at h7
    obtain ⟨b, hbPOVM, hb⟩ := h7 ι ωB hωB
    exact ⟨b, hbPOVM, fun x a ha => by rw [← hext x a ha]; exact hb x a (hAB ha)⟩
