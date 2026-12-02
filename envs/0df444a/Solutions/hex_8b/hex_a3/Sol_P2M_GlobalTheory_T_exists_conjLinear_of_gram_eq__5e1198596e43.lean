-- Prove2me | solution 1 for P2M_GlobalTheory_T_exists_conjLinear_of_gram_eq__5e1198596e43
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:24:56.7261+00:00
-- url     : https://prove2.me/submissions/70964658-132d-477a-8635-abc32c850f19

import Definitions.hex_7c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsConjLinearOfGramEq
import Definitions.hex_ac.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsConjLinearOfGramEqStatement
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.Forms Formalism.UG Matrix NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] (M : Type) [AddCommGroup M] [Module ℂ M] (N : M → M → ℂ) (I : Type) (a : I → W) (b : I → M), (∀ p p' q, N (p + p') q = N p q + N p' q) → (∀ (c : ℂ) p q, N (c • p) q = c * N p q) → (∀ p q, N q p = star (N p q)) → (∀ p, N p p = 0 → p = 0) → Submodule.span ℂ (Set.range a) = ⊤ → (∀ i j, N (b j) (b i) = ⟪a j, a i⟫_ℂ) → ∃ Jm : W →ₗ⋆[ℂ] M, (∀ i, Jm (a i) = b i) ∧ ∀ ξ η, N (Jm η) (Jm ξ) = ⟪η, ξ⟫_ℂ  := by
  intro W _ _ M _ _ N I a b hadd hsmul hherm hpos hspan hgram
  classical
  have h2 : ∀ p q, N p q = star (N q p) := fun p q => hherm q p
  have N_add2 : ∀ p q q', N p (q + q') = N p q + N p q' := by
    intro p q q'
    rw [h2 p (q + q'), hadd, star_add, ← h2 p q, ← h2 p q']
  have N_smul2 : ∀ (z : ℂ) p q, N p (z • q) = star z * N p q := by
    intro z p q
    rw [h2 p (z • q), hsmul, star_mul, ← h2 p q, mul_comm]
  have N_zero1 : ∀ q, N 0 q = 0 := by
    intro q
    have := hsmul 0 0 q
    simpa using this
  have N_zero2 : ∀ p, N p 0 = 0 := by
    intro p
    rw [h2 p 0, N_zero1, star_zero]
  let Φ : (I →₀ ℂ) →ₗ[ℂ] W := Finsupp.linearCombination ℂ a
  let Ψ : (I →₀ ℂ) → M := fun c =>
    Finsupp.linearCombination ℂ b (Finsupp.mapRange (starRingEnd ℂ) (map_zero _) c)
  have Ψ_zero : Ψ 0 = 0 := by simp [Ψ]
  have Ψ_add : ∀ c d, Ψ (c + d) = Ψ c + Ψ d := by
    intro c d
    simp only [Ψ]
    rw [Finsupp.mapRange_add (fun x y => map_add _ x y), map_add]
  have Ψ_smul : ∀ (z : ℂ) c, Ψ (z • c) = star z • Ψ c := by
    intro z c
    simp only [Ψ]
    have : Finsupp.mapRange (starRingEnd ℂ) (map_zero _) (z • c) =
        (starRingEnd ℂ z) • Finsupp.mapRange (starRingEnd ℂ) (map_zero _) c := by
      ext i; simp
    rw [this, map_smul]; rfl
  have Ψ_single : ∀ i x, Ψ (Finsupp.single i x) = star x • b i := by
    intro i x
    simp [Ψ]
  have Φ_single : ∀ i x, Φ (Finsupp.single i x) = x • a i := by
    intro i x; simp [Φ]
  have key : ∀ c d, N (Ψ c) (Ψ d) = ⟪Φ c, Φ d⟫_ℂ := by
    intro c d
    induction c using Finsupp.induction_linear with
    | zero => simp [Ψ_zero, N_zero1]
    | add c1 c2 e1 e2 => rw [Ψ_add, map_add, hadd, inner_add_left, e1, e2]
    | single i x =>
      induction d using Finsupp.induction_linear with
      | zero => simp [Ψ_zero, N_zero2]
      | add d1 d2 e1 e2 => rw [Ψ_add, map_add, N_add2, inner_add_right, e1, e2]
      | single j y =>
        rw [Ψ_single, Ψ_single, Φ_single, Φ_single, hsmul, N_smul2, hgram j i]
        simp [inner_smul_left, inner_smul_right, mul_assoc]
        ring
  have hker : ∀ c, Φ c = 0 → Ψ c = 0 := by
    intro c hc
    apply hpos
    rw [key, hc]; simp
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top]
    show LinearMap.range (Finsupp.linearCombination ℂ a) = ⊤
    rw [Finsupp.range_linearCombination, hspan]
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective Φ (LinearMap.range_eq_top.mpr hsurj)
  have hΦs : ∀ w, Φ (s w) = w := fun w => by
    have := congrArg (fun f => f w) hs
    simpa using this
  refine ⟨{ toFun := fun w => Ψ (s w),
            map_add' := fun x y => by rw [map_add, Ψ_add],
            map_smul' := fun z w => by rw [map_smul, Ψ_smul]; rfl }, ?_, ?_⟩
  · intro i
    show Ψ (s (a i)) = b i
    have h1 : Φ (s (a i) - Finsupp.single i 1) = 0 := by
      rw [map_sub, hΦs, Φ_single, one_smul, sub_self]
    have h3 := hker _ h1
    have h4 : Ψ (s (a i)) = Ψ (Finsupp.single i 1) := by
      have e : s (a i) = (s (a i) - Finsupp.single i 1) + Finsupp.single i 1 := by abel
      rw [e, Ψ_add, h3, zero_add]
    rw [h4, Ψ_single]
    simp
  · intro ξ η
    show N (Ψ (s η)) (Ψ (s ξ)) = ⟪η, ξ⟫_ℂ
    rw [key, hΦs, hΦs]



