-- Prove2me | solution 1 for OpCharQT.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:56:44.275603+00:00
-- url     : https://prove2.me/submissions/fbf86dbd-9b9b-40a9-bfee-dee798505f97

import Mathlib
import Definitions.hex_2e.hex_f1.Def_OpCharQT_Basic
import Definitions.hex_99.hex_30.Def_OpCharQT_GPT
import Definitions.hex_58.hex_2d.Def_OpCharQT_Experiment
import Definitions.hex_bd.hex_ae.Def_OpCharQT_Semigroup
import Theorems.hex_9b.hex_54.Thm_OpCharQT_lemma_5
import Theorems.hex_75.hex_c8.Thm_OpCharQT_corollary_6

set_option autoImplicit false

open OpCharQT

namespace L10

variable {VA W : Type*} [NormedAddCommGroup VA] [NormedSpace ℝ VA] [FiniteDimensional ℝ VA]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The bipartite effect `ψ` with `chain l = ρ̂ ∘ ψ`. -/
noncomputable def psi (I : Instance VA W) : List (Fin 3 × Z22) → (W →L[ℝ] VA)
  | [] => 0
  | [x] => I.φ x.1 x.2
  | x :: y :: l => (psi I (y :: l)).comp (I.ρ.comp (I.φ x.1 x.2))

lemma chain_eq (I : Instance VA W) (l : List (Fin 3 × Z22)) (hl : l ≠ []) :
    I.chain l = I.ρ.comp (psi I l) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x l ih =>
    cases l with
    | nil => simp [Instance.chain, Instance.Λ, psi]
    | cons y l =>
      have := ih (List.cons_ne_nil _ _)
      simp only [Instance.chain] at this ⊢
      rw [this]
      simp only [psi, Instance.Λ]
      rfl

lemma psi_mem (I : Instance VA W) (T : Theory VA W) (hT : I.data.Admits T)
    (l : List (Fin 3 × Z22)) (hl : l ≠ []) : psi I l ∈ T.P2 := by
  obtain ⟨_, _, _, _, hst, heff, hops⟩ := hT
  have hρ : I.ρ ∈ T.D2 := hst (by simp [Instance.data])
  have hφ : ∀ x : Fin 3 × Z22, I.φ x.1 x.2 ∈ T.P2 := fun x => heff ⟨x, rfl⟩
  have hPDP := hops.2.2.2.2.2.2.2.2.2.2
  induction l with
  | nil => exact absurd rfl hl
  | cons x l ih =>
    cases l with
    | nil => exact hφ x
    | cons y l =>
      exact hPDP _ (ih (List.cons_ne_nil _ _)) I.ρ hρ _ (hφ x)

lemma psi_memG (G : Theory VA W) (I : Instance VA W) (hcl : I.closure.Sub G)
    (l : List (Fin 3 × Z22)) (hl : l ≠ []) : psi I l ∈ G.P2 := by
  apply hcl.2.2.2.2.2.2.1
  intro T hT
  exact psi_mem I T hT l hl


lemma trace_chain_nonneg (G : Theory VA W) (hG : G.IsGPT) (I : Instance VA W) (hI : I.InGPT G)
    (hcl : I.closure.Sub G) (l : List (Fin 3 × Z22)) (hl : l ≠ []) :
    0 ≤ LinearMap.trace ℝ W ((I.chain l : W →L[ℝ] W) : W →ₗ[ℝ] W) := by
  rw [chain_eq I l hl]
  have hρ : I.ρ ∈ G.D2 := hI.2.2.2.2.2.2.1
  have hψ := psi_memG G I hcl l hl
  exact hG.2.2.2.2.1.2.2 I.ρ hρ (psi I l) hψ

lemma trace_S_nonneg (G : Theory VA W) (hG : G.IsGPT) (I : Instance VA W) (hI : I.InGPT G)
    (hcl : I.closure.Sub G) (hθ : 0 < I.θ ∧ I.θ ≤ Real.pi / 4) (hC : I.Condition1)
    (z : W →L[ℝ] W) (hz : z ∈ I.S) :
    0 ≤ LinearMap.trace ℝ W (z : W →ₗ[ℝ] W) := by
  obtain ⟨μs, hne, rfl⟩ := hz
  have hmeas : I.MeasCond := hI.2.2.2.2.2.1
  obtain ⟨μ, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hzp : Instance.zeros (μ :: rest) = Instance.zp [] 0 μ rest := by
    simp [Instance.zeros, Instance.zp]
  have hprob : 0 < I.prob (Instance.zeros (μ :: rest)) := by
    rw [hzp, lemma_5 I hθ hmeas hC]
    positivity
  unfold Instance.normChain
  rw [ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hprob.le)
    (trace_chain_nonneg G hG I hI hcl _ (by simp [Instance.zeros]))


/-- the trace as a continuous function on `End(W)` -/
lemma continuous_trace : Continuous fun z : W →L[ℝ] W => LinearMap.trace ℝ W (z : W →ₗ[ℝ] W) := by
  let L : (W →L[ℝ] W) →ₗ[ℝ] ℝ := (LinearMap.trace ℝ W).comp (ContinuousLinearMap.coeLM ℝ)
  exact L.continuous_of_finiteDimensional

lemma trace_Sbar_nonneg (G : Theory VA W) (hG : G.IsGPT) (I : Instance VA W) (hI : I.InGPT G)
    (hcl : I.closure.Sub G) (hθ : 0 < I.θ ∧ I.θ ≤ Real.pi / 4) (hC : I.Condition1)
    (z : W →L[ℝ] W) (hz : z ∈ I.Sbar) :
    0 ≤ LinearMap.trace ℝ W (z : W →ₗ[ℝ] W) := by
  have hclosed : IsClosed {z : W →L[ℝ] W | 0 ≤ LinearMap.trace ℝ W (z : W →ₗ[ℝ] W)} :=
    isClosed_le continuous_const continuous_trace
  have hsub : I.S ⊆ {z : W →L[ℝ] W | 0 ≤ LinearMap.trace ℝ W (z : W →ₗ[ℝ] W)} :=
    fun z hz => trace_S_nonneg G hG I hI hcl hθ hC z hz
  exact closure_minimal hsub hclosed hz

lemma Sbar_mul (I : Instance VA W) (hθ : 0 < I.θ ∧ I.θ ≤ Real.pi / 4) (hmeas : I.MeasCond)
    (hC : I.Condition1) (x y : W →L[ℝ] W) (hx : x ∈ I.Sbar) (hy : y ∈ I.Sbar) :
    x * y ∈ I.Sbar := by
  have hS := (corollary_6 I hθ hmeas hC).1
  exact map_mem_closure₂ continuous_mul hx hy (fun a ha b hb => hS a ha b hb)

end L10

/-- Lemma 10 (arXiv:2610.03694v2, p. 7). Under the standing hypotheses, for every idempotent `P`
of a minimal right ideal of `S̄`, the character of `G_P = P S̄ P` (the trace of `g ∈ G_P`) is
non-negative. -/
theorem solution {VA W : Type*} [NormedAddCommGroup VA] [NormedSpace ℝ VA] [FiniteDimensional ℝ VA]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (G : Theory VA W) (hG : G.IsGPT) (hreg : G.AppBRegular)
    (I : Instance VA W) (hI : I.InGPT G) (hcl : I.closure.Sub G)
    (hθ : 0 < I.θ ∧ I.θ ≤ Real.pi / 4) (hC : I.Condition1)
    (hinv : Function.Bijective I.ρ) (P : W →L[ℝ] W) (hP : IsMinIdempotent I.Sbar P) :
    ∀ g ∈ GP I.Sbar P, 0 ≤ LinearMap.trace ℝ W (g : W →ₗ[ℝ] W) := by
  intro g hg
  obtain ⟨x, hx, rfl⟩ := hg
  have hmeas : I.MeasCond := hI.2.2.2.2.2.1
  obtain ⟨hPP, R, hR, hPR⟩ := hP
  have hPS : P ∈ I.Sbar := hR.1.2.1 hPR
  have hPx : P * x ∈ I.Sbar := L10.Sbar_mul I hθ hmeas hC P x hPS hx
  have htr : LinearMap.trace ℝ W ((P * x * P : W →L[ℝ] W) : W →ₗ[ℝ] W) =
      LinearMap.trace ℝ W ((P * x : W →L[ℝ] W) : W →ₗ[ℝ] W) := by
    rw [ContinuousLinearMap.toLinearMap_mul, LinearMap.trace_mul_comm, ← ContinuousLinearMap.toLinearMap_mul,
      ← mul_assoc, hPP]
  rw [htr]
  exact L10.trace_Sbar_nonneg G hG I hI hcl hθ hC _ hPx
