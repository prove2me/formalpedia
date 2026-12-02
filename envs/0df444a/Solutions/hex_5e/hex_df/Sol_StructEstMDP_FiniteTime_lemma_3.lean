-- Prove2me | solution 1 for StructEstMDP.FiniteTime.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:34:00.781074+00:00
-- url     : https://prove2.me/submissions/e088e652-916f-4fb6-b73c-198ec4a1f87c

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_17.hex_46.Def_FoundationsML_ReinforcementLearning_IsPolicy
import Definitions.hex_d6.hex_f5.Def_StructEstMDP_FiniteTime_Setting
import Theorems.hex_71.hex_12.Thm_StructEstMDP_FiniteTime_optQ_lipschitz
import Theorems.hex_7f.hex_d3.Thm_StructEstMDP_FiniteTime_gradLhat_lipschitz

open FoundationsML.ReinforcementLearning MeasureTheory StructEstMDP.FiniteTime

theorem solution {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [DecidableEq A] [Nonempty A]
    (P : S → A → S → ℝ) (ρ : S → ℝ) (γ : ℝ)
    (hP : IsTransitionKernel P) (hρ : IsDist ρ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (h2 : Assumption2 P)
    {p : ℕ} (r : S → A → EuclideanSpace ℝ (Fin p) → ℝ) (Cr Lr Lg : ℝ)
    (h1 : Assumption1 r Cr) (h3 : Assumption3 r Lr Lg)
    {m : ℕ} (D : Fin m → Traj S A) (hm : 0 < m) :
    (∀ (θ₁ θ₂ : EuclideanSpace ℝ (Fin p)) (s : S) (a : A),
        |optQ P γ r θ₁ s a - optQ P γ r θ₂ s a| ≤ Lr / (1 - γ) * ‖θ₁ - θ₂‖) ∧
      ∀ Cd : ℝ, 0 < Cd →
        (∀ w w' : S → A → ℝ,
          tvDist (visitation P γ ρ (softmax w)) (visitation P γ ρ (softmax w')) ≤
            Cd * frobNorm (w - w')) →
        ∀ θ₁ θ₂ : EuclideanSpace ℝ (Fin p),
          ‖gradient (Lhat P γ ρ r D) θ₁ - gradient (Lhat P γ ρ r D) θ₂‖ ≤
            (2 * (Lr / (1 - γ)) * Lr * Cd * Real.sqrt (Fintype.card S * Fintype.card A) / (1 - γ)
              + 2 * Lg / (1 - γ)) * ‖θ₁ - θ₂‖ :=
  ⟨fun θ₁ θ₂ s a => optQ_lipschitz P γ hP hγ0 hγ1 r Lr Lg h3 θ₁ θ₂ s a,
    fun Cd hCd0 hCd θ₁ θ₂ => gradLhat_lipschitz P ρ γ hP hρ hγ0 hγ1 r Lr Lg h3 D hm Cd hCd0 hCd θ₁ θ₂⟩
