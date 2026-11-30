-- Prove2me | solution 1 for GlobalTheory.TorusDegree.continuousAt_side
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:48:19.189568+00:00
-- url     : https://prove2.me/submissions/37c67b3f-8ae2-4f20-a68b-659d3c68877a

import Mathlib
import Definitions.hex_8a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingSectionQuotientLimitStatement
import Definitions.hex_bd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogOfExpContinuityStatement
import Definitions.hex_a6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicSectionContinuousLimit
import Theorems.hex_42.hex_a6.Thm_GlobalTheory_T_log_of_exp_continuity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set
open GlobalTheory GlobalTheory.TorusDegree
namespace GlobalTheory.TorusDegree
theorem _root_.solution {B : Type} [TopologicalSpace B] (b₀ : B) {J : Type}
    (O : J → Set (B × ℝ × ℝ)) (s : J → B × ℝ × ℝ → ℂ) (K : Set (ℝ × ℝ)) (V : Set B)
    (hV : V ∈ nhds b₀) (r : B × ℝ × ℝ → ℂ) (hr0 : ∀ q ∈ V ×ˢ K, r q ≠ 0)
    (hr : ∀ i, ContinuousOn (fun q => s i q * r q) (O i ∩ V ×ˢ K))
    (hO : ∀ i, IsOpen (O i)) (hcov : ∀ q, ∃ i, q ∈ O i) (hs0 : ∀ i, ∀ q ∈ O i, s i q ≠ 0)
    (γ : B → ℝ × ℝ → ℂ) (hγc : ∀ b ∈ V, Continuous (γ b))
    (hγ : ∀ b ∈ V, ∀ v ∈ K, Complex.exp (γ b v) = r (b, v))
    (p₀ p₁ : ℝ → ℝ × ℝ) (hp₀ : Continuous p₀) (hp₁ : Continuous p₁)
    (hm₀ : ∀ t ∈ Icc (0 : ℝ) 1, p₀ t ∈ K) (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, p₁ t ∈ K)
    (A : B × ℝ × ℝ → ℂ) (hA : ∀ b, Continuous (fun v : ℝ × ℝ => A (b, v)))
    (hper : ∀ i b t, (b, p₀ t) ∈ O i → (b, p₁ t) ∈ O i)
    (hco : ∀ i b t, (b, p₀ t) ∈ O i → s i (b, p₀ t) = Complex.exp (A (b, p₀ t)) * s i (b, p₁ t)) :
    ContinuousAt (fun b => (A (b, p₀ 1) + γ b (p₀ 1) - γ b (p₁ 1))
      - (A (b, p₀ 0) + γ b (p₀ 0) - γ b (p₁ 0))) b₀ := by
  refine GlobalTheory.T.log_of_exp_continuity B b₀ V (fun q => A (q.1, p₀ q.2) + γ q.1 (p₀ q.2) - γ q.1 (p₁ q.2)) hV ?_ ?_
  · refine continuousOn_of_locally_continuousOn fun q hq => ?_
    obtain ⟨i, hi⟩ := hcov (q.1, p₀ q.2)
    have c₀ : Continuous (fun q : B × ℝ => (q.1, p₀ q.2)) :=
      continuous_fst.prodMk (hp₀.comp continuous_snd)
    have c₁ : Continuous (fun q : B × ℝ => (q.1, p₁ q.2)) :=
      continuous_fst.prodMk (hp₁.comp continuous_snd)
    refine ⟨(fun q : B × ℝ => (q.1, p₀ q.2)) ⁻¹' O i, (hO i).preimage c₀, hi, ?_⟩
    have m₀ : MapsTo (fun q : B × ℝ => (q.1, p₀ q.2))
        (V ×ˢ Icc (0 : ℝ) 1 ∩ (fun q : B × ℝ => (q.1, p₀ q.2)) ⁻¹' O i) (O i ∩ V ×ˢ K) :=
      fun z hz => ⟨hz.2, hz.1.1, hm₀ _ hz.1.2⟩
    have m₁ : MapsTo (fun q : B × ℝ => (q.1, p₁ q.2))
        (V ×ˢ Icc (0 : ℝ) 1 ∩ (fun q : B × ℝ => (q.1, p₀ q.2)) ⁻¹' O i) (O i ∩ V ×ˢ K) :=
      fun z hz => ⟨hper i _ _ hz.2, hz.1.1, hm₁ _ hz.1.2⟩
    have h := ((hr i).comp c₀.continuousOn m₀).div ((hr i).comp c₁.continuousOn m₁)
      (fun z hz => mul_ne_zero (hs0 i _ (m₁ hz).1) (hr0 _ (m₁ hz).2))
    refine h.congr fun z hz => ?_
    have e₀ := hγ z.1 hz.1.1 _ (hm₀ _ hz.1.2)
    have e₁ := hγ z.1 hz.1.1 _ (hm₁ _ hz.1.2)
    have e₂ := hco i z.1 z.2 hz.2
    have n₁ : s i (z.1, p₁ z.2) ≠ 0 := hs0 i _ (m₁ hz).1
    have n₂ : r (z.1, p₁ z.2) ≠ 0 := hr0 _ (m₁ hz).2
    simp only [Function.comp, Pi.div_apply]
    rw [Complex.exp_sub, Complex.exp_add, e₀, e₁, e₂]
    field_simp
  · intro b hb
    exact ((((hA b).comp hp₀).add ((hγc b hb).comp hp₀)).sub ((hγc b hb).comp hp₁)).continuousOn
end GlobalTheory.TorusDegree
