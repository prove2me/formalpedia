-- Prove2me | solution 1 for ExPostPrivacy.lemma_2_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:34:58.823711+00:00
-- url     : https://prove2.me/submissions/058d4e84-9ad9-4963-a6cc-307d7ec1aa8b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_22.hex_3a.Thm_ExPostPrivacy_dp_trim
import Theorems.hex_d4.hex_f4.Thm_ExPostPrivacy_pure_dp_renyi
open MeasureTheory ProbabilityTheory PrivInfoHier.Main ExPostPrivacy
open scoped ENNReal NNReal

theorem solution {X Y : Type} [MeasurableSpace Y] (adj : X → X → Prop)
    (M : X → Measure Y) (hp : ∀ x, IsProbabilityMeasure (M x))
    (ε δ : ℝ) (he : 0 ≤ ε) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (h : ContinualCounting.IsApproxDP (fun x y => adj x y ∨ adj y x) M ε δ) :
    ∀ x x', adj x x' → Approx (M x) (M x') (ε^2/2) δ := by

  intro x x' hx
  obtain ⟨U,V,hu,hv,hU,hV,huv,hvu⟩ :=
    dp_trim (M x) (M x') ε δ he hd hd' (h x x' (Or.inl hx)) (h x' x (Or.inr hx))
  refine ⟨U,V,hu,hv,hd,hd',hU,hV,?_⟩
  exact fun a ha => ⟨pure_dp_renyi U V ε a he ha huv hvu,
    pure_dp_renyi V U ε a he ha hvu huv⟩
