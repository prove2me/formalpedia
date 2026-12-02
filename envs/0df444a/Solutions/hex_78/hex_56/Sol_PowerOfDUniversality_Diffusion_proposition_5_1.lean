-- Prove2me | solution 1 for PowerOfDUniversality.Diffusion.proposition_5_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:55:59.492383+00:00
-- url     : https://prove2.me/submissions/b91c0f8b-4fdd-43e6-ab10-ada90f30ea4a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_3d.hex_50.Def_PowerOfDUniversality_Diffusion_Schemes
import Definitions.hex_bc.hex_d1.Def_PowerOfDUniversality_Diffusion_HalfinWhitt
import Theorems.hex_95.hex_7f.Thm_PowerOfDUniversality_Diffusion_diffusion_limit_of_closeInProb
import Theorems.hex_f0.hex_86.Thm_PowerOfDUniversality_Diffusion_proposition_5_1_claims_i_ii
import Theorems.hex_a4.hex_e3.Thm_PowerOfDUniversality_Diffusion_diffusionProcessRule_regular
import Theorems.hex_bc.hex_ee.Thm_PowerOfDUniversality_Diffusion_proposition_5_1_nChoice
import Theorems.hex_2a.hex_12.Thm_PowerOfDUniversality_Diffusion_proposition_5_1_jsq_coupled
import Theorems.hex_a1.hex_83.Thm_PowerOfDUniversality_Diffusion_proposition_5_1_claim_iii

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion.Prop51Sketch

open PowerOfDUniversality.Diffusion PowerOfDUniversality.Fluid

lemma l1dist_triangle (x y z : ℕ → ℝ) : l1dist x z ≤ l1dist x y + l1dist y z := by
  unfold l1dist
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)

lemma l1dist_comm (x y : ℕ → ℝ) : l1dist x y = l1dist y x := by
  unfold l1dist
  congr 1; funext i; rw [abs_sub_comm]

lemma supDistL1_triangle (x y z : ℝ → ℕ → ℝ) (t : ℝ) :
    supDistL1 x z t ≤ supDistL1 x y t + supDistL1 y z t := by
  unfold supDistL1
  refine iSup₂_le fun s hs => (l1dist_triangle (x s) (y s) (z s)).trans ?_
  exact add_le_add (le_iSup₂ (f := fun s (_ : s ∈ Set.Icc 0 t) => l1dist (x s) (y s)) s hs)
    (le_iSup₂ (f := fun s (_ : s ∈ Set.Icc 0 t) => l1dist (y s) (z s)) s hs)

lemma supDistL1_comm (x y : ℝ → ℕ → ℝ) (t : ℝ) : supDistL1 x y t = supDistL1 y x t := by
  unfold supDistL1; simp_rw [l1dist_comm]

variable {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}

lemma closeInProb_symm {X Y : ∀ N, Ω N → ℝ → ℕ → ℝ} (h : CloseInProb P X Y) :
    CloseInProb P Y X := by
  intro t ht ε hε
  simpa [supDistL1_comm] using h t ht ε hε

lemma closeInProb_trans {X Y Z : ∀ N, Ω N → ℝ → ℕ → ℝ} (h1 : CloseInProb P X Y)
    (h2 : CloseInProb P Y Z) : CloseInProb P X Z := by
  intro t ht ε hε
  have hsum := (h1 t ht (ε / 2) (by linarith)).add (h2 t ht (ε / 2) (by linarith))
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => bot_le) (fun N => ?_)
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [Set.mem_setOf_eq, Set.mem_union] at hω ⊢
  by_contra hc
  push Not at hc
  have := (supDistL1_triangle (X N ω) (Y N ω) (Z N ω) t).trans_lt
    (ENNReal.add_lt_add hc.1 hc.2)
  rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves] at this
  exact absurd hω (not_le.mpr this)

lemma closeInProb_congr {X Y Y' : ∀ N, Ω N → ℝ → ℕ → ℝ} (h : CloseInProb P X Y)
    (he : ∀ᶠ N in atTop, ∀ ω t, Y N ω t = Y' N ω t) : CloseInProb P X Y' := by
  intro t ht ε hε
  refine (h t ht ε hε).congr' ?_
  filter_upwards [he] with N hN
  have : ∀ ω, Y N ω = Y' N ω := fun ω => funext (hN ω)
  simp_rw [this]

lemma stateAfter_eq (b : ℕ∞) (N : ℕ) (Q₀ : ℕ → ℕ) (M : ℕ → Mark) (k : ℕ) :
    stateAfter b N Q₀ M k = stateAfterRule b N jsqdPosition Q₀ M k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [stateAfter, stateAfterRule, ih]; rfl

lemma diffusionProcess_eq (b : ℕ∞) (N : ℕ) (Q₀ : ℕ → ℕ) (E : ℕ → ℝ) (M : ℕ → Mark) :
    diffusionProcess b N Q₀ E M = diffusionProcessRule b N jsqdPosition Q₀ E M := by
  funext t
  simp only [diffusionProcess, diffusionProcessRule, occupancyProcess, occupancyProcessRule,
    stateAfter_eq]

end PowerOfDUniversality.Diffusion.Prop51Sketch

open PowerOfDUniversality.Diffusion PowerOfDUniversality.Diffusion.Prop51Sketch

theorem solution (β : ℝ) (hβ : 0 < β) (b : ℕ∞) (hb : 2 ≤ b) (k : ℕ) (hk : 2 ≤ k)
    (ν : Measure (Fin k → ℝ)) (hJSQ : JSQDiffusionLimitStatement β b k ν)
    (d : ℕ → ℕ) (lam : ℕ → ℝ) {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (Q₀ : ∀ N, Ω N → ℕ → ℕ) (E : ∀ N, Ω N → ℕ → ℝ)
    (M : ∀ N, Ω N → ℕ → Mark)
    (hseq : IsHWSequence β b k ν (fun N => N) d lam P Q₀ E M)
    (hd : Tendsto (fun N : ℕ => (d N : ℝ) / (Real.sqrt N * Real.log N)) atTop atTop) :
    HasDiffusionLimit24 β k ν P
      (fun N ω => diffusionProcess b N (Q₀ N ω) (E N ω) (M N ω)) := by
  -- the JSQ system S-coupled with JSQ(d(N)) has the JSQ diffusion limit
  obtain ⟨M', hseq', heq⟩ := proposition_5_1_jsq_coupled β b k ν (fun N => N) d lam P Q₀ E M hseq
  have hX := hJSQ (fun N => N) lam Ω P Q₀ E M' hseq'
  -- λ(N) ≤ N eventually (Halfin–Whitt with β > 0)
  have hlam : ∀ᶠ N : ℕ in atTop, lam N ≤ N := by
    filter_upwards [hseq.halfinWhitt.eventually (lt_mem_nhds hβ)] with N hN
    by_contra hc
    push Not at hc
    have : ((N : ℝ) - lam N) / Real.sqrt N ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
    linarith
  obtain ⟨hn1, hn2⟩ := proposition_5_1_nChoice d hd
  -- Claim (iii): JSQ(d(N)) vs JSQ(n(N), d(N))
  have h3 := proposition_5_1_claim_iii b d lam P Q₀ E M (nChoice d) hseq.system hlam hn2
  -- Claims (i)–(ii): JSQ(n(N), d(N)) vs JSQ
  have h12 := proposition_5_1_claims_i_ii β hβ b hb k hk ν hJSQ d lam P Q₀ E M hseq
    (nChoice d) hn1
  have hdj := closeInProb_trans h3 h12
  have hXY : CloseInProb P (fun N ω => diffusionProcess b N (Q₀ N ω) (E N ω) (M' N ω))
      (fun N ω => diffusionProcess b N (Q₀ N ω) (E N ω) (M N ω)) := by
    refine closeInProb_symm (closeInProb_congr hdj ?_)
    filter_upwards [heq] with N hN ω t
    exact (hN ω t).symm
  refine diffusion_limit_of_closeInProb β k ν P _ _ hX hXY ?_ ?_ ?_
  · filter_upwards [hseq.system] with N hN using hN.isProb
  · filter_upwards [hseq.system] with N hN
    simp_rw [diffusionProcess_eq]
    exact (diffusionProcessRule_regular (P N) N (d N) (lam N) b (Q₀ N) (E N) (M N) hN
      jsqdPosition).1
  · filter_upwards [hseq.system] with N hN
    simp_rw [diffusionProcess_eq]
    exact (diffusionProcessRule_regular (P N) N (d N) (lam N) b (Q₀ N) (E N) (M N) hN
      jsqdPosition).2
