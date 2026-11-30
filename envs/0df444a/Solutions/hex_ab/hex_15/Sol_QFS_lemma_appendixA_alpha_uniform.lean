-- Prove2me | solution 1 for QFS.lemma_appendixA_alpha_uniform
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-09-07T08:39:42.130186+00:00
-- url     : https://prove2.me/submissions/1dbbaa6f-8ebe-4f86-8f34-3976fdefb241

import Theorems.hex_8a.hex_bd.Thm_QFS_formHs_le_form_domain
import Definitions.hex_36.hex_b6.Def_QFS_Translate
import Definitions.hex_ba.hex_0d.Def_QFS_Defs
import Definitions.hex_58.hex_7f.Def_QFS_ConeGap
import Definitions.hex_a6.hex_47.Def_QFS_RefCones
import Definitions.hex_4f.hex_29.Def_QFS_Section4
import Definitions.hex_60.hex_2d.Def_QFS_Cubes
import Definitions.hex_88.hex_c9.Def_QFS_Section3
import Definitions.hex_bb.hex_3b.Def_QFS_Section5
import Definitions.hex_a0.hex_7a.Def_QFS_Section1
import Definitions.hex_6c.hex_30.Def_QFS_ThinCones
import Definitions.hex_c9.hex_cb.Def_QFS_Section3Kernel
import Definitions.hex_32.hex_8c.Def_QFS_LebesgueDiff
import Definitions.hex_a8.hex_5b.Def_QFS_LebesgueDiff2
import Definitions.hex_ab.hex_00.Def_QFS_Renormalization
import Definitions.hex_ad.hex_eb.Def_QFS_FirstJump
import Definitions.hex_2e.hex_c2.Def_QFS_Assembly
import Definitions.hex_19.hex_ee.Def_QFS_PathAssembly
import Definitions.hex_3c.hex_cc.Def_QFS_BlockPaths
import Definitions.hex_ee.hex_45.Def_QFS_Section6
import Definitions.hex_cc.hex_cc.Def_QFS_Rescaling
import Definitions.hex_c2.hex_5e.Def_QFS_Section32
import Definitions.hex_d3.hex_b9.Def_QFS_AppendixA
import Definitions.hex_23.hex_d8.Def_QFS_FavoredGraph
import Definitions.hex_0b.hex_4e.Def_QFS_Indicator
import Definitions.hex_f7.hex_f9.Def_QFS_WhitneyDomain
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Appendix A: the auxiliary lemmas

The paper's `\appendix` prints as Appendix A, with Lemmas A.1 and A.2.

**The chain (18) inside Lemma A.1.** Lemma A.1 passes from balls to a bounded
Lipschitz domain using a Whitney family and Dyda's inequality (13), both quoted
rather than proved. The one step the paper carries out itself is the
finite-overlap estimate, and it is proved here
(`tsum_setLIntegral_le_of_overlap`); `lemma_ball_to_domain` then assembles the
whole chain with the two quoted inputs as explicit hypotheses.
-/

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

open QFS

variable {d : ℕ}

theorem solution {κ c₀ α₀ γ : ℝ} {M : ℕ} (hc₀ : 1 ≤ c₀)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (W : ∀ α, α₀ ≤ α → α < 2 → WhitneyDomainData d α κ Ω)
    (hM : ∀ α h₁ h₂, (W α h₁ h₂).overlapBound = M)
    (hγ : ∀ α h₁ h₂, (W α h₁ h₂).dydaConst = γ)
    (H : ∀ α, α₀ ≤ α → α < 2 → ∀ (y₀ : EuclideanSpace ℝ (Fin d)) (S : ℝ), 0 < S →
      MemLp f 2 (volume.restrict (ball y₀ (κ * S))) →
      formHs (ball y₀ S) α f ≤ ENNReal.ofReal c₀ * form (ball y₀ (κ * S)) k f)
    (hf : MemLp f 2 (volume.restrict Ω))
    (hFmeas : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal ((f p.2 - f p.1) ^ 2) * k p.1 p.2) :
    ∀ α, α₀ ≤ α → α < 2 →
      ENNReal.ofReal (c₀⁻¹ * γ / (M : ℝ)) * formHs Ω α f ≤ form Ω k f := by
  intro α h₁ h₂
  have := QFS.formHs_le_form_domain hc₀ hΩ (W α h₁ h₂) (H α h₁ h₂) hf hFmeas
  rwa [hM α h₁ h₂, hγ α h₁ h₂] at this
