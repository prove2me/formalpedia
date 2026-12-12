-- Prove2me | solution 1 for TailRiskTheory.Generator.theorem_1_ii
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-12T02:01:27.303805+00:00
-- url     : https://prove2.me/submissions/8dd037d8-0d9a-47b6-8c52-e6111c5162a8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_4d.hex_f3.Def_TailRiskTheory_Generator_Model
import Theorems.hex_f2.hex_ac.Thm_TailRiskTheory_Generator_subadditive_lift_kernel
import Theorems.hex_e8.hex_6d.Thm_TailRiskTheory_Generator_convex_lift_kernel
import Theorems.hex_c6.hex_a8.Thm_TailRiskTheory_Generator_cxmonotone_lift_kernel

/-!
# Solution_theorem_1_ii_sketch — PLATFORM-NATIVE REDUCTION of `theorem_1_ii` (Package B)
Platform id 73f3bcba-87c4-42b9-98a1-1ad9cbcbd73d · Theorem 1 (ii), p. 9 of *A Theory for Measures
of Tail Risk* · Attempt dir: actuarial_work/tailrisk/attempt_1ii_build

PURPOSE (Reductions workflow): a submission is SKETCH_ACCEPTED when the reduction proof itself is
fully verified and imports one or more Open platform theorems; the rule is absolute — this file's
OWN code contains no admitted gaps whatsoever (admission-keyword grep = 0). The three property
transfers of Theorem 1(ii) live SERVER-SIDE in three Open platform children registered as
variable-level
(V-L) transfer kernels, each carrying the genuine open content of its conjunct:

- **K1** → imported platform child `TailRiskTheory.Generator.subadditive_lift_kernel`
  (module `Theorems.Thm_TailRiskTheory_Generator_subadditive_lift_kernel`,
  id f2ac6b1b-c5ec-5d01-8611-14ac66195ddf) — OPEN. Tail-lift triangle inequality for subadditive ρ.
- **K2** → imported platform child `TailRiskTheory.Generator.convex_lift_kernel`
  (module `Theorems.Thm_TailRiskTheory_Generator_convex_lift_kernel`,
  id e86d8b85-281c-55ba-ac6c-f6babc375d61) — OPEN. Tail-lift mixture inequality for convex ρ.
- **K3** → imported platform child `TailRiskTheory.Generator.cxmonotone_lift_kernel`
  (module `Theorems.Thm_TailRiskTheory_Generator_cxmonotone_lift_kernel`,
  id c6a8a496-d800-5fa7-bef0-eadb4352c365) — OPEN. Convex-order-preserving tail lifts (WP-1 route).

This file lives INSIDE `namespace TailRiskTheory.Generator`, so the imported children resolve
UNQUALIFIED (same-namespace lesson, Package R v2). The own-code content is elementary assembly:
two Linf closure lemmas (`linf_add`, `linf_convex_combo`) and three four-step bridge chains through
the pair axiom `hpair.2 : IsPTailOf p X Z → rho X = rhoStar Z`. Axiom profile: standard trio plus
the admission axiom ENTERING ONLY THROUGH THE IMPORTED OPEN CHILDREN — the platform-sanctioned reduction
profile (audit in attempt_1ii_build/logs/). Evidence/explanation: explanation_1ii_reduction.txt;
design rationale + STRATEGY.md citations: PACKAGE_B_REPORT.md §1.
-/

namespace TailRiskTheory.Generator

open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

/-- **COMPLETE (own code).** Real triangle inequality `|a + b| ≤ |a| + |b|`, derived from the
normed-group `norm_add_le` transported through `Real.norm_eq_abs` (this Mathlib rev has no bare
`abs_add` under that name). -/
theorem abs_add_real (a b : ℝ) : |a + b| ≤ |a| + |b| := by
  have h := norm_add_le a b
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at h

/-- **COMPLETE (own code).** `Linf P` is closed under pointwise sums: measurability by
`Measurable.add`, boundedness by the triangle inequality with the summed constant. -/
theorem linf_add {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {A B : Ω → ℝ}
    (hA : A ∈ Linf P) (hB : B ∈ Linf P) : (fun ω => A ω + B ω) ∈ Linf P := by
  simp only [TailRiskSharing.TailConv.Linf, Set.mem_ofPred_eq] at hA hB ⊢
  obtain ⟨hAm, CA, hCA⟩ := hA
  obtain ⟨hBm, CB, hCB⟩ := hB
  refine ⟨hAm.add hBm, CA + CB, ?_⟩
  filter_upwards [hCA, hCB] with ω hωA hωB
  exact (abs_add_real (A ω) (B ω)).trans (add_le_add hωA hωB)

/-- **COMPLETE (own code).** `Linf P` is closed under convex combinations `lam • X + (1 - lam) • Y`
for `lam ∈ [0, 1]`: measurability by scalar-multiple additivity, boundedness with the constant
`max CX 0 + max CY 0` (sign-normalized bounds, then `lam * c ≤ c` for `c ≥ 0`, `lam ≤ 1`). -/
theorem linf_convex_combo {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {X Y : Ω → ℝ}
    (hX : X ∈ Linf P) (hY : Y ∈ Linf P) (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    (fun ω => lam * X ω + (1 - lam) * Y ω) ∈ Linf P := by
  simp only [TailRiskSharing.TailConv.Linf, Set.mem_ofPred_eq] at hX hY ⊢
  obtain ⟨hXm, CX, hCX⟩ := hX
  obtain ⟨hYm, CY, hCY⟩ := hY
  have hmeas : Measurable (fun ω => lam * X ω + (1 - lam) * Y ω) :=
    (hXm.const_mul lam).add (hYm.const_mul (1 - lam))
  refine ⟨hmeas, max CX 0 + max CY 0, ?_⟩
  filter_upwards [hCX, hCY] with ω hωX hωY
  have htri : |lam * X ω + (1 - lam) * Y ω| ≤ lam * |X ω| + (1 - lam) * |Y ω| := by
    calc |lam * X ω + (1 - lam) * Y ω|
        ≤ |lam * X ω| + |(1 - lam) * Y ω| := abs_add_real _ _
      _ = |lam| * |X ω| + |1 - lam| * |Y ω| := by rw [abs_mul, abs_mul]
      _ = lam * |X ω| + (1 - lam) * |Y ω| := by
          rw [abs_of_nonneg hl0, abs_of_nonneg (sub_nonneg.mpr hl1)]
  have hstep : lam * |X ω| + (1 - lam) * |Y ω| ≤ max CX 0 + max CY 0 := by
    have h1 : lam * |X ω| ≤ lam * max CX 0 :=
      mul_le_mul_of_nonneg_left (le_trans hωX (le_max_left CX 0)) hl0
    have h2 : (1 - lam) * |Y ω| ≤ (1 - lam) * max CY 0 :=
      mul_le_mul_of_nonneg_left (le_trans hωY (le_max_left CY 0)) (sub_nonneg.mpr hl1)
    have h3 : lam * max CX 0 ≤ max CX 0 := by
      have := mul_le_mul_of_nonneg_right hl1 (le_max_right CX 0)
      rwa [one_mul] at this
    have h4 : (1 - lam) * max CY 0 ≤ max CY 0 := by
      have := mul_le_mul_of_nonneg_right (show 1 - lam ≤ 1 by linarith) (le_max_right CY 0)
      rwa [one_mul] at this
    exact le_trans (add_le_add h1 h2) (add_le_add h3 h4)
  exact le_trans htri hstep

/-- **PRIMARY ROOT DECLARATION — `solution`.** Theorem 1 (ii), p. 9 (platform id
73f3bcba-87c4-42b9-98a1-1ad9cbcbd73d): for a `p`-tail pair `(ρ, ρ^*)`, if `ρ` is subadditive
(convex, `≺cx`-monotone) then so is `ρ^*` — all three properties transfer simultaneously.

STATEMENT VERBATIM from the platform skeleton (machine-diffed against
`prove2me_workspace/Theorems/Thm_TailRiskTheory_Generator_theorem_1_ii.lean` lines 13–16).
PROOF STATUS: the body below is COMPLETE own code — two Linf-closure lemmas + three bridge chains
through the pair axiom; the only external steps are the three IMPORTED PLATFORM CHILDREN (Open),
whose admitted gaps are the V-L transfer kernels K1/K2/K3 (see PACKAGE_B_REPORT.md §1 and
explanation_1ii_reduction.txt). Axiom profile: the standard trio plus the admission axiom flowing
THROUGH the imported children — the platform-sanctioned reduction profile. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hP : IsAtomless P) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho rhoStar : (Ω → ℝ) → ℝ) (hpair : IsPTailPair P p rho rhoStar) :
    (IsSubadditive P rho → IsSubadditive P rhoStar) ∧
    (IsConvexRM P rho → IsConvexRM P rhoStar) ∧
    (IsCxMonotone P rho → IsCxMonotone P rhoStar) := by
  obtain ⟨_hlawinv, hbridge⟩ := hpair
  -- hbridge : ∀ X ∈ Linf P, ∀ Z ∈ Linf P, IsPTailOf P p X Z → rho X = rhoStar Z
  refine ⟨fun hsub => ?_, fun hconv => ?_, fun hcxmono => ?_⟩
  · -- Conjunct 1 (subadditivity): kernel K1 supplies the tail-lift triangle configuration.
    intro A hA B hB
    obtain ⟨LA, LB, LC, hLA, hLB, hLC, htA, htB, htC, hineq⟩ :=
      subadditive_lift_kernel P hP p hp0 hp1 rho hsub A B hA hB
    have eA : rhoStar A = rho LA := (hbridge LA hLA A hA htA).symm
    have eB : rhoStar B = rho LB := (hbridge LB hLB B hB htB).symm
    have eC : rhoStar (fun ω => A ω + B ω) = rho LC :=
      (hbridge LC hLC (fun ω => A ω + B ω) (linf_add P hA hB) htC).symm
    rw [eC, eA, eB]
    exact hineq
  · -- Conjunct 2 (convexity): kernel K2 supplies the tail-lift mixture configuration.
    intro X hX Y hY lam hl0 hl1
    obtain ⟨LX, LY, LC, hLX, hLY, hLC, htX, htY, htC, hineq⟩ :=
      convex_lift_kernel P hP p hp0 hp1 rho hconv X Y hX hY lam hl0 hl1
    have eX : rhoStar X = rho LX := (hbridge LX hLX X hX htX).symm
    have eY : rhoStar Y = rho LY := (hbridge LY hLY Y hY htY).symm
    have eC : rhoStar (fun ω => lam * X ω + (1 - lam) * Y ω) = rho LC :=
      (hbridge LC hLC (fun ω => lam * X ω + (1 - lam) * Y ω)
        (linf_convex_combo P hX hY lam hl0 hl1) htC).symm
    rw [eC, eX, eY]
    exact hineq
  · -- Conjunct 3 (cx-monotonicity): kernel K3 supplies order-preserving tail lifts.
    intro A hA B hB hcx
    obtain ⟨Xp, Yp, hXp, hYp, htX, htY, hcxL⟩ :=
      cxmonotone_lift_kernel P hP p hp0 hp1 A B hA hB hcx
    have eA : rhoStar A = rho Xp := (hbridge Xp hXp A hA htX).symm
    have eB : rhoStar B = rho Yp := (hbridge Yp hYp B hB htY).symm
    rw [eA, eB]
    exact hcxmono Xp hXp Yp hYp hcxL

/-- **SECONDARY ALIAS — skeleton-name convention.** Identical binders and type as `solution`;
body is `solution` applied to every parent binder by name (named application — the empirically
proven form from Package R; a bare `:= solution` does NOT elaborate). ALIAS-RISK NOTE: if the
platform ever rejects the extra declaration or expects ONLY `solution`, deleting this block is
the one-edit fallback. -/
theorem theorem_1_ii {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hP : IsAtomless P) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho rhoStar : (Ω → ℝ) → ℝ) (hpair : IsPTailPair P p rho rhoStar) :
    (IsSubadditive P rho → IsSubadditive P rhoStar) ∧
    (IsConvexRM P rho → IsConvexRM P rhoStar) ∧
    (IsCxMonotone P rho → IsCxMonotone P rhoStar) :=
  solution (Ω := Ω) (P := P) (hP := hP) (p := p) (hp0 := hp0) (hp1 := hp1)
    (rho := rho) (rhoStar := rhoStar) (hpair := hpair)

end TailRiskTheory.Generator

-- ============================================================
-- ROOT-LEVEL EXTRACTION ALIASES [Package R proven form, v2.2]
-- Platform /verify extracts the declaration named bare root-level `solution`;
-- namespaced constants are invisible to it. Form proven locally: repeat the parent's
-- full binders + type verbatim [theorem requires explicit type annotation];
-- body = NAMED POSITIONAL APPLICATION of the namespaced constant
-- [`@`-application with `_` for instance placeholders; a bare `@const` body fails
-- because declaration binders are introduced before the body is checked; term-mode
-- `:= @const` does not parse on Lean 4.33.1].
-- ============================================================
open MeasureTheory ProbabilityTheory
open TailRiskTheory.Generator
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hP : IsAtomless P) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho rhoStar : (Ω → ℝ) → ℝ) (hpair : IsPTailPair P p rho rhoStar) :
    (IsSubadditive P rho → IsSubadditive P rhoStar) ∧
    (IsConvexRM P rho → IsConvexRM P rhoStar) ∧
    (IsCxMonotone P rho → IsCxMonotone P rhoStar) :=
  @TailRiskTheory.Generator.solution Ω _ P _ hP p hp0 hp1 rho rhoStar hpair

theorem theorem_1_ii {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hP : IsAtomless P) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho rhoStar : (Ω → ℝ) → ℝ) (hpair : IsPTailPair P p rho rhoStar) :
    (IsSubadditive P rho → IsSubadditive P rhoStar) ∧
    (IsConvexRM P rho → IsConvexRM P rhoStar) ∧
    (IsCxMonotone P rho → IsCxMonotone P rhoStar) :=
  @TailRiskTheory.Generator.theorem_1_ii Ω _ P _ hP p hp0 hp1 rho rhoStar hpair