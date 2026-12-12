-- Prove2me | solution 2 for TailRiskTheory.Generator.theorem_1_iii
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-12T02:01:28.185584+00:00
-- url     : https://prove2.me/submissions/c9cf4f97-bfd8-47bc-a5a2-4724e102eb03
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_4d.hex_f3.Def_TailRiskTheory_Generator_Model
import Theorems.hex_ff.hex_a5.Thm_TailRiskTheory_Generator_theorem_1_i
import Theorems.hex_73.hex_f3.Thm_TailRiskTheory_Generator_theorem_1_ii
import Theorems.hex_49.hex_a6.Thm_TailRiskTheory_Generator_theorem_3

/-!
# Solution_theorem_1_iii_reduction — OUR-ACCOUNT REDUCTION of `theorem_1_iii`
Platform id 86480d05-63de-41b0-a6ba-4588c7c86da0 · Theorem 1 (iii), p. 9 of *A Theory for
Measures of Tail Risk* · account opfromthestart (user 33d7a2fe-6aa6-4b2d-83f9-b2f1dc8b2d34).

PURPOSE: a second, independent decomposition of the parent recorded via a fully verified parent
solution importing the three platform siblings — belt-and-braces alongside the existing
SKETCH_ACCEPTED reduction 1f0804b9 (tianyipeng), which this does NOT replace. The imports are the
assumptions of this submission:

- `theorem_1_i` (Proved, ACCEPTED submission 3e17c480) — supplies the monetary row (monotonicity +
  translation-invariance equivalences), the positive-homogeneity equivalence, AND the monotonicity
  preamble needed to invoke `theorem_3` (its first conjunct is literally
  `IsMonotone P (Linf P) rho ↔ IsMonotone P (Linf P) rhoStar`).
- `theorem_1_ii` (Open) — clause 2 is verbatim the FORWARD convexity leg
  (`IsConvexRM P rho → IsConvexRM P rhoStar`).
- `theorem_3` (Open) — the aggregation-supremum identity, instantiated at n = 2 with the marginals
  `λ • X`, `(1 − λ) • Y`, mechanizing the REVERSE convexity leg (Row C of PREP.md / ROWC_PLAN.md;
  the F-ii finding there shows theorem_3 cannot mechanize the forward leg).

Everything else is elementary assembly plus three in-file micro-lemmas (M1: `L^∞` scalar closure;
M2: tail-scaling cdf computation; the EReal sup packaging of T3_Reduction's proven pattern).
No refuted/dead-end surface is touched; `theorem_1_ii`, `dir1`, `dir2` are NOT proven outright.

Axiom profile: propext, Classical.choice, Quot.sound, plus the admission axiom flowing THROUGH the
imported Open children (stub mirrors locally; server resolves to real platform declarations) — the
platform-sanctioned SKETCH_ACCEPTED reduction profile.
-/

namespace TailRiskTheory.Generator

open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

/-! ## In-file micro-lemmas (own code, complete) -/

/-- **M1a.** `L^∞(P)` is closed under left multiplication by a fixed real scalar. -/
lemma linf_const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : X ∈ Linf P) (c : ℝ) : (fun ω => c * X ω) ∈ Linf P := by
  refine ⟨measurable_const.mul hX.1, ?_⟩
  obtain ⟨C, hC⟩ := hX.2
  refine ⟨|c| * |C|, ?_⟩
  filter_upwards [hC] with ω hω
  calc |(fun ω => c * X ω) ω| = |c| * |X ω| := by rw [abs_mul]
    _ ≤ |c| * |C| := mul_le_mul_of_nonneg_left (le_trans hω (le_abs_self C)) (abs_nonneg c)

/-- **M1b.** `L^∞(P)` is closed under right multiplication by a fixed real scalar. -/
lemma linf_mul_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : X ∈ Linf P) (c : ℝ) : (fun ω => X ω * c) ∈ Linf P := by
  refine ⟨hX.1.mul_const c, ?_⟩
  obtain ⟨C, hC⟩ := hX.2
  refine ⟨|C| * |c|, ?_⟩
  filter_upwards [hC] with ω hω
  calc |(fun ω => X ω * c) ω| = |X ω| * |c| := by rw [abs_mul]
    _ ≤ |C| * |c| := mul_le_mul_of_nonneg_right (le_trans hω (le_abs_self C)) (abs_nonneg c)

/-- **M2 (tail scaling; ROWC_PLAN chain C3).** For `lam > 0`, if `U` has the law of the `p`-tail
of `lam • X`, then `U / lam` has the law of the `p`-tail of `X`. Pure cdf computation — every step
is an exact set identity (`U/lam ≤ x ↔ U ≤ lam·x` and `lam·X ω ≤ lam·x ↔ X ω ≤ x` for `lam > 0`);
no almost-everywhere adjustment and no stochastic-order machinery is involved. -/
lemma isPTailOf_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p lam : ℝ}
    (hlam : 0 < lam) {X U : Ω → ℝ}
    (hU : IsPTailOf P p (fun ω => lam * X ω) U) :
    IsPTailOf P p X (fun ω => U ω / lam) := by
  intro x
  have hset1 : {ω : Ω | U ω / lam ≤ x} = {ω : Ω | U ω ≤ lam * x} :=
    Set.ext fun ω => div_le_iff₀' hlam
  have hset2 : {ω : Ω | lam * X ω ≤ lam * x} = {ω : Ω | X ω ≤ x} :=
    Set.ext fun ω => mul_le_mul_iff_of_pos_left hlam
  calc TailRiskSharing.VaRConv.distFn P (fun ω => U ω / lam) x
      = TailRiskSharing.VaRConv.distFn P U (lam * x) := by
        simp only [TailRiskSharing.VaRConv.distFn, hset1]
    _ = tailDistFn P p (fun ω => lam * X ω) (lam * x) := hU (lam * x)
    _ = tailDistFn P p X x := by
        simp only [tailDistFn, TailRiskSharing.VaRConv.distFn, hset2]

/-! ## The reduction itself -/

/-- **PRIMARY ROOT DECLARATION — `solution`.** Theorem 1 (iii), p. 9 (platform id
86480d05-63de-41b0-a6ba-4588c7c86da0): for a `p`-tail pair `(ρ, ρ^*)`, `ρ` is a coherent (convex,
monetary) risk measure if and only if so is `ρ^*`.

STATEMENT VERBATIM from the platform formal statement (survey_record.json formal_statement; see
FEASIBILITY_AND_REPORT.md). PROOF STATUS: complete own-code assembly from the three IMPORTED
PLATFORM STATEMENTS (theorem_1_i Proved; theorem_1_ii and theorem_3 Open — the children of this
decomposition). Architecture, per leg:
- monetary ↔: `theorem_1_i` conjuncts 1–2 under the `IsMonetary` unfolding;
- convex →: monetary via the previous line, convex via `theorem_1_ii` clause 2;
- convex ←: monetary via the previous line; the convex part instantiates `theorem_3` at
  n = 2, `Xs = ![λ•X, (1−λ)•Y]`. Its monotonicity preamble is discharged from imports:
  `hmonoStar` is free from the hypothesis side (`IsMonetary ρ*`), and `hmono` comes from
  `theorem_1_i` clause 1 applied to it. Every `TailAggSet` member `T = U + V` then satisfies
  `ρ*(T) ≤ λρ(X) + (1−λ)ρ(Y)` by M2 + the pair axiom + convexity of `ρ*` at the rescaled
  witnesses (`T = λ•(U/λ) + (1−λ)•(V/(1−λ))` POINTWISE), and the EReal-sup packaging
  (`le_iSup₂` / `iSup₂_le`, the proven T3_Reduction pattern) transports the bound to the mixture
  `λX + (1−λ)Y ∈ AggSet` (diagonal witness). Edge cases `λ ∈ {0, 1}` degenerate by ring algebra.
- coherent ↔: conjunction of the convex ↔ with `theorem_1_i` clause 3 (positive homogeneity). -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hP : IsAtomless P) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho rhoStar : (Ω → ℝ) → ℝ) (hpair : IsPTailPair P p rho rhoStar) :
    (IsCoherent P rho ↔ IsCoherent P rhoStar) ∧
    (IsConvexRiskMeasure P rho ↔ IsConvexRiskMeasure P rhoStar) ∧
    (IsMonetary P (Linf P) rho ↔ IsMonetary P (Linf P) rhoStar) := by
  -- the three imported platform statements = the assumptions of this reduction
  have h1i := theorem_1_i P hP p hp0 hp1 rho rhoStar hpair
  have h1ii := theorem_1_ii P hP p hp0 hp1 rho rhoStar hpair
  have hmono_iff := h1i.1
  have htrans_iff := h1i.2.1
  have poshom_iff := h1i.2.2.1
  have hconv_fwd := h1ii.2.1
  -- Conjunct 3 (monetary ↔): pure assembly from theorem_1_i under the IsMonetary unfolding
  have hmon : IsMonetary P (Linf P) rho ↔ IsMonetary P (Linf P) rhoStar :=
    ⟨fun h => ⟨hmono_iff.mp h.1, htrans_iff.mp h.2⟩,
     fun h => ⟨hmono_iff.mpr h.1, htrans_iff.mpr h.2⟩⟩
  -- Conjunct 2, forward leg: monetary rides the line above; convexity rides theorem_1_ii clause 2
  have hcvx_fwd : IsConvexRiskMeasure P rho → IsConvexRiskMeasure P rhoStar := by
    intro h
    exact ⟨hmon.mp h.1, hconv_fwd h.2⟩
  -- Conjunct 2, reverse leg (Row C): via theorem_3 at n = 2 marginals
  have hcvx_bwd : IsConvexRiskMeasure P rhoStar → IsConvexRiskMeasure P rho := by
    intro hstar
    have hmonoStar : IsMonotone P (Linf P) rhoStar := hstar.1.1
    have hmono : IsMonotone P (Linf P) rho := hmono_iff.mpr hmonoStar
    have hconv_star : IsConvexRM P rhoStar := hstar.2
    have hconv_rho : IsConvexRM P rho := by
      intro X hX Y hY lam hl0 hl1
      by_cases hz : lam = 0
      · -- edge case λ = 0: the mixture degenerates to Y
        subst hz
        have hM : (fun ω => (0 : ℝ) * X ω + (1 - 0) * Y ω) = Y := by ext ω; ring
        rw [hM]
        simp only [zero_mul, sub_zero, one_mul, zero_add]
        exact le_rfl
      · by_cases hz1 : lam = 1
        · -- edge case λ = 1: the mixture degenerates to X
          subst hz1
          have hM : (fun ω => (1 : ℝ) * X ω + (1 - 1) * Y ω) = X := by ext ω; ring
          rw [hM]
          simp only [one_mul, sub_self, zero_mul, add_zero]
          exact le_rfl
        · -- main branch: λ ∈ (0, 1); Row C through theorem_3
          have hl0' : 0 < lam := lt_of_le_of_ne hl0 (Ne.symm hz)
          have hl1' : lam < 1 := lt_of_le_of_ne hl1 hz1
          have h1l : 0 < 1 - lam := sub_pos.mpr hl1'
          let Xs : Fin 2 → Ω → ℝ :=
            ![fun ω => lam * X ω, fun ω => (1 - lam) * Y ω]
          have hXs : ∀ i, Xs i ∈ Linf P := by
            intro i
            fin_cases i
            · simpa [Xs] using linf_const_mul hX lam
            · simpa [Xs] using linf_const_mul hY (1 - lam)
          -- C2: the theorem_3 aggregation-supremum identity at these marginals
          have t3 := theorem_3 P hP p hp0 hp1 rho rhoStar hpair hmono hmonoStar 2 Xs hXs
          -- C1: the mixture itself is an AggSet member (diagonal witness: Xs itself)
          have hMine : (fun ω => lam * X ω + (1 - lam) * Y ω) ∈ AggSet P Xs := by
            refine ⟨Xs, ?_, ?_⟩
            · intro i
              exact ⟨hXs i, fun _ => rfl⟩
            · ext ω
              simp [Xs, Fin.sum_univ_two]
          -- C3–C5: EVERY TailAggSet member is bounded by λρ(X) + (1−λ)ρ(Y)
          have hbound : ∀ T ∈ TailAggSet P p Xs,
              (rhoStar T : EReal) ≤ (lam * rho X + (1 - lam) * rho Y : EReal) := by
            intro T hT
            obtain ⟨Ys, hYs, hTdef⟩ := hT
            have hpt0 : IsPTailOf P p (fun ω => lam * X ω) (Ys 0) := by
              simpa [Xs] using (hYs 0).2
            have hpt1 : IsPTailOf P p (fun ω => (1 - lam) * Y ω) (Ys 1) := by
              simpa [Xs] using (hYs 1).2
            -- M2 rescaling of both tail witnesses
            have hU0' : IsPTailOf P p X (fun ω => Ys 0 ω / lam) := isPTailOf_div hl0' hpt0
            have hV0' : IsPTailOf P p Y (fun ω => Ys 1 ω / (1 - lam)) := isPTailOf_div h1l hpt1
            have hlinfU0 : (fun ω => Ys 0 ω / lam) ∈ Linf P := by
              simp only [div_eq_mul_inv]
              exact linf_mul_const (hYs 0).1 lam⁻¹
            have hlinfV0 : (fun ω => Ys 1 ω / (1 - lam)) ∈ Linf P := by
              simp only [div_eq_mul_inv]
              exact linf_mul_const (hYs 1).1 (1 - lam)⁻¹
            -- C4: pair-axiom identification (free from hpair)
            have hpairX : rho X = rhoStar (fun ω => Ys 0 ω / lam) :=
              hpair.2 X hX _ hlinfU0 hU0'
            have hpairY : rho Y = rhoStar (fun ω => Ys 1 ω / (1 - lam)) :=
              hpair.2 Y hY _ hlinfV0 hV0'
            -- C5: convexity of ρ* at the rescaled witnesses
            have hcvx := hconv_star (fun ω => Ys 0 ω / lam) hlinfU0
              (fun ω => Ys 1 ω / (1 - lam)) hlinfV0 lam hl0 hl1
            have key : rhoStar T ≤ lam * rho X + (1 - lam) * rho Y := by
              have hmix : (fun ω => lam * (Ys 0 ω / lam) + (1 - lam) * (Ys 1 ω / (1 - lam)))
                  = fun ω => Ys 0 ω + Ys 1 ω := by
                ext ω
                field_simp [hl0'.ne', h1l.ne']
                try ring
              have hT' : T = fun ω => Ys 0 ω + Ys 1 ω := by
                rw [hTdef]
                ext ω
                exact Fin.sum_univ_two (fun i => Ys i ω)
              have hcvx' := hcvx
              rw [hmix, ← hT', ← hpairX, ← hpairY] at hcvx'
              exact hcvx'
            exact_mod_cast key
          -- C6: EReal-sup packaging (T3_Reduction proven pattern)
          have hstep1 : (rho (fun ω => lam * X ω + (1 - lam) * Y ω) : EReal)
              ≤ ⨆ S ∈ AggSet P Xs, (rho S : EReal) :=
            le_iSup₂ (f := fun S (_ : S ∈ AggSet P Xs) => (rho S : EReal)) _ hMine
          have hstep3 : ⨆ T ∈ TailAggSet P p Xs, (rhoStar T : EReal)
              ≤ (lam * rho X + (1 - lam) * rho Y : EReal) :=
            iSup₂_le (f := fun T (_ : T ∈ TailAggSet P p Xs) => (rhoStar T : EReal)) hbound
          exact_mod_cast
            le_trans hstep1 (le_trans (le_of_eq t3) hstep3)
    exact ⟨hmon.mpr hstar.1, hconv_rho⟩
  -- Assemble the three conjuncts of the parent conclusion
  have hcvx_iff : IsConvexRiskMeasure P rho ↔ IsConvexRiskMeasure P rhoStar :=
    ⟨hcvx_fwd, hcvx_bwd⟩
  have hcoh_iff : IsCoherent P rho ↔ IsCoherent P rhoStar :=
    ⟨fun h => ⟨hcvx_iff.mp h.1, poshom_iff.mp h.2⟩,
     fun h => ⟨hcvx_iff.mpr h.1, poshom_iff.mpr h.2⟩⟩
  exact ⟨hcoh_iff, hcvx_iff, hmon⟩

end TailRiskTheory.Generator

-- ============================================================
-- ROOT-LEVEL EXTRACTION ALIASES (T3_Reduction.lean proven recipe)
-- Platform /verify extracts the declaration named bare root-level `solution`;
-- namespaced constants are invisible to it. Form: repeat the parent's
-- full binders + type verbatim [theorem requires an explicit type annotation];
-- body = POSITIONAL @-application of the namespaced constant [bare @const body
-- fails: declaration binders are introduced before the body is checked],
-- instance binders as `_`. Optional skeleton-name alias `theorem_1_iii` included.
-- ============================================================
open MeasureTheory ProbabilityTheory
open TailRiskTheory.Generator
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hP : IsAtomless P) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho rhoStar : (Ω → ℝ) → ℝ) (hpair : IsPTailPair P p rho rhoStar) :
    (IsCoherent P rho ↔ IsCoherent P rhoStar) ∧
    (IsConvexRiskMeasure P rho ↔ IsConvexRiskMeasure P rhoStar) ∧
    (IsMonetary P (Linf P) rho ↔ IsMonetary P (Linf P) rhoStar) :=
  @TailRiskTheory.Generator.solution Ω _ P _ hP p hp0 hp1 rho rhoStar hpair

theorem theorem_1_iii {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hP : IsAtomless P) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho rhoStar : (Ω → ℝ) → ℝ) (hpair : IsPTailPair P p rho rhoStar) :
    (IsCoherent P rho ↔ IsCoherent P rhoStar) ∧
    (IsConvexRiskMeasure P rho ↔ IsConvexRiskMeasure P rhoStar) ∧
    (IsMonetary P (Linf P) rho ↔ IsMonetary P (Linf P) rhoStar) :=
  @TailRiskTheory.Generator.solution Ω _ P _ hP p hp0 hp1 rho rhoStar hpair