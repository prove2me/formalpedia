-- Prove2me | solution 1 for TailRiskTheory.Generator.theorem_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-12T01:16:12.428381+00:00
-- url     : https://prove2.me/submissions/a2717705-8feb-47e3-9816-b0c6d07898fb
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_4d.hex_f3.Def_TailRiskTheory_Generator_Model
import Theorems.hex_ad.hex_32.Thm_TailRiskTheory_Generator_dir1_domination_package
import Theorems.hex_7f.hex_ab.Thm_TailRiskTheory_Generator_dir2_domination_package

/-!
# T3_Reduction — PLATFORM-NATIVE REDUCTION of `theorem_3` (Package R)
Platform id 49a6d46f-418b-4e93-a11f-746fd70bb243 · eq. (7), p. 10 of *A Theory for Measures of
Tail Risk* · Date: 2026-12-12 (UTC)

PURPOSE (Reductions workflow, prove.md): a submission is SKETCH_ACCEPTED when the reduction
proof itself is fully verified and imports one or more Open platform theorems; the rule is
absolute — this file's OWN code contains no admitted gaps whatsoever. The two direction gaps
of the aggregation-supremum identity live SERVER-SIDE in two Open platform children registered
from the formal statements of the historical `T3_Sketch.lean` submission (that file is left
untouched as the failure-group artifact this package supersedes):

- **O1 (Dir1)** → imported platform child `TailRiskTheory.Generator.dir1_domination_package`
  (module `Theorems.Thm_TailRiskTheory_Generator_dir1_domination_package`) — OPEN.
- **O2 (Dir2)** → imported platform child `TailRiskTheory.Generator.dir2_domination_package`
  (module `Theorems.Thm_TailRiskTheory_Generator_dir2_domination_package`) — OPEN.

(v2 correction: the v1 children were registered under a separate top-level wrapper namespace
whose payload preamble could not resolve the Generator-namespace definitions — server-side
failure confirmed; the orchestrator re-registered both under the mission namespace; the v1
local stub mirrors were removed. This file lives INSIDE `namespace TailRiskTheory.Generator`,
so the imported children resolve UNQUALIFIED — no prefix anywhere in this package. Full v1
history: `T3_REDUCTION_REPORT.md` §2 + `t3red_build.log` sessions 1–4.)

STRUCTURE: primary root declaration `theorem solution` carries the parent's EXACT skeleton
statement (machine-diffed verbatim against
`prove2me_workspace/Theorems/Thm_TailRiskTheory_Generator_theorem_3.lean` lines 14–19) with a
complete own-code body: `le_antisymm` + two `iSup₂_le` branches applying the imported children
(elementwise-domination packages → EReal-iSup monotonicity). Secondary alias `theorem theorem_3`
preserves the skeleton-name convention with `solution` applied to every parent binder by name
(a bare `:= solution` does NOT elaborate — verified empirically; alias-risk note: if the
platform ever rejects the extra declaration or expects ONLY `solution`, removal of that block
is the one-edit fallback — see `T3_REDUCTION_REPORT.md`). `aggSet_nonempty` (left index set of
the identity is always nonempty, obligation O4-left) stays in-file, own code, complete.

PROVENANCE / EVIDENCE POINTERS (full prose lives in
`actuarial_work/tailrisk/attempt_3_recon/explanation_3_sketch.txt` §3/§4/§6):
- Child 1 (O1) open core = the pointwise mass-injection inequality at the cdf level,
  F_{σ^clip}(x) ≤ (F_σ(x) − p)₊/(1−p)  [equivalently σ^clip ≥_st T(σ_π) for EVERY coupling π],
  the named gap of the clip-coupling route (witnesses Zᵢ := q_{τᵢ}((Uᵢ − p)₊/(1−p)), member-law
  pinning via the IsPTailOf cdf equation). Validation status: exact on the F1-family p=⅓
  (matching map u = 1.5t − ½, bijective on the full continuum) + 1475-model exhaustive lattice
  sweep and 15-model continuum-aware sweep (dense rational tables D ≤ 60, genuinely monotone
  f-batteries): ZERO genuine violations. Three failed formalization attempts documented in
  `attempt_3_recon/DIR1_ATTEMPT_LOG.md` (two budget/context deaths, one empty-artifact numerics
  run; slot SHELVED per the no-grind-after-three-failures rule; retry protocol: verification-only
  scope inside a surviving conversation).
- Child 2 (O2) HARD-OPEN. Certified structural facts (explanation §4): NO universal dominating
  coupling exists — probe_comono.py: 92 sampled failures across 15 swept models; F1-family
  p=⅓: 46 of 47 sampled couplings FAIL domination by D₀ = ¼δ₋₁+¾δ₂; Rademacher² p=½:
  comonotone vs independent couplings ≤_st-INCOMPARABLE (no universal stochastic maximal element
  even at n = 2); antithetic hand witness. Hence any dominating coupling MUST depend on C —
  candidate mechanism: fiber transport Φᵢ (lower-p-block move) + common-U digit-split alignment,
  plausible but unverified beyond the exact-match family. Ledger (STRATEGY_T3.md §4 "Verdicts"):
  LIKELY-TRUE — no counterexample despite the full adversarial search program.
- Assembly attribution: the EReal-iSup assembly pattern below is inlined from
  `attempt_3_recon/T3Conj.lean` (`theorem_3_of_packages`, compiled — `T3Conj.olean` beside it),
  which packages the two directions as elementwise variable-level domination packages.
- Obligation map (explanation §6): O1/O2 → the two imported Open children; O3 (coupling
  realizability, claim (R)) remains open platform-side and gates the latent clip construction
  inside child 1; O4-left proved here (`aggSet_nonempty`), O4-right dropped from this reduction
  (the assembly consumes no nonemptiness); O5 (optional weakening of the two monotonicity
  hypotheses) noted, not actioned — both kept verbatim per the platform skeleton.

Base-case remark (comment only): for n = 0 both index sets collapse to {fun _ => 0}; for n = 1
the identity is the one-coordinate instance of the same two packages.
-/

namespace TailRiskTheory.Generator

open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

/-- **COMPLETE (own code).** Left index set of the identity is always nonempty: the
representatives `Xs` themselves are a legal `AggSet` witness (law-pinning holds by reflexivity
of `distFn`). Discharges the LEFT half of obligation O4 ("both index sets are nonempty",
explanation_3_sketch.txt §6). Kept in-file from the T3_Sketch lineage unchanged in content. -/
theorem aggSet_nonempty {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (Xs : Fin n → Ω → ℝ) (hXs : ∀ i, Xs i ∈ Linf P) :
    (AggSet P Xs).Nonempty := by
  refine ⟨fun ω => ∑ i, Xs i ω, Xs, ?_, rfl⟩
  intro i
  exact ⟨hXs i, fun _ => rfl⟩

/-- **PRIMARY ROOT DECLARATION — `solution`.** Theorem 3, p. 10 (platform id
49a6d46f-418b-4e93-a11f-746fd70bb243): for a `p`-tail pair `(ρ, ρ^*)` of monotone risk measures
and any distributions `F_1, …, F_n` (the laws of `Xs 1, …, Xs n ∈ 𝒳`), the aggregation supremum
over `AggSet` couplings equals the pinned-tail supremum over `TailAggSet` (eq. (7)).

STATEMENT VERBATIM from the platform skeleton (machine-diffed). PROOF STATUS: the body below is
COMPLETE own code — `le_antisymm` + two `iSup₂_le` branches; the only external steps are the two
IMPORTED PLATFORM CHILDREN (Open), whose admitted gaps are O1/O2 of explanation_3_sketch.txt §6
and live server-side. Axiom profile: the standard trio plus the admission axiom flowing THROUGH
the imported children — the platform-sanctioned reduction profile (audit recorded in
`T3_REDUCTION_REPORT.md` / `t3red_axcheck.log`). -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hP : IsAtomless P) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho rhoStar : (Ω → ℝ) → ℝ) (hpair : IsPTailPair P p rho rhoStar)
    (hmono : IsMonotone P (Linf P) rho) (hmonoStar : IsMonotone P (Linf P) rhoStar)
    (n : ℕ) (Xs : Fin n → Ω → ℝ) (hXs : ∀ i, Xs i ∈ Linf P) :
    (⨆ S ∈ AggSet P Xs, (rho S : EReal)) = ⨆ T ∈ TailAggSet P p Xs, (rhoStar T : EReal) := by
  refine le_antisymm ?_ ?_
  · -- LHS ≤ RHS: every S is dominated by some TailAggSet member (imported child 1, Open = O1),
    -- which is ≤ the iSup
    refine iSup₂_le (fun S hS => ?_)
    obtain ⟨T, hT, hle⟩ :=
      dir1_domination_package P hP p hp0 hp1 rho rhoStar hpair hmonoStar n Xs hXs S hS
    exact le_trans (by exact_mod_cast hle)
      (le_trans (le_iSup (fun _ : T ∈ TailAggSet P p Xs => (rhoStar T : EReal)) hT)
        (le_iSup (fun T' => ⨆ (_ : T' ∈ TailAggSet P p Xs), (rhoStar T' : EReal)) T))
  · -- RHS ≤ LHS: symmetric direction through imported child 2 (Open = O2)
    refine iSup₂_le (fun T hT => ?_)
    obtain ⟨S, hS, hle⟩ :=
      dir2_domination_package P hP p hp0 hp1 rho rhoStar hpair hmono n Xs hXs T hT
    exact le_trans (by exact_mod_cast hle)
      (le_trans (le_iSup (fun _ : S ∈ AggSet P Xs => (rho S : EReal)) hS)
        (le_iSup (fun S' => ⨆ (_ : S' ∈ AggSet P Xs), (rho S' : EReal)) S))

/-- **SECONDARY ALIAS — skeleton-name convention.** Identical binders and type as `solution`;
body is `solution` applied to every parent binder by name (a bare `:= solution` does NOT
elaborate: Lean 4 will not auto-apply a constant to an expected equality type — verified
empirically, REDUCTION session-2 error). ALIAS-RISK NOTE (T3_REDUCTION_REPORT.md): if the
platform ever rejects the extra declaration or expects ONLY `solution`, deleting this
declaration block is the one-edit fallback. -/
theorem theorem_3 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hP : IsAtomless P) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho rhoStar : (Ω → ℝ) → ℝ) (hpair : IsPTailPair P p rho rhoStar)
    (hmono : IsMonotone P (Linf P) rho) (hmonoStar : IsMonotone P (Linf P) rhoStar)
    (n : ℕ) (Xs : Fin n → Ω → ℝ) (hXs : ∀ i, Xs i ∈ Linf P) :
    (⨆ S ∈ AggSet P Xs, (rho S : EReal)) = ⨆ T ∈ TailAggSet P p Xs, (rhoStar T : EReal) :=
  solution (Ω := Ω) (P := P) (hP := hP) (p := p) (hp0 := hp0) (hp1 := hp1)
    (rho := rho) (rhoStar := rhoStar) (hpair := hpair) (hmono := hmono)
    (hmonoStar := hmonoStar) (n := n) (Xs := Xs) (hXs := hXs)

end TailRiskTheory.Generator

/-! ## Trailing comment — REDUCTION PROFILE + OBLIGATION INVENTORY

This file's own code is admission-free (verified: `grep -c` for the admission keyword returns 0;
compile log shows zero warnings/errors from this file). The complete axiom dependency of
`solution` / `theorem_3` is: propext, Classical.choice, Quot.sound, plus the admission axiom
ENTERING VIA THE TWO IMPORTED OPEN CHILDREN — exactly the platform-sanctioned SKETCH_ACCEPTED
reduction profile of prove.md ("Proof verified, but it imports one or more Open platform
theorems"). Audit output preserved in `t3red_axcheck.log`.

| label | destination                                            | status in this package                     |
|-------|--------------------------------------------------------|--------------------------------------------|
| O1    | imported platform child `TailRiskTheory.Generator.dir1_domination_package` | OPEN (server-side); consumed by `solution` Dir1 branch |
| O2    | imported platform child `TailRiskTheory.Generator.dir2_domination_package` | OPEN (server-side); consumed by `solution` Dir2 branch |
| O3    | coupling realizability (claim (R), uniform RV)         | still open platform-side; gates child 1's latent construction; infra pointer `Realizations.exists_tailReal` (attempt_1i/infra, off-path, cited not imported) |
| O4    | left nonemptiness PROVED here (`aggSet_nonempty`); right nonemptiness dropped (assembly consumes no nonemptiness; T3Conj's hneL/hneR were likewise unused) | partial-by-design |
| O5    | optional monotonicity weakening                        | noted, not actioned; both hypotheses kept verbatim per skeleton |
-/
-- ============================================================
-- ROOT-LEVEL EXTRACTION ALIASES [orchestrator-added after Package-R closure]
-- Platform /verify extracts the declaration named bare root-level `solution`;
-- namespaced constants are invisible to it [WA 'Unknown identifier solution',
-- submission 19c20938 on theorem_1_i]. Form proven locally: repeat the parent's
-- full binders + type verbatim [theorem requires explicit type annotation];
-- body = NAMED APPLICATION of the namespaced constant [bare @const body fails:
-- declaration binders are introduced before the body is checked].
-- ============================================================
open MeasureTheory ProbabilityTheory
open TailRiskTheory.Generator
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hP : IsAtomless P) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho rhoStar : (Ω → ℝ) → ℝ) (hpair : IsPTailPair P p rho rhoStar)
    (hmono : IsMonotone P (Linf P) rho) (hmonoStar : IsMonotone P (Linf P) rhoStar)
    (n : ℕ) (Xs : Fin n → Ω → ℝ) (hXs : ∀ i, Xs i ∈ Linf P) :
    (⨆ S ∈ AggSet P Xs, (rho S : EReal)) = ⨆ T ∈ TailAggSet P p Xs, (rhoStar T : EReal) :=
  @TailRiskTheory.Generator.theorem_3 Ω _ P _ hP p hp0 hp1 rho rhoStar hpair hmono hmonoStar n Xs hXs

theorem theorem_3 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hP : IsAtomless P) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho rhoStar : (Ω → ℝ) → ℝ) (hpair : IsPTailPair P p rho rhoStar)
    (hmono : IsMonotone P (Linf P) rho) (hmonoStar : IsMonotone P (Linf P) rhoStar)
    (n : ℕ) (Xs : Fin n → Ω → ℝ) (hXs : ∀ i, Xs i ∈ Linf P) :
    (⨆ S ∈ AggSet P Xs, (rho S : EReal)) = ⨆ T ∈ TailAggSet P p Xs, (rhoStar T : EReal) :=
  @TailRiskTheory.Generator.theorem_3 Ω _ P _ hP p hp0 hp1 rho rhoStar hpair hmono hmonoStar n Xs hXs
