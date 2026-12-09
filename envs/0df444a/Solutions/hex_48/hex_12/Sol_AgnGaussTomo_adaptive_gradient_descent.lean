-- Prove2me | solution 1 for AgnGaussTomo.adaptive_gradient_descent
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-09T01:42:46.259911+00:00
-- url     : https://prove2.me/submissions/8751666a-93ed-4276-92c1-8a1b8328eb5e

import Mathlib
import Definitions.hex_63.hex_e9.Def_AgnGaussTomo_fobj
import Definitions.hex_93.hex_6a.Def_AgnGaussTomo_Succeeds
import Definitions.hex_ea.hex_0b.Def_AgnGaussTomo_IsSeededProjective
import Theorems.hex_83.hex_0c.Thm_AgnGaussTomo_uniform_projective_gradient_readout
import Theorems.hex_fa.hex_31.Thm_LogLogJam_Supplement_nonadaptive_transcript_product

section
/-!
The following three modules adapt the Apache-2.0 proof of McDiarmid's inequality
in StatLean/Stat-Lean, revision b972a0814e305fc132179660e3b2f9f1bfaf5b92.
The compatibility edits adapt Lean 4.35 elaboration to Lean 4.33.1.
Source: https://github.com/StatLean/Stat-Lean/tree/b972a0814e305fc132179660e3b2f9f1bfaf5b92
-/
section
/- Source module StatLean.ConcentrationInequalities.McDiarmid.CondHoeffding -/

/-!
# Conditional Hoeffding MGF lemma

Junwei Lu, *Big Data Analysis*, Springer Nature Switzerland, 2025
(ISBN 978-3-032-03160-0), Chapter 4 (Concentration Inequalities), §4.2
(Sub-Gaussian Random Variables), Theorem 4.7 (Hoeffding Inequality): for a real random variable `Z`
that is conditionally bounded in an interval of length `c = b − a` given a
sub-σ-algebra `m`, the conditional MGF of the centered random variable
`Z − E[Z|m]` is bounded by `exp(λ² c² / 8)` almost surely. This is the
per-step MGF estimate underpinning McDiarmid's bounded differences inequality
(Lu, *Big Data Analysis*, Chapter 5 §5.1, Theorem 5.1 (McDiarmid Inequality)).

The proof builds a `ProbabilityTheory.HasCondSubgaussianMGF` witness for
`W := Z − E[Z|m]` with parameter `((b − a)/2)² = c²/4`, by applying Mathlib's
unconditional Hoeffding lemma `hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`
fiber-by-fiber against the conditional-expectation kernel `condExpKernel μ m`.
The fiber hypotheses (per-fiber boundedness, integrability, zero mean) are
transported from their global statements via `Measure.ae_ae_of_ae_comp`,
`Measure.ae_integrable_of_integrable_comp`, and
`condExp_ae_eq_trim_integral_condExpKernel` (plus `MeasureTheory.condExp_sub`
and `condExp_of_stronglyMeasurable` to identify `μ[W|m] = 0` a.s.). The bound
then follows from `HasCondSubgaussianMGF.ae_condExp_le`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace StatLean.ConcentrationInequalities

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  [StandardBorelSpace Ω] {μ : Measure Ω}

/-- **Conditional Hoeffding MGF lemma** (Lu-BDA Chapter 4 §4.2 Sub-Gaussian Random Variables,
Theorem 4.7 (Hoeffding Inequality); per-step estimate for the McDiarmid Inequality, Chapter 5 §5.1
Theorem 5.1).

If a real random variable `Z` satisfies, almost surely,
`Z − E[Z|m] ∈ Set.Icc a b` for fixed reals `a, b`, then for every `λ : ℝ` the
conditional MGF obeys
`E[exp(λ (Z − E[Z|m])) | m] ≤ exp(λ² (b − a)² / 8)` almost surely.

The proof goes via the per-fiber unconditional Hoeffding lemma applied to the
conditional-expectation kernel `condExpKernel μ m`. -/
theorem condExp_hoeffding_mgf [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) {Z : Ω → ℝ} {a b : ℝ}
    -- USER-INPUT: Z is integrable w.r.t. μ; Lu-BDA §4.2 (regularity, implicit in the book).
    (hZ_int : Integrable Z μ)
    -- USER-INPUT: Z − E[Z|m] ∈ [a,b] almost surely (length b−a = McDiarmid constant); Lu-BDA §4.2.
    (hbound : ∀ᵐ ω ∂μ, Z ω - (μ[Z | m]) ω ∈ Set.Icc a b)
    (lam : ℝ) :
    ∀ᵐ ω ∂μ, (μ[fun ω' => Real.exp (lam * (Z ω' - (μ[Z | m]) ω')) | m]) ω
      ≤ Real.exp (lam ^ 2 * (b - a) ^ 2 / 8) := by
  -- Centered variable `W := Z - μ[Z | m]` (pointwise).
  -- LEAN-ONLY: integrability and a.e. measurability of W.
  have hW_int : Integrable (fun ω => Z ω - (μ[Z | m]) ω) μ :=
    hZ_int.sub integrable_condExp
  have hW_aem : AEMeasurable (fun ω => Z ω - (μ[Z | m]) ω) μ :=
    hW_int.1.aemeasurable
  -- Step 1: `μ[W|m] = 0` a.e. (μ) — via `condExp_sub` and the fact that the inner
  -- `μ[Z | m]` is itself `m`-strongly-measurable hence its own conditional expectation.
  have h_inner : (μ[(μ[Z | m]) | m]) = (μ[Z | m]) := by
    refine condExp_of_stronglyMeasurable hm ?_ integrable_condExp
    exact stronglyMeasurable_condExp
  have h_sub :
      μ[fun ω => Z ω - (μ[Z | m]) ω | m]
        =ᵐ[μ] (μ[Z | m]) - μ[(μ[Z | m]) | m] :=
    condExp_sub hZ_int integrable_condExp m
  have h_condExp_W_zero :
      μ[fun ω => Z ω - (μ[Z | m]) ω | m] =ᵐ[μ] (0 : Ω → ℝ) := by
    filter_upwards [h_sub] with ω hω
    have : ((μ[Z | m]) - μ[(μ[Z | m]) | m]) ω = (μ[Z | m]) ω - (μ[(μ[Z | m]) | m]) ω := rfl
    rw [hω, this, h_inner]
    simp
  -- Step 1': lift to `μ.trim hm` via `m`-strong measurability.
  have h_condExp_W_zero_trim :
      μ[fun ω => Z ω - (μ[Z | m]) ω | m] =ᵐ[μ.trim hm] (0 : Ω → ℝ) :=
    stronglyMeasurable_condExp.ae_eq_trim_of_stronglyMeasurable hm
      stronglyMeasurable_zero h_condExp_W_zero
  -- Step 2: condExpKernel disintegration.
  have h_disint :
      μ[fun ω => Z ω - (μ[Z | m]) ω | m] =ᵐ[μ.trim hm]
        fun ω' => ∫ y, (Z y - (μ[Z | m]) y) ∂((condExpKernel μ m) ω') :=
    condExp_ae_eq_trim_integral_condExpKernel hm hW_int
  -- Per-fiber zero mean.
  have h_fiber_zero : ∀ᵐ ω' ∂(μ.trim hm),
      ∫ y, (Z y - (μ[Z | m]) y) ∂((condExpKernel μ m) ω') = 0 := by
    filter_upwards [h_disint.symm.trans h_condExp_W_zero_trim] with ω' h
    simpa using h
  -- Step 3: per-fiber boundedness.
  have hμ_eq : (condExpKernel μ m) ∘ₘ (μ.trim hm) = μ := condExpKernel_comp_trim hm
  have h_fiber_bound : ∀ᵐ ω' ∂(μ.trim hm),
      ∀ᵐ ω ∂((condExpKernel μ m) ω'), Z ω - (μ[Z | m]) ω ∈ Set.Icc a b := by
    refine Measure.ae_ae_of_ae_comp ?_
    rw [hμ_eq]; exact hbound
  -- Per-fiber AEMeasurable of W.
  have h_fiber_aem : ∀ᵐ ω' ∂(μ.trim hm),
      AEMeasurable (fun ω => Z ω - (μ[Z | m]) ω) ((condExpKernel μ m) ω') := by
    have h1 : Integrable (fun ω => Z ω - (μ[Z | m]) ω)
        ((condExpKernel μ m) ∘ₘ (μ.trim hm)) := by
      rw [hμ_eq]; exact hW_int
    filter_upwards [Measure.ae_integrable_of_integrable_comp h1] with ω' hI
    exact hI.aestronglyMeasurable.aemeasurable
  -- Step 4: assemble `Kernel.HasSubgaussianMGF` witness, i.e. `HasCondSubgaussianMGF`.
  have hCS : HasCondSubgaussianMGF m hm (fun ω => Z ω - (μ[Z | m]) ω)
      ((‖b - a‖₊ / 2) ^ 2) μ := by
    refine ⟨?_, ?_⟩
    · intro t
      rw [hμ_eq]
      exact integrable_exp_mul_of_mem_Icc hW_aem hbound
    · filter_upwards [h_fiber_bound, h_fiber_zero, h_fiber_aem]
        with ω' h_bd h_mean h_aem t
      have h_subg :
          HasSubgaussianMGF (fun ω => Z ω - (μ[Z | m]) ω)
            ((‖b - a‖₊ / 2) ^ 2) ((condExpKernel μ m) ω') :=
        hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero h_aem h_bd h_mean
      exact h_subg.mgf_le t
  -- Step 5: extract conditional MGF bound; convert the constant.
  have hAE := hCS.ae_condExp_le lam
  -- `(((‖b - a‖₊ / 2)^2 : ℝ≥0) : ℝ) = (b - a)^2 / 4`.
  have h_const : ((((‖b - a‖₊ : ℝ≥0) / 2) ^ 2 : ℝ≥0) : ℝ) = (b - a) ^ 2 / 4 := by
    push_cast
    rw [Real.norm_eq_abs, div_pow, sq_abs]
    ring
  filter_upwards [hAE] with ω hω
  refine hω.trans (le_of_eq ?_)
  apply congr_arg Real.exp
  rw [h_const]
  ring

end StatLean.ConcentrationInequalities

end

section
/- Source module StatLean.ConcentrationInequalities.McDiarmid.DoobDecomposition -/

/-! # Doob-martingale MGF bound (Lu-BDA §5.1, Theorem 5.1, McDiarmid Inequality)

We prove that McDiarmid's bounded-differences function satisfies
`HasSubgaussianMGF (f(X) − E[f(X)]) (∑ₖ (‖cₖ‖₊/2)²) μ`
by building the Doob martingale Mₖ = E[f(X) | σ(X₀,...,Xₖ₋₁)] and applying
Mathlib's Azuma–Hoeffding tower theorem `HasSubgaussianMGF.sum_of_hasCondSubgaussianMGF`.

MGF bound: `∀ λ, E[exp(λ(f(X) − E[f(X)]))] ≤ exp(λ² ∑ₖ cₖ²/8)`.

**Architecture:**
1. `allVars`, `natFiltration`, `doobMartingale`, `doobIncrement` — the core objects.
2. Independence-factorization machinery (`§5.1`): `projVars`/`combineAt`/`condMean`,
   `condDistrib_eq_const_of_indepFun` (independence ⇒ conditional law = marginal),
   `condExpKernel_ae_eq_const_of_measurable` (fiber-constancy), `increment_factorization`
   (`Mⱼ = condMean` of the prefix block), `condMean_update_le` (oscillation `≤ cₖ`).
3. `increment_bounded_of_bounded_differences` — the per-increment `[−cₖ, cₖ]` / fiber-wise
   `[a, a+cₖ]` bounds, assembled from the §5.1 machinery.
4. `increment_hasCondSubgaussianMGF` — proved by wrapping `condExp_hoeffding_mgf`
   (CondHoeffding.lean) fiber-by-fiber.
5. `mgf_sub_expectation_le` — proved rigorously via
   `HasSubgaussianMGF.sum_of_hasCondSubgaussianMGF`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace StatLean.ConcentrationInequalities

section FiberConstancy

-- Variable order `{m} [mΩ]` keeps `mΩ` as the canonical `MeasurableSpace Ω` instance for
-- `Measure Ω`, while exposing the sub-σ-algebra `m` as a hypothesis (cf. Mathlib's
-- `condExpKernel` API). This block is `β`-free, so it lives outside `DoobDecomposition`.
variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {α : Type*} [MeasurableSpace α] [MeasurableEq α]

/-- **Helper.** Any `m`-measurable function is a.e. constant (equal to its value at `ω'`) on the
fiber `condExpKernel μ m ω'`. Proof: under `μ.trim hm ⊗ₘ condExpKernel μ m` the pair `(ω', ω)`
is supported on the diagonal, so `g ω = g ω'` a.e. -/
private lemma condExpKernel_ae_eq_const_of_measurable (hm : m ≤ mΩ)
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → α} (hg : Measurable[m] g) :
    ∀ᵐ ω' ∂(μ.trim hm), ∀ᵐ ω ∂(condExpKernel μ m ω'), g ω = g ω' := by
  have : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  have hcompProd :
      ∀ᵐ p ∂((μ.trim hm) ⊗ₘ condExpKernel μ m), g p.2 = g p.1 := by
    rw [compProd_trim_condExpKernel hm]
    have hdiag : @AEMeasurable Ω (Ω × Ω) (m.prod mΩ) mΩ (fun ω => (id ω, id ω)) μ :=
      @Measurable.aemeasurable Ω (Ω × Ω) mΩ (m.prod mΩ) (fun ω => (id ω, id ω)) μ
        (@Measurable.prodMk Ω mΩ Ω Ω m mΩ id id (measurable_id'' hm) measurable_id)
    have hset : MeasurableSet[m.prod mΩ] {p : Ω × Ω | g p.2 = g p.1} :=
      measurableSet_eq_fun ((hg.mono hm le_rfl).comp measurable_snd) (hg.comp measurable_fst)
    exact (@ae_map_iff Ω (Ω × Ω) mΩ (m.prod mΩ) μ (fun ω => (id ω, id ω))
      hdiag (fun p => g p.2 = g p.1) hset).mpr (ae_of_all _ (fun ω => rfl))
  exact Measure.ae_ae_of_ae_compProd hcompProd

end FiberConstancy

section DoobDecomposition

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {β : Fin n → Type*} [(i : Fin n) → MeasurableSpace (β i)]
  -- LEAN-ONLY: standard-Borel coordinate spaces; needed for condDistrib / condExpKernel
  -- disintegration of the per-coordinate conditional laws. Polish/finite/countable
  -- coordinate spaces all qualify, so this is a mild standard restriction.
  [∀ i, StandardBorelSpace (β i)] [∀ i, Nonempty (β i)]

/-! ### §1 Objects -/

/-- Pack `n` random variables into a product-valued map.
    Constitutive (Lu-BDA §5.1): the joint observable. -/
def allVars (X : ∀ i : Fin n, Ω → β i) : Ω → Π i : Fin n, β i :=
  fun ω i => X i ω

/-- Natural filtration Fₖ = σ(X₀,...,Xₖ₋₁).
    Constitutive (Lu-BDA §5.1): reveals coordinates one at a time. -/
noncomputable def natFiltration
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i)) :
    Filtration ℕ mΩ where
  seq k := ⨆ j : {j : Fin n // (j : ℕ) < k}, MeasurableSpace.comap (X j.1) inferInstance
  mono' {_ _} hkl := iSup_le fun ⟨j, hj⟩ => le_iSup_of_le ⟨j, hj.trans_le hkl⟩ le_rfl
  -- LEAN-ONLY: after destructuring {j : Fin n // j.val < k}, j : Fin n so hX j applies.
  le' _ := iSup_le fun ⟨j, _⟩ => measurable_iff_comap_le.mp (hX j)

/-- Doob martingale Mₖ = E[f(X) | Fₖ]. -/
noncomputable def doobMartingale
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) (μ : Measure Ω) : ℕ → Ω → ℝ :=
  fun k => μ[f ∘ allVars X | (natFiltration X hX) k]

/-- Doob increment: Δ₀ = 0, Δₖ₊₁ = Mₖ₊₁ − Mₖ. -/
noncomputable def doobIncrement
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) (μ : Measure Ω) : ℕ → Ω → ℝ
  | 0 => 0
  | k + 1 => doobMartingale X hX f μ (k + 1) - doobMartingale X hX f μ k

/-! ### §2 Structural lemmas -/

private lemma natFiltration_zero_eq_bot
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i)) :
    (natFiltration X hX) 0 = ⊥ := by
  change (⨆ j : {j : Fin n // (j : ℕ) < 0},
        MeasurableSpace.comap (X j.1) inferInstance) = ⊥
  exact le_antisymm
    (iSup_le (fun ⟨_, hj⟩ => absurd hj (Nat.not_lt_zero _)))
    bot_le

private lemma natFiltration_n_stronglyMeasurable
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) (hf : Measurable f) :
    StronglyMeasurable[(natFiltration X hX) n] (f ∘ allVars X) := by
  -- Override the ambient MeasurableSpace Ω with (natFiltration X hX) n so that
  -- standard lemmas (measurable_pi_lambda, measurable_iff_comap_le) produce the
  -- correct domain sigma-algebra without explicit @ annotations.
  let : MeasurableSpace Ω := (natFiltration X hX) n
  suffices h : Measurable (f ∘ allVars X) from h.stronglyMeasurable
  apply hf.comp
  apply measurable_pi_lambda _
  intro i
  -- X i is measurable w.r.t. (natFiltration X hX) n because
  -- comap (X i) inferInstance ≤ ⨆ j, comap (X j) inferInstance = (natFiltration X hX) n.
  exact measurable_iff_comap_le.mpr
    (le_iSup_of_le (⟨i, i.isLt⟩ : {j : Fin n // (j : ℕ) < n}) le_rfl)

private lemma doobMartingale_zero_eq_mean
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) {μ : Measure Ω} [IsProbabilityMeasure μ] :
    doobMartingale X hX f μ 0 = fun _ => ∫ ω', f (allVars X ω') ∂μ := by
  simp only [doobMartingale]
  rw [show (natFiltration X hX) 0 = ⊥ from natFiltration_zero_eq_bot X hX]
  simp [condExp_bot, Function.comp]

private lemma doobMartingale_n_eq_f
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) (hf : Measurable f) {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf_int : Integrable (f ∘ allVars X) μ) :
    doobMartingale X hX f μ n = f ∘ allVars X := by
  simp only [doobMartingale]
  exact condExp_of_stronglyMeasurable ((natFiltration X hX).le n)
    (natFiltration_n_stronglyMeasurable X hX f hf) hf_int

private lemma sum_doobIncrement_telescope
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) (μ : Measure Ω)
    (k : ℕ) (ω : Ω) :
    ∑ i ∈ Finset.range (k + 1), doobIncrement X hX f μ i ω =
      doobMartingale X hX f μ k ω - doobMartingale X hX f μ 0 ω := by
  induction k with
  | zero => simp [doobIncrement]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [doobIncrement, Pi.sub_apply]
    ring

private lemma doobIncrement_stronglyAdapted
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) (μ : Measure Ω) [IsFiniteMeasure μ] :
    StronglyAdapted (natFiltration X hX) (doobIncrement X hX f μ) := by
  intro k
  match k with
  | 0 => exact stronglyMeasurable_const
  | k + 1 =>
    -- Unfold to: StronglyMeasurable[(natFiltration X hX) (k+1)]
    --   (μ[f ∘ allVars X | (natFiltration X hX) (k+1)] - μ[f ∘ allVars X | (natFiltration X hX) k])
    simp only [doobIncrement, doobMartingale]
    exact stronglyMeasurable_condExp.sub
      (stronglyMeasurable_condExp.mono ((natFiltration X hX).mono' (Nat.le_succ k)))

/-! ### §3 Sub-Gaussian parameter book-keeping -/

private noncomputable def doobCY (c : Fin n → ℝ) : ℕ → ℝ≥0
  | 0 => 0
  | k + 1 => if hk : k < n then (‖c ⟨k, hk⟩‖₊ / 2) ^ 2 else 0

private lemma doobCY_zero (c : Fin n → ℝ) : doobCY c 0 = 0 := rfl

private lemma doobCY_succ (c : Fin n → ℝ) (k : ℕ) (hk : k < n) :
    doobCY c (k + 1) = (‖c ⟨k, hk⟩‖₊ / 2) ^ 2 := by simp [doobCY, hk]

private lemma sum_doobCY_eq (c : Fin n → ℝ) :
    ∑ i ∈ Finset.range (n + 1), doobCY c i = ∑ k : Fin n, (‖c k‖₊ / 2) ^ 2 := by
  -- sum_range_succ' rewrites ∑_{i<n+1} = ∑_{i<n} f(i+1) + f(0).
  rw [Finset.sum_range_succ', doobCY_zero, add_zero]
  -- sum_fin_eq_sum_range rewrites ∑_{k:Fin n} = ∑_{i<n} if h:i<n then f⟨i,h⟩ else 0.
  rw [Finset.sum_fin_eq_sum_range]
  -- Both sums now over range n; each term equals doobCY c (i+1) = if h:i<n then ... else 0.
  -- congr 1 closes by definitional equality of doobCY.
  congr 1

/-! ### §5.1 Independence factorization machinery -/

/-- Coordinates of `X` in the index set `S`, with coordinates outside `S` replaced by an
    arbitrary fixed value. LEAN-ONLY: packages the `σ(Xᵢ : i ∈ S)`-measurable "block" of
    `allVars X` as a single map into the (standard-Borel) product space, so we can feed it
    to `condDistrib` / `condExp_prod_ae_eq_integral_condDistrib`. -/
private noncomputable def projVars (X : ∀ i : Fin n, Ω → β i) (S : Finset (Fin n)) :
    Ω → Π i : Fin n, β i :=
  fun ω i => if i ∈ S then X i ω else Classical.arbitrary (β i)

/-- Reassemble a product value from its `S`-block (`w`) and `Sᶜ`-block (`v`). -/
private def combineAt (S : Finset (Fin n)) (w v : Π i : Fin n, β i) : Π i : Fin n, β i :=
  fun i => if i ∈ S then w i else v i

/-- The prefix index set `{i : Fin n | (i : ℕ) < j}`, generating the filtration level `Fⱼ`. -/
private def headSet (j : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => (i : ℕ) < j)

private lemma measurable_projVars (X : ∀ i : Fin n, Ω → β i)
    (hX : ∀ i : Fin n, Measurable (X i)) (S : Finset (Fin n)) :
    Measurable (projVars X S) := by
  apply measurable_pi_lambda _
  intro i
  by_cases h : i ∈ S
  · simp only [projVars, h, ite_true]; exact hX i
  · simp only [projVars, h, ite_false]; exact measurable_const

private lemma measurable_combineAt (S : Finset (Fin n)) :
    Measurable (fun p : (Π i : Fin n, β i) × (Π i : Fin n, β i) => combineAt S p.1 p.2) := by
  apply measurable_pi_lambda _
  intro i
  by_cases h : i ∈ S
  · simp only [combineAt, h, ite_true]; exact (measurable_pi_apply i).comp measurable_fst
  · simp only [combineAt, h, ite_false]; exact (measurable_pi_apply i).comp measurable_snd

/-- On the `S`-block / `Sᶜ`-block decomposition, recombining reproduces `allVars X`. -/
private lemma combineAt_projVars (X : ∀ i : Fin n, Ω → β i) (S : Finset (Fin n)) (ω : Ω) :
    combineAt S (projVars X S ω) (projVars X Sᶜ ω) = allVars X ω := by
  funext i
  by_cases h : i ∈ S
  · simp only [combineAt, projVars, h, ite_true, allVars]
  · have hc : i ∈ Sᶜ := Finset.mem_compl.mpr h
    simp only [combineAt, projVars, h, ite_false, hc, ite_true, allVars]

/-- **Helper (STEP 1).** If `W` and `Z` are independent, the conditional distribution of `Z`
given `W` is a.e. the constant kernel returning `Z`'s marginal law `μ.map Z`. -/
private lemma condDistrib_eq_const_of_indepFun
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {γ : Type*} [MeasurableSpace γ]
    {δ : Type*} [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
    {W : α → γ} {Z : α → δ} (hW : Measurable W) (hZ : Measurable Z)
    (h : IndepFun W Z μ) :
    condDistrib Z W μ =ᵐ[μ.map W] Kernel.const γ (μ.map Z) := by
  have h2 : μ.map (fun a => (W a, Z a)) = (μ.map W) ⊗ₘ (Kernel.const γ (μ.map Z)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hW.aemeasurable hZ.aemeasurable).1 h,
        Measure.compProd_const]
  exact condDistrib_ae_eq_of_measure_eq_compProd W hZ.aemeasurable h2

/-- The σ-algebra generated by the prefix block `projVars X (headSet j)` is exactly the
filtration level `Fⱼ = σ(X₀,...,Xⱼ₋₁)`. -/
private lemma comap_projVars_headSet
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i)) (j : ℕ) :
    MeasurableSpace.comap (projVars X (headSet j)) inferInstance = (natFiltration X hX) j := by
  apply le_antisymm
  · -- `comap ≤ Fⱼ`: `projVars X (headSet j)` is `Fⱼ`-measurable.
    let : MeasurableSpace Ω := (natFiltration X hX) j
    refine measurable_iff_comap_le.mp ?_
    refine measurable_pi_lambda _ (fun i => ?_)
    by_cases h : i ∈ headSet j
    · have hij : (i : ℕ) < j := by simpa [headSet, Finset.mem_filter] using h
      simp only [projVars, h, ite_true]
      exact measurable_iff_comap_le.mpr
        (le_iSup_of_le (⟨i, hij⟩ : {l : Fin n // (l : ℕ) < j}) le_rfl)
    · simp only [projVars, h, ite_false]; exact measurable_const
  · -- `Fⱼ ≤ comap`: each generator `comap (X l)` (with `l < j`) factors through `projVars`.
    refine iSup_le ?_
    rintro ⟨l, hl⟩
    have hxl : X l = (fun w : Π i : Fin n, β i => w l) ∘ (projVars X (headSet j)) := by
      funext ω
      have hmem : l ∈ headSet j := by simp [headSet, Finset.mem_filter, hl]
      simp only [Function.comp_apply, projVars, hmem, ite_true]
    calc MeasurableSpace.comap (X l) inferInstance
        = MeasurableSpace.comap (projVars X (headSet j))
            (MeasurableSpace.comap (fun w : Π i : Fin n, β i => w l) inferInstance) := by
          rw [hxl, ← MeasurableSpace.comap_comp]
      _ ≤ MeasurableSpace.comap (projVars X (headSet j)) inferInstance :=
          MeasurableSpace.comap_mono (le_iSup (fun a => MeasurableSpace.comap
            (fun w : Π i : Fin n, β i => w a) inferInstance) l)

/-- The prefix block `projVars X S` and its complement `projVars X Sᶜ` are independent,
inherited from the mutual independence of the family `X`. -/
private lemma indepFun_projVars (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    {μ : Measure Ω} (hX_indep : iIndepFun X μ) (S : Finset (Fin n)) :
    IndepFun (projVars X S) (projVars X Sᶜ) μ := by
  classical
  -- Fill a `T`-indexed tuple back into the full product (others arbitrary).
  let fill : ∀ (T : Finset (Fin n)), (Π i : T, β i) → (Π i : Fin n, β i) :=
    fun _ t i => if h : i ∈ _ then t ⟨i, h⟩ else Classical.arbitrary (β i)
  have hfill : ∀ T, Measurable (fill T) := by
    intro T
    refine measurable_pi_lambda _ (fun i => ?_)
    by_cases h : i ∈ T
    · simp only [fill, h, dif_pos]; exact measurable_pi_apply _
    · simp only [fill, h, dif_neg, not_false_iff]; exact measurable_const
  have hcomp : ∀ T, projVars X T = (fill T) ∘ (fun a (i : T) => X i a) := by
    intro T; funext ω i
    by_cases h : i ∈ T
    · simp only [projVars, h, ite_true, Function.comp, fill, dif_pos]
    · simp only [projVars, h, ite_false, Function.comp, fill, dif_neg, not_false_iff]
  rw [hcomp S, hcomp Sᶜ]
  exact (hX_indep.indepFun_finset S Sᶜ disjoint_compl_right hX).comp (hfill S) (hfill Sᶜ)

/-- The "future-averaged conditional mean": for a prefix value `w` (the `S`-block), integrate `f`
over the `Sᶜ`-block against its marginal law. This is the function `g` in McDiarmid's argument:
`Mⱼ = condMean … (Fⱼ-block of X)`. -/
private noncomputable def condMean (X : ∀ i : Fin n, Ω → β i) (f : (Π i : Fin n, β i) → ℝ)
    (μ : Measure Ω) (S : Finset (Fin n)) (w : Π i : Fin n, β i) : ℝ :=
  ∫ v, f (combineAt S w v) ∂(μ.map (projVars X Sᶜ))

/-- **Helper (factorization).** Under independence, the Doob martingale `Mⱼ = E[f(X) | Fⱼ]` equals
`condMean` evaluated at the `Fⱼ`-block of `X`. Proof: `condExp_prod_ae_eq_integral_condDistrib`
turns the conditional expectation into an integral against `condDistrib`, then `STEP 1`
(`condDistrib_eq_const_of_indepFun`) replaces that kernel by the `Sᶜ`-block marginal. -/
private lemma increment_factorization
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) (hf : Measurable f)
    (hf_int : Integrable (f ∘ allVars X) μ)
    (hX_indep : iIndepFun X μ) (j : ℕ) :
    doobMartingale X hX f μ j =ᵐ[μ] condMean X f μ (headSet j) ∘ projVars X (headSet j) := by
  set S := headSet j with hS
  set W := projVars X S with hW_def
  set V := projVars X Sᶜ with hV_def
  set F : (Π i : Fin n, β i) × (Π i : Fin n, β i) → ℝ :=
    fun p => f (combineAt S p.1 p.2) with hF_def
  have hW : Measurable W := measurable_projVars X hX S
  have hV : Measurable V := measurable_projVars X hX Sᶜ
  have hF : StronglyMeasurable F := (hf.comp (measurable_combineAt S)).stronglyMeasurable
  have hFWV : (fun ω => F (W ω, V ω)) = f ∘ allVars X := by
    funext ω; simp only [hF_def, Function.comp_apply, hW_def, hV_def, combineAt_projVars]
  have hFint : Integrable (fun ω => F (W ω, V ω)) μ := by rw [hFWV]; exact hf_int
  have hce := condExp_prod_ae_eq_integral_condDistrib (μ := μ) hW hV.aemeasurable hF hFint
  have hfilt : (natFiltration X hX) j = MeasurableSpace.comap W inferInstance :=
    (comap_projVars_headSet X hX j).symm
  have hindep : IndepFun W V μ := indepFun_projVars X hX hX_indep S
  have hcd := condDistrib_eq_const_of_indepFun hW hV hindep
  have hpull : (fun ω => ∫ v, F (W ω, v) ∂(condDistrib V W μ (W ω)))
      =ᵐ[μ] (fun ω => ∫ v, F (W ω, v) ∂(μ.map V)) := by
    have hΦΨ : (fun a => ∫ v, F (a, v) ∂(condDistrib V W μ a))
        =ᵐ[μ.map W] (fun a => ∫ v, F (a, v) ∂(μ.map V)) := by
      filter_upwards [hcd] with a ha
      rw [ha, Kernel.const_apply]
    exact ae_eq_comp hW.aemeasurable hΦΨ
  have hdoob : doobMartingale X hX f μ j
      = μ[fun a => F (W a, V a) | MeasurableSpace.comap W inferInstance] := by
    simp only [doobMartingale]; rw [hfilt, ← hFWV]
  have hlast : (fun ω => ∫ v, F (W ω, v) ∂(μ.map V)) = condMean X f μ S ∘ projVars X S := by
    funext ω; simp only [condMean, Function.comp_apply, hF_def, hV_def, hW_def]
  calc doobMartingale X hX f μ j
      =ᵐ[μ] (fun ω => ∫ v, F (W ω, v) ∂(condDistrib V W μ (W ω))) := by rw [hdoob]; exact hce
    _ =ᵐ[μ] (fun ω => ∫ v, F (W ω, v) ∂(μ.map V)) := hpull
    _ = condMean X f μ S ∘ projVars X S := hlast

private lemma measurable_combineAt_right (S : Finset (Fin n)) (w : Π i : Fin n, β i) :
    Measurable (fun v : Π i : Fin n, β i => combineAt S w v) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  by_cases h : i ∈ S
  · simp only [combineAt, h, ite_true]; exact measurable_const
  · simp only [combineAt, h, ite_false]; exact measurable_pi_apply i

/-- Updating coordinate `i₀ ∈ S` in the `S`-block commutes with recombining. -/
private lemma combineAt_update (S : Finset (Fin n)) {i0 : Fin n} (hi0 : i0 ∈ S)
    (w v : Π i : Fin n, β i) (y : β i0) :
    combineAt S (Function.update w i0 y) v = Function.update (combineAt S w v) i0 y := by
  funext i
  by_cases hik : i = i0
  · subst hik; simp only [combineAt, hi0, ite_true, Function.update_self]
  · rw [Function.update_of_ne hik]
    by_cases h : i ∈ S
    · simp only [combineAt, h, ite_true, Function.update_of_ne hik]
    · simp only [combineAt, h, ite_false]

/-- **Helper (oscillation).** `condMean` has oscillation `≤ b` in any single coordinate `i₀ ∈ S`,
where `b` bounds the corresponding bounded difference of `f`. (If the integrals diverge, both
`condMean` values are `0`, so the bound holds trivially.) -/
private lemma condMean_update_le
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) (hf : Measurable f)
    {i0 : Fin n} {b : ℝ}
    (hb : ∀ x : Π i : Fin n, β i, ∀ z : β i0, |f x - f (Function.update x i0 z)| ≤ b)
    (S : Finset (Fin n)) (hi0 : i0 ∈ S) (w : Π i : Fin n, β i) (y : β i0) :
    |condMean X f μ S w - condMean X f μ S (Function.update w i0 y)| ≤ b := by
  classical
  have : IsProbabilityMeasure (μ.map (projVars X Sᶜ)) :=
    μ.isProbabilityMeasure_map (measurable_projVars X hX Sᶜ).aemeasurable
  have ha_meas : Measurable (fun v => f (combineAt S w v)) :=
    hf.comp (measurable_combineAt_right S w)
  have hb_meas : Measurable (fun v => f (Function.update (combineAt S w v) i0 y)) := by
    refine hf.comp (measurable_pi_lambda _ (fun i => ?_))
    by_cases hik : i = i0
    · subst hik; simp only [Function.update_self]; exact measurable_const
    · simp only [Function.update_of_ne hik]; exact (measurable_combineAt_right S w).eval
  have hgbound : ∀ v, |f (combineAt S w v) - f (Function.update (combineAt S w v) i0 y)| ≤ b :=
    fun v => hb (combineAt S w v) y
  have hg_int : Integrable (fun v => f (combineAt S w v)
      - f (Function.update (combineAt S w v) i0 y)) (μ.map (projVars X Sᶜ)) :=
    Integrable.mono' (integrable_const b)
      (ha_meas.aestronglyMeasurable.sub hb_meas.aestronglyMeasurable)
      (ae_of_all _ (fun v => by rw [Real.norm_eq_abs]; exact hgbound v))
  have hrw : condMean X f μ S (Function.update w i0 y)
      = ∫ v, f (Function.update (combineAt S w v) i0 y) ∂(μ.map (projVars X Sᶜ)) := by
    unfold condMean
    refine integral_congr_ae (ae_of_all _ (fun v => ?_))
    change f (combineAt S (Function.update w i0 y) v) = f (Function.update (combineAt S w v) i0 y)
    rw [combineAt_update S hi0 w v y]
  rw [hrw, show condMean X f μ S w
      = ∫ v, f (combineAt S w v) ∂(μ.map (projVars X Sᶜ)) from rfl]
  by_cases hint : Integrable (fun v => f (combineAt S w v)) (μ.map (projVars X Sᶜ))
  · have hbb_int : Integrable (fun v => f (Function.update (combineAt S w v) i0 y))
        (μ.map (projVars X Sᶜ)) := by
      refine (hint.sub hg_int).congr (ae_of_all _ (fun v => ?_))
      simp only [Pi.sub_apply]; ring
    rw [← integral_sub hint hbb_int]
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ v, |f (combineAt S w v) - f (Function.update (combineAt S w v) i0 y)|
            ∂(μ.map (projVars X Sᶜ))
        ≤ ∫ _, b ∂(μ.map (projVars X Sᶜ)) :=
          integral_mono hg_int.abs (integrable_const b) hgbound
      _ = b := by simp
  · have hbb_nint : ¬ Integrable (fun v => f (Function.update (combineAt S w v) i0 y))
        (μ.map (projVars X Sᶜ)) := fun hbb => hint (by
          refine (hbb.add hg_int).congr (ae_of_all _ (fun v => ?_))
          simp only [Pi.add_apply]; ring)
    rw [integral_undef hint, integral_undef hbb_nint, sub_zero, abs_zero]
    exact (abs_nonneg _).trans (hb (Classical.arbitrary _) (Classical.arbitrary _))

/-- **Helper (tower).** On the trim measure, `Mₖ` is the `condExpKernel`-fiber average of
`Mₖ₊₁`, via the tower property `Mₖ = E[Mₖ₊₁ | Fₖ]`. -/
private lemma doobMartingale_eq_integral_condExpKernel
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) (k : ℕ) :
    doobMartingale X hX f μ k =ᵐ[μ.trim ((natFiltration X hX).le k)]
      fun ω' => ∫ ω, doobMartingale X hX f μ (k + 1) ω
        ∂(condExpKernel μ ((natFiltration X hX) k) ω') := by
  have hm := (natFiltration X hX).le k
  have htower : doobMartingale X hX f μ k =ᵐ[μ]
      μ[doobMartingale X hX f μ (k + 1) | (natFiltration X hX) k] := by
    simp only [doobMartingale]
    exact (Filtration.condExp_condExp (f ∘ allVars X) (natFiltration X hX) (Nat.le_succ k)).symm
  have htower_trim : doobMartingale X hX f μ k =ᵐ[μ.trim hm]
      μ[doobMartingale X hX f μ (k + 1) | (natFiltration X hX) k] := by
    refine StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable hm ?_
      stronglyMeasurable_condExp htower
    simp only [doobMartingale]; exact stronglyMeasurable_condExp
  exact htower_trim.trans (condExp_ae_eq_trim_integral_condExpKernel hm integrable_condExp)

/-! ### §4 Conditional sub-Gaussianity of each increment -/

/-- Under `iIndepFun X μ` and the bounded-differences condition, the Doob increment
    `Δₖ₊₁ = Mₖ₊₁ − Mₖ` is globally a.e. bounded in `[−cₖ, cₖ]` and fiber-wise a.e. bounded in an
    interval of length exactly `cₖ`.

    Proof: by `increment_factorization`, `Mₖ₊₁ = condMean (Fₖ₊₁-block)`; on a `Fₖ`-fiber the past
    coordinates are frozen (`condExpKernel_ae_eq_const_of_measurable`), so `Mₖ₊₁` reduces to a
    function `φ` of `Xₖ` whose oscillation is `≤ cₖ` (`condMean_update_le`). Subtracting the
    fiber-constant `Mₖ` lands `Δₖ₊₁` in `[inf φ − Mₖ, inf φ − Mₖ + cₖ]`; since `Mₖ` is the fiber
    average of `Mₖ₊₁` (`doobMartingale_eq_integral_condExpKernel`) it lies in `[inf φ, inf φ + cₖ]`,
    so the lower endpoint is in `[−cₖ, 0]`, yielding the global bound by transfer back to `μ`. -/
private lemma increment_bounded_of_bounded_differences
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) (hf : Measurable f)
    (hf_int : Integrable (f ∘ allVars X) μ)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    -- USER-INPUT: bounded differences Dᵢf ≤ cᵢ; Lu-BDA §5.1.
    (hbd : ∀ k : Fin n, ∀ x : Π i : Fin n, β i, ∀ y : β k,
        |f x - f (Function.update x k y)| ≤ c k)
    -- USER-INPUT: independence of (X i); Lu-BDA §5.1.
    (hX_indep : iIndepFun X μ)
    (k : ℕ) (hk : k < n) :
    -- Global a.e. bound (used for integrable_exp_mul).
    (∀ᵐ ω ∂μ, doobIncrement X hX f μ (k + 1) ω ∈ Set.Icc (-(c ⟨k, hk⟩)) (c ⟨k, hk⟩)) ∧
    -- Fiber-wise bound of length cₖ (used for the tight MGF constant).
    (∀ᵐ ω' ∂(μ.trim ((natFiltration X hX).le k)),
      ∃ a : ℝ, ∀ᵐ ω ∂(condExpKernel μ ((natFiltration X hX) k) ω'),
        doobIncrement X hX f μ (k + 1) ω ∈ Set.Icc a (a + c ⟨k, hk⟩)) := by
  classical
  set i0 : Fin n := ⟨k, hk⟩ with hi0_def
  set S : Finset (Fin n) := headSet (k + 1) with hS_def
  set Sp : Finset (Fin n) := headSet k with hSp_def
  have hi0val : (i0 : ℕ) = k := rfl
  have hi0S : i0 ∈ S := by
    rw [hS_def]
    simp only [headSet, Finset.mem_filter, Finset.mem_univ, true_and, hi0val]; omega
  -- Factorization of Mₖ₊₁ as `condMean` of the prefix block.
  have hfact : doobMartingale X hX f μ (k + 1) =ᵐ[μ]
      fun ω => condMean X f μ S (projVars X S ω) := by
    have h := increment_factorization X hX f hf hf_int hX_indep (k + 1)
    rw [← hS_def] at h; exact h
  -- Pointwise: the (≤k)-block equals the (<k)-block with coordinate `i0` reset to `Xₖ`.
  have hWW' : ∀ ω, projVars X S ω = Function.update (projVars X Sp ω) i0 (X i0 ω) := by
    intro ω; funext i
    by_cases hii0 : i = i0
    · subst hii0; simp only [projVars, Function.update_self, if_pos hi0S]
    · rw [Function.update_of_ne hii0]
      have hval : (i : ℕ) ≠ k := fun h => hii0 (by rw [hi0_def]; exact Fin.ext h)
      by_cases hiS : i ∈ S
      · have hiSp : i ∈ Sp := by
          simp only [hS_def, headSet, Finset.mem_filter, Finset.mem_univ, true_and] at hiS
          simp only [hSp_def, headSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        simp only [projVars, if_pos hiS, if_pos hiSp]
      · have hiSp : i ∉ Sp := by
          simp only [hS_def, headSet, Finset.mem_filter, Finset.mem_univ, true_and] at hiS
          simp only [hSp_def, headSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        simp only [projVars, if_neg hiS, if_neg hiSp]
  -- The (<k)-block is `Fₖ`-measurable.
  have hW'meas : Measurable[(natFiltration X hX) k] (projVars X Sp) := by
    rw [measurable_iff_comap_le, hSp_def]; exact le_of_eq (comap_projVars_headSet X hX k)
  -- `MeasurableEq` on the (standard-Borel) product space, for the fiber-constancy of the past.
  have hMEq : MeasurableEq (Π i : Fin n, β i) := by
    infer_instance
  have hconst_W' := condExpKernel_ae_eq_const_of_measurable (μ := μ)
    ((natFiltration X hX).le k) hW'meas
  have hM0meas : Measurable[(natFiltration X hX) k] (doobMartingale X hX f μ k) := by
    simp only [doobMartingale]; exact stronglyMeasurable_condExp.measurable
  have hconst_M0 := condExpKernel_ae_eq_const_of_measurable (μ := μ)
    ((natFiltration X hX).le k) hM0meas
  have hfact_fiber : ∀ᵐ ω' ∂(μ.trim ((natFiltration X hX).le k)),
      ∀ᵐ ω ∂(condExpKernel μ ((natFiltration X hX) k) ω'),
        doobMartingale X hX f μ (k + 1) ω = condMean X f μ S (projVars X S ω) :=
    Measure.ae_ae_of_ae_comp
      (by rw [condExpKernel_comp_trim ((natFiltration X hX).le k)]; exact hfact)
  have hM0_int := doobMartingale_eq_integral_condExpKernel (μ := μ) X hX f k
  have hM1_int_fiber : ∀ᵐ ω' ∂(μ.trim ((natFiltration X hX).le k)),
      Integrable (doobMartingale X hX f μ (k + 1))
        (condExpKernel μ ((natFiltration X hX) k) ω') := by
    have h1 : Integrable (doobMartingale X hX f μ (k + 1))
        (condExpKernel μ ((natFiltration X hX) k) ∘ₘ μ.trim ((natFiltration X hX).le k)) := by
      rw [condExpKernel_comp_trim ((natFiltration X hX).le k)]; exact integrable_condExp
    exact Measure.ae_integrable_of_integrable_comp h1
  -- Core per-fiber claim: a length-`cₖ` interval `[a, a+cₖ]` with `a ∈ [−cₖ, 0]`.
  have hcore : ∀ᵐ ω' ∂(μ.trim ((natFiltration X hX).le k)), ∃ a : ℝ,
      a ∈ Set.Icc (-(c i0)) 0 ∧ ∀ᵐ ω ∂(condExpKernel μ ((natFiltration X hX) k) ω'),
        doobIncrement X hX f μ (k + 1) ω ∈ Set.Icc a (a + c i0) := by
    filter_upwards [hconst_W', hconst_M0, hfact_fiber, hM0_int, hM1_int_fiber]
      with ω' hcW' hcM0 hfacω' hM0eq hM1int
    set φ : β i0 → ℝ := fun y => condMean X f μ S (Function.update (projVars X Sp ω') i0 y)
      with hφ_def
    have hosc : ∀ y y' : β i0, |φ y - φ y'| ≤ c i0 := by
      intro y y'
      simp only [hφ_def]
      have h := condMean_update_le (μ := μ) X hX f hf (fun x z => hbd i0 x z) S hi0S
        (Function.update (projVars X Sp ω') i0 y) y'
      rwa [Function.update_idem] at h
    have hbdd : BddBelow (Set.range φ) :=
      ⟨φ (Classical.arbitrary (β i0)) - c i0, by
        rintro z ⟨y, rfl⟩
        have h := abs_le.mp (hosc (Classical.arbitrary (β i0)) y); linarith [h.2]⟩
    have hsinf_le : ∀ y, sInf (Set.range φ) ≤ φ y := fun y => csInf_le hbdd ⟨y, rfl⟩
    have hle_sinf : ∀ y, φ y ≤ sInf (Set.range φ) + c i0 := by
      intro y
      have hlb : φ y - c i0 ≤ sInf (Set.range φ) :=
        le_csInf (Set.range_nonempty φ) (by
          rintro z ⟨y', rfl⟩
          have h := abs_le.mp (hosc y y'); linarith [h.2])
      linarith
    -- On the fiber, `Mₖ₊₁ = φ(Xₖ)`.
    have hM1φ : ∀ᵐ ω ∂(condExpKernel μ ((natFiltration X hX) k) ω'),
        doobMartingale X hX f μ (k + 1) ω = φ (X i0 ω) := by
      filter_upwards [hfacω', hcW'] with ω hfa hcw
      rw [hfa, hWW' ω, hcw]
    -- `Mₖ(ω')` is the fiber average of `Mₖ₊₁`, hence in `[inf φ, inf φ + cₖ]`.
    have hM0_mem : doobMartingale X hX f μ k ω' ∈
        Set.Icc (sInf (Set.range φ)) (sInf (Set.range φ) + c i0) := by
      rw [hM0eq]
      have hbound_fiber : ∀ᵐ ω ∂(condExpKernel μ ((natFiltration X hX) k) ω'),
          sInf (Set.range φ) ≤ doobMartingale X hX f μ (k + 1) ω ∧
          doobMartingale X hX f μ (k + 1) ω ≤ sInf (Set.range φ) + c i0 := by
        filter_upwards [hM1φ] with ω hM1; rw [hM1]; exact ⟨hsinf_le _, hle_sinf _⟩
      refine ⟨?_, ?_⟩
      · calc sInf (Set.range φ)
            = ∫ _, sInf (Set.range φ) ∂(condExpKernel μ ((natFiltration X hX) k) ω') := by simp
          _ ≤ _ := integral_mono_ae (integrable_const _) hM1int
              (hbound_fiber.mono (fun ω h => h.1))
      · calc ∫ ω, doobMartingale X hX f μ (k + 1) ω ∂(condExpKernel μ ((natFiltration X hX) k) ω')
            ≤ ∫ _, sInf (Set.range φ) + c i0 ∂(condExpKernel μ ((natFiltration X hX) k) ω') :=
              integral_mono_ae hM1int (integrable_const _) (hbound_fiber.mono (fun ω h => h.2))
          _ = sInf (Set.range φ) + c i0 := by simp
    refine ⟨sInf (Set.range φ) - doobMartingale X hX f μ k ω', ?_, ?_⟩
    · rw [Set.mem_Icc]; exact ⟨by linarith [hM0_mem.2], by linarith [hM0_mem.1]⟩
    · filter_upwards [hM1φ, hcM0] with ω hM1 hcm0
      have hΔval : doobIncrement X hX f μ (k + 1) ω
          = φ (X i0 ω) - doobMartingale X hX f μ k ω' := by
        simp only [doobIncrement, Pi.sub_apply]; rw [hM1, hcm0]
      rw [hΔval, Set.mem_Icc]
      exact ⟨by linarith [hsinf_le (X i0 ω)], by linarith [hle_sinf (X i0 ω)]⟩
  refine ⟨?_, ?_⟩
  · -- Global bound: transfer the fiber inclusion `[a,a+cₖ] ⊆ [−cₖ,cₖ]` back to `μ`.
    have hglobal_fiber : ∀ᵐ ω' ∂(μ.trim ((natFiltration X hX).le k)),
        ∀ᵐ ω ∂(condExpKernel μ ((natFiltration X hX) k) ω'),
          doobIncrement X hX f μ (k + 1) ω ∈ Set.Icc (-(c i0)) (c i0) := by
      filter_upwards [hcore] with ω' h
      obtain ⟨a, ha_mem, ha_bd⟩ := h
      rw [Set.mem_Icc] at ha_mem
      filter_upwards [ha_bd] with ω hω
      rw [Set.mem_Icc] at hω ⊢
      exact ⟨le_trans ha_mem.1 hω.1, le_trans hω.2 (by linarith [ha_mem.2])⟩
    have hΔmeas : Measurable (doobIncrement X hX f μ (k + 1)) := by
      have h1 : Measurable (doobMartingale X hX f μ (k + 1)) := by
        simp only [doobMartingale]
        exact (stronglyMeasurable_condExp.mono ((natFiltration X hX).le (k + 1))).measurable
      have h2 : Measurable (doobMartingale X hX f μ k) := by
        simp only [doobMartingale]
        exact (stronglyMeasurable_condExp.mono ((natFiltration X hX).le k)).measurable
      simp only [doobIncrement]; exact h1.sub h2
    have hres := Measure.ae_comp_of_ae_ae (hΔmeas measurableSet_Icc) hglobal_fiber
    rwa [condExpKernel_comp_trim ((natFiltration X hX).le k)] at hres
  · -- Fiber bound: drop the `a ∈ [−cₖ,0]` witness.
    filter_upwards [hcore] with ω' h
    obtain ⟨a, _, ha_bd⟩ := h
    exact ⟨a, ha_bd⟩

/-- Each Doob increment `Δₖ₊₁ = Mₖ₊₁ − Mₖ` satisfies `HasCondSubgaussianMGF` w.r.t. `Fₖ`
    with parameter `(‖cₖ‖₊/2)²`.

    **Proof:** The tower property `E[Mₖ₊₁|Fₖ] = Mₖ` gives zero conditional mean.
    The bounded-differences bound gives the fiber-wise range. Apply
    `hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero` fiber-by-fiber. -/
lemma increment_hasCondSubgaussianMGF
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) (hf : Measurable f)
    (hf_int : Integrable (f ∘ allVars X) μ)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    -- USER-INPUT: bounded differences; Lu-BDA §5.1.
    (hbd : ∀ k : Fin n, ∀ x : Π i : Fin n, β i, ∀ y : β k,
        |f x - f (Function.update x k y)| ≤ c k)
    -- USER-INPUT: independence of (X i); Lu-BDA §5.1.
    (hX_indep : iIndepFun X μ)
    (k : ℕ) (hk : k < n) :
    HasCondSubgaussianMGF ((natFiltration X hX) k) ((natFiltration X hX).le k)
      (doobIncrement X hX f μ (k + 1)) ((‖c ⟨k, hk⟩‖₊ / 2) ^ 2) μ := by
  -- hm_k is a proof term, not a MeasurableSpace instance; safe to use `have`.
  have hm_k : (natFiltration X hX) k ≤ mΩ := (natFiltration X hX).le k
  -- Δ : Ω → ℝ, not a typeclass — `let` is fine.
  let Δ := doobIncrement X hX f μ (k + 1)
  -- Integrability: Δ = Mₖ₊₁ − Mₖ, both integrable as conditional expectations.
  have h_int_k1 : Integrable (doobMartingale X hX f μ (k + 1)) μ := integrable_condExp
  have h_int_k : Integrable (doobMartingale X hX f μ k) μ := integrable_condExp
  have hΔ_int : Integrable Δ μ := h_int_k1.sub h_int_k
  have hΔ_aem : AEMeasurable Δ μ := hΔ_int.1.aemeasurable
  -- Tower: μ[Δ | Fₖ] = 0 a.e.
  -- condExp_sub gives μ[Mₖ₊₁ − Mₖ | Fₖ] = μ[Mₖ₊₁|Fₖ] − μ[Mₖ|Fₖ].
  have h_sub : μ[Δ | (natFiltration X hX) k] =ᵐ[μ]
      μ[doobMartingale X hX f μ (k + 1) | (natFiltration X hX) k] -
      μ[doobMartingale X hX f μ k | (natFiltration X hX) k] :=
    condExp_sub h_int_k1 h_int_k ((natFiltration X hX) k)
  -- Tower: μ[Mₖ₊₁ | Fₖ] = μ[μ[f∘X|Fₖ₊₁] | Fₖ] = μ[f∘X|Fₖ] = Mₖ.
  have htower :
      μ[doobMartingale X hX f μ (k + 1) | (natFiltration X hX) k] =ᵐ[μ]
      doobMartingale X hX f μ k :=
    Filtration.condExp_condExp (f ∘ allVars X) (natFiltration X hX) (Nat.le_succ k)
  -- Mₖ is Fₖ-measurable, so μ[Mₖ | Fₖ] = Mₖ (plain eq, lifted to ae).
  have hMk :
      μ[doobMartingale X hX f μ k | (natFiltration X hX) k] =ᵐ[μ]
      doobMartingale X hX f μ k :=
    ae_of_all μ (congr_fun
      (condExp_of_stronglyMeasurable hm_k stronglyMeasurable_condExp h_int_k))
  have h_condExp_zero : μ[Δ | (natFiltration X hX) k] =ᵐ[μ] (0 : Ω → ℝ) := by
    filter_upwards [h_sub, htower, hMk] with ω h1 h2 h3
    simp only [Pi.sub_apply, Pi.zero_apply] at *
    linarith
  -- Disintegration: condExp via kernel integral.
  have hμ_eq :
      condExpKernel μ ((natFiltration X hX) k) ∘ₘ μ.trim hm_k = μ :=
    condExpKernel_comp_trim hm_k
  have h_condExp_zero_trim :
      μ[Δ | (natFiltration X hX) k] =ᵐ[μ.trim hm_k] (0 : Ω → ℝ) :=
    stronglyMeasurable_condExp.ae_eq_trim_of_stronglyMeasurable hm_k
      stronglyMeasurable_zero h_condExp_zero
  have h_disint :
      μ[Δ | (natFiltration X hX) k] =ᵐ[μ.trim hm_k]
      fun ω' => ∫ y, Δ y ∂(condExpKernel μ ((natFiltration X hX) k) ω') :=
    condExp_ae_eq_trim_integral_condExpKernel hm_k hΔ_int
  -- Per-fiber zero mean.
  have h_fiber_zero : ∀ᵐ ω' ∂(μ.trim hm_k),
      ∫ y, Δ y ∂(condExpKernel μ ((natFiltration X hX) k) ω') = 0 := by
    filter_upwards [h_disint.symm.trans h_condExp_zero_trim] with ω' h
    simpa using h
  -- Per-fiber AEMeasurable.
  have h_fiber_aem : ∀ᵐ ω' ∂(μ.trim hm_k),
      AEMeasurable Δ (condExpKernel μ ((natFiltration X hX) k) ω') := by
    have h1 : Integrable Δ (condExpKernel μ ((natFiltration X hX) k) ∘ₘ μ.trim hm_k) := by
      rw [hμ_eq]; exact hΔ_int
    filter_upwards [Measure.ae_integrable_of_integrable_comp h1] with ω' hI
    exact hI.aestronglyMeasurable.aemeasurable
  -- Bounded differences → global bound + fiber-wise bound.
  obtain ⟨h_global, h_fiber_bound⟩ :=
    increment_bounded_of_bounded_differences X hX f hf hf_int c hc hbd hX_indep k hk
  -- Build HasCondSubgaussianMGF = Kernel.HasSubgaussianMGF.
  refine ⟨?_, ?_⟩
  · -- integrable_exp_mul: use global bound [−cₖ, cₖ].
    intro t
    rw [hμ_eq]
    exact integrable_exp_mul_of_mem_Icc hΔ_aem h_global
  · -- mgf_le: fiber-by-fiber, tight interval [a, a + cₖ].
    filter_upwards [h_fiber_bound, h_fiber_zero, h_fiber_aem] with ω' h_bd_ex h_mean h_aem
    obtain ⟨a, h_bd⟩ := h_bd_ex
    intro t
    -- Apply Hoeffding fiber-by-fiber; interval length exactly cₖ.
    have h_subg : HasSubgaussianMGF Δ ((‖c ⟨k, hk⟩‖₊ / 2) ^ 2)
        (condExpKernel μ ((natFiltration X hX) k) ω') := by
      have h' := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero h_aem h_bd h_mean
      rwa [show ‖(a + c ⟨k, hk⟩) - a‖₊ = ‖c ⟨k, hk⟩‖₊ from by congr 1; ring] at h'
    exact h_subg.mgf_le t

/-! ### §5 Main theorem: McDiarmid MGF bound -/

/-- **Doob-martingale MGF bound for McDiarmid** (Lu-BDA §5.1, Theorem 5.1 (McDiarmid
Inequality)).

Reference: Junwei Lu, *Big Data Analysis*, Springer Nature Switzerland, 2025
(ISBN 978-3-032-03160-0).

For `n` independent random variables `X = (X₀,...,Xₙ₋₁)` and a function `f` satisfying the
bounded-differences condition with constants `c : Fin n → ℝ`, the centered evaluation
`f(X) − E[f(X)]` is sub-Gaussian with parameter `∑ₖ (‖cₖ‖₊/2)²`:

  `HasSubgaussianMGF (f(X) − E[f(X)]) (∑ₖ (‖cₖ‖₊/2)²) μ`

MGF bound: `∀ λ, E[exp(λ(f(X) − E[f(X)]))] ≤ exp((∑ₖ cₖ²/4) · λ²/2) = exp(λ² ∑ₖ cₖ²/8)`.

The proof uses Mathlib's `HasSubgaussianMGF.sum_of_hasCondSubgaussianMGF` (Azuma tower
theorem), feeding `increment_hasCondSubgaussianMGF` for each step. -/
theorem mgf_sub_expectation_le
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) (hf : Measurable f)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    -- USER-INPUT: bounded differences; Lu-BDA §5.1.
    (hbd : ∀ k : Fin n, ∀ x : Π i : Fin n, β i, ∀ y : β k,
        |f x - f (Function.update x k y)| ≤ c k)
    -- USER-INPUT: independence of (X i); Lu-BDA §5.1.
    (hX_indep : iIndepFun X μ)
    -- USER-INPUT: f(X) integrable; Lu-BDA §5.1 (implicit regularity).
    (hf_int : Integrable (f ∘ allVars X) μ) :
    HasSubgaussianMGF (fun ω => f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ)
      (∑ k : Fin n, (‖c k‖₊ / 2) ^ 2) μ := by
  -- Step 1: Apply Azuma tower theorem to doobIncrement / doobCY.
  -- Provide `cY := doobCY c` explicitly; Lean cannot infer it from a per-point constraint.
  have h_sum : HasSubgaussianMGF
      (fun ω => ∑ i ∈ Finset.range (n + 1), doobIncrement X hX f μ i ω)
      (∑ i ∈ Finset.range (n + 1), doobCY c i) μ := by
    apply HasSubgaussianMGF.sum_of_hasCondSubgaussianMGF (cY := doobCY c)
      (doobIncrement_stronglyAdapted X hX f μ) HasSubgaussianMGF.zero (n + 1)
    intro i hi
    rw [doobCY_succ c i (by omega)]
    exact increment_hasCondSubgaussianMGF X hX f hf hf_int c hc hbd hX_indep i (by omega)
  -- Step 2: Simplify the parameter sum.
  rw [sum_doobCY_eq] at h_sum
  -- Step 3: Identify ∑ doobIncrement = f(X) − E[f(X)] pointwise.
  have h_eq : (fun ω => ∑ i ∈ Finset.range (n + 1), doobIncrement X hX f μ i ω) =
      fun ω => f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ := by
    funext ω
    -- Telescope: ∑ Δᵢ = M_n − M_0.
    rw [sum_doobIncrement_telescope X hX f μ n ω]
    -- M_n = f ∘ allVars X (a.e., here pointwise via condExp_of_stronglyMeasurable).
    have hn := congr_fun (doobMartingale_n_eq_f X hX f hf hf_int) ω
    -- M_0 = fun _ => E[f(X)].
    have h0 := congr_fun (doobMartingale_zero_eq_mean (μ := μ) X hX f) ω
    simp only [Function.comp] at hn
    simp only [h0, hn]
  rwa [h_eq] at h_sum

end DoobDecomposition

end StatLean.ConcentrationInequalities

end

section
/- Source module StatLean.ConcentrationInequalities.McDiarmid.McDiarmid -/

/-!
# McDiarmid's bounded-differences inequality

Let $X = (X_0, \dots, X_{n-1})$ be $n$ independent random variables and let
$f$ be a real-valued function satisfying the **bounded-differences condition**
with constants $c_0, \dots, c_{n-1} \ge 0$: changing the $k$-th coordinate of the
argument changes the value of $f$ by at most $c_k$, i.e.
$$\bigl|f(x) - f(x_{-k}, y)\bigr| \le c_k \quad\text{for all } x \text{ and all } y,$$
where $(x_{-k}, y)$ denotes $x$ with its $k$-th coordinate replaced by $y$. Then the
centered evaluation $f(X) - \mathbb{E}[f(X)]$ has the Gaussian-style upper tail, for
every $t \ge 0$,
$$\mathbb{P}\bigl(f(X) - \mathbb{E}[f(X)] > t\bigr) \le \exp\!\left(\frac{-2 t^2}{\sum_{k}
c_k^2}\right),$$ and the corresponding two-sided form
$$\mathbb{P}\bigl(\bigl|f(X) - \mathbb{E}[f(X)]\bigr| > t\bigr)
\le 2\,\exp\!\left(\frac{-2 t^2}{\sum_{k} c_k^2}\right).$$

Two alignments with the Lean statement. First, the book states the bound for $t > 0$; the
Lean statement uses the weaker hypothesis $t \ge 0$, which is strictly stronger (the $t = 0$
case is trivial). Second, the bounded-differences constants are taken nonnegative; this is a
harmless normalization, since a difference bound is vacuous for negative $c_k$.

**Reference.** Junwei Lu, *Big Data Analysis*, Springer Nature Switzerland, 2025
(ISBN 978-3-032-03160-0), Chapter 5 (Sub-exponential Random Variables), §5.1,
Theorem 5.1 (McDiarmid Inequality).

**Proof formalization notes.** The proof is a pure Chernoff bound on the sub-Gaussian MGF
already established in `StatLean/ConcentrationInequalities/McDiarmid/DoobDecomposition.lean`:
`mgf_sub_expectation_le` gives `HasSubgaussianMGF (f(X) − E[f(X)]) σ² μ` with proxy
`σ² = ∑ₖ (‖cₖ‖₊/2)² = (∑ₖ cₖ²)/4`. Mathlib's
`ProbabilityTheory.HasSubgaussianMGF.measure_ge_le` then yields the right-tail bound
`μ.real {t ≤ ·} ≤ exp(−t²/(2σ²))`, and `−t²/(2σ²) = −t²/(2·(∑cₖ²)/4) = −2t²/(∑cₖ²)`.
The `μ.real → ENNReal` bridge mirrors
`StatLean/ConcentrationInequalities/SubGaussian/TailBounds.lean`. For the two-sided form, `t < |Y|`
splits as `t < Y ∨ t < −Y`; the left tail is the right tail of `−Y` via `HasSubgaussianMGF.neg`, and
the two are combined by `measure_union_le`.

The strict inequality `<` on the event is faithful to the book; the brick gives `≤`, and
the slack is absorbed via the inclusion `{t < y} ⊆ {t ≤ y}`.

**Bibliographic comments.** The independent bounded-differences inequality is due to
C. McDiarmid, "On the method of bounded differences", in *Surveys in Combinatorics, 1989*
(J. Siemons, ed.), London Mathematical Society Lecture Note Series 141, Cambridge University
Press, 1989, pp. 148–188 (the inequality is stated there as Lemma (1.2)). The underlying
technique — controlling the Doob martingale of $f(X)$ via a martingale exponential bound —
goes back to W. Hoeffding, "Probability inequalities for sums of bounded random variables",
*Journal of the American Statistical Association* **58** (1963), 13–30, and to K. Azuma,
"Weighted sums of certain dependent random variables", *Tôhoku Mathematical Journal* **19**
(1967), 357–367; for this reason the result is often called the Azuma–Hoeffding bounded-
differences inequality.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace StatLean.ConcentrationInequalities

section McDiarmid

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {β : Fin n → Type*} [(i : Fin n) → MeasurableSpace (β i)]
  -- LEAN-ONLY: standard-Borel coordinate spaces; threaded to `mgf_sub_expectation_le`.
  [∀ i, StandardBorelSpace (β i)] [∀ i, Nonempty (β i)]

/-- The Doob sub-Gaussian proxy `∑ₖ (‖cₖ‖₊/2)²` (an `ℝ≥0`) coerces to `(∑ₖ cₖ²)/4` as a real,
using `‖cₖ‖ = |cₖ| = cₖ` for the nonnegative constants `cₖ`. -/
private lemma coe_doob_proxy (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ((∑ k : Fin n, (‖c k‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = (∑ k : Fin n, c k ^ 2) / 4 := by
  rw [NNReal.coe_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  push_cast
  rw [Real.norm_eq_abs, abs_of_nonneg (hc k)]
  ring

/-- The McDiarmid right-tail exponent rewrite: with proxy `σ² = ∑ₖ (‖cₖ‖₊/2)²`,
`−t²/(2σ²) = −2t²/(∑ₖ cₖ²)`. Holds unconditionally — both sides degenerate to `0`
when `∑ₖ cₖ² = 0` (Lean's `x/0 = 0`). -/
private lemma doob_exp_eq (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (t : ℝ) :
    Real.exp (-t ^ 2 / (2 * ((∑ k : Fin n, (‖c k‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)))
      = Real.exp (-2 * t ^ 2 / (∑ k : Fin n, c k ^ 2)) := by
  congr 1
  rw [coe_doob_proxy c hc]
  ring

/-- **McDiarmid's bounded-differences inequality** (Lu-BDA Ch5 §5.1, Theorem 5.1
(McDiarmid Inequality)), one-sided upper tail.

For `n` independent random variables `X = (X₀,…,Xₙ₋₁)` and `f` satisfying the
bounded-differences condition with constants `c : Fin n → ℝ`, the centered evaluation has
the upper tail bound, for `0 ≤ t`,

  `μ {ω | t < f(X ω) − ∫ f(X) dμ} ≤ exp(−2 t² / (∑ₖ cₖ²))`.

Proof: Chernoff on the sub-Gaussian MGF `mgf_sub_expectation_le` (proxy `(∑cₖ²)/4`) via
`HasSubgaussianMGF.measure_ge_le`, then `−t²/(2σ²) = −2t²/(∑cₖ²)`. -/
theorem McDiarmid
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) (hf : Measurable f)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    -- USER-INPUT: bounded differences Dᵢf ≤ cᵢ; Lu-BDA §5.1.
    (hbd : ∀ k : Fin n, ∀ x : Π i : Fin n, β i, ∀ y : β k,
        |f x - f (Function.update x k y)| ≤ c k)
    -- USER-INPUT: independence of (X i); Lu-BDA §5.1.
    (hX_indep : iIndepFun X μ)
    -- USER-INPUT: f(X) integrable; Lu-BDA §5.1 (implicit regularity).
    (hf_int : Integrable (f ∘ allVars X) μ)
    -- USER-INPUT: 0 ≤ t (book: t > 0); Lu-BDA §5.1.
    {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | t < f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ}
      ≤ ENNReal.ofReal (Real.exp (-2 * t ^ 2 / (∑ k : Fin n, c k ^ 2))) := by
  have hsg : HasSubgaussianMGF (fun ω => f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ)
      (∑ k : Fin n, (‖c k‖₊ / 2) ^ 2) μ :=
    mgf_sub_expectation_le X hX f hf c hc hbd hX_indep hf_int
  -- Mathlib Chernoff brick, then rewrite the exponent to the book form.
  have hbrick := hsg.measure_ge_le ht
  rw [doob_exp_eq c hc t] at hbrick
  -- {t < ·} ⊆ {t ≤ ·}; bridge μ.real → ENNReal exactly as in TailBounds.
  have hsub : {ω | t < f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ}
      ⊆ {ω | t ≤ f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ} := by
    intro ω hω
    have hω' : t < f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ := hω
    exact hω'.le
  calc μ {ω | t < f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ}
      ≤ μ {ω | t ≤ f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ} := measure_mono hsub
    _ ≤ ENNReal.ofReal (Real.exp (-2 * t ^ 2 / (∑ k : Fin n, c k ^ 2))) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
        exact ENNReal.ofReal_le_ofReal hbrick

/-- **McDiarmid's bounded-differences inequality** (Lu-BDA Ch5 §5.1, Theorem 5.1
(McDiarmid Inequality)), two-sided form.

For `0 ≤ t`,

  `μ {ω | t < |f(X ω) − ∫ f(X) dμ|} ≤ 2 · exp(−2 t² / (∑ₖ cₖ²))`.

Proof: `t < |Y|` splits as `t < Y ∨ t < −Y` (`lt_abs`); apply the one-sided Chernoff bound
to `Y := f(X) − E[f(X)]` (right tail) and to `−Y` via `HasSubgaussianMGF.neg` (left tail),
then combine with `measure_union_le`. -/
theorem McDiarmid_abs
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) (hf : Measurable f)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    -- USER-INPUT: bounded differences Dᵢf ≤ cᵢ; Lu-BDA §5.1.
    (hbd : ∀ k : Fin n, ∀ x : Π i : Fin n, β i, ∀ y : β k,
        |f x - f (Function.update x k y)| ≤ c k)
    -- USER-INPUT: independence of (X i); Lu-BDA §5.1.
    (hX_indep : iIndepFun X μ)
    -- USER-INPUT: f(X) integrable; Lu-BDA §5.1 (implicit regularity).
    (hf_int : Integrable (f ∘ allVars X) μ)
    -- USER-INPUT: 0 ≤ t (book: t > 0); Lu-BDA §5.1.
    {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | t < |f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ|}
      ≤ ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2 / (∑ k : Fin n, c k ^ 2))) := by
  have hsg : HasSubgaussianMGF (fun ω => f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ)
      (∑ k : Fin n, (‖c k‖₊ / 2) ^ 2) μ :=
    mgf_sub_expectation_le X hX f hf c hc hbd hX_indep hf_int
  -- Right tail.
  have hbrickR := hsg.measure_ge_le ht
  rw [doob_exp_eq c hc t] at hbrickR
  -- Left tail via negation.
  have hbrickL := hsg.neg.measure_ge_le ht
  rw [doob_exp_eq c hc t] at hbrickL
  simp only [Pi.neg_apply] at hbrickL
  -- Bridge each tail μ.real → ENNReal.
  have hR : μ {ω | t ≤ f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ}
      ≤ ENNReal.ofReal (Real.exp (-2 * t ^ 2 / (∑ k : Fin n, c k ^ 2))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hbrickR
  have hL : μ {ω | t ≤ -(f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ)}
      ≤ ENNReal.ofReal (Real.exp (-2 * t ^ 2 / (∑ k : Fin n, c k ^ 2))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hbrickL
  have hexp_nn : 0 ≤ Real.exp (-2 * t ^ 2 / (∑ k : Fin n, c k ^ 2)) := (Real.exp_pos _).le
  have hsub : {ω | t < |f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ|}
      ⊆ {ω | t ≤ f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ}
        ∪ {ω | t ≤ -(f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ)} := by
    intro ω hω
    have hω' : t < |f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ| := hω
    rcases lt_abs.mp hω' with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  calc μ {ω | t < |f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ|}
      ≤ μ ({ω | t ≤ f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ}
            ∪ {ω | t ≤ -(f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ)}) := measure_mono hsub
    _ ≤ μ {ω | t ≤ f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ}
          + μ {ω | t ≤ -(f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ)} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-2 * t ^ 2 / (∑ k : Fin n, c k ^ 2)))
          + ENNReal.ofReal (Real.exp (-2 * t ^ 2 / (∑ k : Fin n, c k ^ 2))) := add_le_add hR hL
    _ = ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2 / (∑ k : Fin n, c k ^ 2))) := by
        rw [← ENNReal.ofReal_add hexp_nn hexp_nn]
        ring_nf

end McDiarmid

end StatLean.ConcentrationInequalities

end


/-
Original upstream license
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship made available under
      the License, as indicated by a copyright notice that is included in
      or attached to the work (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean, as submitted to the Licensor for inclusion
      in the Work by the copyright owner or by an individual or Legal Entity
      authorized to submit on behalf of the copyright owner. For the purposes
      of this definition, "submitted" means any form of electronic, verbal,
      or written communication sent to the Licensor or its representatives,
      including but not limited to communication on electronic mailing lists,
      source code control systems, and issue tracking systems that are managed
      by, or on behalf of, the Licensor for the purpose of discussing and
      improving the Work, but excluding communication that is conspicuously
      marked or otherwise designated in writing by the copyright owner as
      "Not a Contribution."

      "Contributor" shall mean Licensor and any Legal Entity on behalf of
      whom a Contribution has been received by the Licensor and subsequently
      incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a cross-claim
      or counterclaim in a lawsuit) alleging that the Work or any
      Contribution embodied within the Work constitutes direct or contributory
      patent infringement, then any patent licenses granted to You under
      this License for that Work shall terminate as of the date such
      litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or Derivative Works
          a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, You must include a readable copy of the attribution
          notices contained within such NOTICE file, in at least one of the
          following places: within a NOTICE text file distributed as part of
          the Derivative Works; within the Source form or documentation, if
          provided along with the Derivative Works; or, within a display
          generated by the Derivative Works, if and wherever such third-party
          notices normally appear. The contents of the NOTICE file are for
          informational purposes only and do not modify the License. You may
          add Your own attribution notices within Derivative Works that You
          distribute, alongside or as an addendum to the NOTICE text from the
          Work, provided that such additional attribution notices cannot be
          construed as modifying the License.

      You may add Your own license statement for Your modifications and
      may provide additional grant of rights to use, copy, modify, merge,
      publish, distribute, sublicense, and/or sell copies of the Work,
      as permitted under this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or reproducing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or exemplary damages of any character arising as a result
      of this License or out of the use or inability to use the Work
      (including but not limited to damages for loss of goodwill, work
      stoppage, computer failure or malfunction, or all other commercial
      damages or losses), even if such Contributor has been advised of the
      possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer, and
      charge a fee for, acceptance of support, warranty, indemnity, or
      other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may offer only
      conditions consistent with this License. You may add additional
      exclusion of warranty clauses, if such exclusions conflict with this
      License, or if required to do so for any reason. You should read all
      applicable laws and regulations before distributing your Work.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format in question. You may also add
      additional terms or conditions for use.

   Copyright 2024 Junwei Lu

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

end

section
open MeasureTheory ProbabilityTheory BosonicLearn
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal

/-! A first adaptive experiment chooses one of countably many second experiments.
The chosen readout in the second experiment may depend on its entire previous history.
The transcript restrictions and the one-step integral are reused from the public
adaptive seed-calibration proof. -/
namespace AgnGaussTomo.ProtocolComposition
noncomputable section
abbrev Hist (O : Type) (N : ℕ) := Fin N → O

def takeHist {O : Type} {L t : ℕ} (h : L ≤ t) (x : Hist O t) : Hist O L :=
  fun i => x (Fin.castLE h i)

def lastHist {O : Type} (L M : ℕ) (x : Hist O (L+M)) : Hist O M :=
  fun i => x (Fin.natAdd L i)

lemma measurable_take {O : Type} [MeasurableSpace O] {L t : ℕ} (h : L ≤ t) :
    Measurable (takeHist (O := O) h) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

lemma measurable_last {O : Type} [MeasurableSpace O] (L M : ℕ) :
    Measurable (lastHist (O := O) L M) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

def snocHist {O : Type} {t : ℕ} (p : Hist O t × O) : Hist O (t+1) :=
  Fin.snoc (α := fun _ => O) p.1 p.2

lemma measurable_snoc {O : Type} [MeasurableSpace O] (t : ℕ) : Measurable (snocHist (O := O) (t := t)) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [snocHist] using (measurable_snd : Measurable (Prod.snd : Hist O t × O → O))
  · simp only [snocHist,Fin.snoc_castSucc]
    exact ((measurable_pi_apply (X := fun _ : Fin t => O) j).comp measurable_fst)

private lemma take_snoc {O : Type} (L k : ℕ) (b : Hist O (L+k)) (o : O) :
    takeHist (Nat.le_add_right L (k+1)) (snocHist (b,o)) = takeHist (Nat.le_add_right L k) b := by
  funext i
  change Fin.snoc (α := fun _ => O) b o (Fin.castSucc (Fin.castLE (Nat.le_add_right L k) i)) = _
  exact Fin.snoc_castSucc (α := fun _ => O) o _ _

private lemma last_snoc {O : Type} (L k : ℕ) (b : Hist O (L+k)) (o : O) :
    lastHist L (k+1) (snocHist (b,o)) = snocHist (lastHist L k b, o) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Fin.snoc (α := fun _ => O) b o (Fin.last (L+k)) = Fin.snoc (α := fun _ => O) _ _ (Fin.last k)
    simp
  · change Fin.snoc (α := fun _ => O) b o (Fin.castSucc (Fin.natAdd L j)) = Fin.snoc (α := fun _ => O) _ _ (Fin.castSucc j)
    simp only [Fin.snoc_castSucc]
    rfl

lemma seq_probability {O : Type} [MeasurableSpace O] {N : ℕ}
    (κ : (t : Fin N) → Kernel (Hist O t) O) (hκ : ∀ t, IsMarkovKernel (κ t))
    (t : ℕ) (ht : t ≤ N) : IsProbabilityMeasure (sequentialLaw κ t ht) := by
  induction t with
  | zero => dsimp [sequentialLaw]; infer_instance
  | succ t ih =>
    have := ih (Nat.le_of_succ_le ht)
    have := hκ ⟨t,ht⟩
    exact Measure.isProbabilityMeasure_map (measurable_snoc t).aemeasurable


private def selectKernel {H O : Type} [MeasurableSpace H] [MeasurableSpace O]
    (K : ℕ → Kernel H O) : Kernel (ℕ × H) O where
  toFun p := K p.1 p.2
  measurable' := measurable_from_prod_countable_right fun k => (K k).measurable

private instance selectMarkov {H O : Type} [MeasurableSpace H] [MeasurableSpace O]
    (K : ℕ → Kernel H O) [∀ k, IsMarkovKernel (K k)] : IsMarkovKernel (selectKernel K) :=
  ⟨fun p => (inferInstance : IsMarkovKernel (K p.1)).isProbabilityMeasure p.2⟩

/-- Physical concatenation, allowing both experiments to be adaptive. -/
def splice {n L M : ℕ} {O : Type} [MeasurableSpace O] (S : AdaptiveScheme n L O)
    (T : ℕ → AdaptiveScheme n M O) (idx : Hist O L → ℕ) (hi : Measurable idx) :
    AdaptiveScheme n (L+M) O where
  povm := Fin.addCases (motive := fun t => Hist O t → FockPOVM (Occupation (Fin n)) O)
    S.povm (fun j x => (T (idx (takeHist (Nat.le_add_right L j.val) x))).povm j (lastHist L j.val x))
  round ρ := Fin.addCases (motive := fun t => Kernel (Hist O t) O) (S.round ρ)
    (fun j => (selectKernel (fun k => (T k).round ρ j)).comap
      (fun x => (idx (takeHist (Nat.le_add_right L j.val) x), lastHist L j.val x))
      ((hi.comp (measurable_take _)).prodMk (measurable_last L j.val)))
  round_markov ρ t := by
    induction t using Fin.addCases with
    | left i => simpa only [Fin.addCases_left] using S.round_markov ρ i
    | right j =>
      rw [Fin.addCases_right]
      let (k : ℕ) : IsMarkovKernel ((T k).round ρ j) := (T k).round_markov _ _
      infer_instance
  round_born ρ hd t := by
    induction t using Fin.addCases with
    | left i =>
      intro x
      simp only [Fin.addCases_left]
      exact S.round_born ρ hd i x
    | right j =>
      simp only [Fin.addCases_right,Kernel.comap_apply]
      intro x
      exact (T _).round_born _ hd _ _

private lemma prefix_law {n L M : ℕ} {O : Type} [MeasurableSpace O] (S : AdaptiveScheme n L O)
    (T : ℕ → AdaptiveScheme n M O) (idx : Hist O L → ℕ) (hi : Measurable idx)
    (ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ) (t : ℕ) (ht : t≤L) :
    sequentialLaw ((splice S T idx hi).round ρ) t (by omega) = sequentialLaw (S.round ρ) t ht := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [sequentialLaw,ih (by omega)]
    congr 2
    have left_round (i : Fin L) : (splice S T idx hi).round ρ (Fin.castAdd M i) = S.round ρ i := by
      simp only [splice,Fin.addCases_left]
    exact left_round ⟨t,ht⟩

private lemma splice_round {n L M : ℕ} {O : Type} [MeasurableSpace O] (S : AdaptiveScheme n L O)
    (T : ℕ → AdaptiveScheme n M O) (idx : Hist O L → ℕ) (hi : Measurable idx)
    (ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ) (k : ℕ) (hk : k<M) (x : Hist O (L+k)) :
    (splice S T idx hi).round ρ ⟨L+k,by omega⟩ x =
      (T (idx (takeHist (Nat.le_add_right L k) x))).round ρ ⟨k,hk⟩ (lastHist L k x) := by
  change Fin.addCases (motive := fun j => Kernel (Hist O j) O) (S.round ρ) _ (Fin.natAdd L ⟨k,hk⟩) x = _
  rw [Fin.addCases_right]
  rfl

private lemma stepIntegral {O : Type} [MeasurableSpace O] {M : ℕ}
    (κ : (t : Fin M) → Kernel (Hist O t) O) (hκ : ∀ t, IsMarkovKernel (κ t))
    (k : ℕ) (hk : k<M) (f : Hist O (k+1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, ∫⁻ x, f (snocHist (p,x)) ∂κ ⟨k,hk⟩ p ∂sequentialLaw κ k hk.le) =
      ∫⁻ p, f p ∂sequentialLaw κ (k+1) hk := by
  let := seq_probability κ hκ k hk.le
  let := hκ ⟨k,hk⟩
  change _ = ∫⁻ p, f p ∂((sequentialLaw κ k _ ⊗ₘ κ ⟨k,hk⟩).map snocHist)
  exact ((lintegral_map hf (measurable_snoc k)).trans (Measure.lintegral_compProd (hf.comp (measurable_snoc k)))).symm

/-- The end-to-end transcript separates into the prefix law and the conditional law of
the selected, possibly history-dependent second experiment. -/
theorem integral_splice {n L M : ℕ} {O : Type} [MeasurableSpace O] (S : AdaptiveScheme n L O)
    (T : ℕ → AdaptiveScheme n M O) (idx : Hist O L → ℕ) (hi : Measurable idx)
    (ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ) (k : ℕ) (hk : k ≤ M)
    (f : Hist O L × Hist O k → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (takeHist (Nat.le_add_right L k) x,lastHist L k x)
      ∂sequentialLaw ((splice S T idx hi).round ρ) (L+k) (by omega)) =
    ∫⁻ h, (∫⁻ y, f (h,y) ∂sequentialLaw ((T (idx h)).round ρ) k hk) ∂transcriptLaw S ρ := by
  induction k with
  | zero =>
    rw [prefix_law S T idx hi ρ (L+0) (by omega)]
    apply lintegral_congr
    intro h
    rw [sequentialLaw, lintegral_dirac']
    · exact congrArg (fun y => f (h,y)) (Subsingleton.elim _ _)
    · exact hf.comp measurable_prodMk_left
  | succ k ih =>
    let j : Fin M := ⟨k,hk⟩
    let K : Kernel (Hist O L × Hist O k) O :=
      (selectKernel (fun i => (T i).round ρ j)).comap
        (fun p => (idx p.1,p.2)) ((hi.comp measurable_fst).prodMk measurable_snd)
    let g (p : Hist O L × Hist O k) := ∫⁻ o, f (p.1,snocHist (p.2,o)) ∂K p
    have hinner : Measurable (fun p : (Hist O L × Hist O k) × O =>
        f (p.1.1, snocHist (p.1.2,p.2))) :=
      hf.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snoc k).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    let (i : ℕ) : IsMarkovKernel ((T i).round ρ j) := (T i).round_markov _ _
    let : IsMarkovKernel K := by dsimp [K]; infer_instance
    have hg : Measurable g := hinner.lintegral_kernel_prod_right' (κ := K)
    let R := splice S T idx hi
    let := seq_probability (R.round ρ) (R.round_markov ρ) (L+k) (by omega)
    let := R.round_markov ρ ⟨L+k,by omega⟩
    have hb : Measurable (fun x : Hist O (L+(k+1)) =>
        f (takeHist (Nat.le_add_right L (k+1)) x,lastHist L (k+1) x)) :=
      hf.comp ((measurable_take _).prodMk (measurable_last _ _))
    change (∫⁻ x, f _ ∂((sequentialLaw (R.round ρ) (L+k) _ ⊗ₘ R.round ρ ⟨L+k,by omega⟩).map snocHist)) = _
    refine (lintegral_map hb (measurable_snoc (L+k))).trans ?_
    refine (Measure.lintegral_compProd (hb.comp (measurable_snoc (L+k)))).trans ?_
    simp only [Function.comp_apply]
    refine Eq.trans (b := ∫⁻ x, g (takeHist (Nat.le_add_right L k) x,lastHist L k x)
      ∂sequentialLaw (R.round ρ) (L+k) (by omega)) ?_ ?_
    · apply lintegral_congr
      intro x
      dsimp only [R]
      rw [splice_round S T idx hi ρ k hk x]
      apply lintegral_congr
      intro o
      rw [take_snoc L k x o, last_snoc L k x o]
    rw [ih (by omega) g hg]
    apply lintegral_congr
    intro h
    exact stepIntegral ((T (idx h)).round ρ) ((T (idx h)).round_markov ρ) k hk
      (fun y => f (h,y)) (hf.comp measurable_prodMk_left)

/-- Even when the success predicates are not measurable, countable selection permits
one measurable witness per continuation. Only indices reached on the good prefix
event require a conditional success guarantee. -/
theorem succeeds_splice {n L M : ℕ} {O : Type} [MeasurableSpace O] (S : AdaptiveScheme n L O)
    (T : ℕ → AdaptiveScheme n M O) (idx : Hist O L → ℕ) (hi : Measurable idx)
    (ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
    (P : Hist O L → Prop) (Q : ℕ → Hist O M → Prop) (α β : ℝ)
    (hα : 0 ≤ α) (_hα' : α ≤ 1) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hp : Succeeds S ρ P α)
    (hq : ∀ x, P x → Succeeds (T (idx x)) ρ (Q (idx x)) β) :
    Succeeds (splice S T idx hi) ρ (fun x =>
      P (takeHist (Nat.le_add_right L M) x) ∧
      Q (idx (takeHist (Nat.le_add_right L M) x)) (lastHist L M x)) (α+β) := by
  classical
  obtain ⟨A,ma,pa,μa⟩ := hp
  let I (j : ℕ) := ∃ x ∈ A, idx x = j
  have witness (j : ℕ) : ∃ B : Set (Hist O M), MeasurableSet B ∧ (∀ y ∈ B, Q j y) ∧
      (I j → ENNReal.ofReal (1-β) ≤ transcriptLaw (T j) ρ B) := by
    by_cases h : I j
    · obtain ⟨x,hx,rfl⟩ := h
      obtain ⟨B,mb,qb,μb⟩ := hq x (pa x hx)
      exact ⟨B,mb,qb,fun _ => μb⟩
    · exact ⟨∅,MeasurableSet.empty,by simp,fun hi => (h hi).elim⟩
  choose B mb qb μb using witness
  let D : Set (Hist O L × Hist O M) := {p | p.1 ∈ A ∧ p.2 ∈ B (idx p.1)}
  have md : MeasurableSet D := by
    have he : D = ⋃ j : ℕ, (A ∩ idx ⁻¹' {j}) ×ˢ B j := by
      ext p
      simp [D, Set.mem_prod, and_assoc]
    rw [he]
    exact MeasurableSet.iUnion fun j => (ma.inter (hi (measurableSet_singleton j))).prod (mb j)
  let cut (x : Hist O (L+M)) := (takeHist (Nat.le_add_right L M) x, lastHist L M x)
  have mc : Measurable cut := (measurable_take _).prodMk (measurable_last _ _)
  refine ⟨cut ⁻¹' D,mc md,fun x hx => ⟨pa _ hx.1, qb _ _ hx.2⟩,?_⟩
  let f := D.indicator (fun _ => (1 : ℝ≥0∞))
  have mf : Measurable f := measurable_const.indicator md
  have indicator_eq : (cut ⁻¹' D).indicator (1 : Hist O (L+M) → ℝ≥0∞) = fun x => f (cut x) := by
    funext x
    by_cases hx : cut x ∈ D <;> simp [f,Set.indicator,hx]
  rw [← lintegral_indicator_one (mc md),indicator_eq]
  change _ ≤ ∫⁻ x, f (takeHist (Nat.le_add_right L M) x,lastHist L M x)
    ∂sequentialLaw ((splice S T idx hi).round ρ) (L+M) _
  rw [integral_splice S T idx hi ρ M le_rfl f mf]
  calc
    _ ≤ ENNReal.ofReal ((1-β)*(1-α)) := ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hα hβ])
    _ = ENNReal.ofReal (1-β) * ENNReal.ofReal (1-α) := ENNReal.ofReal_mul (by linarith)
    _ ≤ ENNReal.ofReal (1-β) * transcriptLaw S ρ A := by gcongr
    _ = ∫⁻ h, A.indicator (fun _ => ENNReal.ofReal (1-β)) h ∂transcriptLaw S ρ :=
      (lintegral_indicator_const ma _).symm
    _ ≤ _ := by
      apply lintegral_mono
      intro h
      by_cases hh : h ∈ A
      · rw [Set.indicator_of_mem hh]
        have hei : (fun y => f (h,y)) = (B (idx h)).indicator (fun _ => (1 : ℝ≥0∞)) := by
          funext y
          by_cases hy : y ∈ B (idx h) <;> simp [f,D,Set.indicator,hh,hy]
        change _ ≤ ∫⁻ y, f (h,y) ∂transcriptLaw (T (idx h)) ρ
        rw [hei,lintegral_indicator_const (mb _) _,one_mul]
        exact μb _ ⟨h,hh,rfl⟩
      · simp [Set.indicator_of_notMem hh]

end
end AgnGaussTomo.ProtocolComposition
end

section
open Metric InnerProductSpace
open scoped BigOperators
namespace AgnGaussTomo

/-- Fixed-chart gradient descent tolerates a uniformly bounded error in every measured gradient.
The iterates remain inside the chart, and after logarithmically many steps the excess objective
is quadratic in the gradient error. -/
theorem inexact_gradient_descent {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (R κ : ℝ) (hR : 0 < R) (hκ : 0 ≤ κ) (hκR : κ ≤ R/4)
    (xstar : E) (hstar : ‖xstar‖ ≤ R/4) (hgrad : gradient f xstar = 0)
    (hf : ∀ x : E, ‖x‖ ≤ R → DifferentiableAt ℝ f x)
    (hg : ∀ x : E, ‖x‖ ≤ R → DifferentiableAt ℝ (gradient f) x)
    (hH : ∀ x : E, ‖x‖ ≤ R →
      ‖fderiv ℝ (gradient f) x - (2:ℝ) • ContinuousLinearMap.id ℝ E‖ ≤ 1)
    (T : ℕ) (x g : ℕ → E) (hx0 : x 0 = 0)
    (hupdate : ∀ t < T, x (t+1) = x t - (1/2:ℝ) • g t)
    (herr : ∀ t < T, ‖x t‖ ≤ R → ‖g t - gradient f (x t)‖ ≤ κ) :
    (∀ t ≤ T, ‖x t‖ ≤ R/2 ∧ ‖x t - xstar‖ ≤ (1/2:ℝ)^t * ‖xstar‖ + κ) ∧
    ∀ t ≤ T, f (x t) - f xstar ≤ 3 * ((1/2:ℝ)^t * ‖xstar‖ + κ)^2 := by
  let s := closedBall (0 : E) R
  have hb {z : E} : z ∈ s ↔ ‖z‖ ≤ R := by simp [s,mem_closedBall]
  have hs : xstar ∈ s := hb.mpr (by linarith)
  let G (y : E) := y - (1/2:ℝ) • gradient f y
  have hg' {z : E} (hz : z ∈ s) :
      HasFDerivAt G (ContinuousLinearMap.id ℝ E - (1/2:ℝ) • fderiv ℝ (gradient f) z) z :=
    (hasFDerivAt_id z).sub ((hg z (hb.mp hz)).hasFDerivAt.const_smul (1/2:ℝ))
  have hc {u v : E} (hu : u ∈ s) (hv : v ∈ s) : ‖G u - G v‖ ≤ (1/2:ℝ)*‖u-v‖ := by
    apply (convex_closedBall (0:E) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy => (hg' hy).hasFDerivWithinAt) _ hv hu
    intro y hy
    have he : ContinuousLinearMap.id ℝ E - (1/2:ℝ) • fderiv ℝ (gradient f) y =
        (-(1/2:ℝ)) • (fderiv ℝ (gradient f) y - (2:ℝ) • ContinuousLinearMap.id ℝ E) := by module
    rw [he, norm_smul]
    norm_num
    have h := hH y (hb.mp hy)
    linarith
  have step {t : ℕ} (htT : t < T) (ht : x t ∈ s) :
      ‖x (t+1) - xstar‖ ≤ (1/2:ℝ)*‖x t-xstar‖ + (1/2:ℝ)*κ := by
    have he : x (t+1) - xstar = (G (x t)-G xstar) + (-(1/2:ℝ)) • (g t-gradient f (x t)) := by
      rw [hupdate t htT]
      dsimp [G]
      rw [hgrad]
      module
    rw [he]
    apply (norm_add_le _ _).trans
    apply add_le_add (hc ht hs)
    rw [norm_smul]
    norm_num
    exact herr t htT (hb.mp ht)
  have hdist (t : ℕ) (htT : t ≤ T) : ‖x t - xstar‖ ≤ R/4 ∧
      ‖x t-xstar‖ ≤ (1/2:ℝ)^t * ‖xstar‖ + κ := by
    induction t with
    | zero => simp [hx0]; exact ⟨hstar,by linarith⟩
    | succ t ih =>
      specialize ih (by omega)
      have hn := norm_add_le (x t-xstar) xstar
      rw [sub_add_cancel] at hn
      have ht := step (t:=t) (by omega) (hb.mpr (by linarith [ih.1]))
      constructor
      · linarith [ih.1]
      · rw [pow_succ]
        linarith [ih.2]
  have hball (t : ℕ) (htT : t ≤ T) : ‖x t‖ ≤ R/2 := by
    have h := norm_add_le (x t - xstar) xstar
    rw [sub_add_cancel] at h
    linarith [(hdist t htT).1]
  refine ⟨fun t htT => ⟨hball t htT, (hdist t htT).2⟩, fun t htT => ?_⟩
  let r := ‖x t-xstar‖
  let b := closedBall xstar r
  have hb' {z : E} (hz : z ∈ b) : ‖z - xstar‖ ≤ r :=
    (dist_eq_norm z xstar) ▸ (mem_closedBall.mp hz)
  have hs' {z : E} (hz : z ∈ b) : z ∈ s := by
    have h := norm_add_le (z-xstar) xstar
    rw [sub_add_cancel] at h
    have hr : r ≤ R/4 := (hdist t htT).1
    exact hb.mpr (by linarith [hb' hz])
  have hnorm {z : E} (hz : z ∈ b) : ‖gradient f z‖ ≤ 3*r := by
    have hd {y : E} (hy : y ∈ s) : ‖fderiv ℝ (gradient f) y‖ ≤ 3 := by
      have hh := norm_add_le (fderiv ℝ (gradient f) y - (2:ℝ) • ContinuousLinearMap.id ℝ E)
        ((2:ℝ) • ContinuousLinearMap.id ℝ E)
      rw [sub_add_cancel,norm_smul] at hh
      have hid := ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=E)
      norm_num at hh
      linarith [hH y (hb.mp hy)]
    have hl := (convex_closedBall (0:E) R).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => hg y (hb.mp hy)) (fun _ hy => hd hy) hs (hs' hz)
    rw [hgrad,sub_zero] at hl
    linarith [hb' hz]
  have hval := (convex_closedBall xstar r).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => hf y (hb.mp (hs' hy))) (fun y hy => by
      rw [← toDual_gradient (f:=f) (x:=y), LinearIsometryEquiv.norm_map]
      exact hnorm hy) (mem_closedBall_self (norm_nonneg _)) (y:=x t) (by
        rw [mem_closedBall, dist_eq_norm])
  apply (le_abs_self _).trans
  refine hval.trans ?_
  change 3*r*r ≤ _
  have ht : 0 ≤ (1/2:ℝ)^t * ‖xstar‖ + κ := by positivity
  calc
    _ = 3*r^2 := by ring
    _ ≤ _ := by gcongr; exact (hdist t htT).2

end AgnGaussTomo
end

section
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace AgnGaussTomo

private theorem mean_normsq_bound {Ω E : Type*} [MeasurableSpace Ω] [Fintype Ω]
    [MeasurableSingletonClass Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) (g : Ω → E) (R : ℝ)
    (hg : ∀ z, ‖g z‖ ≤ R) :
    (∫ x, ‖(N : ℝ)⁻¹ • (∑ i, g (x i)) - ∫ z, g z ∂μ‖ ^ 2
        ∂(Measure.pi fun _ : Fin N => μ)) ≤ 4 * R^2 / N := by
  classical
  let m := ∫ z, g z ∂μ
  let law := Measure.pi fun _ : Fin N => μ
  let y (i : Fin N) (x : Fin N → Ω) := g (x i) - m
  have hB : ‖m‖ ≤ R := by
    apply (norm_integral_le_integral_norm g).trans
    calc ∫ z, ‖g z‖ ∂μ ≤ ∫ _, R ∂μ := integral_mono .of_finite (integrable_const _) hg
      _ = _ := by simp
  have hY (i : Fin N) : ∫ x, y i x ∂law = 0 := by
    have hp := measurePreserving_eval (fun _ : Fin N => μ) i
    have hint := integral_map (μ := law) hp.measurable.aemeasurable
      (f := fun u => g u - m) (Integrable.of_finite).aestronglyMeasurable
    rw [hp.map_eq] at hint
    change (∫ x, g (x i) - m ∂law) = 0
    rw [← hint, integral_sub .of_finite (integrable_const _)]
    simp [m]
  have hind : iIndepFun y law := iIndepFun_pi (fun _ =>
    (measurable_of_finite (fun z => g z - m)).aemeasurable)
  have hcross (i j : Fin N) (hne : i ≠ j) : ∫ x, ⟪y i x, y j x⟫ ∂law = 0 := by
    have h := (hind.indepFun hne).integral_bilin
      (Integrable.of_finite (f := y i)) (Integrable.of_finite (f := y j)) (innerSL ℝ)
    change (∫ x, ⟪y i x, y j x⟫ ∂law) = ⟪(∫ x, y i x ∂law), (∫ x, y j x ∂law)⟫ at h
    simpa only [hY, inner_zero_left] using h
  have hdiag (i : Fin N) : ∫ x, ⟪y i x, y i x⟫ ∂law ≤ 4 * R^2 := by
    calc ∫ x, ⟪y i x, y i x⟫ ∂law ≤ ∫ _, 4 * R^2 ∂law := by
          apply integral_mono .of_finite (integrable_const _)
          intro x
          change ⟪y i x, y i x⟫ ≤ 4 * R^2
          rw [real_inner_self_eq_norm_sq]
          have h : ‖y i x‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith [hg (x i)])
          nlinarith [sq_le_sq₀ (norm_nonneg _) (by linarith [norm_nonneg m] : 0 ≤ 2 * R) |>.mpr h]
      _ = _ := by simp
  have hsum : ∫ x, ‖∑ i, y i x‖ ^ 2 ∂law ≤ N * (4 * R^2) := by
    simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum]
    rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
    calc ∑ i, ∫ x, ∑ j, ⟪y i x, y j x⟫ ∂law ≤ ∑ _i : Fin N, 4 * R^2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
          rw [Finset.sum_eq_single i]
          · exact hdiag i
          · exact fun j _ h => hcross i j h.symm
          · simp
      _ = _ := by simp
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have ha (x : Fin N → Ω) :
      (N : ℝ)⁻¹ • (∑ i, g (x i)) - m = (N : ℝ)⁻¹ • ∑ i, y i x := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, inv_smul_smul₀ hn.ne']
  change ∫ x, ‖(N : ℝ)⁻¹ • _ - m‖ ^ 2 ∂law ≤ _
  simp_rw [ha, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, mul_pow]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans_eq ?_
  field_simp

/-- Dimension-free bounded differences for a finite-outcome Hilbert-space sample mean. -/
theorem finite_hilbert_mean_concentration {Ω E : Type*} [MeasurableSpace Ω] [Fintype Ω]
    [MeasurableSingletonClass Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ} (g : Ω → E) {R κ δ : ℝ}
    (hR : 0 < R) (hg : ∀ z, ‖g z‖ ≤ R) (hκ : 0 < κ) (hδ : 0 < δ)
    (hδ' : δ < 1 / 2) (hsize : 16 * R^2 / κ^2 * Real.log (2 / δ) ≤ N) :
    (Measure.pi fun _ : Fin N => μ) {x | κ < ‖(N : ℝ)⁻¹ • (∑ i, g (x i)) - ∫ z, g z ∂μ‖}
      ≤ ENNReal.ofReal δ := by
  classical
  let law := Measure.pi fun _ : Fin N => μ
  let f (x : Fin N → Ω) := ‖(N : ℝ)⁻¹ • (∑ i, g (x i)) - ∫ z, g z ∂μ‖
  have hlog : 1 ≤ Real.log (2 / δ) := by
    calc 1 ≤ Real.log (2 * 2) := by rw [Real.log_mul (by norm_num) (by norm_num)]; linarith [Real.log_two_gt_d9]
      _ ≤ _ := Real.log_le_log (by norm_num) ((le_div_iff₀ hδ).2 (by linarith))
  have hbase : 0 < 16 * R^2 / κ^2 := by positivity
  have hn : (0 : ℝ) < N := lt_of_lt_of_le (mul_pos hbase (by linarith)) hsize
  have hN : 0 < N := by exact_mod_cast hn
  have hvar := variance_nonneg f law
  have hL : MemLp f 2 law := (memLp_two_iff_integrable_sq (Integrable.of_finite (f:=f)).aestronglyMeasurable).2 .of_finite
  rw [variance_eq_sub hL] at hvar
  have hmean : ∫ x, f x ∂law ≤ κ/2 := by
    have hsec := mean_normsq_bound μ hN g R hg
    change ∫ x, (f x)^2 ∂law ≤ _ at hsec
    change 0 ≤ (∫ x, (f x)^2 ∂law) - (∫ x, f x ∂law)^2 at hvar
    have hs : 16 * R^2 / κ^2 ≤ N := (le_mul_of_one_le_right hbase.le hlog).trans hsize
    have : 4 * R^2 / N ≤ (κ / 2)^2 := (div_le_iff₀ hn).2 (by
      have := (div_le_iff₀ (sq_pos_of_pos hκ)).1 hs
      nlinarith)
    nlinarith [sq_nonneg ((∫ x, f x ∂law) - κ / 2)]
  let : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  let X (i : Fin N) (x : Fin N → Ω) := x i
  have hind : iIndepFun X law := iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hbd (i : Fin N) (x : Fin N → Ω) (z : Ω) :
      |f x - f (Function.update x i z)| ≤ 2 * R / N := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_right, ← smul_sub, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i, Function.update_self, norm_smul, Real.norm_eq_abs, abs_inv,
      Nat.abs_cast]
    · have hz : ‖g (x i) - g z‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith [hg (x i), hg z])
      simpa [div_eq_inv_mul] using mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hn.le)
    · intro j _ h
      rw [Function.update_of_ne h, sub_self]
    · simp
  have hm := StatLean.ConcentrationInequalities.McDiarmid (μ := law) X
    (fun _ => measurable_of_finite _) f (measurable_of_finite _)
    (fun _ => 2 * R / N) (fun _ => by positivity) hbd hind .of_finite
    (t := κ/2) (by positivity)
  change law {x | κ/2 < f x - ∫ x, f x ∂law} ≤ _ at hm
  refine (measure_mono (fun x (h : κ < f x) => show κ/2 < f x - ∫ x, f x ∂law by linarith)).trans
    (hm.trans (ENNReal.ofReal_le_ofReal ?_))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hneg : -2 * (κ / 2)^2 / (N * (2 * R / N)^2) = -(N * κ^2 / (8 * R^2)) := by field_simp; ring
  rw [hneg, ← Real.exp_log hδ]
  apply Real.exp_le_exp.2
  rw [Real.log_div (by norm_num) hδ.ne'] at hsize
  have hs : 16 * R^2 * (Real.log 2 - Real.log δ) ≤ N * κ^2 := by
    have := (div_le_iff₀ (sq_pos_of_pos hκ)).1 (show 16 * R^2 * (Real.log 2 - Real.log δ) / κ^2 ≤ N by
      linarith only [hsize, show 16 * R^2 * (Real.log 2 - Real.log δ) / κ^2 = 16 * R^2 / κ^2 * (Real.log 2 - Real.log δ) by ring])
    exact this
  have hdlog := Real.log_nonpos hδ.le (by linarith : δ ≤ 1)
  have hrl := mul_nonneg (sq_nonneg R) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have hrd := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg R) hdlog
  apply neg_le.mpr
  apply (le_div_iff₀ (by positivity : 0 < 8 * R^2)).2
  nlinarith

end AgnGaussTomo

end

section
open MeasureTheory ProbabilityTheory BosonicLearn
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal

namespace AgnGaussTomo
noncomputable section

private def repeatPOVM {n N : ℕ} {Ω : Type} [MeasurableSpace Ω] [Inhabited Ω]
    (P : FockPOVM (Occupation (Fin n)) Ω) : AdaptiveScheme n N Ω := by
  classical
  refine {
    povm := fun _ _ => P
    round := fun X _ => Kernel.const _ (if IsDensity X then P.law X else Measure.dirac default)
    round_markov := ?_
    round_born := ?_ }
  · intro X t
    split_ifs with h
    · have := P.law_prob X h
      infer_instance
    · infer_instance
  · intro X hX t x
    simp [hX]

/-- A single-copy, bounded, unbiased seeded projective readout can be averaged
with a number of copies proportional to its squared radius. The transcript
estimator and the number of copies are uniform over input states. -/
private theorem fixed_batch_mean {n a b : ℕ} [NeZero a] [NeZero b]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : FockPOVM (Occupation (Fin n)) (Fin a × Fin b)) (hP : IsSeededProjective P)
    (g : Fin a × Fin b → E) {R κ δ : ℝ} (hR : 1 ≤ R)
    (hg : ∀ z, ‖g z‖ ≤ R) (hκ : 0 < κ) (hκ1 : κ < 1) (hδ : 0 < δ) (hδ1 : δ < 1/2) :
    let N := ⌈16 * (R^2 / κ^2 * Real.log (2/δ))⌉₊
    ∃ (S : AdaptiveScheme n N (Fin a × Fin b)) (est : (Fin N → Fin a × Fin b) → E),
      (N : ℝ) ≤ 17 * R^2 / κ^2 * Real.log (2/δ) ∧ IsProjectiveScheme S ∧
      ∀ ρ : State (Occupation (Fin n)),
        Succeeds S ρ.coefficients (fun x => ‖est x - ∫ z, g z ∂(P.law ρ.coefficients)‖ ≤ κ) δ := by
  classical
  let v := R^2 / κ^2 * Real.log (2/δ)
  let N := ⌈16*v⌉₊
  have hl : 1 ≤ Real.log (2 / δ) := by
    calc 1 ≤ Real.log (2 * 2) := by rw [Real.log_mul (by norm_num) (by norm_num)]; linarith [Real.log_two_gt_d9]
      _ ≤ _ := Real.log_le_log (by norm_num) ((le_div_iff₀ hδ).2 (by linarith))
  have hv : 1 ≤ v := by
    apply one_le_mul_of_one_le_of_one_le _ hl
    exact (one_le_div₀ (by positivity)).2 (by nlinarith [mul_nonneg (sub_nonneg.mpr hR) (by linarith : 0 ≤ R + 1), mul_pos (by linarith : 0 < 1 - κ) (by linarith : 0 < 1 + κ)])
  use repeatPOVM P, fun x => (N : ℝ)⁻¹ • ∑ i, g (x i)
  refine ⟨?_, fun _ _ => hP, ?_⟩
  · have h := Nat.ceil_lt_add_one (show 0 ≤ 16*v by linarith)
    change (N : ℝ) ≤ _
    calc (N : ℝ) ≤ 16*v+1 := h.le
      _ ≤ 17*v := by linarith
      _ = _ := by dsimp [v]; ring
  · intro ρ
    let μ := P.law ρ.coefficients
    have : IsProbabilityMeasure μ := P.law_prob _ ρ.density
    let law := Measure.pi fun _ : Fin N => μ
    let B : Set (Fin N → Fin a × Fin b) :=
      {x | ‖(N : ℝ)⁻¹ • (∑ i, g (x i)) - ∫ z, g z ∂μ‖ ≤ κ}
    have hB : MeasurableSet B := Set.Finite.measurableSet (Set.toFinite _)
    refine ⟨B, hB, fun _ hx => hx, ?_⟩
    have hbad : law Bᶜ ≤ ENNReal.ofReal δ := by
      simpa only [B, Set.compl_ofPred, not_le] using finite_hilbert_mean_concentration μ g
        (by linarith : 0 < R) hg hκ hδ hδ1 (N:=N) (by
          calc 16*R^2/κ^2*Real.log (2/δ) = 16*v := by dsimp [v]; ring
            _ ≤ N := Nat.le_ceil _)
    have hx := LogLogJam.Supplement.nonadaptive_transcript_product
      (repeatPOVM P : AdaptiveScheme n N _) ρ (fun _ _ _ => rfl)
    change transcriptLaw _ _ = law at hx
    rw [hx, ENNReal.ofReal_sub _ hδ.le, ENNReal.ofReal_one]
    have he := measure_compl hB.compl (measure_ne_top law _)
    rw [compl_compl, measure_univ] at he
    rw [he]
    exact tsub_le_tsub_left hbad _
end
end AgnGaussTomo

end

namespace AgnGaussTomo.AdaptiveGradient
open MeasureTheory ProbabilityTheory BosonicLearn ProtocolComposition
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal
noncomputable section

private abbrev Outcomes (n : ℕ) := Fin 4 × Fin ((1 + Fintype.card (PIdx n))+1)

private theorem succeeds_mono {n L : ℕ} {O : Type} [MeasurableSpace O]
    {S : AdaptiveScheme n L O} {ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ}
    {p q : (Fin L → O) → Prop} {a b : ℝ} (h : Succeeds S ρ p a)
    (he : ∀ x, p x → q x) (hd : a ≤ b) : Succeeds S ρ q b := by
  obtain ⟨A,mA,hA,μA⟩ := h
  exact ⟨A,mA,fun x hx => he x (hA x hx),
    (ENNReal.ofReal_le_ofReal (by linarith)).trans μA⟩

private theorem splice_projective {n L M a b : ℕ} (S : AdaptiveScheme n L (Fin a × Fin b))
    (T : ℕ → AdaptiveScheme n M (Fin a × Fin b)) (idx : (Fin L → Fin a × Fin b) → ℕ)
    (hi : Measurable idx) (hS : IsProjectiveScheme S) (hT : ∀ i, IsProjectiveScheme (T i)) :
    IsProjectiveScheme (splice S T idx hi) := by
  intro t
  induction t using Fin.addCases with
  | left i =>
    intro h
    simp only [splice,Fin.addCases_left]
    exact hS i _
  | right j =>
    intro h
    simp only [splice,Fin.addCases_right]
    exact hT _ j _

/-- A successful path records every update and controls its gradient error at
all iterates inside the chart, including the ones chosen using earlier batches. -/
private def Tracks {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : E → E) (η : ℝ) (t : ℕ) (θ : E) : Prop :=
  ∃ x g : ℕ → E, x 0 = 0 ∧ x t = θ ∧ ∀ k < t,
    x (k+1) = x k - (1/2:ℝ) • g k ∧ (‖x k‖ ≤ 1/8 → ‖g k - D (x k)‖ ≤ η)

private theorem tracks_succ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : E → E} {η : ℝ} {t : ℕ} {θ z : E} (h : Tracks D η t θ)
    (hz : ‖θ‖ ≤ 1/8 → ‖z - D θ‖ ≤ η) : Tracks D η (t+1) (θ - (1/2:ℝ) • z) := by
  obtain ⟨x,g,h0,hθ,hs⟩ := h
  refine ⟨Function.update x (t+1) (θ - (1/2:ℝ) • z), Function.update g t z, ?_, by simp, ?_⟩
  · simpa only [Function.update_of_ne (by omega : 0 ≠ t+1)] using h0
  · intro k hk
    by_cases he : k=t
    · subst k
      simp only [Function.update_self, Function.update_of_ne (by omega : t ≠ t+1),hθ]
      exact ⟨trivial,hz⟩
    · have ht : k < t := by omega
      simpa only [Function.update_of_ne (by omega : k+1 ≠ t+1),
        Function.update_of_ne (by omega : k ≠ t+1),Function.update_of_ne he] using hs k ht

private def emptyScheme {n : ℕ} (O : Type) [MeasurableSpace O] : AdaptiveScheme n 0 O where
  povm t := t.elim0
  round _ t := t.elim0
  round_markov _ t := t.elim0
  round_born _ _ t := t.elim0

private theorem iterate_batch {n B : ℕ} {η d : ℝ} (T : ℕ) (hd : 0 ≤ d) (hTd : T*d ≤ 1)
    (stage : Pspace n → AdaptiveScheme n B (Outcomes n))
    (read : Pspace n → (Fin B → Outcomes n) → Pspace n)
    (proj : ∀ θ, IsProjectiveScheme (stage θ))
    (hstage : ∀ θ (ρ : State (Occupation (Fin n))), Succeeds (stage θ) ρ.coefficients
      (fun y => ‖θ‖ ≤ 1/8 → ‖read θ y - gradient (fobj ρ.coefficients) θ‖ ≤ η) d)
    (hd1 : d ≤ 1) (t : ℕ) (ht : t ≤ T) :
    ∃ (S : AdaptiveScheme n (B*t) (Outcomes n)) (est : (Fin (B*t) → Outcomes n) → Pspace n),
      IsProjectiveScheme S ∧ ∀ ρ : State (Occupation (Fin n)),
        Succeeds S ρ.coefficients (fun x => Tracks (gradient (fobj ρ.coefficients)) η t (est x)) (t*d) := by
  classical
  induction t with
  | zero =>
    refine ⟨emptyScheme _,fun _ => 0,fun t => t.elim0,?_⟩
    intro ρ
    refine ⟨Set.univ,MeasurableSet.univ,fun _ _ => ⟨fun _ => 0,fun _ => 0,rfl,rfl,by simp⟩,?_⟩
    change _ ≤ (Measure.dirac _) Set.univ
    simp
  | succ t ih =>
    obtain ⟨S,x,hS,hx⟩ := ih (by omega)
    let Hist := Fin (B*t) → Outcomes n
    let : Encodable Hist := Fintype.toEncodable Hist
    let enc : Hist → ℕ := Encodable.encode
    let dec : ℕ → Hist := Function.invFun enc
    have back (p : Hist) : dec (enc p) = p := Function.leftInverse_invFun Encodable.encode_injective p
    have me : Measurable enc := measurable_of_finite _
    let R := splice S (fun i => stage (x (dec i))) enc me
    let pre := takeHist (O := Outcomes n) (Nat.le_add_right (B*t) B)
    let suf := lastHist (O := Outcomes n) (B*t) B
    let next (p : Fin (B*(t+1)) → Outcomes n) := x (pre p) - (1/2:ℝ) • read (x (pre p)) (suf p)
    refine ⟨R,next,splice_projective _ _ _ _ hS (fun i => proj _),?_⟩
    intro ρ
    let D := gradient (fobj ρ.coefficients)
    let Q (k : ℕ) (y : Fin B → Outcomes n) :=
      ‖x (dec k)‖ ≤ 1/8 → ‖read (x (dec k)) y - D (x (dec k))‖ ≤ η
    have h := succeeds_splice S (fun i => stage (x (dec i))) enc me ρ.coefficients
      (fun p => Tracks D η t (x p)) Q (t*d) d (by positivity)
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : t ≤ T)) hd).trans hTd)
      hd hd1 (hx ρ) (fun p _ => hstage _ ρ)
    apply succeeds_mono h
    · intro p hp
      apply tracks_succ hp.1
      simpa only [Q,back,pre,suf] using hp.2
    · push_cast
      linarith

/-- A state-independent adaptive scheme performs T noisy gradient steps. Conditional
on the prefix, each batch measures fresh copies at that prefix's center. The finite
transcript specifies all estimators without a measurability assumption on the
choice of a projective device as a function of a continuous center. -/
theorem adaptive_gradient_descent :
    ∃ C : ℝ, 0 < C ∧ ∀ (n T : ℕ) (η δ : ℝ), 0 < η → η < 1 → 0 < δ → δ < 1/2 →
      ∃ (N a b : ℕ) (S : AdaptiveScheme n N (Fin a × Fin b))
        (est : (Fin N → Fin a × Fin b) → Pspace n),
        (N : ℝ) ≤ C * (n+1:ℝ)^2 / η^2 * T * Real.log (2*((T:ℝ)+1)/δ) ∧
        IsProjectiveScheme S ∧ ∀ (ρ : State (Occupation (Fin n))) (R : ℝ) (θ : Pspace n),
        0 < R → R ≤ 1/8 → η ≤ R/4 → ‖θ‖ ≤ R/4 → gradient (fobj ρ.coefficients) θ = 0 →
        (∀ y : Pspace n, ‖y‖ ≤ R → DifferentiableAt ℝ (fobj ρ.coefficients) y) →
        (∀ y : Pspace n, ‖y‖ ≤ R → DifferentiableAt ℝ (gradient (fobj ρ.coefficients)) y) →
        (∀ y : Pspace n, ‖y‖ ≤ R →
          ‖fderiv ℝ (gradient (fobj ρ.coefficients)) y - (2:ℝ) • ContinuousLinearMap.id ℝ (Pspace n)‖ ≤ 1) →
        Succeeds S ρ.coefficients (fun h => ‖est h‖ ≤ R/2 ∧
          fobj ρ.coefficients (est h) - fobj ρ.coefficients θ ≤
            3 * ((1/2:ℝ)^T * ‖θ‖ + η)^2) δ := by
  classical
  obtain ⟨c,hc,hread⟩ := uniform_projective_gradient_readout
  let C := max 1 c
  have hC : 1 ≤ C := le_max_left _ _
  have hCp : 0 < C := by linarith
  refine ⟨17*C^2,by positivity,?_⟩
  intro n T η δ hη hη1 hδ hδ1
  let d := δ/((T:ℝ)+1)
  have hd : 0 < d := div_pos hδ (by positivity)
  have hdδ : d ≤ δ := div_le_self hδ.le (by linarith [Nat.cast_nonneg (α:=ℝ) T])
  have hTd : (T:ℝ)*d ≤ δ := by
    dsimp [d]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  let K := C*((n:ℝ)+1)
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hC (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  let B := ⌈16 * (K^2 / η^2 * Real.log (2/d))⌉₊
  have hb (θ : Pspace n) : ∃ (S : AdaptiveScheme n B (Outcomes n)) (read : (Fin B → Outcomes n) → Pspace n),
      (B : ℝ) ≤ 17*K^2 / η^2 * Real.log (2/d) ∧ IsProjectiveScheme S ∧
      ∀ ρ : State (Occupation (Fin n)), Succeeds S ρ.coefficients
        (fun y => ‖θ‖ ≤ 1/8 → ‖read y - gradient (fobj ρ.coefficients) θ‖ ≤ η) d := by
    let θ' := if ‖θ‖ ≤ 1/8 then θ else 0
    have hθ' : ‖θ'‖ ≤ 1/8 := by
      dsimp [θ']; split_ifs with h
      · exact h
      · norm_num
    obtain ⟨P,g,hP,hg,hmean⟩ := hread n θ' hθ'
    obtain ⟨S,read,hB,hS,hs⟩ := fixed_batch_mean P hP g hK
      (fun o => (hg o).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
      hη hη1 hd (hdδ.trans_lt hδ1)
    refine ⟨S,read,hB,hS,?_⟩
    intro ρ
    apply succeeds_mono (hs ρ) _ le_rfl
    intro y hy hθ
    simpa only [hmean ρ,θ',if_pos hθ] using hy
  choose stage read hB project succeed using hb
  obtain ⟨S,est,hS,hs⟩ := iterate_batch T hd.le (hTd.trans (by linarith)) stage read project succeed
    (hdδ.trans (by linarith)) T le_rfl
  refine ⟨B*T,4,_,S,est,?_,hS,?_⟩
  · rw [Nat.cast_mul]
    have heq : 2/d = 2*((T:ℝ)+1)/δ := by dsimp [d]; field_simp
    calc
      _ ≤ (17*K^2 / η^2 * Real.log (2/d)) * T :=
        mul_le_mul_of_nonneg_right (hB 0) (by positivity)
      _ = _ := by rw [heq]; dsimp [K]; ring
  · intro ρ R θ hR hR1 hηR hstar hg hf hdg hH
    apply succeeds_mono (hs ρ) _ hTd
    intro h success
    obtain ⟨x,g,h0,ht,hstep⟩ := success
    obtain ⟨hball,hvalue⟩ := inexact_gradient_descent (fobj ρ.coefficients) R η hR hη.le hηR
      θ hstar hg hf hdg hH T x g h0 (fun i hi => (hstep i hi).1)
      (fun i hi hr => (hstep i hi).2 (hr.trans hR1))
    rw [← ht]
    exact ⟨(hball T le_rfl).1,hvalue T le_rfl⟩

end
end AgnGaussTomo.AdaptiveGradient
end

open AgnGaussTomo BosonicLearn
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (n T : ℕ) (η δ : ℝ), 0 < η → η < 1 → 0 < δ → δ < 1/2 →
      ∃ (N a b : ℕ) (S : AdaptiveScheme n N (Fin a × Fin b))
        (est : (Fin N → Fin a × Fin b) → Pspace n),
        (N : ℝ) ≤ C * (n+1:ℝ)^2 / η^2 * T * Real.log (2*((T:ℝ)+1)/δ) ∧
        IsProjectiveScheme S ∧ ∀ (ρ : State (Occupation (Fin n))) (R : ℝ) (θ : Pspace n),
        0 < R → R ≤ 1/8 → η ≤ R/4 → ‖θ‖ ≤ R/4 → gradient (fobj ρ.coefficients) θ = 0 →
        (∀ y : Pspace n, ‖y‖ ≤ R → DifferentiableAt ℝ (fobj ρ.coefficients) y) →
        (∀ y : Pspace n, ‖y‖ ≤ R → DifferentiableAt ℝ (gradient (fobj ρ.coefficients)) y) →
        (∀ y : Pspace n, ‖y‖ ≤ R →
          ‖fderiv ℝ (gradient (fobj ρ.coefficients)) y - (2:ℝ) • ContinuousLinearMap.id ℝ (Pspace n)‖ ≤ 1) →
        Succeeds S ρ.coefficients (fun h => ‖est h‖ ≤ R/2 ∧
          fobj ρ.coefficients (est h) - fobj ρ.coefficients θ ≤
            3 * ((1/2:ℝ)^T * ‖θ‖ + η)^2) δ := by
  exact AgnGaussTomo.AdaptiveGradient.adaptive_gradient_descent
