-- Prove2me | solution 1 for AgnGaussTomo.gaussian_parameter_oracle_estimation
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-09T01:34:51.737631+00:00
-- url     : https://prove2.me/submissions/ea82c151-cc6a-4b00-9eff-f3e2b677f9f2

import Mathlib
import Definitions.hex_c7.hex_8c.Def_TotalVariationDist
import Theorems.hex_6a.hex_51.Thm_BosonicResources_multivariateGaussian_density

/-!
# Robust estimation of a classical Gaussian

A countable minimum-discrepancy Gaussian estimator for the statistical step in adaptive tomography.
StatLean's upstream copyright and Apache 2.0 license texts accompany its bundled source.
-/

section

/-!
# VC uniform convergence for countable classes

This file bundles the source dependencies of `StatLean.StatisticalLearning.vc_uniformDeviation_hp`
from StatLean/Stat-Lean, revision b972a0814e305fc132179660e3b2f9f1bfaf5b92.
The original modules are identified below. Compatibility edits adapt names, typeclass
instances and tactic elaboration from upstream Lean 4.35 to Prove2Me Lean 4.33.1.
Upstream source: https://github.com/StatLean/Stat-Lean/tree/b972a0814e305fc132179660e3b2f9f1bfaf5b92
-/

section
/- Source module StatLean.StatisticalLearning.Core.Defs -/

/-!
# Statistical learning — the risk/ERM/PAC data model

The general learning setting of SSBD Ch. 2–4: an example domain `Z`, an
abstract hypothesis type `H`, a loss family `ℓ : H → Z → ℝ`, true risk
`L_D(h) = E_{z∼D} ℓ(h,z)` (SSBD Eq. (3.3)), empirical risk
`L_S(h) = n⁻¹ ∑ᵢ ℓ(h, zᵢ)` (SSBD Eq. (3.4)), the ERM/approximate-ERM
*predicates* (SSBD §2.3 — deliberately not an `argmin` construction),
`ε`-representative samples in sup-free `∀`-form (SSBD Definition 4.1), and the
sample-complexity-witnessed learnability predicates: uniform convergence (SSBD
Definition 4.3), agnostic PAC (SSBD Definition 3.4), and realizable PAC for
binary classification (SSBD Definitions 2.1 and 3.1).

**Reference.** Shalev-Shwartz & Ben-David, *Understanding Machine Learning*
(Cambridge, 2014), Ch. 2–4.

**Formalization notes.**
* A sample is a *sequence* `Fin n → Z` (SSBD footnote 1, p. 14: order and
  repeats matter); its law is the `n`-fold product `Measure.pi` (`D^m`).
* Probability statements are phrased as
  `ENNReal.ofReal (1 − δ) ≤ sampleLaw D n {s | …}` on raw (outer-measure)
  events; measurability enters only in proofs, as LEAN-ONLY hypotheses
  (SSBD Remark 3.1 measurability caveat).
* Best-in-class risk is `sInf (risk D ℓ '' 𝓗)` (image form — avoids the
  real-`⨅` junk floor at `0`); junk value `0` when `𝓗 = ∅` or the image is
  unbounded below. Theorems carry nonemptiness/nonnegativity hypotheses.
* This file is a Defs surface: definitions and instances only; all lemma
  content lives in the sibling files.

**Bibliographic comments.** The PAC model is due to L. G. Valiant, "A theory
of the learnable," *Comm. ACM* 27 (1984), 1134–1142; the agnostic extension to
D. Haussler, "Decision theoretic generalizations of the PAC model," *Inf.
Comput.* 100 (1992), 78–150. Uniform convergence as the route to learnability
goes back to Vapnik–Chervonenkis (1971).
-/

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace StatLean.StatisticalLearning

/-- A training sample of size `n` from example domain `Z` (SSBD §2.1): a
finite *sequence* of examples — the same example may appear twice and order is
visible (SSBD footnote 1, p. 14) — modeled as a function on `Fin n`. -/
abbrev Sample (Z : Type*) (n : ℕ) := Fin n → Z

variable {Z H : Type*}

/-- The law `D^n` of an i.i.d. sample of size `n` (SSBD §2.1, "the i.i.d.
assumption"): the `n`-fold product measure on `Fin n → Z`. -/
noncomputable def sampleLaw [MeasurableSpace Z] (D : Measure Z) (n : ℕ) :
    Measure (Sample Z n) :=
  Measure.pi fun _ => D

instance [MeasurableSpace Z] (D : Measure Z) [IsProbabilityMeasure D] (n : ℕ) :
    IsProbabilityMeasure (sampleLaw D n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

/-- **True risk** (SSBD Eq. (3.3)): the expected loss `E_{z∼D} ℓ(h, z)` of
hypothesis `h` under distribution `D`. Edge behavior: Bochner junk value `0`
when `ℓ(h, ·)` is not integrable. -/
noncomputable def risk [MeasurableSpace Z] (D : Measure Z) (ℓ : H → Z → ℝ)
    (h : H) : ℝ :=
  ∫ z, ℓ h z ∂D

/-- **Empirical risk** (SSBD Eq. (3.4)): the average loss `n⁻¹ ∑ᵢ ℓ(h, zᵢ)` of
`h` on the sample `s`. Edge behavior: `n = 0` gives junk `0` (`(0:ℝ)⁻¹ = 0`). -/
noncomputable def empRisk {n : ℕ} (ℓ : H → Z → ℝ) (s : Sample Z n) (h : H) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, ℓ h (s i)

/-- **Best-in-class risk** `inf_{g ∈ 𝓗} L_D(g)` (SSBD Definition 3.3 RHS), in
`sInf`-of-image form (junk `0` for `𝓗 = ∅` or an unbounded-below image). -/
noncomputable def bestRisk [MeasurableSpace Z] (D : Measure Z)
    (𝓗 : Set H) (ℓ : H → Z → ℝ) : ℝ :=
  sInf (risk D ℓ '' 𝓗)

/-- **Empirical risk minimizer, predicate form** (SSBD Eq. (2.4), §2.3): `h`
lies in the class and its empirical risk is minimal over the class. Existence,
selection, and measurability of a minimizer are deliberately *not* built in —
an ERM selector enters downstream theorems as data. -/
def IsERM {n : ℕ} (𝓗 : Set H) (ℓ : H → Z → ℝ) (s : Sample Z n) (h : H) :
    Prop :=
  h ∈ 𝓗 ∧ ∀ g ∈ 𝓗, empRisk ℓ s h ≤ empRisk ℓ s g

/-- **Approximate empirical risk minimizer**: in-class and within `η` of every
competitor's empirical risk. `IsApproxERM 𝓗 ℓ s 0 h ↔ IsERM 𝓗 ℓ s h`
definitionally up to `add_zero`. -/
def IsApproxERM {n : ℕ} (𝓗 : Set H) (ℓ : H → Z → ℝ) (s : Sample Z n) (η : ℝ)
    (h : H) : Prop :=
  h ∈ 𝓗 ∧ ∀ g ∈ 𝓗, empRisk ℓ s h ≤ empRisk ℓ s g + η

/-- **`ε`-representative sample** (SSBD Definition 4.1), sup-free `∀`-form:
every hypothesis in the class has empirical risk within `ε` of its true
risk. -/
def UniformDeviationLE [MeasurableSpace Z] (D : Measure Z) (𝓗 : Set H)
    (ℓ : H → Z → ℝ) {n : ℕ} (s : Sample Z n) (ε : ℝ) : Prop :=
  ∀ h ∈ 𝓗, |empRisk ℓ s h - risk D ℓ h| ≤ ε

/-- **Uniform convergence property with sample-complexity witness `mUC`**
(SSBD Definition 4.3): for every distribution and every `n ≥ mUC ε δ`, an
i.i.d. sample is `ε`-representative with probability at least `1 − δ`. The
event is a raw (outer-measure) set — measurability is a proof-side concern. -/
def HasUniformConvergenceWith [MeasurableSpace Z] (𝓗 : Set H)
    (ℓ : H → Z → ℝ) (mUC : ℝ → ℝ → ℕ) : Prop :=
  ∀ (D : Measure Z), IsProbabilityMeasure D →
    ∀ ε δ : ℝ, 0 < ε → 0 < δ → δ < 1 →
      ∀ n : ℕ, mUC ε δ ≤ n →
        ENNReal.ofReal (1 - δ) ≤
          sampleLaw D n {s | UniformDeviationLE D 𝓗 ℓ s ε}

/-- **Agnostic PAC learner with sample-complexity witness `mSC`** (SSBD
Definition 3.4, general loss): for every distribution over `Z` and every
`n ≥ mSC ε δ`, with probability at least `1 − δ` the returned hypothesis has
risk within `ε` of the best in the class. -/
def IsAgnosticPACLearnerWith [MeasurableSpace Z] (𝓗 : Set H)
    (ℓ : H → Z → ℝ) (A : ∀ n : ℕ, Sample Z n → H) (mSC : ℝ → ℝ → ℕ) : Prop :=
  ∀ (D : Measure Z), IsProbabilityMeasure D →
    ∀ ε δ : ℝ, 0 < ε → 0 < δ → δ < 1 →
      ∀ n : ℕ, mSC ε δ ≤ n →
        ENNReal.ofReal (1 - δ) ≤
          sampleLaw D n {s | risk D ℓ (A n s) ≤ bestRisk D 𝓗 ℓ + ε}

section BinaryClassification

variable {X : Type*}

/-- **0–1 loss** for binary classifiers (SSBD §3.2.1): `1` iff the prediction
differs from the label. -/
def zeroOneLoss (h : X → Bool) (p : X × Bool) : ℝ :=
  if h p.1 = p.2 then 0 else 1

/-- Label the instance sample `s` by the target `f` (SSBD §2.1's data-generation
model: instances from `D`, labels from `f`). -/
def labeledBy {n : ℕ} (f : X → Bool) (s : Sample X n) : Sample (X × Bool) n :=
  fun i => (s i, f (s i))

/-- **True error against `(D, f)`** (SSBD Eq. (2.1)): the `D`-mass of the
disagreement set `{x | h(x) ≠ f(x)}`, as a real number. -/
noncomputable def errProb [MeasurableSpace X] (D : Measure X) (f h : X → Bool) :
    ℝ :=
  D.real {x | h x ≠ f x}

/-- **Realizability** (SSBD Definition 2.1): some hypothesis in the class has
zero true error against `(D, f)` — stated as `D`-null disagreement set. -/
def Realizable [MeasurableSpace X] (D : Measure X) (f : X → Bool)
    (𝓗 : Set (X → Bool)) : Prop :=
  ∃ h ∈ 𝓗, D {x | h x ≠ f x} = 0

/-- **PAC learner (realizable binary classification) with sample-complexity
witness `mSC`** (SSBD Definition 3.1): for every marginal `D` and target `f`
realizable in `𝓗`, on `n ≥ mSC ε δ` labeled i.i.d. examples the learner's
output has true error at most `ε` with probability at least `1 − δ`. -/
def IsPACLearnerWith [MeasurableSpace X] (𝓗 : Set (X → Bool))
    (A : ∀ n : ℕ, Sample (X × Bool) n → (X → Bool)) (mSC : ℝ → ℝ → ℕ) :
    Prop :=
  ∀ (D : Measure X), IsProbabilityMeasure D → ∀ f : X → Bool,
    Realizable D f 𝓗 →
      ∀ ε δ : ℝ, 0 < ε → 0 < δ → δ < 1 →
        ∀ n : ℕ, mSC ε δ ≤ n →
          ENNReal.ofReal (1 - δ) ≤
            sampleLaw D n {s | errProb D f (A n (labeledBy f s)) ≤ ε}

end BinaryClassification

end StatLean.StatisticalLearning

end

section
/- Source module StatLean.StatisticalLearning.Rademacher.Defs -/

/-!
# Rademacher complexity — finite-average definition

The Rademacher complexity of a set of vectors `A ⊆ ℝⁿ` (SSBD Eq. (26.5)),
`R(A) = (1/n) E_{σ∼{±1}ⁿ} sup_{a∈A} ∑ᵢ σᵢ aᵢ`, and its instantiation to a
loss family evaluated on a sample, `R(ℓ∘𝓗∘S)` (SSBD Eq. (26.4)).

**Reference.** SSBD §26.1.

**Formalization notes.**
* The `σ`-expectation is a **finite average over all `2ⁿ` sign patterns**
  (`σ : Fin n → Bool`), not an integral — no measure theory in the definition.
  The bridge to the `signVec` product-measure world of
  `ConcentrationInequalities/Symmetrization/` is
  `StatLean/StatisticalLearning/Rademacher/Symmetrization.lean`'s `signAvg_eq_integral_signVec`.
* The sup over the class is `sSup` of an **image** (not a real `⨆ a ∈ A`,
  whose junk floor at `0` is a known trap). Edge behavior: `sSup ∅ = 0` and
  `sSup` of an unbounded image is `0` — theorems carry
  nonemptiness/boundedness (typically finiteness) hypotheses.
* This file is a Defs surface: definitions only.

**Bibliographic comments.** Rademacher averages as a complexity measure are
due to V. Koltchinskii, "Rademacher penalties and structural risk
minimization," *IEEE Trans. Inf. Theory* 47 (2001), 1902–1914, and
P. L. Bartlett & S. Mendelson, "Rademacher and Gaussian complexities: risk
bounds and structural results," *JMLR* 3 (2002), 463–482.
-/

open scoped BigOperators

namespace StatLean.StatisticalLearning

variable {n : ℕ} {ι Z : Type*}

/-- The `±1` vector of a Boolean sign pattern: `true ↦ 1`, `false ↦ -1`. -/
def signOf (σ : Fin n → Bool) : Fin n → ℝ :=
  fun i => if σ i then 1 else -1

/-- Average of `g` over all `2ⁿ` sign vectors — the finite-sum reading of
`E_{σ ∼ {±1}ⁿ}[g(σ)]` (SSBD §26.1). -/
noncomputable def signAvg (n : ℕ) (g : (Fin n → ℝ) → ℝ) : ℝ :=
  (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool, g (signOf σ)

/-- **Rademacher complexity of a set of vectors** `A ⊆ ℝⁿ` (SSBD Eq. (26.5)):
`R(A) = (1/n) E_σ sup_{a ∈ A} ⟨σ, a⟩`, with the sup as `sSup` of the image.
Edge behavior: junk `0` for `A = ∅`, for an unbounded image, or for `n = 0`. -/
noncomputable def radComplexity (A : Set (Fin n → ℝ)) : ℝ :=
  (n : ℝ)⁻¹ * signAvg n (fun ε => sSup ((fun a => ∑ i, ε i * a i) '' A))

/-- The evaluation image `F ∘ S` of a loss/function family on a sample (SSBD
§26.1's `𝓕 ∘ S = {(f(z₁),…,f(zₙ)) : f ∈ 𝓕}`), for an index set `K`. -/
def evalFamily (F : ι → Z → ℝ) (K : Set ι) (s : Sample Z n) :
    Set (Fin n → ℝ) :=
  (fun k => fun i => F k (s i)) '' K

/-- **Empirical Rademacher complexity of a family on a sample** (SSBD
Eq. (26.4)): `R(F ∘ S)`. -/
noncomputable def empRad (F : ι → Z → ℝ) (K : Set ι) (s : Sample Z n) : ℝ :=
  radComplexity (evalFamily F K s)

end StatLean.StatisticalLearning

end

section
/- Source module StatLean.StatisticalLearning.Core.SampleLaw -/

/-!
# The i.i.d. sample law — coordinate structure and unbiasedness

Working lemmas about `sampleLaw D n = Measure.pi (fun _ => D)`: the coordinate
evaluations are measure-preserving and jointly independent (the Lean form of
"`S ∼ D^m` i.i.d.", SSBD §2.1), the empirical risk of a fixed hypothesis is
measurable in the sample, unbiased for the true risk (the "preliminary
observation" of SSBD p. 33), and bounded when the loss is bounded.

**Reference.** SSBD §2.1, §4.2 (p. 33).

**Formalization notes.** The independence/measure-preservation content is
Mathlib's (`ProbabilityTheory.iIndepFun_pi`, `Measure.pi` marginals); this file
only specializes it to the `sampleLaw` spelling so downstream files never touch
`Measure.pi` directly. Unbiasedness `E_{S∼Dⁿ}[L_S(h)] = L_D(h)` needs `1 ≤ n`
(at `n = 0` the LHS is junk `0`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace StatLean.StatisticalLearning

variable {Z H : Type*} [MeasurableSpace Z] {D : Measure Z}
  [IsProbabilityMeasure D] {n : ℕ}

/-- Coordinate evaluation is measure-preserving from `sampleLaw D n` to `D`
(the marginal of `D^n` is `D`; SSBD §2.1). -/
theorem measurePreserving_eval_sampleLaw (i : Fin n) :
    MeasurePreserving (fun s : Sample Z n => s i) (sampleLaw D n) D :=
  MeasureTheory.measurePreserving_eval (fun _ : Fin n => D) i

/-- The coordinate evaluations of an i.i.d. sample are jointly independent
(SSBD §2.1, "independently ... distributed"). -/
theorem iIndepFun_eval_sampleLaw :
    iIndepFun (fun (i : Fin n) (s : Sample Z n) => s i) (sampleLaw D n) :=
  iIndepFun_pi (X := fun _ : Fin n => (id : Z → Z)) fun _ => aemeasurable_id

/-- Measurability of the empirical risk of a fixed hypothesis in the sample
(LEAN-ONLY regularity; SSBD Remark 3.1 supplies measurability of the loss). -/
theorem measurable_empRisk {ℓ : H → Z → ℝ} {h : H}
    -- USER-INPUT: measurability of the loss of `h`; SSBD Remark 3.1
    (hmeas : Measurable (ℓ h)) :
    Measurable fun s : Sample Z n => empRisk ℓ s h := by
  simp only [empRisk]
  exact measurable_const.mul
    (Finset.measurable_sum _ fun i _ => hmeas.comp (measurable_pi_apply i))

/-- **Unbiasedness of the empirical risk** (SSBD p. 33, "the expected value of
`L_S(h)` is `L_D(h)`"): for `1 ≤ n`, `E_{S∼Dⁿ}[L_S(h)] = L_D(h)`. -/
theorem integral_empRisk {ℓ : H → Z → ℝ} {h : H}
    -- USER-INPUT: integrability of the loss of `h`; SSBD Remark 3.1 (implicit)
    (hint : Integrable (ℓ h) D)
    -- USER-INPUT: at least one example; SSBD §2.1 (implicit in `S ≠ ∅`)
    (hn : 1 ≤ n) :
    ∫ s, empRisk ℓ s h ∂(sampleLaw D n) = risk D ℓ h := by
  -- Each coordinate slot integrates to the true risk (marginal = `D`).
  have hslot : ∀ i : Fin n,
      ∫ s : Sample Z n, ℓ h (s i) ∂(sampleLaw D n) = risk D ℓ h := by
    intro i
    have hmap := (measurePreserving_eval_sampleLaw (D := D) (n := n) i).map_eq
    have : ∫ z, ℓ h z ∂D = ∫ s : Sample Z n, ℓ h (s i) ∂(sampleLaw D n) := by
      conv_lhs => rw [← hmap]
      exact integral_map (measurable_pi_apply i).aemeasurable
        (by rw [hmap]; exact hint.1)
    exact this.symm
  -- Each slot is integrable, so the finite sum comes out of the integral.
  have hslot_int : ∀ i : Fin n, Integrable (fun s : Sample Z n => ℓ h (s i))
      (sampleLaw D n) := fun i =>
    (measurePreserving_eval_sampleLaw (D := D) (n := n) i).integrable_comp_of_integrable hint
  have hsum : ∫ s : Sample Z n, ∑ i, ℓ h (s i) ∂(sampleLaw D n)
      = ∑ i : Fin n, ∫ s : Sample Z n, ℓ h (s i) ∂(sampleLaw D n) :=
    integral_finsetSum _ fun i _ => hslot_int i
  have hconst : ∫ s : Sample Z n, (n : ℝ)⁻¹ * ∑ i, ℓ h (s i) ∂(sampleLaw D n)
      = (n : ℝ)⁻¹ * ∫ s : Sample Z n, ∑ i, ℓ h (s i) ∂(sampleLaw D n) :=
    integral_const_mul _ _
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [empRisk]
  rw [hconst, hsum]
  simp only [hslot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Pointwise bounds on the empirical risk from bounds on the loss
(LEAN-ONLY convenience; used throughout the finite-class and Rademacher
files). -/
theorem empRisk_mem_Icc {ℓ : H → Z → ℝ} {h : H} {a b : ℝ}
    -- USER-INPUT: the loss of `h` has range in `[a,b]`; SSBD §4.2 / Ex. 4.2
    (hab : ∀ z, ℓ h z ∈ Set.Icc a b)
    -- LEAN-ONLY: `1 ≤ n` (at `n = 0` the empirical risk is junk `0`)
    (hn : 1 ≤ n)
    (s : Sample Z n) :
    empRisk ℓ s h ∈ Set.Icc a b := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlow : (n : ℝ) * a ≤ ∑ i, ℓ h (s i) := by
    have := Finset.sum_le_sum (f := fun _ : Fin n => a) (g := fun i => ℓ h (s i))
      (s := Finset.univ) fun i _ => (hab (s i)).1
    simpa [Finset.sum_const, Finset.card_univ, mul_comm] using this
  have hhigh : ∑ i, ℓ h (s i) ≤ (n : ℝ) * b := by
    have := Finset.sum_le_sum (f := fun i => ℓ h (s i)) (g := fun _ : Fin n => b)
      (s := Finset.univ) fun i _ => (hab (s i)).2
    simpa [Finset.sum_const, Finset.card_univ, mul_comm] using this
  have hinv : (0 : ℝ) ≤ (n : ℝ)⁻¹ := le_of_lt (inv_pos.mpr hn0)
  have hn0' : (n : ℝ) ≠ 0 := ne_of_gt hn0
  refine ⟨?_, ?_⟩
  · rw [empRisk]
    calc a = (n : ℝ)⁻¹ * ((n : ℝ) * a) := by field_simp
      _ ≤ (n : ℝ)⁻¹ * ∑ i, ℓ h (s i) := mul_le_mul_of_nonneg_left hlow hinv
  · rw [empRisk]
    calc (n : ℝ)⁻¹ * ∑ i, ℓ h (s i)
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * b) := mul_le_mul_of_nonneg_left hhigh hinv
      _ = b := by field_simp

/-- Bounds on the true risk from bounds on the loss (LEAN-ONLY convenience). -/
theorem risk_mem_Icc {ℓ : H → Z → ℝ} {h : H} {a b : ℝ}
    -- USER-INPUT: the loss of `h` has range in `[a,b]`; SSBD §4.2 / Ex. 4.2
    (hab : ∀ z, ℓ h z ∈ Set.Icc a b)
    -- LEAN-ONLY: measurability, so that the risk integral is genuine
    (hmeas : Measurable (ℓ h)) :
    risk D ℓ h ∈ Set.Icc a b := by
  -- A bounded measurable function on a probability space is integrable.
  have hbound : ∀ z, ‖ℓ h z‖ ≤ |a| + |b| := by
    intro z
    obtain ⟨h1, h2⟩ := hab z
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have : -|a| ≤ a := neg_abs_le a
      have : (0 : ℝ) ≤ |b| := abs_nonneg b
      linarith [neg_abs_le a, abs_nonneg b]
    · linarith [le_abs_self b, abs_nonneg a]
  have hint : Integrable (ℓ h) D :=
    Integrable.mono' (integrable_const (|a| + |b|)) hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall hbound)
  refine ⟨?_, ?_⟩
  · have h1 : ∫ _z, a ∂D ≤ ∫ z, ℓ h z ∂D :=
      integral_mono (integrable_const a) hint fun z => (hab z).1
    simpa [risk] using h1
  · have h2 : ∫ z, ℓ h z ∂D ≤ ∫ _z, b ∂D :=
      integral_mono hint (integrable_const b) fun z => (hab z).2
    simpa [risk] using h2

/-- Nonnegativity of the true risk for a nonnegative loss (LEAN-ONLY; SSBD's
losses take values in `ℝ₊`, §3.2.1). Holds without integrability (junk `0`). -/
theorem risk_nonneg {ℓ : H → Z → ℝ} {h : H}
    -- USER-INPUT: nonnegative loss; SSBD §3.2.1 (`ℓ : 𝓗 × Z → ℝ₊`)
    (hpos : ∀ z, 0 ≤ ℓ h z) :
    0 ≤ risk D ℓ h :=
  integral_nonneg hpos

/-- The best-in-class risk is a lower bound: `bestRisk ≤ risk g` for `g ∈ 𝓗`,
provided the risk image is bounded below (LEAN-ONLY `sInf` regularity;
nonnegative losses give `BddBelow` via `risk_nonneg`). -/
theorem bestRisk_le_risk {𝓗 : Set H} {ℓ : H → Z → ℝ} {g : H}
    (hg : g ∈ 𝓗)
    -- LEAN-ONLY: bounded-below risk image (from loss nonnegativity)
    (hbdd : BddBelow (risk D ℓ '' 𝓗)) :
    bestRisk D 𝓗 ℓ ≤ risk D ℓ g :=
  csInf_le hbdd ⟨g, hg, rfl⟩

end StatLean.StatisticalLearning

end

section
/- Source module StatLean.ConcentrationInequalities.VC.Defs -/

/-!
# VC dimension — shattering, trace family, growth function, empirical fraction

A class of Boolean functions on $\Omega$ is encoded as a class of *sets*
$\mathcal{C} \subseteq \mathcal{P}(\Omega)$ (a classifier is identified with
the set it indicates). A finite set $\Lambda \subseteq \Omega$ is *shattered*
by $\mathcal{C}$ if every subset of $\Lambda$ is cut out by some member:
$\{\Lambda \cap S : S \in \mathcal{C}\} = \mathcal{P}(\Lambda)$. The
*VC dimension* $\mathrm{vc}(\mathcal{C})$ is the supremum of cardinalities of
shattered sets. The *trace family* $\mathcal{C}|_\Lambda$ and *growth
function* $\Pi_{\mathcal{C}}(n)$ count realized restrictions; the *empirical
fraction* $\mu_n(S) = n^{-1}\#\{i : x_i \in S\}$ realizes the empirical
measure used in the $L^2(\mu_n)$ arguments of §8.3.5–8.3.6.

**Reference.** Roman Vershynin, *High-Dimensional Probability*, 2nd ed.,
Cambridge University Press: Definition 8.3.1 (shattering, VC dimension),
§8.3.4 Definition 8.3.10 (growth function), §8.3.5 Eq. (8.32) (empirical
measure/fraction).

**Proof formalization notes.** Classes are `Set (Set Ω)` — this serves both
the combinatorial side (the `traceFamily` bridges to Mathlib's
`Finset.Shatters`/`Finset.shatterer`, whose Pajor lemma
`Finset.card_le_card_shatterer` we reuse in `StatLean/ConcentrationInequalities/VC/SauerShelah.lean`
rather than re-prove) and the probabilistic side (indicators into `ℝ` via `empFrac`).
`vcDim` is `ℕ∞`-valued: `⊤` when arbitrarily large sets are shattered (HDP's
"largest cardinality, `∞` if no largest exists"). Edge behavior: an *empty*
class shatters nothing (not even `∅`, since no witness set exists), so
`vcDim ∅ = ⨆ over empty = 0` — degenerate but harmless: every downstream
theorem assumes a nonempty class. `empFrac` at `n = 0` is `0` (junk `0⁻¹`
times empty sum). This file is a Defs surface: definitions plus
`Iff.rfl`/short API only.

**Bibliographic comments.** VC dimension is due to V. N. Vapnik and A. Ya.
Chervonenkis, "On the uniform convergence of relative frequencies of events
to their probabilities," *Theory Probab. Appl.* 16 (1971), 264–280. The
growth function and its polynomial bound trace to the same paper and,
independently, N. Sauer, *J. Combin. Theory Ser. A* 13 (1972), 145–147, and
S. Shelah, *Pacific J. Math.* 41 (1972), 247–261.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace StatLean.ConcentrationInequalities

variable {Ω : Type*}

/-- **Shattering** (HDP Definition 8.3.1, set-class form): `Λ` is shattered by
`C` iff every subset of `Λ` is realized as `Λ ∩ S` for some `S ∈ C`. -/
def Shatters (C : Set (Set Ω)) (Λ : Finset Ω) : Prop :=
  ∀ T ⊆ Λ, ∃ S ∈ C, (↑Λ : Set Ω) ∩ S = ↑T

/-- **VC dimension** (HDP Definition 8.3.1): the supremum of cardinalities of
shattered finite sets, valued in `ℕ∞` (`⊤` if unbounded). Edge behavior: the
empty class shatters nothing, giving the degenerate value `0`. -/
noncomputable def vcDim (C : Set (Set Ω)) : ℕ∞ :=
  ⨆ (Λ : Finset Ω) (_ : Shatters C Λ), (Λ.card : ℕ∞)

lemma Shatters.mono_left {C C' : Set (Set Ω)} {Λ : Finset Ω}
    (h : C ⊆ C') (hC : Shatters C Λ) : Shatters C' Λ := by
  intro T hT
  obtain ⟨S, hS, hST⟩ := hC T hT
  exact ⟨S, h hS, hST⟩

/-- Subsets of shattered sets are shattered (HDP §8.3.1). -/
lemma Shatters.mono_right {C : Set (Set Ω)} {Λ Λ' : Finset Ω}
    (h : Λ' ⊆ Λ) (hC : Shatters C Λ) : Shatters C Λ' := by
  intro T hT
  obtain ⟨S, hS, hST⟩ := hC T (hT.trans h)
  refine ⟨S, hS, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    have hxΛ : x ∈ (↑Λ : Set Ω) ∩ S := ⟨Finset.coe_subset.mpr h hx.1, hx.2⟩
    rw [hST] at hxΛ
    exact hxΛ
  · intro x hx
    have hxΛS : x ∈ (↑Λ : Set Ω) ∩ S := by
      rw [hST]
      exact hx
    exact ⟨Finset.coe_subset.mpr hT hx, hxΛS.2⟩

lemma shatters_empty_iff {C : Set (Set Ω)} : Shatters C ∅ ↔ C.Nonempty := by
  constructor
  · intro h
    obtain ⟨S, hS, -⟩ := h ∅ (Finset.Subset.refl _)
    exact ⟨S, hS⟩
  · rintro ⟨S, hS⟩ T hT
    rw [Finset.subset_empty] at hT
    subst hT
    exact ⟨S, hS, by simp⟩

lemma Shatters.card_le_vcDim {C : Set (Set Ω)} {Λ : Finset Ω}
    (h : Shatters C Λ) : (Λ.card : ℕ∞) ≤ vcDim C :=
  le_iSup₂ (f := fun (Λ : Finset Ω) (_ : Shatters C Λ) => (Λ.card : ℕ∞)) Λ h

lemma vcDim_le_iff {C : Set (Set Ω)} {d : ℕ∞} :
    vcDim C ≤ d ↔ ∀ Λ : Finset Ω, Shatters C Λ → (Λ.card : ℕ∞) ≤ d :=
  iSup₂_le_iff

lemma vcDim_mono {C C' : Set (Set Ω)} (h : C ⊆ C') : vcDim C ≤ vcDim C' :=
  iSup₂_le fun _Λ hΛ => (hΛ.mono_left h).card_le_vcDim

/-- Finset/Set coercion helper for trace and symmetric-difference bridges
(LEAN-ONLY). -/
lemma exists_finset_coe_of_subset_coe {Λ : Finset Ω} {s : Set Ω}
    (h : s ⊆ ↑Λ) : ∃ T : Finset Ω, T ⊆ Λ ∧ (↑T : Set Ω) = s := by
  classical
  refine ⟨Λ.filter (· ∈ s), Finset.filter_subset _ _, ?_⟩
  ext x
  simp only [Finset.coe_filter, Set.mem_ofPred_eq]
  exact ⟨fun hx => hx.2, fun hx => ⟨h hx, hx⟩⟩

open Classical in
/-- **Trace family** `C|_Λ` (HDP §8.3.4): the family of restrictions
`Λ ∩ S`, `S ∈ C`, as a `Finset (Finset Ω)`. Edge behavior: empty class gives
the empty trace family. -/
noncomputable def traceFamily (C : Set (Set Ω)) (Λ : Finset Ω) :
    Finset (Finset Ω) :=
  Λ.powerset.filter fun T => ∃ S ∈ C, (↑Λ : Set Ω) ∩ S = ↑T

lemma mem_traceFamily {C : Set (Set Ω)} {Λ T : Finset Ω} :
    T ∈ traceFamily C Λ ↔ T ⊆ Λ ∧ ∃ S ∈ C, (↑Λ : Set Ω) ∩ S = ↑T := by
  simp [traceFamily, Finset.mem_filter, Finset.mem_powerset]

/-- **Growth function** `Π_C(n)` (HDP Definition 8.3.10): the largest number
of distinct restrictions of `C` to an `n`-point set, `ℕ∞`-valued (`⨆` over
all `n`-point sets; `0` when `Ω` has fewer than `n` points). -/
noncomputable def growthFunction (C : Set (Set Ω)) (n : ℕ) : ℕ∞ :=
  ⨆ (Λ : Finset Ω) (_ : Λ.card = n), ((traceFamily C Λ).card : ℕ∞)

/-- **Empirical fraction** (HDP §8.3.5, Eq. (8.32)): `μ_n(S)` for the
empirical measure of the sample `x`, as a plain real number
`n⁻¹ ∑ᵢ 𝟙_S(xᵢ)`. Edge behavior: `n = 0` gives `0` (junk `0⁻¹` times an
empty sum). Applied at `S := S₁ ∆ S₂` this is the squared empirical
`L²(μ_n)` distance between the indicators of `S₁` and `S₂`. -/
noncomputable def empFrac {n : ℕ} (x : Fin n → Ω) (S : Set Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, S.indicator (fun _ => (1 : ℝ)) (x i)

lemma empFrac_nonneg {n : ℕ} (x : Fin n → Ω) (S : Set Ω) :
    0 ≤ empFrac x S :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _i _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _)

lemma empFrac_le_one {n : ℕ} (x : Fin n → Ω) (S : Set Ω) :
    empFrac x S ≤ 1 := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [empFrac]
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hone : ∀ i : Fin n, S.indicator (fun _ => (1 : ℝ)) (x i) ≤ 1 := by
      intro i
      rw [Set.indicator_apply]
      split_ifs <;> norm_num
    have h1 : (∑ i, S.indicator (fun _ => (1 : ℝ)) (x i)) ≤ (n : ℝ) := by
      calc (∑ i, S.indicator (fun _ => (1 : ℝ)) (x i))
          ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hone i
        _ = (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
    calc empFrac x S
        ≤ (n : ℝ)⁻¹ * (n : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hn'.le)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hn')

/-- Positivity of the empirical fraction detects a sample point in `S`
(LEAN-ONLY: distinct-trace extraction device for Theorem 8.3.13). -/
lemma empFrac_pos_iff {n : ℕ} [NeZero n] {x : Fin n → Ω} {S : Set Ω} :
    0 < empFrac x S ↔ ∃ i, x i ∈ S := by
  classical
  have hn' : (0 : ℝ) < n :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  constructor
  · intro h
    by_contra hno
    push Not at hno
    have hzero : empFrac x S = 0 := by
      unfold empFrac
      rw [Finset.sum_eq_zero fun i _ => ?_, mul_zero]
      rw [Set.indicator_apply, if_neg (hno i)]
    rw [hzero] at h
    exact lt_irrefl 0 h
  · rintro ⟨i, hi⟩
    unfold empFrac
    refine mul_pos (inv_pos.mpr hn') ?_
    refine Finset.sum_pos' (fun j _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _) ?_
    refine ⟨i, Finset.mem_univ i, ?_⟩
    rw [Set.indicator_apply, if_pos hi]
    norm_num

/-- Measurability of the empirical fraction along a measurable data stream
(LEAN-ONLY regularity). -/
lemma measurable_empFrac [MeasurableSpace Ω] {Ξ : Type*} [MeasurableSpace Ξ]
    {n : ℕ} {X : ℕ → Ξ → Ω} (hX : ∀ i, Measurable (X i)) {S : Set Ω}
    (hS : MeasurableSet S) :
    Measurable fun ξ => empFrac (fun i : Fin n => X i ξ) S := by
  have hsum : Measurable fun ξ =>
      ∑ i : Fin n, S.indicator (fun _ => (1 : ℝ)) (X i ξ) :=
    Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
      (measurable_const.indicator hS).comp (hX i)
  unfold empFrac
  exact hsum.const_mul ((n : ℝ)⁻¹)

end StatLean.ConcentrationInequalities

end

section
/- Source module StatLean.ConcentrationInequalities.ForMathlib.BinomialSumBound -/

/-!
# Truncated binomial sum bound `∑_{k ≤ d} C(n,k) ≤ (en/d)^d`

For natural numbers $1 \le d \le n$,
$$ \sum_{k=0}^{d} \binom{n}{k} \;\le\; \Bigl(\frac{e\,n}{d}\Bigr)^{d}. $$
This is the classical closed-form bound on the truncated binomial sum that
turns the Sauer–Shelah counting lemma into the polynomial growth bound used
throughout VC theory.

**Reference.** Roman Vershynin, *High-Dimensional Probability*, 2nd ed.,
Cambridge University Press, Exercise 0.6 (used in §8.3.3, Lemma 8.3.9,
second inequality).

**Proof formalization notes.** Absent from Mathlib (brick check). Proof plan:
multiply by $(d/n)^d \le (d/n)^k$ (for $k \le d$, since $d/n \le 1$), bound
the resulting sum by the full binomial expansion of $(1 + d/n)^n$ via
`add_pow` + `Finset.sum_le_sum_of_subset_of_nonneg`, then
$(1 + d/n)^n \le e^d$ from `Real.add_one_le_exp`. The constant is exactly
the book's $e = $ `Real.exp 1`; no numeric slack is taken here. Edge
behavior: the hypothesis `1 ≤ d` rules out the degenerate `0^0` division;
`d ≤ n` is the book's stated regime (the bound is false for `d > n` as
stated, e.g. `n = 1, d = 2`). Pure real algebra, zero probability content;
candidate upstream.

**Bibliographic comments.** The bound is folklore in combinatorics and
statistical learning theory; it appears as the standard companion to the
Sauer–Shelah lemma (N. Sauer, *J. Combin. Theory Ser. A* 13 (1972), 145–147;
S. Shelah, *Pacific J. Math.* 41 (1972), 247–261).
-/

open Finset

namespace StatLean.ConcentrationInequalities

/-- Truncated binomial theorem: for `0 ≤ x`, the sum of the first `d + 1`
terms of the binomial expansion of `(1 + x)^n` is at most the whole
expansion. -/
lemma sum_choose_mul_pow_le_one_add_pow {n d : ℕ}
    -- LEAN-ONLY: truncation range fits inside the expansion range; pure
    -- algebra, no book content.
    (hdn : d ≤ n) {x : ℝ}
    -- LEAN-ONLY: nonnegativity so dropped binomial terms are nonnegative.
    (hx0 : 0 ≤ x) :
    ∑ k ∈ Finset.Iic d, (n.choose k : ℝ) * x ^ k ≤ (1 + x) ^ n := by
  have hpow : (1 + x) ^ n
      = ∑ k ∈ Finset.range (n + 1), x ^ k * (n.choose k : ℝ) := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one]
  have hcomm : ∑ k ∈ Finset.Iic d, (n.choose k : ℝ) * x ^ k
      = ∑ k ∈ Finset.Iic d, x ^ k * (n.choose k : ℝ) := by
    refine Finset.sum_congr rfl fun k _ => ?_; ring
  rw [hcomm, hpow]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro k hk
    simp only [Finset.mem_Iic] at hk
    simp only [Finset.mem_range]
    omega
  · intro k _ _
    positivity

/-- `(1 + d/n)^n ≤ e^d`, from `Real.add_one_le_exp` applied at `d/n`. -/
lemma one_add_div_pow_le_exp {n d : ℕ}
    -- LEAN-ONLY: positivity of the denominator; pure algebra.
    (hn : 0 < n) :
    ((1 : ℝ) + (d : ℝ) / (n : ℝ)) ^ n ≤ Real.exp d := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 : ℝ) + (d : ℝ) / (n : ℝ) ≤ Real.exp ((d : ℝ) / (n : ℝ)) := by
    have := Real.add_one_le_exp ((d : ℝ) / (n : ℝ))
    linarith
  calc ((1 : ℝ) + (d : ℝ) / (n : ℝ)) ^ n
      ≤ (Real.exp ((d : ℝ) / (n : ℝ))) ^ n :=
        pow_le_pow_left₀ (by positivity) h1 n
    _ = Real.exp ((n : ℝ) * ((d : ℝ) / (n : ℝ))) := by rw [Real.exp_nat_mul]
    _ = Real.exp d := by congr 1; field_simp

/-- **Truncated binomial sum bound** (HDP Exercise 0.6; used in §8.3.3,
Lemma 8.3.9): for `1 ≤ d ≤ n`,
`∑_{k ≤ d} C(n,k) ≤ (e·n/d)^d` with `e = Real.exp 1`. -/
theorem sum_choose_le_exp_mul_pow {n d : ℕ}
    -- USER-INPUT: 1 ≤ d (nondegenerate dimension); HDP Exercise 0.6.
    (hd1 : 1 ≤ d)
    -- USER-INPUT: d ≤ n (the book's stated regime; the bound fails above the
    -- diagonal); HDP Exercise 0.6.
    (hdn : d ≤ n) :
    (∑ k ∈ Finset.Iic d, (n.choose k : ℝ)) ≤ (Real.exp 1 * n / d) ^ d := by
  have hnN : 0 < n := lt_of_lt_of_le hd1 hdn
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hnN
  set r : ℝ := (d : ℝ) / (n : ℝ) with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r ≤ 1 := by rw [hr, div_le_one hn0]; exact_mod_cast hdn
  have hrd0 : 0 < r ^ d := pow_pos hr0 d
  -- Key: `(∑ C(n,k)) · rᵈ ≤ eᵈ`.
  have hkey : (∑ k ∈ Finset.Iic d, (n.choose k : ℝ)) * r ^ d ≤ Real.exp d := by
    rw [Finset.sum_mul]
    have step2 : ∑ k ∈ Finset.Iic d, (n.choose k : ℝ) * r ^ d
        ≤ ∑ k ∈ Finset.Iic d, (n.choose k : ℝ) * r ^ k := by
      refine Finset.sum_le_sum fun k hk => ?_
      simp only [Finset.mem_Iic] at hk
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr0.le hr1 hk) (Nat.cast_nonneg _)
    refine step2.trans ?_
    refine (sum_choose_mul_pow_le_one_add_pow hdn hr0.le).trans ?_
    rw [hr]
    exact one_add_div_pow_le_exp hnN
  -- `RHSᵈ · rᵈ = eᵈ`, so cancel the positive factor `rᵈ`.
  have hrhs : (Real.exp 1 * n / d) ^ d * r ^ d = Real.exp d := by
    rw [hr, ← mul_pow]
    have hcollapse : Real.exp 1 * (n : ℝ) / (d : ℝ) * ((d : ℝ) / (n : ℝ))
        = Real.exp 1 := by field_simp
    rw [hcollapse, ← Real.exp_nat_mul, mul_one]
  refine le_of_mul_le_mul_right ?_ hrd0
  rw [hrhs]
  exact hkey

end StatLean.ConcentrationInequalities

end

section
/- Source module StatLean.ConcentrationInequalities.VC.SauerShelah -/

/-!
# Pajor and Sauer–Shelah lemmas for set-encoded classes

For a class $\mathcal{C} \subseteq \mathcal{P}(\Omega)$ with VC dimension at
most $d$ and any finite $\Lambda \subseteq \Omega$ with $|\Lambda| \le n$,
$$ \bigl|\mathcal{C}|_\Lambda\bigr|
   \;\le\; \#\{T \subseteq \Lambda : \mathcal{C} \text{ shatters } T\}
   \;\le\; \sum_{k=0}^{d} \binom{|\Lambda|}{k}
   \;\le\; \Bigl(\frac{e\,n}{d}\Bigr)^{d}, $$
together with the growth-function bounds
$2^{d} \le \Pi_{\mathcal{C}}(n) \le \sum_{k \le d} \binom{n}{k}$ of
Eq. (8.30).

**Reference.** Roman Vershynin, *High-Dimensional Probability*, 2nd ed.,
Cambridge University Press, §8.3.2 Lemma 8.3.7 (Pajor), §8.3.3 Lemma 8.3.9
(Sauer–Shelah), §8.3.4 Eq. (8.30) (growth-function bounds).

**Proof formalization notes.** Maximal Mathlib reuse: Pajor's lemma is
`Finset.card_le_card_shatterer` on the `traceFamily` bridge
(`shatters_traceFamily_iff` identifies Mathlib's `Finset.Shatters` of the
trace family with our set-level `Shatters` — beware, `Finset.Shatters` and
our `Shatters` coexist in scope, so Mathlib's must stay dot- or fully
qualified). Mathlib's `Finset.card_shatterer_le_sum_vcDim` requires
`[Fintype Ω]` and is unusable for `Ω = ℝⁿ`; instead we count Λ-relatively:
every trace-shattered `T` is `C`-shattered (hence `T.card ≤ d`) and `T ⊆ Λ`,
so `Finset.card_powersetCard` bounds the count by `∑_{k ≤ d} C(|Λ|, k)`.
The closed form is `sum_choose_le_exp_mul_pow`
(`StatLean/ConcentrationInequalities/ForMathlib/BinomialSumBound.lean`). Constants are the book's
exactly. Edge/degenerate behavior: `two_pow_le_growthFunction` needs `[Infinite Ω]`
and attainment of the `ℕ∞`-valued `vcDim` (`exists_shatters_card_eq`) —
nothing downstream consumes it; the one lemma Theorem 8.3.13 needs is
`card_traceFamily_le_sum_choose`.

**Bibliographic comments.** The counting lemma was found independently by
V. N. Vapnik and A. Ya. Chervonenkis (*Theory Probab. Appl.* 16 (1971),
264–280), N. Sauer (*J. Combin. Theory Ser. A* 13 (1972), 145–147), and
S. Shelah (*Pacific J. Math.* 41 (1972), 247–261). The sharper
"count shattered sets" form is due to A. Pajor, *Sous-espaces $\ell_1^n$ des
espaces de Banach*, Hermann, Paris, 1985.
-/

open Finset

namespace StatLean.ConcentrationInequalities

variable {Ω : Type*}

/-- Bridge between Mathlib's `Finset.Shatters` of the trace family and our
set-level `Shatters` (LEAN-ONLY: encoding bridge, no book content). -/
lemma shatters_traceFamily_iff [DecidableEq Ω] {C : Set (Set Ω)}
    {Λ Λ' : Finset Ω}
    -- LEAN-ONLY: the trace is only faithful on subsets of Λ; encoding-side
    -- condition, no scope change.
    (h : Λ' ⊆ Λ) :
    (traceFamily C Λ).Shatters Λ' ↔ Shatters C Λ' := by
  have hcoe : (↑Λ' : Set Ω) ⊆ ↑Λ := Finset.coe_subset.mpr h
  constructor
  · intro hsh T hT
    obtain ⟨u, hu, huT⟩ := hsh hT
    obtain ⟨huΛ, S, hS, hSeq⟩ := mem_traceFamily.mp hu
    refine ⟨S, hS, ?_⟩
    calc (↑Λ' : Set Ω) ∩ S
        = (↑Λ' ∩ ↑Λ) ∩ S := by rw [Set.inter_eq_self_of_subset_left hcoe]
      _ = ↑Λ' ∩ (↑Λ ∩ S) := by rw [Set.inter_assoc]
      _ = ↑Λ' ∩ ↑u := by rw [hSeq]
      _ = ↑(Λ' ∩ u) := by rw [Finset.coe_inter]
      _ = ↑T := by rw [huT]
  · intro hsh t ht
    obtain ⟨S, hS, hSeq⟩ := hsh t ht
    obtain ⟨U, hUΛ, hUeq⟩ :=
      exists_finset_coe_of_subset_coe
        (Set.inter_subset_left : (↑Λ : Set Ω) ∩ S ⊆ ↑Λ)
    have hcoeq : (↑(Λ' ∩ U) : Set Ω) = ↑t := by
      rw [Finset.coe_inter, hUeq]
      calc (↑Λ' : Set Ω) ∩ (↑Λ ∩ S)
          = (↑Λ' ∩ ↑Λ) ∩ S := by rw [← Set.inter_assoc]
        _ = ↑Λ' ∩ S := by rw [Set.inter_eq_self_of_subset_left hcoe]
        _ = ↑t := hSeq
    exact ⟨U, mem_traceFamily.mpr ⟨hUΛ, S, hS, hUeq.symm⟩,
      Finset.coe_injective hcoeq⟩

open Classical in
/-- **Pajor's lemma** (HDP §8.3.2, Lemma 8.3.7): the trace family has at most
as many members as there are subsets of `Λ` shattered by `C`. Via
`Finset.card_le_card_shatterer` and the `shatters_traceFamily_iff` bridge. -/
theorem pajor [DecidableEq Ω] (C : Set (Set Ω)) (Λ : Finset Ω) :
    (traceFamily C Λ).card ≤ (Λ.powerset.filter fun T => Shatters C T).card := by
  refine (Finset.card_le_card_shatterer (traceFamily C Λ)).trans ?_
  refine Finset.card_le_card ?_
  intro s hs
  rw [Finset.mem_shatterer] at hs
  obtain ⟨t, ht, hst⟩ := hs.exists_superset
  have htΛ : t ⊆ Λ := (mem_traceFamily.mp ht).1
  have hsΛ : s ⊆ Λ := hst.trans htΛ
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hsΛ, (shatters_traceFamily_iff hsΛ).mp hs⟩

/-- **Sauer–Shelah, binomial form** (HDP §8.3.3, Lemma 8.3.9, first
inequality): `|C|_Λ| ≤ ∑_{k ≤ d} C(|Λ|, k)` when `vc(C) ≤ d`. Pajor + (every
shattered set has card ≤ d) + `Finset.card_powersetCard`. -/
theorem card_traceFamily_le_sum_choose {C : Set (Set Ω)} {d : ℕ}
    -- USER-INPUT: VC dimension bound; HDP §8.3.3, Lemma 8.3.9.
    (hd : vcDim C ≤ (d : ℕ∞)) (Λ : Finset Ω) :
    (traceFamily C Λ).card ≤ ∑ k ∈ Finset.Iic d, Λ.card.choose k := by
  classical
  refine (pajor C Λ).trans ?_
  have hsub : (Λ.powerset.filter fun T => Shatters C T)
      ⊆ (Finset.Iic d).biUnion (fun k => Λ.powersetCard k) := by
    intro T hT
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    obtain ⟨hTΛ, hShT⟩ := hT
    have hcard : (T.card : ℕ∞) ≤ (d : ℕ∞) := hShT.card_le_vcDim.trans hd
    have hcard' : T.card ≤ d := by exact_mod_cast hcard
    rw [Finset.mem_biUnion]
    exact ⟨T.card, Finset.mem_Iic.mpr hcard',
      Finset.mem_powersetCard.mpr ⟨hTΛ, rfl⟩⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine Finset.card_biUnion_le.trans ?_
  refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
  rw [Finset.card_powersetCard]

/-- **Sauer–Shelah, closed form** (HDP §8.3.3, Lemma 8.3.9, second
inequality): `|C|_Λ| ≤ (e·n/d)^d` for `|Λ| ≤ n`, via
`sum_choose_le_exp_mul_pow` and monotonicity of `Nat.choose` in `n`. -/
theorem card_traceFamily_le_pow {C : Set (Set Ω)} {d n : ℕ}
    -- USER-INPUT: VC dimension bound; HDP §8.3.3, Lemma 8.3.9.
    (hd : vcDim C ≤ (d : ℕ∞))
    -- USER-INPUT: 1 ≤ d (nondegenerate dimension); HDP Exercise 0.6 regime.
    (hd1 : 1 ≤ d) {Λ : Finset Ω}
    -- USER-INPUT: sample-size bound |Λ| ≤ n; HDP §8.3.3, Lemma 8.3.9.
    (hΛ : Λ.card ≤ n)
    -- USER-INPUT: d ≤ n (the closed form's regime); HDP Exercise 0.6.
    (hdn : d ≤ n) :
    ((traceFamily C Λ).card : ℝ) ≤ (Real.exp 1 * n / d) ^ d := by
  have h1 : (traceFamily C Λ).card ≤ ∑ k ∈ Finset.Iic d, Λ.card.choose k :=
    card_traceFamily_le_sum_choose hd Λ
  have h2 : (∑ k ∈ Finset.Iic d, Λ.card.choose k)
      ≤ ∑ k ∈ Finset.Iic d, n.choose k :=
    Finset.sum_le_sum fun k _ => Nat.choose_le_choose k hΛ
  have h3 : ((traceFamily C Λ).card : ℝ) ≤ ∑ k ∈ Finset.Iic d, (n.choose k : ℝ) := by
    have hnat : (traceFamily C Λ).card ≤ ∑ k ∈ Finset.Iic d, n.choose k := h1.trans h2
    calc ((traceFamily C Λ).card : ℝ)
        ≤ ((∑ k ∈ Finset.Iic d, n.choose k : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = ∑ k ∈ Finset.Iic d, (n.choose k : ℝ) := by push_cast; rfl
  exact h3.trans (sum_choose_le_exp_mul_pow hd1 hdn)

/-- Growth-function upper bound (HDP §8.3.4, Eq. (8.30), right inequality,
`ℕ∞` form): `Π_C(n) ≤ ∑_{k ≤ d} C(n, k)` when `vc(C) ≤ d`. -/
theorem growthFunction_le_sum_choose {C : Set (Set Ω)} {d n : ℕ}
    -- USER-INPUT: VC dimension bound; HDP §8.3.4, Eq. (8.30).
    (hd : vcDim C ≤ (d : ℕ∞)) :
    growthFunction C n ≤ ((∑ k ∈ Finset.Iic d, n.choose k : ℕ) : ℕ∞) := by
  refine iSup₂_le fun Λ hΛ => ?_
  have hc := card_traceFamily_le_sum_choose hd Λ
  rw [hΛ] at hc
  exact_mod_cast hc

/-- Attainment of the `ℕ∞`-valued `vcDim` supremum at a finite value
(LEAN-ONLY: `iSup` attainment in `ℕ∞`, no book content). -/
theorem exists_shatters_card_eq {C : Set (Set Ω)} {d : ℕ}
    -- LEAN-ONLY: a nonempty class shatters ∅, so the iSup ranges over a
    -- nonempty family; no scope change.
    (hC : C.Nonempty)
    -- USER-INPUT: exact finite VC dimension; HDP §8.3.4, Eq. (8.30).
    (hd : vcDim C = (d : ℕ∞)) :
    ∃ Λ : Finset Ω, Shatters C Λ ∧ Λ.card = d := by
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · exact ⟨∅, shatters_empty_iff.mpr hC, by simp [hd0]⟩
  · by_contra hcon
    push Not at hcon
    have hub : vcDim C ≤ ((d - 1 : ℕ) : ℕ∞) := by
      rw [vcDim_le_iff]
      intro Λ hΛ
      have hle : (Λ.card : ℕ∞) ≤ (d : ℕ∞) := hd ▸ hΛ.card_le_vcDim
      have hle' : Λ.card ≤ d := by exact_mod_cast hle
      have hne : Λ.card ≠ d := hcon Λ hΛ
      have hdec : Λ.card ≤ d - 1 := by omega
      exact_mod_cast hdec
    rw [hd] at hub
    have hnat : d ≤ d - 1 := by exact_mod_cast hub
    omega

/-- Growth-function lower bound (HDP §8.3.4, Eq. (8.30), left inequality):
`2^d ≤ Π_C(n)` for `n ≥ d = vc(C)`. -/
theorem two_pow_le_growthFunction [Infinite Ω] {C : Set (Set Ω)} {d n : ℕ}
    -- LEAN-ONLY: nonempty class so a shattered d-set exists; no scope change.
    (hC : C.Nonempty)
    -- USER-INPUT: exact finite VC dimension; HDP §8.3.4, Eq. (8.30).
    (hd : vcDim C = (d : ℕ∞))
    -- USER-INPUT: n ≥ d so a shattered d-set extends to an n-point set;
    -- HDP §8.3.4, Eq. (8.30). ([Infinite Ω] is LEAN-ONLY: an n-point
    -- superset must exist inside Ω.)
    (hn : d ≤ n) :
    (2 ^ d : ℕ∞) ≤ growthFunction C n := by
  classical
  -- a shattered `d`-set exists at the exact VC dimension
  obtain ⟨Λ₀, hΛ₀sh, hΛ₀card⟩ := exists_shatters_card_eq hC hd
  -- extend it to an `n`-point set (possible since `Ω` is infinite and `d ≤ n`)
  obtain ⟨Λ, hsub, hΛcard⟩ :=
    Infinite.exists_superset_card_eq Λ₀ n (by rw [hΛ₀card]; exact hn)
  -- the trace family shatters `Λ₀` (Mathlib's `Finset.Shatters` via the bridge)
  have hshtrace : (traceFamily C Λ).Shatters Λ₀ :=
    (shatters_traceFamily_iff hsub).mpr hΛ₀sh
  -- so its `Λ₀ ∩ ·` image realizes all `2^d` subsets of `Λ₀`
  have himg : (traceFamily C Λ).image (fun t => Λ₀ ∩ t) = Λ₀.powerset :=
    shatters_iff.mp hshtrace
  have hcard : 2 ^ d ≤ (traceFamily C Λ).card := by
    calc 2 ^ d = 2 ^ Λ₀.card := by rw [hΛ₀card]
      _ = Λ₀.powerset.card := (Finset.card_powerset Λ₀).symm
      _ = ((traceFamily C Λ).image (fun t => Λ₀ ∩ t)).card := by rw [himg]
      _ ≤ (traceFamily C Λ).card := Finset.card_image_le
  have hcast : (2 ^ d : ℕ∞) ≤ ((traceFamily C Λ).card : ℕ∞) := by exact_mod_cast hcard
  exact hcast.trans (le_iSup₂ (f := fun (Λ : Finset Ω) (_ : Λ.card = n) =>
    ((traceFamily C Λ).card : ℕ∞)) Λ hΛcard)

end StatLean.ConcentrationInequalities

end

section
/- Source module StatLean.StatisticalLearning.VC.Bridge -/

/-!
# Boolean classifiers ↔ set classes: the VC dictionary

The bridge between this area's learning-theoretic data model (predictors
`h : X → Bool`, 0–1 loss on pairs `X × Bool`, `risk`/`empRisk`) and the
set-class VC machinery of `ConcentrationInequalities/VC/` (`Shatters`,
`vcDim`, `traceFamily`, `empFrac` on `Set X`): the positive-set encoding of a
predictor class, the pair-space error set of a predictor, the risk/empirical
risk dictionaries, and the Sauer–Shelah trace count for the evaluated loss
family `{(𝟙[h(xᵢ)≠yᵢ])ᵢ : h ∈ 𝓗}` (SSBD §28.1 step 1: the loss vectors are
an XOR-mask of the trace vectors, so their number is bounded by the growth
function).

**Reference.** SSBD Definitions 6.2/6.3/6.5/6.9, Lemma 6.10, and §28.1
step 1.

**Formalization notes.** VC hypotheses downstream are phrased as
`vcDim (setClassOf 𝓗) ≤ d` — no new Boolean `vcDim` is introduced. The trace
bound deliberately avoids `growthFunction` (whose `ℕ∞` sup is junk `0` when
`X` has fewer than `n` points) and goes through `traceFamily` on the sample's
instance `Finset` directly, then Sauer–Shelah
(`StatLean/ConcentrationInequalities/VC/SauerShelah.lean`).
-/

open MeasureTheory StatLean.ConcentrationInequalities
open scoped ENNReal BigOperators

namespace StatLean.StatisticalLearning

variable {X : Type*} {n : ℕ}

/-- The positive-set encoding of a Boolean predictor class (SSBD's
identification of `h : X → {0,1}` with `{x | h(x) = 1}`). -/
def setClassOf (𝓗 : Set (X → Bool)) : Set (Set X) :=
  (fun h => {x | h x = true}) '' 𝓗

/-- The pair-space error set of a predictor: `{(x,y) | h(x) ≠ y}` — the 0–1
loss of `h` is its indicator (SSBD Eq. (3.1)). -/
def errSet (h : X → Bool) : Set (X × Bool) :=
  {p | h p.1 ≠ p.2}

/-- Risk dictionary: the 0–1 risk is the mass of the error set
(SSBD Eq. (3.1) vs Eq. (3.3), "the definitions coincide"). -/
theorem risk_zeroOneLoss_eq [MeasurableSpace X] (D : Measure (X × Bool))
    [IsProbabilityMeasure D] (h : X → Bool)
    -- USER-INPUT: measurable error set; SSBD Remark 3.1 (0–1-loss form)
    (hmeas : MeasurableSet (errSet h)) :
    risk D zeroOneLoss h = D.real (errSet h) := by
  have hfun : (fun p : X × Bool => zeroOneLoss h p) = (errSet h).indicator 1 := by
    funext p
    by_cases hp : h p.1 = p.2
    · have : p ∉ errSet h := by simpa [errSet] using hp
      simp [zeroOneLoss, hp, this]
    · have : p ∈ errSet h := by simpa [errSet] using hp
      simp [zeroOneLoss, hp, this]
  rw [risk, hfun, integral_indicator_one hmeas]

/-- Empirical-risk dictionary: the empirical 0–1 risk is the empirical
fraction of the error set (SSBD Eq. (2.2) vs `empFrac`); pure algebra. -/
theorem empRisk_zeroOneLoss_eq (s : Sample (X × Bool) n) (h : X → Bool) :
    empRisk zeroOneLoss s h = empFrac s (errSet h) := by
  rw [empRisk, empFrac]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hp : h (s i).1 = (s i).2
  · have : s i ∉ errSet h := by simpa [errSet] using hp
    simp [zeroOneLoss, hp, this]
  · have : s i ∈ errSet h := by simpa [errSet] using hp
    simp [zeroOneLoss, hp, this]

/-- The evaluated 0–1 loss family is finite: loss vectors take values in
`{0,1}ⁿ` (LEAN-ONLY; feeds the `Finset`-typed Massart lemma). -/
theorem finite_evalFamily_zeroOneLoss (𝓗 : Set (X → Bool))
    (s : Sample (X × Bool) n) :
    (evalFamily zeroOneLoss 𝓗 s).Finite := by
  classical
  refine Set.Finite.subset
    (Set.finite_range (fun (b : Fin n → Bool) => fun i => if b i then (1 : ℝ) else 0)) ?_
  rintro v ⟨h, -, rfl⟩
  refine ⟨fun i => decide (h (s i).1 ≠ (s i).2), ?_⟩
  funext i
  by_cases hp : h (s i).1 = (s i).2 <;> simp [zeroOneLoss, hp]

/-- The instance points of a sample, and the identification of loss vectors
with traces on them (LEAN-ONLY packaging of SSBD §28.1 step 1: on the
instance set `Λ`, `h` is determined by `Λ ∩ {h = true}`, and the label mask
`y` is common to all `h`, so distinct loss vectors need distinct traces). -/
private theorem exists_traceFamily_card_bound (𝓗 : Set (X → Bool))
    (s : Sample (X × Bool) n) :
    ∃ Λ : Finset X, Λ.card ≤ n ∧
      (evalFamily zeroOneLoss 𝓗 s).ncard ≤
        (traceFamily (setClassOf 𝓗) Λ).card := by
  classical
  refine ⟨Finset.image (fun i => (s i).1) Finset.univ, ?_, ?_⟩
  · calc (Finset.image (fun i => (s i).1) Finset.univ).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  · set Λ : Finset X := Finset.image (fun i => (s i).1) Finset.univ with hΛdef
    set φ : Finset X → Fin n → ℝ :=
      fun T i => if ((s i).1 ∈ T ↔ (s i).2 = true) then 0 else 1 with hφdef
    have hsub : evalFamily zeroOneLoss 𝓗 s ⊆
        ↑((traceFamily (setClassOf 𝓗) Λ).image φ) := by
      rintro v ⟨h, hh, rfl⟩
      have hS : {x | h x = true} ∈ setClassOf 𝓗 := ⟨h, hh, rfl⟩
      obtain ⟨T, hTΛ, hTeq⟩ := exists_finset_coe_of_subset_coe
        (Set.inter_subset_left : (↑Λ : Set X) ∩ {x | h x = true} ⊆ ↑Λ)
      have hTmem : T ∈ traceFamily (setClassOf 𝓗) Λ :=
        mem_traceFamily.mpr ⟨hTΛ, _, hS, hTeq.symm⟩
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨T, hTmem, ?_⟩)
      funext i
      have hxΛ : (s i).1 ∈ Λ :=
        Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      have hmemT : ((s i).1 ∈ T) ↔ (h (s i).1 = true) := by
        constructor
        · intro hx
          have hx' : (s i).1 ∈ (↑Λ : Set X) ∩ {x | h x = true} := by
            rw [← hTeq]; exact hx
          exact hx'.2
        · intro hx
          have hx' : (s i).1 ∈ (↑T : Set X) := by
            rw [hTeq]; exact ⟨hxΛ, hx⟩
          exact hx'
      simp only [hφdef]
      by_cases hp : h (s i).1 = (s i).2
      · rw [if_pos, zeroOneLoss, if_pos hp]
        rw [hmemT, hp]
      · rw [if_neg, zeroOneLoss, if_neg hp]
        rw [hmemT]
        intro hq
        exact hp (Bool.eq_iff_iff.mpr hq)
    calc (evalFamily zeroOneLoss 𝓗 s).ncard
        ≤ (↑((traceFamily (setClassOf 𝓗) Λ).image φ) : Set (Fin n → ℝ)).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ((traceFamily (setClassOf 𝓗) Λ).image φ).card := Set.ncard_coe_finset _
      _ ≤ (traceFamily (setClassOf 𝓗) Λ).card := Finset.card_image_le

/-- **Loss-pattern count via Sauer–Shelah** (SSBD §28.1 step 1): if
`vcDim (setClassOf 𝓗) ≤ d`, the number of distinct loss vectors
`{(𝟙[h(xᵢ)≠yᵢ])ᵢ : h ∈ 𝓗}` on any `n`-sample is at most
`∑_{j=0}^d C(n,j)` — the XOR mask `y` identifies loss vectors with trace
vectors, and the trace count is Sauer–Shelah's. -/
theorem ncard_evalFamily_zeroOneLoss_le (𝓗 : Set (X → Bool)) {d : ℕ}
    (s : Sample (X × Bool) n)
    -- USER-INPUT: VC dimension bound; SSBD Lemma 6.10
    (hd : vcDim (setClassOf 𝓗) ≤ (d : ℕ∞)) :
    (evalFamily zeroOneLoss 𝓗 s).ncard ≤
      ∑ j ∈ Finset.range (d + 1), n.choose j := by
  obtain ⟨Λ, hΛn, hle⟩ := exists_traceFamily_card_bound 𝓗 s
  calc (evalFamily zeroOneLoss 𝓗 s).ncard
      ≤ (traceFamily (setClassOf 𝓗) Λ).card := hle
    _ ≤ ∑ k ∈ Finset.Iic d, Λ.card.choose k :=
        card_traceFamily_le_sum_choose hd Λ
    _ ≤ ∑ k ∈ Finset.Iic d, n.choose k :=
        Finset.sum_le_sum fun k _ => Nat.choose_le_choose k hΛn
    _ = ∑ j ∈ Finset.range (d + 1), n.choose j := by
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k
        simp

/-- **Polynomial loss-pattern count** (SSBD Lemma 6.10 second half /
Lemma A.5): for `1 ≤ d` and `d + 1 < n`, the loss-pattern count is at most
`(en/d)^d`. -/
theorem ncard_evalFamily_zeroOneLoss_le_pow (𝓗 : Set (X → Bool)) {d : ℕ}
    (s : Sample (X × Bool) n)
    (hd : vcDim (setClassOf 𝓗) ≤ (d : ℕ∞))
    -- USER-INPUT: `1 ≤ d`; SSBD Lemma 6.10 (nondegenerate class)
    (hd1 : 1 ≤ d)
    -- USER-INPUT: `d + 1 < n`; SSBD Lemma 6.10 (`m > d + 1`)
    (hn : d + 1 < n) :
    ((evalFamily zeroOneLoss 𝓗 s).ncard : ℝ) ≤
      (Real.exp 1 * n / d) ^ d := by
  obtain ⟨Λ, hΛn, hle⟩ := exists_traceFamily_card_bound 𝓗 s
  have hcast : ((evalFamily zeroOneLoss 𝓗 s).ncard : ℝ) ≤
      ((traceFamily (setClassOf 𝓗) Λ).card : ℝ) := by exact_mod_cast hle
  exact hcast.trans (card_traceFamily_le_pow hd hd1 hΛn (by omega))

end StatLean.StatisticalLearning

end

section
/- Source module StatLean.StatisticalLearning.Rademacher.Structural -/

/-!
# Structural properties of Rademacher complexity, and Massart's lemma

Scaling/translation invariance (SSBD Lemma 26.6), the sub-Gaussian sign-MGF
bound `(e^a + e^{−a})/2 ≤ e^{a²/2}` (SSBD Lemma A.6), and **Massart's lemma**
(SSBD Lemma 26.8): for a finite `A = {a₁,…,a_N} ⊆ ℝⁿ` with mean `ā`,
`R(A) ≤ max_{a∈A} ‖a − ā‖₂ · √(2 log N)/n`, plus the center-form consumer
shape `R(A) ≤ r √(2 log |A|)/n` when every `a ∈ A` lies in the `ℓ₂`-ball of
radius `r` around a fixed center.

**Reference.** SSBD §26.1 (Lemmas 26.6, 26.8), Appendix A (Lemma A.6).

**Formalization notes.** Everything here is finite real analysis — the sign
average is a finite sum, so Massart's proof is the book's verbatim:
log-sum-exp + Jensen + Lemma A.6 termwise + the optimization
`λ⋆ = √(2 log N / max ‖a‖²)`, with the WLOG-centering step made explicit via
`radComplexity_translate`. The Euclidean norm on `Fin n → ℝ` is spelled
`√(∑ᵢ (aᵢ − cᵢ)²)` (the ambient `pi` norm is the sup norm — deliberately
avoided). Classes are `Finset (Fin n → ℝ)` so `N = A.card`.
-/

open scoped BigOperators

namespace StatLean.StatisticalLearning

variable {n : ℕ}

/-! ### The sign-average toolkit

`signAvg` is a finite average over the `2ⁿ` sign patterns, so all of its
algebra is `Finset.sum` bookkeeping. The one nontrivial ingredient is the
global sign flip `σ ↦ −σ`, an involution of the index set, which kills the
average of every odd function — in particular of `ε ↦ ⟨ε, a₀⟩`.
-/

/-- The global sign flip as an involutive equivalence of sign patterns. -/
private def flipSigns (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun σ i := !σ i
  invFun σ i := !σ i
  left_inv σ := by funext i; simp
  right_inv σ := by funext i; simp

private lemma signOf_flipSigns (σ : Fin n → Bool) :
    signOf (flipSigns n σ) = -signOf σ := by
  funext i
  simp only [signOf, flipSigns, Equiv.coe_fn_mk, Pi.neg_apply]
  by_cases h : σ i = true <;> simp [h]

/-- Averaging over the sign patterns is invariant under the global flip. -/
private lemma signAvg_comp_neg (n : ℕ) (g : (Fin n → ℝ) → ℝ) :
    signAvg n (fun ε => g (-ε)) = signAvg n g := by
  unfold signAvg
  congr 1
  refine Fintype.sum_equiv (flipSigns n) _ _ fun σ => ?_
  rw [signOf_flipSigns]

/-- Composition form of `signAvg_comp_neg` (avoids a `rw` on a beta-redex). -/
private lemma signAvg_comp_neg' (n : ℕ) (F G : (Fin n → ℝ) → ℝ)
    (h : ∀ ε, F ε = G (-ε)) : signAvg n F = signAvg n G := by
  rw [show F = fun ε => G (-ε) from funext h]
  exact signAvg_comp_neg n G

private lemma signAvg_add (n : ℕ) (f g : (Fin n → ℝ) → ℝ) :
    signAvg n (fun ε => f ε + g ε) = signAvg n f + signAvg n g := by
  unfold signAvg
  rw [Finset.sum_add_distrib]
  ring

private lemma signAvg_const_mul (n : ℕ) (c : ℝ) (g : (Fin n → ℝ) → ℝ) :
    signAvg n (fun ε => c * g ε) = c * signAvg n g := by
  unfold signAvg
  rw [← Finset.mul_sum]
  ring

private lemma signAvg_mono (n : ℕ) {f g : (Fin n → ℝ) → ℝ} (h : ∀ ε, f ε ≤ g ε) :
    signAvg n f ≤ signAvg n g := by
  unfold signAvg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => h _) (by positivity)

private lemma signAvg_sum {ι : Type*} (n : ℕ) (s : Finset ι)
    (g : ι → (Fin n → ℝ) → ℝ) :
    signAvg n (fun ε => ∑ a ∈ s, g a ε) = ∑ a ∈ s, signAvg n (g a) := by
  simp only [signAvg, ← Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

/-- The sign average of an odd function vanishes. -/
private lemma signAvg_odd (n : ℕ) {g : (Fin n → ℝ) → ℝ}
    (h : ∀ ε, g (-ε) = -g ε) : signAvg n g = 0 := by
  have h1 : signAvg n (fun ε => g (-ε)) = signAvg n g := signAvg_comp_neg n g
  have h2 : signAvg n (fun ε => g (-ε)) = signAvg n (fun ε => (-1 : ℝ) * g ε) := by
    congr 1
    funext ε
    rw [h ε]
    ring
  rw [h2, signAvg_const_mul] at h1
  linarith

/-- `E_σ ⟨σ, a₀⟩ = 0` — the finite-average reading of `E σᵢ = 0`. -/
private lemma signAvg_inner_eq_zero (n : ℕ) (a₀ : Fin n → ℝ) :
    signAvg n (fun ε => ∑ i, ε i * a₀ i) = 0 := by
  refine signAvg_odd n fun ε => ?_
  simp [Finset.sum_neg_distrib]

private lemma image_inner_neg (A : Set (Fin n → ℝ)) (ε : Fin n → ℝ) :
    (fun a => ∑ i, ε i * a i) '' ((fun a => -a) '' A)
      = (fun a => ∑ i, (-ε) i * a i) '' A := by
  rw [Set.image_image]
  congr 1
  funext a
  simp

/-- The negation-invariance content, proved ahead of `radComplexity_smul_le`
(which consumes it for negative scalars). -/
private lemma radComplexity_neg_aux (A : Set (Fin n → ℝ)) :
    radComplexity ((fun a => -a) '' A) = radComplexity A := by
  unfold radComplexity
  congr 1
  refine signAvg_comp_neg' n _ _ fun ε => ?_
  rw [image_inner_neg]

/-- The sup image of a finite class is a finite set, hence bounded above. -/
private lemma bddAbove_coe_finset (B : Finset (Fin n → ℝ)) (ε : Fin n → ℝ) :
    BddAbove ((fun a => ∑ i, ε i * a i) '' (↑B : Set (Fin n → ℝ))) :=
  (B.finite_toSet.image _).bddAbove

/-- On a finite class the `sSup` of the image is the attained `Finset.sup'`. -/
private lemma sSup_coe_finset_image (B : Finset (Fin n → ℝ)) (hne : B.Nonempty)
    (f : (Fin n → ℝ) → ℝ) : sSup (f '' (↑B : Set (Fin n → ℝ))) = B.sup' hne f :=
  (Finset.sup'_eq_csSup_image B hne f).symm

/-! ### Structural lemmas -/

/-- **Translation invariance** (SSBD Lemma 26.6, translation part):
`R(A + a₀) = R(A)` — the shift is killed by `E σᵢ = 0`. -/
theorem radComplexity_translate (A : Set (Fin n → ℝ)) (a₀ : Fin n → ℝ)
    -- LEAN-ONLY: nonempty class (both sides junk-`0` otherwise)
    (hne : A.Nonempty)
    -- LEAN-ONLY: bounded sups on the untranslated class (junk-safety; a
    -- `Finset` image satisfies it)
    (hbdd : ∀ ε : Fin n → ℝ, BddAbove ((fun a => ∑ i, ε i * a i) '' A)) :
    radComplexity ((fun a => a + a₀) '' A) = radComplexity A := by
  unfold radComplexity
  congr 1
  have key : (fun ε : Fin n → ℝ =>
        sSup ((fun a => ∑ i, ε i * a i) '' ((fun a => a + a₀) '' A)))
      = fun ε : Fin n → ℝ =>
        sSup ((fun a => ∑ i, ε i * a i) '' A) + ∑ i, ε i * a₀ i := by
    funext ε
    have himg : (fun a => ∑ i, ε i * a i) '' ((fun a : Fin n → ℝ => a + a₀) '' A)
        = (fun t : ℝ => t + ∑ i, ε i * a₀ i) ''
            ((fun a => ∑ i, ε i * a i) '' A) := by
      rw [Set.image_image, Set.image_image]
      congr 1
      funext a
      simp [mul_add, Finset.sum_add_distrib]
    rw [himg]
    have := (OrderIso.addRight (∑ i, ε i * a₀ i)).map_csSup'
      (hne.image (fun a => ∑ i, ε i * a i)) (hbdd ε)
    simpa using this.symm
  rw [key, signAvg_add, signAvg_inner_eq_zero, add_zero]

/-- Scaling by a nonnegative factor, the auxiliary half of
`radComplexity_smul_le`. -/
private lemma radComplexity_smul_le_of_nonneg (A : Set (Fin n → ℝ)) {c : ℝ}
    (hc : 0 ≤ c) (hne : A.Nonempty)
    (hbdd : ∀ ε : Fin n → ℝ, BddAbove ((fun a => ∑ i, ε i * a i) '' A)) :
    radComplexity ((fun a => c • a) '' A) ≤ c * radComplexity A := by
  have hstep : ∀ ε : Fin n → ℝ,
      sSup ((fun a => ∑ i, ε i * a i) '' ((fun a => c • a) '' A))
        ≤ c * sSup ((fun a => ∑ i, ε i * a i) '' A) := by
    intro ε
    have himg : (fun a => ∑ i, ε i * a i) '' ((fun a : Fin n → ℝ => c • a) '' A)
        = (fun t : ℝ => c * t) '' ((fun a => ∑ i, ε i * a i) '' A) := by
      rw [Set.image_image, Set.image_image]
      congr 1
      funext a
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul]; ring
    rw [himg]
    refine csSup_le ((hne.image _).image _) ?_
    rintro x ⟨t, ht, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_csSup (hbdd ε) ht) hc
  unfold radComplexity
  have h1 : signAvg n
        (fun ε => sSup ((fun a => ∑ i, ε i * a i) '' ((fun a => c • a) '' A)))
      ≤ c * signAvg n (fun ε => sSup ((fun a => ∑ i, ε i * a i) '' A)) := by
    rw [← signAvg_const_mul]
    exact signAvg_mono n hstep
  calc (n : ℝ)⁻¹ * signAvg n
        (fun ε => sSup ((fun a => ∑ i, ε i * a i) '' ((fun a => c • a) '' A)))
      ≤ (n : ℝ)⁻¹ *
          (c * signAvg n (fun ε => sSup ((fun a => ∑ i, ε i * a i) '' A))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = c * ((n : ℝ)⁻¹ *
          signAvg n (fun ε => sSup ((fun a => ∑ i, ε i * a i) '' A))) := by ring

/-- **Scaling** (SSBD Lemma 26.6, scaling part): `R(c • A) ≤ |c| R(A)`. -/
theorem radComplexity_smul_le (A : Set (Fin n → ℝ)) (c : ℝ)
    -- LEAN-ONLY: nonempty class (both sides junk-`0` otherwise)
    (hne : A.Nonempty)
    -- LEAN-ONLY: bounded sups (junk-safety)
    (hbdd : ∀ ε : Fin n → ℝ, BddAbove ((fun a => ∑ i, ε i * a i) '' A)) :
    radComplexity ((fun a => c • a) '' A) ≤ |c| * radComplexity A := by
  rcases le_or_gt 0 c with hc | hc
  · rw [abs_of_nonneg hc]
    exact radComplexity_smul_le_of_nonneg A hc hne hbdd
  · have hA' : ((fun a : Fin n → ℝ => c • a) '' A)
        = (fun a : Fin n → ℝ => |c| • a) '' ((fun a => -a) '' A) := by
      rw [Set.image_image]
      congr 1
      funext a
      funext i
      simp [abs_of_neg hc]
    rw [hA']
    have hne' : ((fun a : Fin n → ℝ => -a) '' A).Nonempty := hne.image _
    have hbdd' : ∀ ε : Fin n → ℝ,
        BddAbove ((fun a => ∑ i, ε i * a i) '' ((fun a : Fin n → ℝ => -a) '' A)) := by
      intro ε
      rw [image_inner_neg]
      exact hbdd (-ε)
    calc radComplexity ((fun a : Fin n → ℝ => |c| • a) '' ((fun a => -a) '' A))
        ≤ |c| * radComplexity ((fun a : Fin n → ℝ => -a) '' A) :=
          radComplexity_smul_le_of_nonneg _ (abs_nonneg c) hne' hbdd'
      _ = |c| * radComplexity A := by rw [radComplexity_neg_aux]

/-- **Negation invariance** (SSBD §26.1, the `σ ≍ −σ` symmetry):
`R(−A) = R(A)` — negating every vector is absorbed by the sign average. Used
for the two-sided (±family) union step of SSBD §28.1. -/
theorem radComplexity_neg (A : Set (Fin n → ℝ)) :
    radComplexity ((fun a => -a) '' A) = radComplexity A :=
  radComplexity_neg_aux A

/-- **SSBD Lemma A.6**: `(e^a + e^{−a})/2 ≤ e^{a²/2}` — the MGF of a
Rademacher sign is sub-Gaussian with variance proxy `1`. -/
theorem add_exp_neg_div_two_le_exp_sq (a : ℝ) :
    (Real.exp a + Real.exp (-a)) / 2 ≤ Real.exp (a ^ 2 / 2) := by
  have h := Real.cosh_le_exp_half_sq a
  rwa [Real.cosh_eq] at h

/-! ### Massart's lemma

The proof is the book's: exponentiate, use Jensen for the sign average,
bound the sup of exponentials by their sum, factor the resulting product over
coordinates, apply Lemma A.6 termwise, and optimize in `λ`.
-/

/-- The one-vector sign MGF: `E_σ e^{λ⟨σ,b⟩} ≤ e^{λ²r²/2}` whenever
`‖b‖₂ ≤ r` (SSBD Lemma 26.8's inner step, from Lemma A.6). -/
private lemma signAvg_exp_inner_le (n : ℕ) (lam : ℝ) (b : Fin n → ℝ) {r : ℝ}
    (hsq : ∑ i, b i ^ 2 ≤ r ^ 2) :
    signAvg n (fun ε => Real.exp (lam * ∑ i, ε i * b i))
      ≤ Real.exp (lam ^ 2 * r ^ 2 / 2) := by
  set g : Fin n → Bool → ℝ :=
    fun i x => Real.exp (lam * ((if x then (1 : ℝ) else -1) * b i)) with hg
  have hprod : ∀ σ : Fin n → Bool,
      Real.exp (lam * ∑ i, signOf σ i * b i) = ∏ i, g i (σ i) := by
    intro σ
    rw [Finset.mul_sum, Real.exp_sum]
    rfl
  have hswap : ∑ σ : Fin n → Bool, ∏ i, g i (σ i)
      = ∏ i, ∑ x : Bool, g i x := by
    rw [← Finset.sum_prod_piFinset, Fintype.piFinset_univ]
  have hfac : ∀ i : Fin n, ∑ x : Bool, g i x
      ≤ 2 * Real.exp ((lam * b i) ^ 2 / 2) := by
    intro i
    have ht : g i true = Real.exp (lam * b i) := by simp [hg]
    have hf : g i false = Real.exp (-(lam * b i)) := by
      have hif : ((if (false : Bool) = true then (1 : ℝ) else -1)) = -1 := by
        norm_num
      simp only [hg, hif]
      congr 1
      ring
    have h2 : ∑ x : Bool, g i x = Real.exp (lam * b i) + Real.exp (-(lam * b i)) := by
      rw [Fintype.sum_bool, ht, hf]
    rw [h2]
    have := add_exp_neg_div_two_le_exp_sq (lam * b i)
    linarith
  have hnn : ∀ i : Fin n, (0 : ℝ) ≤ ∑ x : Bool, g i x := fun i =>
    Finset.sum_nonneg fun x _ => (Real.exp_pos _).le
  have hbound : ∏ i, ∑ x : Bool, g i x
      ≤ 2 ^ n * Real.exp (lam ^ 2 * r ^ 2 / 2) := by
    calc ∏ i, ∑ x : Bool, g i x
        ≤ ∏ i : Fin n, (2 * Real.exp ((lam * b i) ^ 2 / 2)) :=
          Finset.prod_le_prod (fun i _ => hnn i) (fun i _ => hfac i)
      _ = 2 ^ n * Real.exp (∑ i, (lam * b i) ^ 2 / 2) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum]
          simp
      _ ≤ 2 ^ n * Real.exp (lam ^ 2 * r ^ 2 / 2) := by
          have hs : ∑ i, (lam * b i) ^ 2 / 2 ≤ lam ^ 2 * r ^ 2 / 2 := by
            have hrw : ∑ i, (lam * b i) ^ 2 / 2 = lam ^ 2 / 2 * ∑ i, b i ^ 2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring
            rw [hrw]
            have hl : (0 : ℝ) ≤ lam ^ 2 / 2 := by positivity
            nlinarith [hsq]
          have := Real.exp_le_exp.mpr hs
          have h2n : (0 : ℝ) ≤ 2 ^ n := by positivity
          nlinarith
  unfold signAvg
  have hsum : ∑ σ : Fin n → Bool, Real.exp (lam * ∑ i, signOf σ i * b i)
      ≤ 2 ^ n * Real.exp (lam ^ 2 * r ^ 2 / 2) := by
    calc ∑ σ : Fin n → Bool, Real.exp (lam * ∑ i, signOf σ i * b i)
        = ∑ σ : Fin n → Bool, ∏ i, g i (σ i) :=
          Finset.sum_congr rfl fun σ _ => hprod σ
      _ = ∏ i, ∑ x : Bool, g i x := hswap
      _ ≤ 2 ^ n * Real.exp (lam ^ 2 * r ^ 2 / 2) := hbound
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  rw [inv_mul_le_iff₀ hpos]
  linarith

/-- Massart's lemma for a class centered at the origin — the form the
optimization in `λ` is carried out in. -/
private lemma massart_core (B : Finset (Fin n → ℝ)) (hne : B.Nonempty) {r : ℝ}
    (hr : ∀ b ∈ B, Real.sqrt (∑ i, b i ^ 2) ≤ r) :
    radComplexity (↑B : Set (Fin n → ℝ)) ≤
      r * Real.sqrt (2 * Real.log B.card) / n := by
  obtain ⟨b₁, hb₁⟩ := hne
  have hr0 : 0 ≤ r := le_trans (Real.sqrt_nonneg _) (hr b₁ hb₁)
  set S : (Fin n → ℝ) → ℝ :=
    fun ε => B.sup' ⟨b₁, hb₁⟩ (fun b => ∑ i, ε i * b i) with hSdef
  have hrad : radComplexity (↑B : Set (Fin n → ℝ)) = (n : ℝ)⁻¹ * signAvg n S := by
    unfold radComplexity
    congr 1
    congr 1
    funext ε
    exact sSup_coe_finset_image B ⟨b₁, hb₁⟩ _
  have key : signAvg n S ≤ r * Real.sqrt (2 * Real.log B.card) := by
    have hcard1 : 1 ≤ B.card := Finset.card_pos.mpr ⟨b₁, hb₁⟩
    rcases eq_or_lt_of_le hcard1 with hcard | hcard
    · -- a singleton class: the sign average of a linear functional vanishes
      have hc : B.card = 1 := hcard.symm
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc
      have hS1 : S = fun ε => ∑ i, ε i * b i := by
        funext ε
        simp [hSdef, hb]
      rw [hS1, signAvg_inner_eq_zero, hc]
      simp
    · -- `N ≥ 2`: log-sum-exp with the optimal `λ = √(2 log N)/r`
      have hN2 : 2 ≤ B.card := hcard
      have hNR : (2 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hN2
      set L : ℝ := Real.log B.card with hL
      have hLpos : 0 < L := Real.log_pos (by linarith)
      have hrpos : 0 < r := by
        rcases hr0.lt_or_eq with h | h
        · exact h
        · exfalso
          have hzero : ∀ b ∈ B, b = 0 := by
            intro b hb
            have h1 : Real.sqrt (∑ i, b i ^ 2) ≤ 0 := by rw [h]; exact hr b hb
            have h2 : Real.sqrt (∑ i, b i ^ 2) = 0 :=
              le_antisymm h1 (Real.sqrt_nonneg _)
            have h3 : ∑ i, b i ^ 2 = 0 := by
              have hnn : (0 : ℝ) ≤ ∑ i, b i ^ 2 :=
                Finset.sum_nonneg fun i _ => sq_nonneg _
              nlinarith [Real.sq_sqrt hnn]
            funext i
            have := (Finset.sum_eq_zero_iff_of_nonneg
              (fun i (_ : i ∈ Finset.univ) => sq_nonneg (b i))).mp h3 i
              (Finset.mem_univ i)
            simpa using pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
          have hsub : B ⊆ {0} := fun b hb => by simp [hzero b hb]
          have hle := Finset.card_le_card hsub
          simp at hle
          omega
      set lam : ℝ := Real.sqrt (2 * L) / r with hlam
      have hsqrtpos : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.mpr (by linarith)
      have hlampos : 0 < lam := div_pos hsqrtpos hrpos
      have hsqsq : Real.sqrt (2 * L) * Real.sqrt (2 * L) = 2 * L :=
        Real.mul_self_sqrt (by linarith)
      have hlam2 : lam ^ 2 * r ^ 2 / 2 = L := by
        rw [hlam]
        field_simp
        nlinarith [hsqsq]
      -- Jensen for the finite uniform average
      have hjensen : Real.exp (lam * signAvg n S)
          ≤ signAvg n (fun ε => Real.exp (lam * S ε)) := by
        have hw : ∑ _σ : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ = 1 := by
          simp [Finset.sum_const, Finset.card_univ]
        have hj := convexOn_exp.map_sum_le (t := (Finset.univ : Finset (Fin n → Bool)))
          (w := fun _ => ((2 : ℝ) ^ n)⁻¹)
          (p := fun σ => lam * S (signOf σ))
          (fun i _ => by positivity) hw (fun i _ => Set.mem_univ _)
        simp only [smul_eq_mul] at hj
        have hleft : ∑ σ : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ * (lam * S (signOf σ))
            = lam * signAvg n S := by
          unfold signAvg
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ _ => by ring
        have hright : ∑ σ : Fin n → Bool,
            ((2 : ℝ) ^ n)⁻¹ * Real.exp (lam * S (signOf σ))
            = signAvg n (fun ε => Real.exp (lam * S ε)) := by
          unfold signAvg
          rw [Finset.mul_sum]
        rw [hleft, hright] at hj
        exact hj
      -- the sup of exponentials is at most their sum
      have hsup : ∀ ε : Fin n → ℝ, Real.exp (lam * S ε)
          ≤ ∑ b ∈ B, Real.exp (lam * ∑ i, ε i * b i) := by
        intro ε
        obtain ⟨b₀, hb₀, hEq⟩ :=
          Finset.exists_mem_eq_sup' (⟨b₁, hb₁⟩ : B.Nonempty) (fun b => ∑ i, ε i * b i)
        have hSe : S ε = ∑ i, ε i * b₀ i := hEq
        rw [hSe]
        exact Finset.single_le_sum (f := fun b => Real.exp (lam * ∑ i, ε i * b i))
          (fun b _ => (Real.exp_pos _).le) hb₀
      have hsq : ∀ b ∈ B, ∑ i, b i ^ 2 ≤ r ^ 2 := by
        intro b hb
        have hnn : (0 : ℝ) ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        nlinarith [Real.sq_sqrt hnn, hr b hb, Real.sqrt_nonneg (∑ i, b i ^ 2)]
      have hchain : Real.exp (lam * signAvg n S)
          ≤ (B.card : ℝ) * Real.exp (lam ^ 2 * r ^ 2 / 2) := by
        calc Real.exp (lam * signAvg n S)
            ≤ signAvg n (fun ε => Real.exp (lam * S ε)) := hjensen
          _ ≤ signAvg n (fun ε => ∑ b ∈ B, Real.exp (lam * ∑ i, ε i * b i)) :=
              signAvg_mono n hsup
          _ = ∑ b ∈ B, signAvg n (fun ε => Real.exp (lam * ∑ i, ε i * b i)) :=
              signAvg_sum n B _
          _ ≤ ∑ _b ∈ B, Real.exp (lam ^ 2 * r ^ 2 / 2) :=
              Finset.sum_le_sum fun b hb => signAvg_exp_inner_le n lam b (hsq b hb)
          _ = (B.card : ℝ) * Real.exp (lam ^ 2 * r ^ 2 / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hlog : lam * signAvg n S ≤ L + lam ^ 2 * r ^ 2 / 2 := by
        have := Real.log_le_log (Real.exp_pos _) hchain
        rwa [Real.log_exp, Real.log_mul (by positivity) (Real.exp_ne_zero _),
          Real.log_exp] at this
      rw [hlam2] at hlog
      have hfin : signAvg n S ≤ 2 * L / lam := by
        rw [le_div_iff₀ hlampos]
        nlinarith [hlog]
      have heq : 2 * L / lam = r * Real.sqrt (2 * L) := by
        rw [hlam]
        field_simp
        nlinarith [hsqsq]
      rw [heq] at hfin
      exact hfin
  rw [hrad]
  calc (n : ℝ)⁻¹ * signAvg n S
      ≤ (n : ℝ)⁻¹ * (r * Real.sqrt (2 * Real.log B.card)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = r * Real.sqrt (2 * Real.log B.card) / n := by rw [div_eq_inv_mul]

/-- **Massart's lemma, center form** (SSBD Lemma 26.8 as consumed by §28.1):
if every `a ∈ A` lies in the Euclidean ball of radius `r` around a fixed
center `c`, then `R(A) ≤ r √(2 log |A|)/n`. -/
theorem radComplexity_le_of_dist_center_le (A : Finset (Fin n → ℝ))
    (c : Fin n → ℝ) {r : ℝ}
    -- USER-INPUT: nonempty finite class; SSBD Lemma 26.8
    (hne : A.Nonempty)
    -- USER-INPUT: Euclidean radius bound around the center; SSBD Lemma 26.8
    -- (with `c = ā` this is `max_{a} ‖a − ā‖ ≤ r`)
    (hr : ∀ a ∈ A, Real.sqrt (∑ i, (a i - c i) ^ 2) ≤ r) :
    radComplexity (↑A : Set (Fin n → ℝ)) ≤
      r * Real.sqrt (2 * Real.log A.card) / n := by
  classical
  -- center the class: `B = A − c`
  set B : Finset (Fin n → ℝ) := A.image (fun a => a - c) with hB
  have hinj : Function.Injective (fun a : Fin n → ℝ => a - c) := by
    intro x y hxy
    simpa using congrArg (fun z : Fin n → ℝ => z + c) hxy
  have hcard : B.card = A.card := Finset.card_image_of_injective A hinj
  have hneB : B.Nonempty := hne.image _
  have hrB : ∀ b ∈ B, Real.sqrt (∑ i, b i ^ 2) ≤ r := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    simpa using hr a ha
  have htr : radComplexity (↑A : Set (Fin n → ℝ))
      = radComplexity (↑B : Set (Fin n → ℝ)) := by
    have himg : (fun a : Fin n → ℝ => a + c) '' (↑B : Set (Fin n → ℝ))
        = (↑A : Set (Fin n → ℝ)) := by
      rw [hB, Finset.coe_image, Set.image_image]
      simp
    rw [← himg, radComplexity_translate _ c hneB (fun ε => bddAbove_coe_finset B ε)]
  rw [htr, ← hcard]
  exact massart_core B hneB hrB

/-- **Massart's lemma** (SSBD Lemma 26.8, book form): for finite
`A = {a₁,…,a_N}` with mean `ā = N⁻¹ ∑ a`,
`R(A) ≤ max_{a∈A} ‖a − ā‖₂ · √(2 log N)/n`. -/
theorem massart (A : Finset (Fin n → ℝ))
    -- USER-INPUT: nonempty finite class; SSBD Lemma 26.8
    (hne : A.Nonempty) :
    radComplexity (↑A : Set (Fin n → ℝ)) ≤
      (A.sup' hne fun a =>
          Real.sqrt (∑ i, (a i - (A.card : ℝ)⁻¹ * ∑ b ∈ A, b i) ^ 2)) *
        Real.sqrt (2 * Real.log A.card) / n := by
  refine radComplexity_le_of_dist_center_le A
    (fun i => (A.card : ℝ)⁻¹ * ∑ b ∈ A, b i) hne ?_
  intro a ha
  exact Finset.le_sup'
    (f := fun a : Fin n → ℝ =>
      Real.sqrt (∑ i, (a i - (A.card : ℝ)⁻¹ * ∑ b ∈ A, b i) ^ 2)) ha

end StatLean.StatisticalLearning

end

section
/- Source module StatLean.ConcentrationInequalities.Symmetrization.Rademacher -/

/-!
# The Rademacher law and the canonical sign vector

A *Rademacher (symmetric Bernoulli) random variable* $\varepsilon$ takes the
values $\pm 1$ with probability $\tfrac12$ each:
$$ \mathbb{P}(\varepsilon = 1) = \mathbb{P}(\varepsilon = -1) = \tfrac12. $$
This file defines its law `radLaw` $= \tfrac12\delta_{1} + \tfrac12\delta_{-1}$
on $\mathbb{R}$ and the canonical vector of $N$ independent Rademacher signs
`signVec N` $= \mathrm{radLaw}^{\otimes N}$ on $\mathrm{Fin}\,N \to \mathbb{R}$,
together with their integral / a.e. / pushforward API. Throughout the
symmetrization chapter, auxiliary sign randomness lives on this explicit
product space (as the second coordinate of `μ.prod (signVec N)`), never on the
abstract sample space.

**Reference.** Roman Vershynin, *High-Dimensional Probability*, 2nd ed.,
Cambridge University Press, §6.3 (symmetric Bernoulli signs
$\varepsilon_1,\dots,\varepsilon_N$, p. 179); the symmetric Bernoulli
distribution itself is §2.2.

**Proof formalization notes.** `radLaw` is a weighted sum of two Dirac
measures on `ℝ` (not `PMF.bernoulli` on `Bool`): integrals against it compute
*unconditionally* for every `f : ℝ → ℝ` (every `f` is a.e. equal to a two-value
simple function, hence integrable), via `integral_dirac` +
`integral_add_measure`. The property "takes values ±1" is the a.e. statement
`radLaw_ae_pm` / `signVec_ae_pm`. The `2^N` finite-average representation of
`signVec` is deliberately not provided: contraction uses coordinate-convexity
induction and the symmetrization flip uses measure-preserving maps, so only
the pushforward API below is ever consumed.

**Bibliographic comments.** Rademacher functions originate with H. Rademacher,
"Einige Sätze über Reihen von allgemeinen Orthogonalfunktionen," *Math. Ann.*
87 (1922), 112–138; their systematic use as random signs in Banach-space
probability is classical (Kahane, *Some Random Series of Functions*, 1968).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace StatLean.ConcentrationInequalities

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **The Rademacher law** (HDP §6.3, symmetric Bernoulli §2.2): the uniform
distribution on `{-1, 1}` as the two-Dirac measure `½·δ₁ + ½·δ₋₁` on `ℝ`.
Edge behavior: none — a genuine probability measure; integrals against it
compute unconditionally (`radLaw_integral`). -/
noncomputable def radLaw : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ)

instance : IsProbabilityMeasure radLaw := ⟨by
  simp only [radLaw, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.inv_two_add_inv_two⟩

/-- Integration against `radLaw` is the two-point average (HDP §6.3). Holds
for *every* `f` — no integrability hypothesis, since every `f` is a.e. equal
to a two-value simple function under `radLaw`. -/
theorem radLaw_integral (f : ℝ → ℝ) : ∫ x, f x ∂radLaw = (f 1 + f (-1)) / 2 := by
  have hi : ∀ a : ℝ, Integrable f (Measure.dirac a) := fun a =>
    integrable_dirac (by simp)
  have h1 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
    (integrable_smul_measure (by simp) (by simp)).2 (hi 1)
  have h2 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
    (integrable_smul_measure (by simp) (by simp)).2 (hi (-1))
  rw [radLaw, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- A Rademacher variable takes only the values `±1` (HDP §6.3), as an a.e.
statement of the law. -/
theorem radLaw_ae_pm : ∀ᵐ x ∂radLaw, x = 1 ∨ x = -1 := by
  rw [ae_iff]
  simp only [radLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [Measure.dirac_apply, Measure.dirac_apply, Set.indicator_of_notMem (by simp),
      Set.indicator_of_notMem (by simp)]
  simp

/-- Rademacher signs are mean zero (HDP §6.3). -/
theorem radLaw_integral_id : ∫ x, x ∂radLaw = 0 := by
  rw [radLaw_integral (fun x => x)]; norm_num

/-- `E|ε| = 1` for a Rademacher sign (HDP §6.3). -/
theorem radLaw_integral_abs : ∫ x, |x| ∂radLaw = 1 := by
  rw [radLaw_integral (fun x => |x|)]; norm_num

/-- The Rademacher law is symmetric: `(-ε) =ᵈ ε` (HDP §6.3). -/
theorem radLaw_map_neg : radLaw.map (fun x => -x) = radLaw := by
  rw [radLaw, Measure.map_add _ _ measurable_neg, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac, Measure.map_dirac]
  all_goals try fun_prop
  simp only [neg_neg]
  rw [add_comm]

/-- Multiplying a Rademacher sign by a fixed sign `c ∈ {±1}` preserves the law
(HDP §6.3). -/
theorem radLaw_map_mul_pm {c : ℝ}
    -- USER-INPUT: c is a fixed deterministic sign; HDP §6.3
    (hc : c = 1 ∨ c = -1) :
    radLaw.map (fun x => c * x) = radLaw := by
  rw [radLaw, Measure.map_add _ _ (by fun_prop), Measure.map_smul, Measure.map_smul,
      Measure.map_dirac, Measure.map_dirac]
  all_goals try fun_prop
  rcases hc with rfl | rfl
  · norm_num
  · rw [show ((-1 : ℝ) * 1) = -1 from by ring, show ((-1 : ℝ) * -1) = 1 from by ring, add_comm]

/-- **The canonical sign vector** (HDP §6.3): the joint law of `N` independent
Rademacher signs `ε₁, …, ε_N`, realized as the `N`-fold product measure
`radLaw^⊗N` on `Fin N → ℝ`. Edge behavior: `N = 0` gives the Dirac mass at the
empty function (still a probability measure). -/
noncomputable def signVec (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ => radLaw

instance (N : ℕ) : IsProbabilityMeasure (signVec N) := by
  unfold signVec; infer_instance

/-- Almost every realization of the sign vector is `±1`-valued in each
coordinate. -/
-- LEAN-ONLY: a.e. ±1-valued; transfers `radLaw_ae_pm` through `Measure.pi`.
theorem signVec_ae_pm (N : ℕ) : ∀ᵐ s ∂signVec N, ∀ i, s i = 1 ∨ s i = -1 := by
  rw [ae_all_iff]
  intro i
  unfold signVec
  have hmp := measurePreserving_eval (fun _ : Fin N => radLaw) i
  have hpm : ∀ᵐ x ∂radLaw, x = 1 ∨ x = -1 := radLaw_ae_pm
  rw [← hmp.map_eq, ae_map_iff hmp.measurable.aemeasurable
      (by measurability : MeasurableSet {x : ℝ | x = 1 ∨ x = -1})] at hpm
  exact hpm

/-- Each coordinate of the sign vector is a Rademacher variable. -/
-- LEAN-ONLY: coordinate marginal of the product measure; no book content.
theorem measurePreserving_eval_signVec (N : ℕ) (i : Fin N) :
    MeasurePreserving (fun s => s i) (signVec N) radLaw := by
  unfold signVec
  exact measurePreserving_eval (fun _ => radLaw) i

/-- Flipping the coordinates of the sign vector by any fixed sign pattern
`c ∈ {±1}^N` preserves the law: `(cᵢεᵢ)ᵢ =ᵈ (εᵢ)ᵢ` (HDP §6.6, Theorem 6.6.1
vertex step), via `Measure.pi_map_pi` + `radLaw_map_mul_pm`. -/
theorem signVec_map_mul_pm {N : ℕ} {c : Fin N → ℝ}
    -- USER-INPUT: c is a fixed deterministic sign pattern; HDP §6.6 Thm 6.6.1
    (hc : ∀ i, c i = 1 ∨ c i = -1) :
    (signVec N).map (fun s i => c i * s i) = signVec N := by
  have hmap : (Measure.pi (fun _ : Fin N => radLaw)).map (fun s i => c i * s i)
      = Measure.pi (fun i => radLaw.map (fun x => c i * x)) :=
    Measure.pi_map_pi (f := fun i x => c i * x)
      (hμ := fun i => by rw [radLaw_map_mul_pm (hc i)]; infer_instance)
      (fun i => (measurable_id.const_mul (c i)).aemeasurable)
  rw [signVec, hmap]
  refine congrArg Measure.pi (funext fun i => ?_)
  exact radLaw_map_mul_pm (hc i)

/-- The coordinates of the canonical sign vector are independent
(HDP §6.3: `ε₁, …, ε_N` independent). -/
-- LEAN-ONLY: coordinates of `Measure.pi` are independent; via `iIndepFun_pi`.
theorem iIndepFun_eval_signVec (N : ℕ) :
    ProbabilityTheory.iIndepFun (fun (i : Fin N) (s : Fin N → ℝ) => s i)
      (signVec N) := by
  unfold signVec
  exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)

end StatLean.ConcentrationInequalities

end

section
/- Source module StatLean.ConcentrationInequalities.Symmetrization.SignFlip -/

/-!
# The sign flip: conditional coordinate swap of two independent copies

The crux of symmetrization. For two independent copies
$(X_1,\dots,X_N)$, $(X_1',\dots,X_N')$ with $X_i, X_i' \sim \nu_i$, and any
deterministic sign pattern $c \in \{\pm 1\}^N$,
$$ \Bigl(c_i\,(X_i - X_i')\Bigr)_{i \le N}
   \;\overset{d}{=}\; \Bigl(X_i - X_i'\Bigr)_{i \le N}, $$
because swapping $X_i \leftrightarrow X_i'$ in exactly the coordinates with
$c_i = -1$ is measure-preserving on the product of two copies of
$\bigotimes_i \nu_i$. This is Lemma 6.3.1(c) + Exercise 6.16(b) of HDP in
vector form ("$X - X'$ is symmetric"), packaged as the measure-preservation
statement `measurePreserving_condSwap` and its integral consequence
`integral_flip_diff`.

**Reference.** Roman Vershynin, *High-Dimensional Probability*, 2nd ed.,
Cambridge University Press, §6.3, Lemma 6.3.1(c) and Exercise 6.16(b)
(used in the proof of Lemma 6.3.2, pp. 180–181).

**Proof formalization notes.** The conditional swap is assembled
coordinatewise: per index `i` the map on `E × E` is `id` or `Prod.swap`
according to `σ i`, each factor `(ν i).prod (ν i)` being swap-invariant
(`measurePreserving_swap`); the family is glued by `measurePreserving_pi` and
conjugated through `MeasurableEquiv.arrowProdEquivProdArrow`
(`measurePreserving_arrowProdEquivProdArrow` handles varying factors `ν i`).
This route avoids Sum-type reindexing (`sumPiEquivProdPi`) and its `Eq.rec`
casts entirely — both directions of `arrowProdEquivProdArrow` are cast-free
lambda terms. The integral identity `integral_flip_diff` is a pure change of
variables (`Measure.map` + `integral_map`) and needs **no** integrability
hypotheses.

**Bibliographic comments.** The symmetrization device of comparing a sum with
the difference of two independent copies goes back to P. Lévy (1937) and was
developed for Banach-space-valued sums by J.-P. Kahane, *Some Random Series of
Functions* (1968), and Ledoux–Talagrand, *Probability in Banach Spaces*
(1991), §6.1.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace StatLean.ConcentrationInequalities

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **The conditional coordinate swap is measure-preserving** (engine of HDP
§6.3, Lemma 6.3.1(c) / Exercise 6.16(b)): on the product of two independent
copies of `⊗ᵢ νᵢ`, swapping the two copies in exactly the coordinates selected
by `σ` preserves the measure. -/
theorem measurePreserving_condSwap {E : Type*} [MeasurableSpace E] {N : ℕ}
    (ν : Fin N → Measure E) [∀ i, IsProbabilityMeasure (ν i)]
    (σ : Fin N → Bool) :
    MeasurePreserving
      (fun w : (Fin N → E) × (Fin N → E) =>
        (fun i => if σ i then w.1 i else w.2 i,
         fun i => if σ i then w.2 i else w.1 i))
      ((Measure.pi ν).prod (Measure.pi ν))
      ((Measure.pi ν).prod (Measure.pi ν)) := by
  classical
  set e := MeasurableEquiv.arrowProdEquivProdArrow E E (Fin N) with he_def
  have he : MeasurePreserving e (Measure.pi fun i => (ν i).prod (ν i))
      ((Measure.pi ν).prod (Measure.pi ν)) :=
    measurePreserving_arrowProdEquivProdArrow E E (Fin N) ν ν
  have hh : ∀ i, MeasurePreserving (fun p : E × E => if σ i then p else Prod.swap p)
      ((ν i).prod (ν i)) ((ν i).prod (ν i)) := by
    intro i
    by_cases hσ : σ i
    · simpa [hσ] using! MeasurePreserving.id ((ν i).prod (ν i))
    · simpa [hσ] using! Measure.measurePreserving_swap (μ := ν i) (ν := ν i)
  have hH : MeasurePreserving
      (fun (u : Fin N → E × E) i => if σ i then u i else Prod.swap (u i))
      (Measure.pi fun i => (ν i).prod (ν i)) (Measure.pi fun i => (ν i).prod (ν i)) :=
    measurePreserving_pi _ _ hh
  have hcomp := he.comp (hH.comp (MeasurePreserving.symm e he))
  have hFeq : (fun w : (Fin N → E) × (Fin N → E) =>
        (fun i => if σ i then w.1 i else w.2 i, fun i => if σ i then w.2 i else w.1 i))
      = ⇑e ∘ ((fun (u : Fin N → E × E) i => if σ i then u i else Prod.swap (u i)) ∘ ⇑e.symm) := by
    funext w
    have h1 : (⇑e ∘ ((fun (u : Fin N → E × E) i => if σ i then u i else Prod.swap (u i))
          ∘ ⇑e.symm)) w
        = (fun i => (if σ i then (w.1 i, w.2 i) else Prod.swap (w.1 i, w.2 i)).1,
           fun i => (if σ i then (w.1 i, w.2 i) else Prod.swap (w.1 i, w.2 i)).2) := rfl
    rw [h1]
    refine Prod.ext ?_ ?_
    · funext i; rcases hσ : σ i with _ | _ <;> simp [hσ]
    · funext i; rcases hσ : σ i with _ | _ <;> simp [hσ]
  rw [hFeq]
  exact hcomp

/-- **The flip identity** (HDP §6.3, proof of Lemma 6.3.2): for a fixed sign
pattern `c ∈ {±1}^N`, `(cᵢ(Xᵢ − Xᵢ'))ᵢ =ᵈ (Xᵢ − Xᵢ')ᵢ`, hence the expected
norms of the signed and unsigned difference sums agree. Pure change of
variables — no integrability hypotheses needed. -/
theorem integral_flip_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {N : ℕ}
    (ν : Fin N → Measure E) [∀ i, IsProbabilityMeasure (ν i)] {c : Fin N → ℝ}
    -- USER-INPUT: fixed deterministic sign pattern; HDP §6.3 Lemma 6.3.2 proof
    (hc : ∀ i, c i = 1 ∨ c i = -1) :
    ∫ w, ‖∑ i, c i • (w.1 i - w.2 i)‖ ∂((Measure.pi ν).prod (Measure.pi ν))
      = ∫ w, ‖∑ i, (w.1 i - w.2 i)‖ ∂((Measure.pi ν).prod (Measure.pi ν)) := by
  classical
  set μ := (Measure.pi ν).prod (Measure.pi ν) with hμ
  set σ : Fin N → Bool := fun i => if c i = 1 then true else false with hσdef
  have hσtrue : ∀ i, c i = 1 → σ i = true := fun i h => by simp [hσdef, h]
  have hσfalse : ∀ i, c i = -1 → σ i = false := fun i h => by
    simp only [hσdef]; rw [if_neg (by rw [h]; norm_num)]
  have hF := measurePreserving_condSwap ν σ
  set F := (fun w : (Fin N → E) × (Fin N → E) =>
      (fun i => if σ i then w.1 i else w.2 i, fun i => if σ i then w.2 i else w.1 i))
    with hFdef
  set g : (Fin N → E) × (Fin N → E) → ℝ := fun w => ‖∑ i, (w.1 i - w.2 i)‖ with hgdef
  have hg_meas : AEStronglyMeasurable g μ := by
    refine (Measurable.norm ?_).aestronglyMeasurable
    refine Finset.measurable_sum _ (fun i _ => ?_)
    exact ((measurable_pi_apply i).comp measurable_fst).sub
      ((measurable_pi_apply i).comp measurable_snd)
  have hcomp_eq : ∀ w, g (F w) = ‖∑ i, c i • (w.1 i - w.2 i)‖ := by
    intro w
    simp only [hgdef, hFdef]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rcases hc i with hci | hci
    · rw [hσtrue i hci, hci]; simp
    · rw [hσfalse i hci, hci]; simp [neg_smul]
  have hFμ : MeasurePreserving F μ μ := hF
  have hmap : ∫ w, g w ∂μ = ∫ w, g (F w) ∂μ := by
    conv_lhs => rw [← hFμ.map_eq]
    exact integral_map hFμ.measurable.aemeasurable (hFμ.map_eq.symm ▸ hg_meas)
  rw [hmap]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun w => ?_))
  exact (hcomp_eq w).symm

end StatLean.ConcentrationInequalities

end

section
/- Source module StatLean.ConcentrationInequalities.Symmetrization.NormAddMeanZero -/

/-!
# Adding an independent mean-zero term can only increase the expected norm

HDP Eq. (6.13): if $Y$ and $Z$ are independent random vectors in a Banach
space with $\mathbb{E} Z = 0$, then
$$ \mathbb{E}\,\|Y\| \;\le\; \mathbb{E}\,\|Y + Z\|. $$
Formalized on an explicit product of measures (independence holds by
construction): the pointwise core is
$$ \|y\| \;=\; \Bigl\| \int (y + g(z))\, dP_2(z) \Bigr\|
   \;\le\; \int \|y + g(z)\|\, dP_2(z) $$
(Jensen for norms), and the product form follows by integrating over $P_1$.
Both directions of the symmetrization Lemma 6.3.2, the Gaussian
symmetrization Lemma 6.6.2, and Exercise 8.11 consume this one lemma.

**Reference.** Roman Vershynin, *High-Dimensional Probability*, 2nd ed.,
Cambridge University Press, §6.3, Eq. (6.13) (stated with "(Check it!)";
we prove it in full).

**Proof formalization notes.** Pointwise core: `integral_const_add` writes
`y = ∫ (y + g z) ∂P₂` using `∫ g ∂P₂ = 0` and `P₂` a probability measure, then
`norm_integral_le_integral_norm` (Jensen for the norm — no convexity API
needed). Product form: integrate the pointwise inequality over `P₁` with
`integral_mono`; the Fubini side conditions are discharged by
`Integrable.integral_norm_prod_left` and
`MeasurePreserving.integrable_comp` along `measurePreserving_fst`/`snd`.
Integrability of `f` and `g` is a genuine hypothesis (the book's
`E‖·‖ < ∞` standing assumption).

**Bibliographic comments.** This inequality is folklore (a one-line
consequence of Jensen's inequality for the norm); in the Banach-space
literature it appears as the standard "centering increases moments" step, see
Ledoux–Talagrand, *Probability in Banach Spaces* (1991), Lemma 6.3.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace StatLean.ConcentrationInequalities

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Pointwise core of HDP Eq. (6.13)**: for integrable mean-zero `g` under a
probability measure, `‖y‖ ≤ ∫ ‖y + g z‖ ∂P` — insert the mean of `g` inside
the norm and apply Jensen (`norm_integral_le_integral_norm`). -/
theorem norm_le_integral_norm_add {β : Type*} {mβ : MeasurableSpace β}
    {P : Measure β} [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : β → E}
    -- LEAN-ONLY: integrability so the Bochner mean of g is genuine; implicit
    -- in the book's E‖Z‖ < ∞ standing assumption
    (hg : Integrable g P)
    -- USER-INPUT: E Z = 0; HDP Eq. (6.13)
    (hg0 : ∫ z, g z ∂P = 0)
    (y : E) :
    ‖y‖ ≤ ∫ z, ‖y + g z‖ ∂P := by
  have hy : ∫ z, (y + g z) ∂P = y := by
    rw [integral_add (integrable_const y) hg, integral_const, hg0, add_zero,
        probReal_univ, one_smul]
  calc ‖y‖ = ‖∫ z, (y + g z) ∂P‖ := by rw [hy]
    _ ≤ ∫ z, ‖y + g z‖ ∂P := norm_integral_le_integral_norm _

/-- **HDP Eq. (6.13)**, product form: for independent `Y ∼ P₁`-component `f`
and mean-zero `Z ∼ P₂`-component `g` (independence by construction on
`P₁.prod P₂`), `E‖Y‖ ≤ E‖Y + Z‖`. -/
theorem integral_norm_le_integral_norm_add_prod {α β : Type*}
    {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    (P₁ : Measure α) (P₂ : Measure β)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : α → E} {g : β → E}
    -- LEAN-ONLY: integrability of the Y-component; book's E‖Y‖ < ∞
    (hf : Integrable f P₁)
    -- LEAN-ONLY: integrability of the Z-component; book's E‖Z‖ < ∞
    (hg : Integrable g P₂)
    -- USER-INPUT: E Z = 0; HDP Eq. (6.13)
    (hg0 : ∫ z, g z ∂P₂ = 0) :
    ∫ x, ‖f x‖ ∂P₁ ≤ ∫ p, ‖f p.1 + g p.2‖ ∂(P₁.prod P₂) := by
  have hF : Integrable (fun p : α × β => ‖f p.1 + g p.2‖) (P₁.prod P₂) :=
    ((hf.comp_fst P₂).add (hg.comp_snd P₁)).norm
  rw [integral_prod _ hF]
  refine integral_mono hf.norm hF.integral_prod_left (fun x => ?_)
  exact norm_le_integral_norm_add hg hg0 (f x)

end StatLean.ConcentrationInequalities

end

section
/- Source module StatLean.ConcentrationInequalities.ForMathlib.IndepTransport -/

/-!
# Integral transport between independence hypotheses and canonical products

Theorem-agnostic wrappers translating abstract-sample-space independence
hypotheses into integrals over explicit canonical product measures. For an
independent family $X_i : \Omega \to \beta_i$,
$$ \int_\Omega G\bigl((X_i(\omega))_i\bigr)\, d\mu
   \;=\; \int G \, d\Bigl(\bigotimes_i (X_i)_\# \mu\Bigr), $$
with a variant carrying a passenger product factor, and the
introduce/eliminate-auxiliary-randomness identity for a pair of independent
maps: if $A \perp B$ and $B$ has law $\rho$, then
$$ \int_\Omega G(A(\omega), B(\omega))\, d\mu
   \;=\; \int_{\Omega \times \gamma} G(A(\omega'), z)\, d(\mu \otimes \rho). $$
These are the three moves every symmetrization assembly file and every
downstream consumer (VC, chaining) uses to move between "signs on `Ω`" and
"signs as a product coordinate".

**Reference.** Roman Vershynin, *High-Dimensional Probability*, 2nd ed.,
Cambridge University Press, §6.3 (joint law of an independent family;
footnote 7 on enlarging the probability space with independent signs). Pure
plumbing — no numbered theorem.

**Proof formalization notes.** All three lemmas are wraps of pin-verified
Mathlib bricks: `ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map`,
`ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map`,
`MeasureTheory.MeasurePreserving.prod`, and `MeasureTheory.integral_map`.
Measurability of the integrand is taken as `AEStronglyMeasurable` with respect
to the *pushforward* measure — the natural hypothesis for `integral_map`.
Mathlib-only imports; candidate upstream. The two single-map transports are direct wraps.

**Bibliographic comments.** The identification of an independent family with
the product of its marginal laws is Kolmogorov's construction (*Grundbegriffe
der Wahrscheinlichkeitsrechnung*, 1933); the "enlarge the space by an
independent auxiliary sequence" device is standard in Banach-space probability
(Ledoux–Talagrand, *Probability in Banach Spaces*, 1991, Ch. 6).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace StatLean.ConcentrationInequalities

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Transport an integral of a function of an independent family to the
product of the marginal laws (HDP §6.3: the joint law of an independent
family is the product of the marginals). -/
theorem integral_eq_integral_pi_map {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {X : (i : ι) → Ω → β i}
    -- LEAN-ONLY: a.e.-measurability of the family; matches
    -- `iIndepFun_iff_map_fun_eq_pi_map`'s hypothesis shape
    (h_meas : ∀ i, AEMeasurable (X i) μ)
    -- USER-INPUT: independent family; HDP §6.3
    (h_indep : iIndepFun X μ)
    {G : ((i : ι) → β i) → ℝ}
    -- LEAN-ONLY: integrand measurability w.r.t. the pushforward; the natural
    -- `integral_map` side condition
    (hG : AEStronglyMeasurable G (Measure.pi fun i => μ.map (X i))) :
    ∫ ω, G (fun i => X i ω) ∂μ = ∫ y, G y ∂(Measure.pi fun i => μ.map (X i)) := by
  have hφ : AEMeasurable (fun ω i => X i ω) μ := aemeasurable_pi_lambda _ h_meas
  have hmap : μ.map (fun ω i => X i ω) = Measure.pi (fun i => μ.map (X i)) :=
    (iIndepFun_iff_map_fun_eq_pi_map h_meas).mp h_indep
  rw [← hmap] at hG ⊢
  exact (integral_map hφ hG).symm

/-- Transport with a passenger product factor: an integral over `μ.prod ρ` of
a function of the independent family in the first coordinate equals the
integral over the canonical product `(⊗ᵢ (Xᵢ)#μ).prod ρ`. -/
theorem integral_prod_eq_integral_pi_prod {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {X : (i : ι) → Ω → β i}
    -- LEAN-ONLY: measurability of the family
    (h_meas : ∀ i, Measurable (X i))
    -- USER-INPUT: independent family; HDP §6.3
    (h_indep : iIndepFun X μ)
    {γ : Type*} {mγ : MeasurableSpace γ} {ρ : Measure γ} [IsProbabilityMeasure ρ]
    {G : (((i : ι) → β i) × γ) → ℝ}
    -- LEAN-ONLY: integrand measurability w.r.t. the pushforward product
    (hG : AEStronglyMeasurable G ((Measure.pi fun i => μ.map (X i)).prod ρ)) :
    ∫ p, G (fun i => X i p.1, p.2) ∂(μ.prod ρ)
      = ∫ q, G q ∂((Measure.pi fun i => μ.map (X i)).prod ρ) := by
  have hφ : Measurable (fun ω i => X i ω) := measurable_pi_lambda _ h_meas
  have hmapφ : μ.map (fun ω i => X i ω) = Measure.pi (fun i => μ.map (X i)) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (h_meas i).aemeasurable)).mp h_indep
  have hψ : Measurable (fun p : Ω × γ => (fun i => X i p.1, p.2)) :=
    (measurable_pi_lambda _ (fun i => (h_meas i).comp measurable_fst)).prodMk measurable_snd
  have hmapψ : (μ.prod ρ).map (fun p : Ω × γ => (fun i => X i p.1, p.2))
      = (Measure.pi fun i => μ.map (X i)).prod ρ := by
    rw [show (fun p : Ω × γ => (fun i => X i p.1, p.2))
          = Prod.map (fun ω i => X i ω) id from rfl,
        ← Measure.map_prod_map μ ρ hφ measurable_id, Measure.map_id, hmapφ]
  rw [← hmapψ, integral_map hψ.aemeasurable (by rw [hmapψ]; exact hG)]

/-- Replace on-`Ω` auxiliary randomness by a product extension: if `A ⊥ B`
and `B` has law `ρ`, integrating `G (A ω, B ω)` over `Ω` equals integrating
`G (A ω, z)` over `μ.prod ρ` (HDP §6.3 footnote 7: signs independent of the
data may be realized on an enlarged product space). -/
theorem integral_indepFun_eq_integral_prod {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α γ : Type*} {mα : MeasurableSpace α} {mγ : MeasurableSpace γ}
    {A : Ω → α} {B : Ω → γ} {ρ : Measure γ}
    -- LEAN-ONLY: measurability of the data map
    (hA : Measurable A)
    -- LEAN-ONLY: measurability of the auxiliary map
    (hB : Measurable B)
    -- USER-INPUT: auxiliary randomness independent of the data; HDP §6.3 footnote 7
    (hAB : IndepFun A B μ)
    -- USER-INPUT: law of the auxiliary randomness; HDP §6.3
    (hBlaw : μ.map B = ρ)
    {G : α × γ → ℝ}
    -- LEAN-ONLY: integrand measurability w.r.t. the pushforward product
    (hG : AEStronglyMeasurable G ((μ.map A).prod ρ)) :
    ∫ ω, G (A ω, B ω) ∂μ = ∫ p, G (A p.1, p.2) ∂(μ.prod ρ) := by
  have : IsProbabilityMeasure ρ := hBlaw ▸ μ.isProbabilityMeasure_map hB.aemeasurable
  have hφ : AEMeasurable (fun ω => (A ω, B ω)) μ := hA.aemeasurable.prodMk hB.aemeasurable
  have hmapφ : μ.map (fun ω => (A ω, B ω)) = (μ.map A).prod ρ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable).mp hAB, hBlaw]
  have hψ : Measurable (fun p : Ω × γ => (A p.1, p.2)) :=
    (hA.comp measurable_fst).prodMk measurable_snd
  have hmapψ : (μ.prod ρ).map (fun p : Ω × γ => (A p.1, p.2)) = (μ.map A).prod ρ := by
    rw [show (fun p : Ω × γ => (A p.1, p.2)) = Prod.map A id from rfl,
        ← Measure.map_prod_map μ ρ hA measurable_id, Measure.map_id]
  have hL : ∫ ω, G (A ω, B ω) ∂μ = ∫ y, G y ∂((μ.map A).prod ρ) := by
    rw [← hmapφ, integral_map hφ (by rw [hmapφ]; exact hG)]
  have hR : ∫ p, G (A p.1, p.2) ∂(μ.prod ρ) = ∫ y, G y ∂((μ.map A).prod ρ) := by
    rw [← hmapψ, integral_map hψ.aemeasurable (by rw [hmapψ]; exact hG)]
  rw [hL, hR]

end StatLean.ConcentrationInequalities

end

section
/- Source module StatLean.ConcentrationInequalities.Symmetrization.Symmetrization -/

/-!
# Symmetrization (HDP Lemma 6.3.2)

For independent mean-zero random vectors $X_1, \dots, X_N$ in a Banach space
and independent Rademacher signs $\varepsilon_1, \dots, \varepsilon_N$,
$$ \tfrac12\, \mathbb{E}\Bigl\|\sum_{i=1}^N \varepsilon_i X_i\Bigr\|
   \;\le\; \mathbb{E}\Bigl\|\sum_{i=1}^N X_i\Bigr\|
   \;\le\; 2\, \mathbb{E}\Bigl\|\sum_{i=1}^N \varepsilon_i X_i\Bigr\|, $$
stated as two one-sided inequalities with the book's factors `2` exactly. The
signs live on the canonical product extension `μ.prod (signVec N)` (the mixed
public form); the mathematics happens in a canonical core over laws
`ν : Fin N → Measure E` on `Measure.pi ν`.

**Reference.** Roman Vershynin, *High-Dimensional Probability*, 2nd ed.,
Cambridge University Press, §6.3, Lemma 6.3.2 (Symmetrization), pp. 180–181.

**Proof formalization notes.** The canonical **upper** bound is stated in
*centered* form with **no mean-zero hypothesis**:
`∫ ‖∑ (yᵢ − ∫ z ∂νᵢ)‖ ≤ 2 ∫ ‖∑ sᵢ • yᵢ‖` — the centering constant cancels in
`Xᵢ − Xᵢ'`, which is why the empirical RHS of Exercise 8.11 is uncentered;
Lemma 6.3.2 (mean-zero: the centering term vanishes) and Exercise 8.11 are
then one-line instantiations, and no mean-zero hypothesis is laundered where
none is needed. Mean zero **is** needed for the lower bound. Proof per book
pp. 180–181: Eq. (6.13) (`NormAddMeanZero`) with the independent copy realized
as a second `Measure.pi ν` factor, the sign flip (`SignFlip`) plus
a.e.-constancy averaging over `signVec`, then the triangle inequality and
marginalization along `measurePreserving_fst`/`snd`. Mixed public forms follow
by the `ForMathlib/IndepTransport` wrappers. Constants: `2` and `2`, exactly
as the book. Degenerate case: both mixed forms are true and provable at
`N = 0` (empty sums; no `NeZero` hypotheses).

**Bibliographic comments.** Symmetrization goes back to P. Lévy; the modern
two-sided Banach-space form is due to J.-P. Kahane and is often called the
Kahane symmetrization lemma (Kahane, *Some Random Series of Functions*, 1968;
Ledoux–Talagrand, *Probability in Banach Spaces*, 1991, Lemma 6.3).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace StatLean.ConcentrationInequalities

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ## Private plumbing helpers -/

/-- Marginalize the second (probability) factor: an integral of a function of
the first coordinate over `μ.prod ν` equals the integral over `μ`. -/
private theorem integral_comp_fst {α β G' : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν]
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G']
    {g : α → G'} (hg : AEStronglyMeasurable g μ) :
    ∫ w, g w.1 ∂(μ.prod ν) = ∫ x, g x ∂μ := by
  have hmap := (measurePreserving_fst (μ := μ) (ν := ν)).map_eq
  have h := integral_map (μ := μ.prod ν) (φ := (Prod.fst : α × β → α))
    measurable_fst.aemeasurable (f := g) (by rw [hmap]; exact hg)
  rw [hmap] at h
  exact h.symm

/-- Marginalize the first (probability) factor. -/
private theorem integral_comp_snd {α β G' : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    [SFinite ν] [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G']
    {g : β → G'} (hg : AEStronglyMeasurable g ν) :
    ∫ w, g w.2 ∂(μ.prod ν) = ∫ y, g y ∂ν := by
  have hmap := (measurePreserving_snd (μ := μ) (ν := ν)).map_eq
  have h := integral_map (μ := μ.prod ν) (φ := (Prod.snd : α × β → β))
    measurable_snd.aemeasurable (f := g) (by rw [hmap]; exact hg)
  rw [hmap] at h
  exact h.symm

/-- Each coordinate is integrable under the product law. -/
private theorem integrable_pi_eval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {N : ℕ} (ν : Fin N → Measure E)
    [∀ i, IsProbabilityMeasure (ν i)] (h_int : ∀ i, Integrable id (ν i))
    (i : Fin N) : Integrable (fun y : Fin N → E => y i) (Measure.pi ν) := by
  have h := ((measurePreserving_eval (μ := ν) i).integrable_comp
    (g := (id : E → E)) aestronglyMeasurable_id).mpr (h_int i)
  simpa [Function.comp, Function.eval] using h

/-- The coordinate mean under the product law is the marginal mean. -/
private theorem integral_pi_eval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {N : ℕ} (ν : Fin N → Measure E)
    [∀ i, IsProbabilityMeasure (ν i)] (i : Fin N) :
    ∫ y : Fin N → E, y i ∂(Measure.pi ν) = ∫ z, z ∂(ν i) := by
  have hmap := (measurePreserving_eval (μ := ν) i).map_eq
  have h := integral_map (μ := Measure.pi ν) (φ := Function.eval i)
    (measurable_pi_apply i).aemeasurable (f := (id : E → E))
    (by rw [hmap]; exact aestronglyMeasurable_id)
  rw [hmap] at h
  simpa [Function.eval] using h.symm

/-- Domination principle: a sign-randomized sum of per-coordinate integrable
data has integrable norm on the canonical sign-product, because a.e. the signs
are `±1`, so the norm is dominated by the sum of coordinate norms. -/
private theorem integrable_norm_sign_prod {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {N : ℕ} {D : Type*} [MeasurableSpace D]
    {Q : Measure D} [IsProbabilityMeasure Q] (a : D → Fin N → E)
    (ha_meas : ∀ i, Measurable (fun d => a d i))
    (ha_int : ∀ i, Integrable (fun d => ‖a d i‖) Q) :
    Integrable (fun p : D × (Fin N → ℝ) => ‖∑ i, p.2 i • a p.1 i‖)
      (Q.prod (signVec N)) := by
  have hsum : Integrable (fun d => ∑ i, ‖a d i‖) Q :=
    integrable_finsetSum _ (fun i _ => ha_int i)
  have hg : Integrable (fun p : D × (Fin N → ℝ) => ∑ i, ‖a p.1 i‖)
      (Q.prod (signVec N)) := by
    have h := ((measurePreserving_fst (μ := Q) (ν := signVec N)).integrable_comp
      (g := fun d => ∑ i, ‖a d i‖) hsum.aestronglyMeasurable).mpr hsum
    simpa [Function.comp] using! h
  have hmeas0 : Measurable
      (fun p : D × (Fin N → ℝ) => ∑ i, p.2 i • a p.1 i) := by
    apply Finset.measurable_sum
    intro i _
    exact ((measurable_pi_apply i).comp measurable_snd).smul
      ((ha_meas i).comp measurable_fst)
  have hmeas : AEStronglyMeasurable
      (fun p : D × (Fin N → ℝ) => ∑ i, p.2 i • a p.1 i) (Q.prod (signVec N)) :=
    hmeas0.aestronglyMeasurable
  have hpm : ∀ᵐ p ∂(Q.prod (signVec N)), ∀ i, p.2 i = 1 ∨ p.2 i = -1 :=
    (measurePreserving_snd (μ := Q)
      (ν := signVec N)).quasiMeasurePreserving.tendsto_ae.eventually (signVec_ae_pm N)
  refine Integrable.mono' hg hmeas.norm ?_
  filter_upwards [hpm] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul]
  rcases hp i with h | h <;> simp [h]

/-- **Flip averaging** (engine of Lemma 6.3.2): averaging the sign-randomized
difference-of-copies norm over the sign vector gives back the plain
difference-of-copies norm, because for each fixed `±1` sign pattern the two are
equidistributed (`integral_flip_diff`). -/
private theorem flip_average {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {N : ℕ} (ν : Fin N → Measure E)
    [∀ i, IsProbabilityMeasure (ν i)] (h_int : ∀ i, Integrable id (ν i)) :
    ∫ q, ‖∑ i, q.2 i • (q.1.1 i - q.1.2 i)‖
        ∂(((Measure.pi ν).prod (Measure.pi ν)).prod (signVec N))
      = ∫ w, ‖∑ i, (w.1 i - w.2 i)‖ ∂((Measure.pi ν).prod (Measure.pi ν)) := by
  have hyi := integrable_pi_eval ν h_int
  have hw1 : ∀ i, Integrable
      (fun w : (Fin N → E) × (Fin N → E) => w.1 i)
      ((Measure.pi ν).prod (Measure.pi ν)) := fun i => by
    have h := ((measurePreserving_fst (μ := Measure.pi ν)
      (ν := Measure.pi ν)).integrable_comp
      (g := fun y : Fin N → E => y i) (hyi i).aestronglyMeasurable).mpr (hyi i)
    simpa [Function.comp] using! h
  have hw2 : ∀ i, Integrable
      (fun w : (Fin N → E) × (Fin N → E) => w.2 i)
      ((Measure.pi ν).prod (Measure.pi ν)) := fun i => by
    have h := ((measurePreserving_snd (μ := Measure.pi ν)
      (ν := Measure.pi ν)).integrable_comp
      (g := fun y : Fin N → E => y i) (hyi i).aestronglyMeasurable).mpr (hyi i)
    simpa [Function.comp] using! h
  have hF_int : Integrable
      (fun q : ((Fin N → E) × (Fin N → E)) × (Fin N → ℝ) =>
        ‖∑ i, q.2 i • (q.1.1 i - q.1.2 i)‖)
      (((Measure.pi ν).prod (Measure.pi ν)).prod (signVec N)) :=
    integrable_norm_sign_prod (D := (Fin N → E) × (Fin N → E))
      (Q := (Measure.pi ν).prod (Measure.pi ν)) (a := fun w i => w.1 i - w.2 i)
      (fun i => ((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply i).comp measurable_snd))
      (fun i => ((hw1 i).sub (hw2 i)).norm)
  have hinner :
      (fun s : Fin N → ℝ => ∫ w, ‖∑ i, s i • (w.1 i - w.2 i)‖
          ∂((Measure.pi ν).prod (Measure.pi ν)))
        =ᵐ[signVec N]
      (fun _ => ∫ w, ‖∑ i, (w.1 i - w.2 i)‖
          ∂((Measure.pi ν).prod (Measure.pi ν))) := by
    filter_upwards [signVec_ae_pm N] with s hs
    exact integral_flip_diff ν hs
  have e : ∫ q, ‖∑ i, q.2 i • (q.1.1 i - q.1.2 i)‖
        ∂(((Measure.pi ν).prod (Measure.pi ν)).prod (signVec N))
      = ∫ s, (∫ w, ‖∑ i, s i • (w.1 i - w.2 i)‖
          ∂((Measure.pi ν).prod (Measure.pi ν))) ∂(signVec N) :=
    integral_prod_symm _ hF_int
  rw [e, integral_congr_ae hinner, integral_const, probReal_univ, one_smul]

/-- **Symmetrization, upper bound, canonical centered form** (HDP §6.3,
Lemma 6.3.2): over the product of the laws `νᵢ`, the expected norm of the
*centered* sum is at most twice the expected norm of the sign-randomized
(uncentered) sum. No mean-zero hypothesis — the centering constant cancels in
the difference of two independent copies. -/
theorem symmetrization_upper_pi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {N : ℕ}
    (ν : Fin N → Measure E) [∀ i, IsProbabilityMeasure (ν i)]
    -- USER-INPUT: per-coordinate integrability (book's E‖Xᵢ‖ < ∞); HDP §6.3 Lemma 6.3.2
    (h_int : ∀ i, Integrable id (ν i)) :
    ∫ y, ‖∑ i, (y i - ∫ z, z ∂(ν i))‖ ∂(Measure.pi ν)
      ≤ 2 * ∫ p, ‖∑ i, p.2 i • p.1 i‖ ∂((Measure.pi ν).prod (signVec N)) := by
  have hyi := integrable_pi_eval ν h_int
  -- per-coordinate integrability on the doubled product
  have hw1 : ∀ i, Integrable
      (fun w : (Fin N → E) × (Fin N → E) => w.1 i)
      ((Measure.pi ν).prod (Measure.pi ν)) := fun i => by
    have h := ((measurePreserving_fst (μ := Measure.pi ν)
      (ν := Measure.pi ν)).integrable_comp
      (g := fun y : Fin N → E => y i) (hyi i).aestronglyMeasurable).mpr (hyi i)
    simpa [Function.comp] using! h
  have hw2 : ∀ i, Integrable
      (fun w : (Fin N → E) × (Fin N → E) => w.2 i)
      ((Measure.pi ν).prod (Measure.pi ν)) := fun i => by
    have h := ((measurePreserving_snd (μ := Measure.pi ν)
      (ν := Measure.pi ν)).integrable_comp
      (g := fun y : Fin N → E => y i) (hyi i).aestronglyMeasurable).mpr (hyi i)
    simpa [Function.comp] using! h
  -- E-valued centered sums on `Measure.pi ν`
  have hf : Integrable (fun y => ∑ i, (y i - ∫ z, z ∂(ν i))) (Measure.pi ν) :=
    integrable_finsetSum _ (fun i _ => (hyi i).sub (integrable_const _))
  have hg : Integrable (fun y => ∑ i, ((∫ z, z ∂(ν i)) - y i)) (Measure.pi ν) :=
    integrable_finsetSum _ (fun i _ => (integrable_const _).sub (hyi i))
  have hg0 : ∫ y, ∑ i, ((∫ z, z ∂(ν i)) - y i) ∂(Measure.pi ν) = 0 := by
    have hsplit : ∫ y, ∑ i, ((∫ z, z ∂(ν i)) - y i) ∂(Measure.pi ν)
        = ∑ i, ∫ y, ((∫ z, z ∂(ν i)) - y i) ∂(Measure.pi ν) :=
      integral_finsetSum _ (fun i _ => (integrable_const _).sub (hyi i))
    rw [hsplit]
    apply Finset.sum_eq_zero
    intro i _
    rw [integral_sub (integrable_const _) (hyi i), integral_pi_eval ν i, integral_const,
      probReal_univ, one_smul, sub_self]
  -- integrands used on the sign-product
  have hΦμS : Integrable
      (fun p : (Fin N → E) × (Fin N → ℝ) => ‖∑ i, p.2 i • p.1 i‖)
      ((Measure.pi ν).prod (signVec N)) :=
    integrable_norm_sign_prod (D := Fin N → E) (Q := Measure.pi ν)
      (a := fun y i => y i)
      (fun i => measurable_pi_apply i) (fun i => (hyi i).norm)
  have hG1_int : Integrable
      (fun q : ((Fin N → E) × (Fin N → E)) × (Fin N → ℝ) =>
        ‖∑ i, q.2 i • q.1.1 i‖)
      (((Measure.pi ν).prod (Measure.pi ν)).prod (signVec N)) :=
    integrable_norm_sign_prod (D := (Fin N → E) × (Fin N → E))
      (Q := (Measure.pi ν).prod (Measure.pi ν)) (a := fun w i => w.1 i)
      (fun i => (measurable_pi_apply i).comp measurable_fst)
      (fun i => (hw1 i).norm)
  have hG2_int : Integrable
      (fun q : ((Fin N → E) × (Fin N → E)) × (Fin N → ℝ) =>
        ‖∑ i, q.2 i • q.1.2 i‖)
      (((Measure.pi ν).prod (Measure.pi ν)).prod (signVec N)) :=
    integrable_norm_sign_prod (D := (Fin N → E) × (Fin N → E))
      (Q := (Measure.pi ν).prod (Measure.pi ν)) (a := fun w i => w.2 i)
      (fun i => (measurable_pi_apply i).comp measurable_snd)
      (fun i => (hw2 i).norm)
  have hF_int_upper : Integrable
      (fun q : ((Fin N → E) × (Fin N → E)) × (Fin N → ℝ) =>
        ‖∑ i, q.2 i • (q.1.1 i - q.1.2 i)‖)
      (((Measure.pi ν).prod (Measure.pi ν)).prod (signVec N)) :=
    integrable_norm_sign_prod (D := (Fin N → E) × (Fin N → E))
      (Q := (Measure.pi ν).prod (Measure.pi ν)) (a := fun w i => w.1 i - w.2 i)
      (fun i => ((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply i).comp measurable_snd))
      (fun i => ((hw1 i).sub (hw2 i)).norm)
  -- partial-integral measurability for marginalization
  have hk_aesm : AEStronglyMeasurable
      (fun a => ∫ s, ‖∑ i, s i • a i‖ ∂(signVec N)) (Measure.pi ν) :=
    hΦμS.integral_prod_left.aestronglyMeasurable
  -- STEP A + B: introduce the independent copy (Eq. 6.13) and cancel centering
  have stepA := integral_norm_le_integral_norm_add_prod (Measure.pi ν) (Measure.pi ν)
    (f := fun y => ∑ i, (y i - ∫ z, z ∂(ν i)))
    (g := fun y => ∑ i, ((∫ z, z ∂(ν i)) - y i)) hf hg hg0
  have stepB : ∫ p, ‖(∑ i, (p.1 i - ∫ z, z ∂(ν i))) + (∑ i, ((∫ z, z ∂(ν i)) - p.2 i))‖
        ∂((Measure.pi ν).prod (Measure.pi ν))
      = ∫ w, ‖∑ i, (w.1 i - w.2 i)‖ ∂((Measure.pi ν).prod (Measure.pi ν)) := by
    apply integral_congr_ae
    filter_upwards with p
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    abel
  -- STEP C: the plain difference-of-copies norm equals its sign-averaged version
  have claim1 := (flip_average ν h_int).symm
  -- STEP D: `∫_P G1 = ∫_P G2 = RHS-integral`
  have hG1 : ∫ q, ‖∑ i, q.2 i • q.1.1 i‖
        ∂(((Measure.pi ν).prod (Measure.pi ν)).prod (signVec N))
      = ∫ p, ‖∑ i, p.2 i • p.1 i‖ ∂((Measure.pi ν).prod (signVec N)) := by
    have hG1a : ∫ q, ‖∑ i, q.2 i • q.1.1 i‖
          ∂(((Measure.pi ν).prod (Measure.pi ν)).prod (signVec N))
        = ∫ w, (∫ s, ‖∑ i, s i • w.1 i‖ ∂(signVec N))
            ∂((Measure.pi ν).prod (Measure.pi ν)) := integral_prod _ hG1_int
    have hG1b : ∫ w, (∫ s, ‖∑ i, s i • w.1 i‖ ∂(signVec N))
            ∂((Measure.pi ν).prod (Measure.pi ν))
        = ∫ a, (∫ s, ‖∑ i, s i • a i‖ ∂(signVec N)) ∂(Measure.pi ν) :=
      integral_comp_fst (μ := Measure.pi ν) (ν := Measure.pi ν)
        (g := fun a => ∫ s, ‖∑ i, s i • a i‖ ∂(signVec N)) hk_aesm
    have hΦa : ∫ p, ‖∑ i, p.2 i • p.1 i‖ ∂((Measure.pi ν).prod (signVec N))
        = ∫ a, (∫ s, ‖∑ i, s i • a i‖ ∂(signVec N)) ∂(Measure.pi ν) :=
      integral_prod _ hΦμS
    rw [hG1a, hG1b, hΦa]
  have hG2 : ∫ q, ‖∑ i, q.2 i • q.1.2 i‖
        ∂(((Measure.pi ν).prod (Measure.pi ν)).prod (signVec N))
      = ∫ p, ‖∑ i, p.2 i • p.1 i‖ ∂((Measure.pi ν).prod (signVec N)) := by
    have hG2a : ∫ q, ‖∑ i, q.2 i • q.1.2 i‖
          ∂(((Measure.pi ν).prod (Measure.pi ν)).prod (signVec N))
        = ∫ w, (∫ s, ‖∑ i, s i • w.2 i‖ ∂(signVec N))
            ∂((Measure.pi ν).prod (Measure.pi ν)) := integral_prod _ hG2_int
    have hG2b : ∫ w, (∫ s, ‖∑ i, s i • w.2 i‖ ∂(signVec N))
            ∂((Measure.pi ν).prod (Measure.pi ν))
        = ∫ a, (∫ s, ‖∑ i, s i • a i‖ ∂(signVec N)) ∂(Measure.pi ν) :=
      integral_comp_snd (μ := Measure.pi ν) (ν := Measure.pi ν)
        (g := fun a => ∫ s, ‖∑ i, s i • a i‖ ∂(signVec N)) hk_aesm
    have hΦa : ∫ p, ‖∑ i, p.2 i • p.1 i‖ ∂((Measure.pi ν).prod (signVec N))
        = ∫ a, (∫ s, ‖∑ i, s i • a i‖ ∂(signVec N)) ∂(Measure.pi ν) :=
      integral_prod _ hΦμS
    rw [hG2a, hG2b, hΦa]
  -- STEP E: triangle inequality
  have hpt : ∀ q : ((Fin N → E) × (Fin N → E)) × (Fin N → ℝ),
      ‖∑ i, q.2 i • (q.1.1 i - q.1.2 i)‖
        ≤ ‖∑ i, q.2 i • q.1.1 i‖ + ‖∑ i, q.2 i • q.1.2 i‖ := by
    intro q
    have h : ∑ i, q.2 i • (q.1.1 i - q.1.2 i)
        = (∑ i, q.2 i • q.1.1 i) - (∑ i, q.2 i • q.1.2 i) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_sub]
    rw [h]
    exact norm_sub_le _ _
  calc ∫ y, ‖∑ i, (y i - ∫ z, z ∂(ν i))‖ ∂(Measure.pi ν)
      ≤ ∫ p, ‖(∑ i, (p.1 i - ∫ z, z ∂(ν i))) + (∑ i, ((∫ z, z ∂(ν i)) - p.2 i))‖
          ∂((Measure.pi ν).prod (Measure.pi ν)) := stepA
    _ = ∫ w, ‖∑ i, (w.1 i - w.2 i)‖ ∂((Measure.pi ν).prod (Measure.pi ν)) := stepB
    _ = ∫ q, ‖∑ i, q.2 i • (q.1.1 i - q.1.2 i)‖
          ∂(((Measure.pi ν).prod (Measure.pi ν)).prod (signVec N)) := claim1
    _ ≤ ∫ q, (‖∑ i, q.2 i • q.1.1 i‖ + ‖∑ i, q.2 i • q.1.2 i‖)
          ∂(((Measure.pi ν).prod (Measure.pi ν)).prod (signVec N)) :=
        integral_mono hF_int_upper (hG1_int.add hG2_int) hpt
    _ = (∫ q, ‖∑ i, q.2 i • q.1.1 i‖
            ∂(((Measure.pi ν).prod (Measure.pi ν)).prod (signVec N)))
          + ∫ q, ‖∑ i, q.2 i • q.1.2 i‖
            ∂(((Measure.pi ν).prod (Measure.pi ν)).prod (signVec N)) :=
        integral_add hG1_int hG2_int
    _ = 2 * ∫ p, ‖∑ i, p.2 i • p.1 i‖ ∂((Measure.pi ν).prod (signVec N)) := by
        rw [hG1, hG2]; ring

/-- **Symmetrization, lower bound, canonical form** (HDP §6.3, Lemma 6.3.2):
for mean-zero laws, the expected norm of the sign-randomized sum is at most
twice the expected norm of the plain sum. -/
theorem symmetrization_lower_pi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {N : ℕ}
    (ν : Fin N → Measure E) [∀ i, IsProbabilityMeasure (ν i)]
    -- USER-INPUT: per-coordinate integrability; HDP §6.3 Lemma 6.3.2
    (h_int : ∀ i, Integrable id (ν i))
    -- USER-INPUT: mean zero; HDP §6.3 Lemma 6.3.2
    (h_mean : ∀ i, ∫ z, z ∂(ν i) = 0) :
    ∫ p, ‖∑ i, p.2 i • p.1 i‖ ∂((Measure.pi ν).prod (signVec N))
      ≤ 2 * ∫ y, ‖∑ i, y i‖ ∂(Measure.pi ν) := by
  have hyi := integrable_pi_eval ν h_int
  have hw1 : ∀ i, Integrable
      (fun w : (Fin N → E) × (Fin N → E) => w.1 i)
      ((Measure.pi ν).prod (Measure.pi ν)) := fun i => by
    have h := ((measurePreserving_fst (μ := Measure.pi ν)
      (ν := Measure.pi ν)).integrable_comp
      (g := fun y : Fin N → E => y i) (hyi i).aestronglyMeasurable).mpr (hyi i)
    simpa [Function.comp] using! h
  have hw2 : ∀ i, Integrable
      (fun w : (Fin N → E) × (Fin N → E) => w.2 i)
      ((Measure.pi ν).prod (Measure.pi ν)) := fun i => by
    have h := ((measurePreserving_snd (μ := Measure.pi ν)
      (ν := Measure.pi ν)).integrable_comp
      (g := fun y : Fin N → E => y i) (hyi i).aestronglyMeasurable).mpr (hyi i)
    simpa [Function.comp] using! h
  have hΦμS : Integrable
      (fun p : (Fin N → E) × (Fin N → ℝ) => ‖∑ i, p.2 i • p.1 i‖)
      ((Measure.pi ν).prod (signVec N)) :=
    integrable_norm_sign_prod (D := Fin N → E) (Q := Measure.pi ν)
      (a := fun y i => y i)
      (fun i => measurable_pi_apply i) (fun i => (hyi i).norm)
  have hF_int : Integrable
      (fun q : ((Fin N → E) × (Fin N → E)) × (Fin N → ℝ) =>
        ‖∑ i, q.2 i • (q.1.1 i - q.1.2 i)‖)
      (((Measure.pi ν).prod (Measure.pi ν)).prod (signVec N)) :=
    integrable_norm_sign_prod (D := (Fin N → E) × (Fin N → E))
      (Q := (Measure.pi ν).prod (Measure.pi ν)) (a := fun w i => w.1 i - w.2 i)
      (fun i => ((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply i).comp measurable_snd))
      (fun i => ((hw1 i).sub (hw2 i)).norm)
  -- STEP L1 (per frozen sign): Eq. (6.13) with the mean-zero independent copy
  have hL1s : ∀ s : Fin N → ℝ,
      ∫ y, ‖∑ i, s i • y i‖ ∂(Measure.pi ν)
        ≤ ∫ w, ‖∑ i, s i • (w.1 i - w.2 i)‖ ∂((Measure.pi ν).prod (Measure.pi ν)) := by
    intro s
    have hfs : Integrable (fun y => ∑ i, s i • y i) (Measure.pi ν) :=
      integrable_finsetSum _ (fun i _ => (hyi i).smul (s i))
    have hgs : Integrable (fun y => ∑ i, s i • (-(y i))) (Measure.pi ν) :=
      integrable_finsetSum _ (fun i _ => ((hyi i).neg).smul (s i))
    have hgs0 : ∫ y, ∑ i, s i • (-(y i)) ∂(Measure.pi ν) = 0 := by
      have hsplit : ∫ y, ∑ i, s i • (-(y i)) ∂(Measure.pi ν)
          = ∑ i, ∫ y, s i • (-(y i)) ∂(Measure.pi ν) :=
        integral_finsetSum _ (fun i _ => ((hyi i).neg).smul (s i))
      rw [hsplit]
      apply Finset.sum_eq_zero
      intro i _
      rw [integral_smul, integral_neg, integral_pi_eval ν i, h_mean i, neg_zero, smul_zero]
    have hstep := integral_norm_le_integral_norm_add_prod (Measure.pi ν) (Measure.pi ν)
      (f := fun y => ∑ i, s i • y i) (g := fun y => ∑ i, s i • (-(y i))) hfs hgs hgs0
    refine hstep.trans_eq ?_
    apply integral_congr_ae
    filter_upwards with w
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_neg, smul_sub]
    abel
  -- integrate the frozen-sign inequality over the sign vector
  have hL1 : ∫ p, ‖∑ i, p.2 i • p.1 i‖ ∂((Measure.pi ν).prod (signVec N))
      ≤ ∫ q, ‖∑ i, q.2 i • (q.1.1 i - q.1.2 i)‖
          ∂(((Measure.pi ν).prod (Measure.pi ν)).prod (signVec N)) := by
    have e1 : ∫ p, ‖∑ i, p.2 i • p.1 i‖ ∂((Measure.pi ν).prod (signVec N))
        = ∫ s, (∫ y, ‖∑ i, s i • y i‖ ∂(Measure.pi ν)) ∂(signVec N) :=
      integral_prod_symm _ hΦμS
    have e2 : ∫ q, ‖∑ i, q.2 i • (q.1.1 i - q.1.2 i)‖
          ∂(((Measure.pi ν).prod (Measure.pi ν)).prod (signVec N))
        = ∫ s, (∫ w, ‖∑ i, s i • (w.1 i - w.2 i)‖
            ∂((Measure.pi ν).prod (Measure.pi ν))) ∂(signVec N) :=
      integral_prod_symm _ hF_int
    rw [e1, e2]
    exact integral_mono_ae hΦμS.swap.integral_prod_left hF_int.swap.integral_prod_left
      (ae_of_all _ hL1s)
  -- STEP L3: triangle inequality on the difference of copies
  have hsumy : Integrable (fun y => ∑ i, y i) (Measure.pi ν) :=
    integrable_finsetSum _ (fun i _ => hyi i)
  have hsumw1 : Integrable (fun w : (Fin N → E) × (Fin N → E) => ∑ i, w.1 i)
      ((Measure.pi ν).prod (Measure.pi ν)) :=
    integrable_finsetSum _ (fun i _ => hw1 i)
  have hsumw2 : Integrable (fun w : (Fin N → E) × (Fin N → E) => ∑ i, w.2 i)
      ((Measure.pi ν).prod (Measure.pi ν)) :=
    integrable_finsetSum _ (fun i _ => hw2 i)
  have hsumdiff : Integrable (fun w : (Fin N → E) × (Fin N → E) => ∑ i, (w.1 i - w.2 i))
      ((Measure.pi ν).prod (Measure.pi ν)) :=
    integrable_finsetSum _ (fun i _ => (hw1 i).sub (hw2 i))
  have hpt3 : ∀ w : (Fin N → E) × (Fin N → E),
      ‖∑ i, (w.1 i - w.2 i)‖ ≤ ‖∑ i, w.1 i‖ + ‖∑ i, w.2 i‖ := by
    intro w
    have h : ∑ i, (w.1 i - w.2 i) = (∑ i, w.1 i) - (∑ i, w.2 i) := by
      rw [← Finset.sum_sub_distrib]
    rw [h]
    exact norm_sub_le _ _
  have hL3 : ∫ w, ‖∑ i, (w.1 i - w.2 i)‖ ∂((Measure.pi ν).prod (Measure.pi ν))
      ≤ 2 * ∫ y, ‖∑ i, y i‖ ∂(Measure.pi ν) := by
    calc ∫ w, ‖∑ i, (w.1 i - w.2 i)‖ ∂((Measure.pi ν).prod (Measure.pi ν))
        ≤ ∫ w, (‖∑ i, w.1 i‖ + ‖∑ i, w.2 i‖) ∂((Measure.pi ν).prod (Measure.pi ν)) :=
          integral_mono hsumdiff.norm ((hsumw1.norm).add (hsumw2.norm)) hpt3
      _ = (∫ w, ‖∑ i, w.1 i‖ ∂((Measure.pi ν).prod (Measure.pi ν)))
            + ∫ w, ‖∑ i, w.2 i‖ ∂((Measure.pi ν).prod (Measure.pi ν)) :=
          integral_add hsumw1.norm hsumw2.norm
      _ = (∫ y, ‖∑ i, y i‖ ∂(Measure.pi ν)) + ∫ y, ‖∑ i, y i‖ ∂(Measure.pi ν) := by
          rw [integral_comp_fst (μ := Measure.pi ν) (ν := Measure.pi ν)
                (g := fun y => ‖∑ i, y i‖) hsumy.norm.aestronglyMeasurable,
              integral_comp_snd (μ := Measure.pi ν) (ν := Measure.pi ν)
                (g := fun y => ‖∑ i, y i‖) hsumy.norm.aestronglyMeasurable]
      _ = 2 * ∫ y, ‖∑ i, y i‖ ∂(Measure.pi ν) := by ring
  calc ∫ p, ‖∑ i, p.2 i • p.1 i‖ ∂((Measure.pi ν).prod (signVec N))
      ≤ ∫ q, ‖∑ i, q.2 i • (q.1.1 i - q.1.2 i)‖
          ∂(((Measure.pi ν).prod (Measure.pi ν)).prod (signVec N)) := hL1
    _ = ∫ w, ‖∑ i, (w.1 i - w.2 i)‖ ∂((Measure.pi ν).prod (Measure.pi ν)) :=
        flip_average ν h_int
    _ ≤ 2 * ∫ y, ‖∑ i, y i‖ ∂(Measure.pi ν) := hL3

/-- **Symmetrization, upper bound, mixed public form** (HDP §6.3,
Lemma 6.3.2): `E‖∑ Xᵢ‖ ≤ 2 E‖∑ εᵢXᵢ‖` for independent mean-zero `Xᵢ` on an
abstract sample space, with the signs as the second coordinate of the product
extension `μ.prod (signVec N)`. -/
theorem symmetrization_upper {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {N : ℕ}
    {X : Fin N → Ω → E}
    -- LEAN-ONLY: measurability of the data
    (hX_meas : ∀ i, Measurable (X i))
    -- USER-INPUT: integrability (book's E‖Xᵢ‖ < ∞); HDP §6.3 Lemma 6.3.2
    (hX_int : ∀ i, Integrable (X i) μ)
    -- USER-INPUT: mean zero; HDP §6.3 Lemma 6.3.2
    (hX_mean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    -- USER-INPUT: independent family; HDP §6.3 Lemma 6.3.2
    (hX_indep : iIndepFun X μ) :
    ∫ ω, ‖∑ i, X i ω‖ ∂μ
      ≤ 2 * ∫ p, ‖∑ i, p.2 i • X i p.1‖ ∂(μ.prod (signVec N)) := by
  have hνp : ∀ i, IsProbabilityMeasure (μ.map (X i)) :=
    fun i => μ.isProbabilityMeasure_map (hX_meas i).aemeasurable
  have hν_int : ∀ i, Integrable id (μ.map (X i)) := fun i =>
    (integrable_map_measure aestronglyMeasurable_id (hX_meas i).aemeasurable).mpr
      (by simpa using hX_int i)
  have hν_mean : ∀ i, ∫ z, z ∂(μ.map (X i)) = 0 := fun i => by
    rw [integral_map (hX_meas i).aemeasurable (f := fun z : E => z) aestronglyMeasurable_id]
    simpa using hX_mean i
  have hG1 : AEStronglyMeasurable (fun y : Fin N → E => ‖∑ i, y i‖)
      (Measure.pi fun i => μ.map (X i)) := by
    have hm : Measurable (fun y : Fin N → E => ∑ i, y i) :=
      Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
    exact hm.aestronglyMeasurable.norm
  have hG2 : AEStronglyMeasurable
      (fun q : (Fin N → E) × (Fin N → ℝ) => ‖∑ i, q.2 i • q.1 i‖)
      ((Measure.pi fun i => μ.map (X i)).prod (signVec N)) := by
    have hm : Measurable (fun q : (Fin N → E) × (Fin N → ℝ) => ∑ i, q.2 i • q.1 i) := by
      apply Finset.measurable_sum
      intro i _
      exact ((measurable_pi_apply i).comp measurable_snd).smul
        ((measurable_pi_apply i).comp measurable_fst)
    exact hm.aestronglyMeasurable.norm
  have hLHS : ∫ ω, ‖∑ i, X i ω‖ ∂μ
      = ∫ y, ‖∑ i, y i‖ ∂(Measure.pi fun i => μ.map (X i)) := by
    have h := integral_eq_integral_pi_map (μ := μ) (X := X)
      (fun i => (hX_meas i).aemeasurable) hX_indep (G := fun y => ‖∑ i, y i‖) hG1
    simpa using h
  have hRHS : ∫ p, ‖∑ i, p.2 i • X i p.1‖ ∂(μ.prod (signVec N))
      = ∫ q, ‖∑ i, q.2 i • q.1 i‖ ∂((Measure.pi fun i => μ.map (X i)).prod (signVec N)) := by
    have h := integral_prod_eq_integral_pi_prod (μ := μ) hX_meas hX_indep (ρ := signVec N)
      (G := fun q => ‖∑ i, q.2 i • q.1 i‖) hG2
    simpa using h
  rw [hLHS, hRHS]
  have key := symmetrization_upper_pi (fun i => μ.map (X i)) hν_int
  simp only [hν_mean, sub_zero] at key
  exact key

/-- **Symmetrization, lower bound, mixed public form** (HDP §6.3,
Lemma 6.3.2; the book's `½E‖∑εX‖ ≤ E‖∑X‖` rearranged):
`E‖∑ εᵢXᵢ‖ ≤ 2 E‖∑ Xᵢ‖`. -/
theorem symmetrization_lower {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {N : ℕ}
    {X : Fin N → Ω → E}
    -- LEAN-ONLY: measurability of the data
    (hX_meas : ∀ i, Measurable (X i))
    -- USER-INPUT: integrability; HDP §6.3 Lemma 6.3.2
    (hX_int : ∀ i, Integrable (X i) μ)
    -- USER-INPUT: mean zero; HDP §6.3 Lemma 6.3.2
    (hX_mean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    -- USER-INPUT: independent family; HDP §6.3 Lemma 6.3.2
    (hX_indep : iIndepFun X μ) :
    ∫ p, ‖∑ i, p.2 i • X i p.1‖ ∂(μ.prod (signVec N))
      ≤ 2 * ∫ ω, ‖∑ i, X i ω‖ ∂μ := by
  have hνp : ∀ i, IsProbabilityMeasure (μ.map (X i)) :=
    fun i => μ.isProbabilityMeasure_map (hX_meas i).aemeasurable
  have hν_int : ∀ i, Integrable id (μ.map (X i)) := fun i =>
    (integrable_map_measure aestronglyMeasurable_id (hX_meas i).aemeasurable).mpr
      (by simpa using hX_int i)
  have hν_mean : ∀ i, ∫ z, z ∂(μ.map (X i)) = 0 := fun i => by
    rw [integral_map (hX_meas i).aemeasurable (f := fun z : E => z) aestronglyMeasurable_id]
    simpa using hX_mean i
  have hG1 : AEStronglyMeasurable (fun y : Fin N → E => ‖∑ i, y i‖)
      (Measure.pi fun i => μ.map (X i)) := by
    have hm : Measurable (fun y : Fin N → E => ∑ i, y i) :=
      Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
    exact hm.aestronglyMeasurable.norm
  have hG2 : AEStronglyMeasurable
      (fun q : (Fin N → E) × (Fin N → ℝ) => ‖∑ i, q.2 i • q.1 i‖)
      ((Measure.pi fun i => μ.map (X i)).prod (signVec N)) := by
    have hm : Measurable (fun q : (Fin N → E) × (Fin N → ℝ) => ∑ i, q.2 i • q.1 i) := by
      apply Finset.measurable_sum
      intro i _
      exact ((measurable_pi_apply i).comp measurable_snd).smul
        ((measurable_pi_apply i).comp measurable_fst)
    exact hm.aestronglyMeasurable.norm
  have hLHS : ∫ ω, ‖∑ i, X i ω‖ ∂μ
      = ∫ y, ‖∑ i, y i‖ ∂(Measure.pi fun i => μ.map (X i)) := by
    have h := integral_eq_integral_pi_map (μ := μ) (X := X)
      (fun i => (hX_meas i).aemeasurable) hX_indep (G := fun y => ‖∑ i, y i‖) hG1
    simpa using h
  have hRHS : ∫ p, ‖∑ i, p.2 i • X i p.1‖ ∂(μ.prod (signVec N))
      = ∫ q, ‖∑ i, q.2 i • q.1 i‖ ∂((Measure.pi fun i => μ.map (X i)).prod (signVec N)) := by
    have h := integral_prod_eq_integral_pi_prod (μ := μ) hX_meas hX_indep (ρ := signVec N)
      (G := fun q => ‖∑ i, q.2 i • q.1 i‖) hG2
    simpa using h
  rw [hRHS, hLHS]
  exact symmetrization_lower_pi (fun i => μ.map (X i)) hν_int hν_mean

end StatLean.ConcentrationInequalities

end

section
/- Source module StatLean.ConcentrationInequalities.ForMathlib.GaussianAbsMoment -/

/-!
# Absolute first moment of the standard Gaussian

For $g \sim N(0,1)$,
$$ \mathbb{E}\,|g| \;=\; \sqrt{\tfrac{2}{\pi}}, $$
an exact equality (not an inequality). Absent from Mathlib at our pin
(verified); Mathlib-only imports — candidate upstream. This is the source of
the sharp constant $\sqrt{2\pi} = 2\sqrt{\pi/2}$ (the book's display constant
$3$) in the Gaussian symmetrization Lemma 6.6.2 (upper bound).

**Reference.** Roman Vershynin, *High-Dimensional Probability*, 2nd ed.,
Cambridge University Press, §6.6, p. 185 ($\mathbb{E}|g_i| = \sqrt{2/\pi}$ in
the proof of Lemma 6.6.2).

**Proof formalization notes.** Route: unfold `gaussianReal 0 1` as
`withDensity` of `gaussianPDFReal` (variance ≠ 0 branch), split
$\int_{\mathbb{R}} |x|\,\varphi(x)\,dx$ at $0$ by evenness into
$2\int_0^\infty x\,\varphi(x)\,dx$, and evaluate the improper integral of
$x e^{-x^2/2}$ over `Ioi 0` by the antiderivative $-e^{-x^2/2}$
(`integral_Ioi_of_hasDerivAt_of_tendsto`); several `toReal`/`ofReal`
conversions on the density are expected. Integrability from
`memLp_id_gaussianReal` at `p = 1`.

**Bibliographic comments.** The half-normal mean $\sqrt{2/\pi}$ is classical
(the first absolute moment of the normal law appears already in Gauss's
*Theoria motus*, 1809, and the folded-normal literature); it is standard
material and not attributable to a research paper.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace StatLean.ConcentrationInequalities

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `|g|` is integrable for `g ∼ N(0,1)`. -/
-- LEAN-ONLY: via `memLp_id_gaussianReal` at `p = 1`; no book content.
theorem integrable_abs_id_gaussianReal :
    Integrable (fun x => |x|) (gaussianReal 0 1) := by
  have h : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal' 1 (by simp))
  simpa using h.abs

/-- **Absolute first moment of the standard Gaussian** (HDP §6.6, p. 185):
`E|g| = √(2/π)`, an exact equality. -/
theorem integral_abs_id_gaussianReal :
    ∫ x, |x| ∂(gaussianReal 0 1) = Real.sqrt (2 / Real.pi) := by
  -- Rewrite the Gaussian integral as a weighted volume integral against the pdf.
  rw [integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) (by norm_num)]
  simp only [smul_eq_mul]
  -- The pdf `φ(x) = (√(2π))⁻¹ · exp(-x²/2)`.
  have hpdf : ∀ x : ℝ,
      gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * x ^ 2) := by
    intro x
    simp only [gaussianPDFReal_def]
    have h1 : Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)) = Real.sqrt (2 * Real.pi) := by
      norm_num
    have h2 : (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) = -(1 / 2) * x ^ 2 := by
      push_cast; ring
    rw [h1, h2]
  -- `x · exp(-x²/2)` is integrable on the whole line (a Gaussian moment).
  have hXexp : Integrable (fun x : ℝ => x * Real.exp (-(1 / 2) * x ^ 2)) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := 1) (by norm_num)
    simpa [Real.rpow_one] using h
  -- Integrability of the two antiderivative-derivatives and of the full integrand.
  have hEvalInt : Integrable (fun x : ℝ => (-(Real.sqrt (2 * Real.pi))⁻¹)
      * (Real.exp (-(1 / 2) * x ^ 2) * (-x))) :=
    (hXexp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr
      (Filter.Eventually.of_forall (fun x => by ring))
  have hEvalGInt : Integrable (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹
      * (Real.exp (-(1 / 2) * x ^ 2) * (-x))) :=
    (hXexp.const_mul (-(Real.sqrt (2 * Real.pi))⁻¹)).congr
      (Filter.Eventually.of_forall (fun x => by ring))
  have hAbsXexp : Integrable (fun x : ℝ => |x| * Real.exp (-(1 / 2) * x ^ 2)) :=
    hXexp.abs.congr (Filter.Eventually.of_forall
      (fun x => by simp only [abs_mul, abs_of_nonneg (Real.exp_pos _).le]))
  have hf_int : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * |x|) :=
    (hAbsXexp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr
      (Filter.Eventually.of_forall (fun x => by simp only [hpdf]; ring))
  -- Derivative of `exp(-x²/2)`.
  have hE_deriv : ∀ x : ℝ, HasDerivAt (fun x => Real.exp (-(1 / 2) * x ^ 2))
      (Real.exp (-(1 / 2) * x ^ 2) * (-x)) x := by
    intro x
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hin : HasDerivAt (fun x : ℝ => -(1 / 2) * x ^ 2) (-x) x := by
      have h := h2.const_mul (-(1 / 2 : ℝ))
      rw [show (-(1 / 2 : ℝ)) * (2 * x) = -x from by ring] at h
      exact h
    exact hin.exp
  -- Limits at ±∞.
  have hExp_top : Filter.Tendsto (fun x : ℝ => Real.exp (-(1 / 2) * x ^ 2))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => -(1 / 2) * x ^ 2) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) (Filter.tendsto_pow_atTop (by norm_num))
    exact Real.tendsto_exp_atBot.comp h1
  have hExp_bot : Filter.Tendsto (fun x : ℝ => Real.exp (-(1 / 2) * x ^ 2))
      Filter.atBot (nhds 0) := by
    have hx2 : Filter.Tendsto (fun x : ℝ => x ^ 2) Filter.atBot Filter.atTop := by
      have hpow : Filter.Tendsto (fun x : ℝ => x ^ 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_pow_atTop (by norm_num)
      have := hpow.comp (Filter.tendsto_neg_atBot_atTop (G := ℝ))
      simpa only [Function.comp_def, neg_sq] using this
    have h1 : Filter.Tendsto (fun x : ℝ => -(1 / 2) * x ^ 2) Filter.atBot Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) hx2
    exact Real.tendsto_exp_atBot.comp h1
  have hF_top : Filter.Tendsto (fun x : ℝ => (-(Real.sqrt (2 * Real.pi))⁻¹)
      * Real.exp (-(1 / 2) * x ^ 2)) Filter.atTop (nhds 0) := by
    simpa using hExp_top.const_mul (-(Real.sqrt (2 * Real.pi))⁻¹)
  have hG_bot : Filter.Tendsto (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹
      * Real.exp (-(1 / 2) * x ^ 2)) Filter.atBot (nhds 0) := by
    simpa using hExp_bot.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  -- The two half-line integrals both evaluate to `(√(2π))⁻¹`.
  have hIoival : ∫ x in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 x * |x|
      = (Real.sqrt (2 * Real.pi))⁻¹ := by
    have hEq : Set.EqOn (fun x => gaussianPDFReal 0 1 x * |x|)
        (fun x => (-(Real.sqrt (2 * Real.pi))⁻¹) * (Real.exp (-(1 / 2) * x ^ 2) * (-x)))
        (Set.Ioi 0) := by
      intro x hx
      have hxpos : (0 : ℝ) < x := hx
      simp only [hpdf x, abs_of_nonneg hxpos.le]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hEq,
      integral_Ioi_of_hasDerivAt_of_tendsto'
        (f := fun x => (-(Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-(1 / 2) * x ^ 2))
        (fun x _ => (hE_deriv x).const_mul (-(Real.sqrt (2 * Real.pi))⁻¹))
        hEvalInt.integrableOn hF_top]
    simp
  have hIicval : ∫ x in Set.Iic (0 : ℝ), gaussianPDFReal 0 1 x * |x|
      = (Real.sqrt (2 * Real.pi))⁻¹ := by
    have hEq : Set.EqOn (fun x => gaussianPDFReal 0 1 x * |x|)
        (fun x => (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(1 / 2) * x ^ 2) * (-x)))
        (Set.Iic 0) := by
      intro x hx
      have hxnp : x ≤ 0 := hx
      simp only [hpdf x, abs_of_nonpos hxnp]; ring
    rw [setIntegral_congr_fun measurableSet_Iic hEq,
      integral_Iic_of_hasDerivAt_of_tendsto'
        (f := fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * x ^ 2))
        (fun x _ => (hE_deriv x).const_mul (Real.sqrt (2 * Real.pi))⁻¹)
        hEvalGInt.integrableOn hG_bot]
    simp
  -- Split the line integral at `0` and combine.
  rw [← integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hf_int, Set.compl_Iic,
    hIicval, hIoival]
  -- `2·(√(2π))⁻¹ = √(2/π)`.
  have hs : (0 : ℝ) < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [← two_mul, ← div_eq_mul_inv, div_eq_iff hs.ne', ← Real.sqrt_mul (by positivity),
    show (2 / Real.pi) * (2 * Real.pi) = 4 by field_simp; ring,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end StatLean.ConcentrationInequalities

end

section
/- Source module StatLean.ConcentrationInequalities.SubGaussian.Defs -/

/-!
# Sub-Gaussian random variables — definition

A random variable $X$ is *sub-Gaussian with variance proxy $\sigma^2$* if its
centered moment generating function is dominated by that of a centered Gaussian
with variance $\sigma^2$:
$$ \mathbb{E}\bigl[\exp\bigl(\lambda (X - \mathbb{E} X)\bigr)\bigr]
   \le \exp\!\left(\frac{\lambda^2 \sigma^2}{2}\right)
   \qquad \text{for all } \lambda \in \mathbb{R}. $$
Equivalently, the tails of $X$ decay at least as fast as those of a Gaussian.
This is the foundational object of the concentration-inequalities area: Markov /
Chernoff bounds, Gaussian-type tail bounds, Hoeffding's inequality, and the
maximal inequalities are all derived from this single MGF condition.

**Reference.** Junwei Lu, *Big Data Analysis*, Springer Nature Switzerland, 2025
(ISBN 978-3-032-03160-0), Chapter 4 (Concentration Inequalities), §4.2,
Definition 4.1 (Sub-Gaussian). The Lean statement matches the book's
centered-MGF definition with variance proxy $\sigma^2$.

**Proof formalization notes.** We formalize `IsSubGaussian` as a thin bridge to
Mathlib's `ProbabilityTheory.HasSubgaussianMGF` applied to the **centered**
variable $X - \mathbb{E}[X]$. Mathlib's predicate bounds the *raw* MGF
(`mgf X μ t ≤ exp (c t²/2)`, via `cgf_le`); centering by the Bochner mean
$\int X \, d\mu$ recovers the textbook form and immediately inherits the Mathlib
MGF / Chernoff / Hoeffding / Azuma toolkit. Edge behavior: for non-integrable
$X$ the Bochner integral is Mathlib's junk value $0$, so the definition reduces
to the un-centered Mathlib predicate. `isSubGaussian_iff` records that
`IsSubGaussian` is definitionally this centered `HasSubgaussianMGF`. The
textbook theorems (Markov, Chernoff, tails, Hoeffding, …) live in sibling files
and consume `IsSubGaussian`; concept files never import assembly files.

**Bibliographic comments.** The notion of a sub-Gaussian random variable is
classical folklore with no single seminal origin. The terminology and the
defining MGF bound trace to J.-P. Kahane, "Propriétés locales des fonctions à
séries de Fourier aléatoires," *Studia Mathematica* 19 (1960), 1–25, and the
systematic study to V. V. Buldygin and Yu. V. Kozachenko, "Sub-Gaussian random
variables," *Ukrainian Mathematical Journal* 32 (1980), 483–489. The
variance-proxy MGF formulation used here is the standard modern synthesis (see
also Wainwright, *High-Dimensional Statistics*, 2019, §2.1.2, Def. 2.2;
Boucheron, Lugosi & Massart, *Concentration Inequalities*, 2013, §2.3); no
attribution to a single research paper is appropriate.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace StatLean.ConcentrationInequalities

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `IsSubGaussian X σ2 μ`: the random variable `X` is sub-Gaussian with variance
proxy `σ2` under the measure `μ`, i.e. its centered moment generating function
satisfies `E[exp(λ (X − E[X]))] ≤ exp(λ² σ2 / 2)` for every `λ ∈ ℝ`
(Lu-BDA §4.2, Definition 4.1 (Sub-Gaussian)).

Implemented as `ProbabilityTheory.HasSubgaussianMGF` of the centered variable
`fun ω => X ω − ∫ x, X x ∂μ`. The mean `∫ x, X x ∂μ` is the Bochner integral of
`X`; for non-integrable `X` it is `0` (Mathlib's junk value), in which case this
reduces to the un-centered Mathlib predicate. -/
def IsSubGaussian (X : Ω → ℝ) (σ2 : ℝ≥0) (μ : Measure Ω := by volume_tac) : Prop :=
  HasSubgaussianMGF (fun ω => X ω - ∫ x, X x ∂μ) σ2 μ

/-- Unfolding lemma: `IsSubGaussian` is definitionally the centered
`HasSubgaussianMGF`. -/
theorem isSubGaussian_iff {X : Ω → ℝ} {σ2 : ℝ≥0} {μ : Measure Ω} :
    IsSubGaussian X σ2 μ ↔ HasSubgaussianMGF (fun ω => X ω - ∫ x, X x ∂μ) σ2 μ :=
  Iff.rfl

end StatLean.ConcentrationInequalities

end

section
/- Source module StatLean.ConcentrationInequalities.Symmetrization.GaussianVector -/

/-!
# The canonical standard Gaussian vector

The joint law of $N$ i.i.d. standard Gaussians $g_1, \dots, g_N \sim N(0,1)$,
realized as the product measure
$$ \mathrm{gaussVec}\,N \;=\; \bigl(N(0,1)\bigr)^{\otimes N}
   \quad\text{on } \mathrm{Fin}\,N \to \mathbb{R}, $$
with its coordinate API: coordinate marginals are measure-preserving
evaluations; coordinates are integrable, mean zero, with
$\mathbb{E}|g_i| = \sqrt{2/\pi}$; and each coordinate (and its negation) is
sub-Gaussian with variance proxy $1$. The Gaussian analogue of
`Rademacher.lean`, consumed by `GaussianMax.lean` and `Gaussian.lean`.

**Reference.** Roman Vershynin, *High-Dimensional Probability*, 2nd ed.,
Cambridge University Press, §6.6 ($g_1,\dots,g_N$ i.i.d. $N(0,1)$, Lemma
6.6.2); the Gaussian-is-sub-Gaussian bridge is §2.5 (Example 2.5.8 with
$\sigma^2 = 1$).

**Proof formalization notes.** The MGF bridge
`hasSubgaussianMGF_eval_gaussVec` is *sharp* (the Gaussian MGF equals the
sub-Gaussian bound): route `mgf_gaussianReal` + `mgf_map`/`mgf_id_map` +
`integrable_exp_mul_gaussianReal` + `MeasurePreserving.integrable_comp` along
`measurePreserving_eval` (all pin-verified), then our centered `IsSubGaussian`
via mean zero; negation by `HasSubgaussianMGF.neg`. The abs-moment lemma
transports `ForMathlib/GaussianAbsMoment` along the coordinate evaluation.
Edge behavior: all statements are per-coordinate, so `N = 0` is vacuous.

**Bibliographic comments.** Gaussian multipliers as the comparison class for
Rademacher sums are classical Banach-space probability (Ledoux–Talagrand,
*Probability in Banach Spaces*, 1991, Ch. 4); the sub-Gaussian bridging facts
are standard.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace StatLean.ConcentrationInequalities

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **The canonical Gaussian vector** (HDP §6.6): the joint law of `N` i.i.d.
standard Gaussians, as the `N`-fold product of `gaussianReal 0 1` on
`Fin N → ℝ`. Edge behavior: `N = 0` gives the Dirac mass at the empty
function. -/
noncomputable def gaussVec (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ => ProbabilityTheory.gaussianReal 0 1

instance (N : ℕ) : IsProbabilityMeasure (gaussVec N) := by
  unfold gaussVec; infer_instance

/-- Each coordinate of the Gaussian vector is a standard Gaussian. -/
-- LEAN-ONLY: coordinate marginal of the product measure; no book content.
theorem measurePreserving_eval_gaussVec (N : ℕ) (i : Fin N) :
    MeasurePreserving (fun g => g i) (gaussVec N) (gaussianReal 0 1) := by
  rw [gaussVec]
  exact MeasureTheory.measurePreserving_eval (μ := fun _ => gaussianReal 0 1) i

/-- Coordinates of the Gaussian vector are integrable. -/
-- LEAN-ONLY: `memLp_id_gaussianReal` transported along the coordinate eval.
theorem integrable_eval_gaussVec (N : ℕ) (i : Fin N) :
    Integrable (fun g => g i) (gaussVec N) := by
  have hid : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal' 1 (by simp))
  simpa using (measurePreserving_eval_gaussVec N i).integrable_comp_of_integrable hid

/-- Coordinates of the Gaussian vector are mean zero (HDP §6.6). -/
theorem integral_eval_gaussVec (N : ℕ) (i : Fin N) :
    ∫ g, g i ∂(gaussVec N) = 0 := by
  have hmap := integral_map (μ := gaussVec N) (φ := fun g : Fin N → ℝ => g i)
    (f := fun x : ℝ => x) (measurable_pi_apply i).aemeasurable (by fun_prop)
  rw [(measurePreserving_eval_gaussVec N i).map_eq] at hmap
  try simp only [] at hmap
  rw [← hmap]
  exact integral_id_gaussianReal

/-- `E|gᵢ| = √(2/π)` for each coordinate (HDP §6.6, p. 185); transport of
`integral_abs_id_gaussianReal` along the coordinate evaluation. -/
theorem integral_abs_eval_gaussVec (N : ℕ) (i : Fin N) :
    ∫ g, |g i| ∂(gaussVec N) = Real.sqrt (2 / Real.pi) := by
  have hmap := integral_map (μ := gaussVec N) (φ := fun g : Fin N → ℝ => g i)
    (f := fun x : ℝ => |x|) (measurable_pi_apply i).aemeasurable (by fun_prop)
  rw [(measurePreserving_eval_gaussVec N i).map_eq] at hmap
  try simp only [] at hmap
  rw [← hmap]
  exact integral_abs_id_gaussianReal

/-- Each coordinate has the sub-Gaussian MGF bound with proxy `1` — sharp,
since the Gaussian MGF *equals* `exp(t²/2)`. -/
-- LEAN-ONLY: MGF bridge via `mgf_gaussianReal`; no scope change.
theorem hasSubgaussianMGF_eval_gaussVec (N : ℕ) (i : Fin N) :
    HasSubgaussianMGF (fun g => g i) 1 (gaussVec N) := by
  have haem : AEMeasurable (fun g : Fin N → ℝ => g i) (gaussVec N) :=
    (measurable_pi_apply i).aemeasurable
  rw [← HasSubgaussianMGF.id_map_iff haem, (measurePreserving_eval_gaussVec N i).map_eq]
  refine ⟨fun t => ?_, fun t => ?_⟩
  · exact integrable_exp_mul_gaussianReal t
  · rw [mgf_id_gaussianReal]; simp

/-- Each coordinate of the Gaussian vector is sub-Gaussian with variance
proxy `1` (HDP §2.5, Gaussian is sub-Gaussian). -/
theorem isSubGaussian_eval_gaussVec (N : ℕ) (i : Fin N) :
    IsSubGaussian (fun g => g i) 1 (gaussVec N) := by
  unfold IsSubGaussian
  rw [integral_eval_gaussVec]
  simpa using hasSubgaussianMGF_eval_gaussVec N i

/-- Negated coordinates are sub-Gaussian with the same proxy. -/
-- LEAN-ONLY: `HasSubgaussianMGF.neg`; feeds the two-sided max in GaussianMax.
theorem isSubGaussian_neg_eval_gaussVec (N : ℕ) (i : Fin N) :
    IsSubGaussian (fun g => -g i) 1 (gaussVec N) := by
  unfold IsSubGaussian
  have hneg : ∫ g, -g i ∂(gaussVec N) = 0 := by
    rw [integral_neg, integral_eval_gaussVec, neg_zero]
  rw [hneg]
  simpa using! (hasSubgaussianMGF_eval_gaussVec N i).neg

/-- The coordinates of the canonical Gaussian vector are independent
(HDP §6.6: `g₁, …, g_N` independent). -/
-- LEAN-ONLY: coordinates of `Measure.pi` are independent; via `iIndepFun_pi`.
theorem iIndepFun_eval_gaussVec (N : ℕ) :
    ProbabilityTheory.iIndepFun (fun (i : Fin N) (g : Fin N → ℝ) => g i)
      (gaussVec N) := by
  rw [gaussVec]
  exact iIndepFun_pi (X := fun _ => (id : ℝ → ℝ)) (fun i => measurable_id.aemeasurable)

end StatLean.ConcentrationInequalities

end

section
/- Source module StatLean.ConcentrationInequalities.SubGaussian.TailBounds -/

/-!
# Two-Sided Tail Probability for Sub-Gaussian Random Variables

Let $X$ be a sub-Gaussian random variable with variance proxy $\sigma^2$ under a
measure $\mu$, and write $\mathbb{E}X = \int X \, d\mu$ for its mean. Then for
every $t \ge 0$:

* **One-sided (Chernoff) tail.** The right deviation satisfies
  $$\mu\bigl(\{t < X - \mathbb{E}X\}\bigr) \le \exp\!\Bigl(-\frac{t^2}{2\sigma^2}\Bigr).$$
  This is the right-tail step used inside the book's proof of the two-sided form.
* **Two-sided tail.** The absolute deviation satisfies
  $$\mu\bigl(\{t < |X - \mathbb{E}X|\}\bigr) \le 2\exp\!\Bigl(-\frac{t^2}{2\sigma^2}\Bigr).$$

The first statement is formalized as `IsSubGaussian.measure_sub_integral_lt_le`
and the second (the headline theorem) as
`IsSubGaussian.measure_abs_sub_integral_lt_le`.

**Added/changed hypotheses.** The book states both bounds for $t > 0$; we use the
weaker hypothesis $t \ge 0$, which yields a (formally) stronger statement (the
$t = 0$ case is trivially true). The strict inequality $t < \cdot$ on the event is
faithful to the book.

**Reference.** Junwei Lu, *Big Data Analysis*, Springer Nature Switzerland, 2025
(ISBN 978-3-032-03160-0). Chapter 4 (Concentration Inequalities),
§4.2 (Sub-Gaussian Random Variables), Theorem 4.5 (Two-Sided Tail Probability).

**Proof formalization notes.**
Both theorems consume `IsSubGaussian X σ² μ` from
`StatLean/ConcentrationInequalities/SubGaussian/Defs.lean` and reduce to
Mathlib's `ProbabilityTheory.HasSubgaussianMGF.measure_ge_le` applied to the
centered variable `X − ∫ X dμ`, and (for the left tail) to its negation via
`ProbabilityTheory.HasSubgaussianMGF.neg`. The two-sided form decomposes the
event `t < |X − ∫ X dμ|` as `t < (X − ∫ X dμ) ∨ t < −(X − ∫ X dμ)` (via
`lt_abs`) and combines the right- and left-tail bounds with `measure_union_le`.
The book uses strict `>`; we mirror that with `μ {ω | t < ·}`, packaging the
right-hand side as `ENNReal.ofReal` to bridge from Mathlib's `μ.real`-form bound
to the ENNReal-valued measure; the slack between the strict event `{t < y}` and
the closed event `{t ≤ y}` supplied by the brick is absorbed via the inclusion
`{t < y} ⊆ {t ≤ y}`.

No `IsFiniteMeasure μ` typeclass is assumed at the user surface: the
`HasSubgaussianMGF` predicate embedded in `IsSubGaussian` already forces it,
since integrability of `exp(0 · (X − ∫ X dμ)) = 1` is equivalent to
`IsFiniteMeasure μ`. We derive it as a private lemma and use it internally to
obtain `μ S ≠ ∞` for the `μ.real → μ` conversion.

**Bibliographic comments.**
The two-sided sub-Gaussian tail bound is folklore: it follows immediately from
the defining moment-generating-function bound by an optimized Chernoff argument
and a union bound over the two tails, and has no single seminal origin. The
modern axiomatic theory of sub-Gaussian random variables — the equivalence of
the MGF bound, the tail bound, and the Orlicz-norm characterization — was
systematized by V. V. Buldygin and Yu. V. Kozachenko, "Sub-Gaussian random
variables," *Ukrainian Mathematical Journal* **32** (1980), 483–489. The
underlying technique traces to J.-P. Kahane's study of sub-Gaussian series and
ultimately to the Chernoff/Cramér large-deviation bound. Standard textbook
treatments include M. J. Wainwright, *High-Dimensional Statistics: A
Non-Asymptotic Viewpoint* (Cambridge University Press, 2019), §2.1, and
R. Vershynin, *High-Dimensional Probability* (Cambridge University Press, 2018),
§2.5.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace StatLean.ConcentrationInequalities

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `IsSubGaussian` forces the underlying measure to be finite: the
integrability of `exp(0 · (X − ∫ X dμ)) = 1` packaged inside
`HasSubgaussianMGF` is equivalent to `IsFiniteMeasure μ`. -/
private lemma IsSubGaussian.isFiniteMeasure
    {X : Ω → ℝ} {σ2 : ℝ≥0} {μ : Measure Ω} (hX : IsSubGaussian X σ2 μ) :
    IsFiniteMeasure μ := by
  have h := (isSubGaussian_iff.mp hX).integrable_exp_mul 0
  simp only [zero_mul, Real.exp_zero] at h
  exact (integrable_const_iff_isFiniteMeasure (one_ne_zero)).mp h

/-- **One-sided sub-Gaussian Chernoff tail** (Lu-BDA §4.2, the right-tail step
used inside the proof of Theorem 4.5 (Two-Sided Tail Probability)).

If `X` is sub-Gaussian with variance proxy `σ²` under `μ`, then for `0 ≤ t`,
`μ {ω | t < X ω − ∫ X dμ} ≤ exp(−t² / (2σ²))`.

Deviation from the book: Lu states the bound for `t > 0`; we use the weaker
`0 ≤ t` to match Mathlib's `HasSubgaussianMGF.measure_ge_le`, yielding a
strictly stronger statement (the `t = 0` case is trivial). The strict
inequality `<` on the event is faithful to the book; the brick gives `≤`, and
the slack is absorbed via the inclusion `{t < y} ⊆ {t ≤ y}`. -/
theorem IsSubGaussian.measure_sub_integral_lt_le
    {X : Ω → ℝ} {σ2 : ℝ≥0} {μ : Measure Ω}
    (hX : IsSubGaussian X σ2 μ)
    -- USER-INPUT: 0 ≤ t (book: t > 0); Lu-BDA §4.2 Theorem 4.5
    {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | t < X ω - ∫ x, X x ∂μ}
      ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * σ2))) := by
  have := hX.isFiniteMeasure
  have hsg : HasSubgaussianMGF (fun ω => X ω - ∫ x, X x ∂μ) σ2 μ :=
    isSubGaussian_iff.mp hX
  have hbrick :
      μ.real {ω | t ≤ X ω - ∫ x, X x ∂μ} ≤ Real.exp (-t ^ 2 / (2 * σ2)) :=
    hsg.measure_ge_le ht
  have hsub : {ω | t < X ω - ∫ x, X x ∂μ}
      ⊆ {ω | t ≤ X ω - ∫ x, X x ∂μ} := by
    intro ω hω
    have hω' : t < X ω - ∫ x, X x ∂μ := hω
    exact hω'.le
  calc μ {ω | t < X ω - ∫ x, X x ∂μ}
      ≤ μ {ω | t ≤ X ω - ∫ x, X x ∂μ} := measure_mono hsub
    _ ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * σ2))) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
        exact ENNReal.ofReal_le_ofReal hbrick

/-- **Two-Sided Tail Probability** for sub-Gaussian variables
(Lu-BDA §4.2, Theorem 4.5 (Two-Sided Tail Probability)).

If `X` is sub-Gaussian with variance proxy `σ²` under `μ`, then for `0 ≤ t`,
`μ {ω | t < |X ω − ∫ X dμ|} ≤ 2 · exp(−t² / (2σ²))`.

Proof (book): `t < |Y|` decomposes as `t < Y ∨ t < −Y` (`lt_abs`); apply the
one-sided Chernoff bound `HasSubgaussianMGF.measure_ge_le` to `Y := X − ∫ X dμ`
for the right tail and to `-Y` (via `HasSubgaussianMGF.neg`) for the left
tail; combine with `measure_union_le`.

Deviation from the book: Lu states the bound for `t > 0`; we use the weaker
`0 ≤ t` to match Mathlib's brick. -/
theorem IsSubGaussian.measure_abs_sub_integral_lt_le
    {X : Ω → ℝ} {σ2 : ℝ≥0} {μ : Measure Ω}
    (hX : IsSubGaussian X σ2 μ)
    -- USER-INPUT: 0 ≤ t (book: t > 0); Lu-BDA §4.2 Theorem 4.5
    {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | t < |X ω - ∫ x, X x ∂μ|}
      ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * σ2))) := by
  have := hX.isFiniteMeasure
  have hsg : HasSubgaussianMGF (fun ω => X ω - ∫ x, X x ∂μ) σ2 μ :=
    isSubGaussian_iff.mp hX
  have hbrickR :
      μ.real {ω | t ≤ X ω - ∫ x, X x ∂μ} ≤ Real.exp (-t ^ 2 / (2 * σ2)) :=
    hsg.measure_ge_le ht
  have hbrickL :
      μ.real {ω | t ≤ -(X ω - ∫ x, X x ∂μ)} ≤ Real.exp (-t ^ 2 / (2 * σ2)) := by
    have h := hsg.neg.measure_ge_le ht
    simpa [Pi.neg_apply] using h
  have hR : μ {ω | t ≤ X ω - ∫ x, X x ∂μ}
      ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * σ2))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hbrickR
  have hL : μ {ω | t ≤ -(X ω - ∫ x, X x ∂μ)}
      ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * σ2))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hbrickL
  have hexp_nn : 0 ≤ Real.exp (-t ^ 2 / (2 * σ2)) := (Real.exp_pos _).le
  have hsub : {ω | t < |X ω - ∫ x, X x ∂μ|}
      ⊆ {ω | t ≤ X ω - ∫ x, X x ∂μ} ∪ {ω | t ≤ -(X ω - ∫ x, X x ∂μ)} := by
    intro ω hω
    have hω' : t < |X ω - ∫ x, X x ∂μ| := hω
    rcases lt_abs.mp hω' with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  calc μ {ω | t < |X ω - ∫ x, X x ∂μ|}
      ≤ μ ({ω | t ≤ X ω - ∫ x, X x ∂μ}
            ∪ {ω | t ≤ -(X ω - ∫ x, X x ∂μ)}) := measure_mono hsub
    _ ≤ μ {ω | t ≤ X ω - ∫ x, X x ∂μ}
          + μ {ω | t ≤ -(X ω - ∫ x, X x ∂μ)} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * σ2)))
          + ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * σ2))) := add_le_add hR hL
    _ = ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * σ2))) := by
        rw [← ENNReal.ofReal_add hexp_nn hexp_nn]
        ring_nf

end StatLean.ConcentrationInequalities

end

section
/- Source module StatLean.ConcentrationInequalities.Maximal.FiniteMaximal -/

/-!
# Finite Maximal Inequality for Sub-Gaussian Variables

Let $X_1, \dots, X_d$ ($d \ge 1$) be (not necessarily independent) sub-Gaussian random
variables with variance proxy $\sigma^2$ and mean zero, $\mathbb{E}[X_j] = 0$ for every
$j$. Then:

* **Tail bound.** For every $t \ge 0$,
  $$\mathbb{P}\!\Big(\max_{1 \le j \le d} X_j > t\Big) \le d\, e^{-t^2/(2\sigma^2)}.$$
* **Expectation bound.** Under a probability measure,
  $$\mathbb{E}\!\Big[\max_{1 \le j \le d} X_j\Big] \le \sigma\sqrt{2\log d}.$$

In the Lean statements the finite maximum is written as the supremum
$\bigvee_{j} X_j$ over the index set $\{1, \dots, d\}$ (the supremum equals the
pointwise maximum once $d \ge 1$), and $\sigma$ is recovered as $\sqrt{\sigma^2}$.

**Deviation from the book.** The book states the tail bound for $t > 0$; we allow
$t \ge 0$ throughout, which is strictly stronger. The book's high-probability form
"$\max_j X_j \le \sigma\sqrt{2\log(d/\delta)}$ with probability at least $1-\delta$" is
the same statement as the tail bound after substituting $\delta = d\,e^{-t^2/(2\sigma^2)}$.

**Reference.** Junwei Lu, *Big Data Analysis*, Springer Nature Switzerland, 2025
(ISBN 978-3-032-03160-0), Chapter 6 (Bernstein and Maximal Inequalities), §6.2,
Theorem 6.2 (Finite Maximal Inequality).
The expectation bound is the first display of the theorem; the tail bound is the union
bound established in its proof.

**Proof formalization notes.**

The tail bound (`tail_max_le`) is proved via a union bound: the event
$\{\max_j X_j > t\}$ is the union of the events $\{X_j > t\}$, each bounded by
$e^{-t^2/(2\sigma^2)}$ via `IsSubGaussian.measure_sub_integral_lt_le` (centeredness
kills the $-\int X_j$ shift).

The expectation bound (`expectation_max_le`) uses the Jensen + MGF argument: for
$\lambda > 0$,
$$e^{\lambda\,\mathbb{E}[\max]} \le \mathbb{E}[e^{\lambda\max}]
  \le \sum_j \mathbb{E}[e^{\lambda X_j}] \le d\, e^{\sigma^2\lambda^2/2}.$$
Taking logs and dividing by $\lambda$ gives
$\mathbb{E}[\max] \le \tfrac{\log d}{\lambda} + \tfrac{\sigma^2\lambda}{2}$; optimising
at $\lambda^\star = \sqrt{2\log d / \sigma^2}$ yields $\sigma\sqrt{2\log d}$. Two corner
cases are handled separately: $\sigma^2 = 0$ forces each $X_j = 0$ a.e. (sub-Gaussian
with proxy $0$), and $d = 1$ gives $\max = X_0$ with $\mathbb{E}[X_0] = 0$ and
$\sqrt{2\log 1} = 0$; both reduce to $0 \le 0$.

**Bibliographic comments.** This is a folklore result with no single seminal origin; it
is the prototype of the maximal-inequality-via-MGF argument. A standard modern
reference is S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A
Nonasymptotic Theory of Independence*, Oxford University Press, 2013, §2.5 (the maximal
inequality $\mathbb{E}[\max_j X_j] \le \sqrt{2v\log d}$ for sub-Gaussian variables with
variance factor $v$). The same bound appears in P. Massart, *Concentration Inequalities
and Model Selection*, Lecture Notes in Mathematics 1896, Springer, 2007. The argument
goes back to the classical Cramér–Chernoff method applied to the maximum and is not
attributable to a single research paper.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace StatLean.ConcentrationInequalities

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### Tail bound -/

/-- **Finite Maximal Inequality — tail bound** (Lu-BDA §6.2, Theorem 6.2).

Given `d ≥ 1` random variables, each sub-Gaussian with variance proxy `σ²` and
centered (`E[X_j] = 0`), and `t ≥ 0`:
```
μ {ω | t < ⨆ j : Fin d, X j ω} ≤ ENNReal.ofReal (d · exp(−t²/(2σ²)))
```

The finite max is expressed as `⨆ j : Fin d, X j ω` (the `iSup` equals the pointwise
maximum for `d ≥ 1`).

Proof: union bound (`measure_iUnion_fintype_le`) + per-`j` sub-Gaussian Chernoff tail
(`IsSubGaussian.measure_sub_integral_lt_le`; centeredness kills the `−∫ X_j` shift). -/
theorem tail_max_le
    {d : ℕ} [NeZero d] {μ : Measure Ω} {σ2 : ℝ≥0}
    {X : Fin d → Ω → ℝ}
    -- USER-INPUT: E[X_j] = 0; Lu-BDA §6.2, Theorem 6.2
    (hcenter : ∀ j, ∫ x, X j x ∂μ = 0)
    -- USER-INPUT: X_j is sub-Gaussian with variance proxy σ²; Lu-BDA §6.2, Theorem 6.2
    (hX : ∀ j, IsSubGaussian (X j) σ2 μ)
    -- USER-INPUT: 0 ≤ t (book: t > 0); Lu-BDA §6.2, Theorem 6.2
    {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | t < ⨆ j, X j ω}
      ≤ ENNReal.ofReal ((d : ℝ) * Real.exp (-t ^ 2 / (2 * ↑σ2))) := by
  -- `Fin d` is nonempty since d ≥ 1.
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_neZero d)
  -- The range of `j ↦ X j ω` is finite hence bounded above, for every fixed `ω`.
  have hbdd : ∀ ω, BddAbove (Set.range (fun j => X j ω)) := fun ω =>
    Finite.bddAbove_range _
  -- Step 1: Rewrite `{ω | t < ⨆ j, X j ω}` as the union `⋃ j, {ω | t < X j ω}`.
  have heq : {ω | t < ⨆ j, X j ω} = ⋃ j, {ω | t < X j ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h => (lt_ciSup_iff (hbdd ω)).mp h,
           fun ⟨j, hj⟩ => lt_of_lt_of_le hj (le_ciSup (hbdd ω) j)⟩
  rw [heq]
  -- Step 2: Union bound + per-j Chernoff tail.
  calc μ (⋃ j, {ω | t < X j ω})
      ≤ ∑ j : Fin d, μ {ω | t < X j ω} :=
          measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : Fin d, ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * ↑σ2))) := by
          apply Finset.sum_le_sum
          intro j _
          -- Centeredness: X j ω - ∫ X j ∂μ = X j ω - 0 = X j ω.
          have hj := (hX j).measure_sub_integral_lt_le ht
          simp only [hcenter j, sub_zero] at hj
          exact hj
    _ = ENNReal.ofReal ((d : ℝ) * Real.exp (-t ^ 2 / (2 * ↑σ2))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          -- d • ENNReal.ofReal e = ENNReal.ofReal (d * e)
          rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul]

/-! ### Expectation bound — private helpers -/

/-- The pointwise finite iSup of integrable functions is integrable, dominated by
the sum of absolute values. -/
private lemma integrable_ciSup_fin
    {d : ℕ} [NeZero d] {μ : Measure Ω}
    {X : Fin d → Ω → ℝ} (hX : ∀ j, Integrable (X j) μ) :
    Integrable (fun ω => ⨆ j, X j ω) μ := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_neZero d)
  apply Integrable.mono' (g := fun ω => ∑ j : Fin d, ‖X j ω‖)
  · exact integrable_finsetSum _ (fun j _ => (hX j).norm)
  · exact (AEMeasurable.iSup
      (fun j => (hX j).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  · filter_upwards with ω
    simp only [Real.norm_eq_abs]
    have hbdd : BddAbove (Set.range (fun j => X j ω)) := Finite.bddAbove_range _
    have h1 : ⨆ j, X j ω ≤ ∑ j : Fin d, |X j ω| :=
      ciSup_le fun j =>
        (le_abs_self _).trans
          (Finset.single_le_sum (f := fun k => |X k ω|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
    have h2 : -(⨆ j, X j ω) ≤ ∑ j : Fin d, |X j ω| :=
      calc -(⨆ j, X j ω)
          ≤ -(X 0 ω) := neg_le_neg (le_ciSup hbdd 0)
        _ ≤ |X 0 ω| := by rw [← abs_neg]; exact le_abs_self _
        _ ≤ ∑ j : Fin d, |X j ω| :=
            Finset.single_le_sum (f := fun k => |X k ω|)
                (fun _ _ => abs_nonneg _) (Finset.mem_univ 0)
    exact abs_le.mpr ⟨by linarith, h1⟩

/-- For `lam > 0` and any function `f : Fin d → ℝ`, `exp(lam · sup_j f j) ≤ ∑_j exp(lam · f j)`.
The max is achieved at some `j₀`, and one term in
the sum equals it while all others are positive. -/
private lemma exp_mul_ciSup_le_sum_exp
    {d : ℕ} [NeZero d] {lam : ℝ} (hlam : 0 < lam) (f : Fin d → ℝ) :
    Real.exp (lam * ⨆ j, f j) ≤ ∑ j : Fin d, Real.exp (lam * f j) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_neZero d)
  obtain ⟨j0, _, hj0⟩ := Finset.exists_max_image Finset.univ f ⟨0, Finset.mem_univ _⟩
  have hmax : ⨆ j, f j = f j0 := le_antisymm
    (ciSup_le fun j => hj0 j (Finset.mem_univ j))
    (le_ciSup (Finite.bddAbove_range _) j0)
  rw [hmax]
  exact Finset.single_le_sum (f := fun j => Real.exp (lam * f j))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j0)

/-! ### Expectation bound -/

/-- **Finite Maximal Inequality — expectation bound** (Lu-BDA §6.2, Theorem 6.2).

Given `d ≥ 1` centered sub-Gaussian random variables with variance proxy `σ²` under a
probability measure `μ`:
```
E[⨆ j : Fin d, X j] ≤ √σ² · √(2 log d)
```

Proof (Lu §6.2): for any `lam > 0`, by Jensen (exp convex, μ probability):
`exp(lam · E[max]) ≤ E[exp(lam · max)] ≤ E[∑_j exp(lam X_j)] = ∑_j mgf(X_j, lam)`;
sub-Gaussian MGF gives `∑_j mgf(X_j, lam) ≤ d · exp(σ² lam²/2)`. Taking log and dividing by
`lam` yields `E[max] ≤ log d / lam + σ² lam / 2`; optimising at `lam* = √(2 log d / σ²)` gives
`σ · √(2 log d)`.

Corner cases: `σ² = 0` → each `X_j = 0` a.e. (sub-Gaussian with proxy 0); `d = 1` → max = X₀ with
`E X₀ = 0` and `√(2 log 1) = 0`. Both give `0 ≤ 0`. -/
theorem expectation_max_le
    {d : ℕ} [NeZero d] {μ : Measure Ω} [IsProbabilityMeasure μ] {σ2 : ℝ≥0}
    {X : Fin d → Ω → ℝ}
    -- USER-INPUT: E[X_j] = 0; Lu-BDA §6.2, Theorem 6.2
    (hcenter : ∀ j, ∫ x, X j x ∂μ = 0)
    -- USER-INPUT: X_j is sub-Gaussian with variance proxy σ²; Lu-BDA §6.2, Theorem 6.2
    (hX : ∀ j, IsSubGaussian (X j) σ2 μ) :
    ∫ ω, ⨆ j, X j ω ∂μ ≤ Real.sqrt (σ2 : ℝ) * Real.sqrt (2 * Real.log d) := by
  -- Convert IsSubGaussian to HasSubgaussianMGF (centering kills the mean shift).
  have hsg : ∀ j, HasSubgaussianMGF (X j) σ2 μ := fun j => by
    have h := isSubGaussian_iff.mp (hX j)
    simp only [hcenter j, sub_zero] at h
    exact h
  -- *** Corner case A: σ² = 0 ***
  -- Each X_j = 0 a.e., so ⨆_j X_j = 0 a.e., and RHS = 0.
  by_cases hσ0 : σ2 = 0
  · have hX0 : ∀ j, X j =ᵐ[μ] 0 := fun j =>
      HasSubgaussianMGF.ae_eq_zero_of_hasSubgaussianMGF_zero (hσ0 ▸ hsg j)
    have hsupr0 : (fun ω => ⨆ j : Fin d, X j ω) =ᵐ[μ] fun _ => (0 : ℝ) := by
      have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_neZero d)
      have hall : ∀ᵐ ω ∂μ, ∀ j : Fin d, X j ω = 0 := ae_all_iff.mpr hX0
      filter_upwards [hall] with ω hω
      simp_rw [hω]
      exact ciSup_const
    simp only [hσ0, NNReal.coe_zero, Real.sqrt_zero, zero_mul]
    have : ∫ ω, ⨆ j : Fin d, X j ω ∂μ = 0 :=
      integral_eq_zero_of_ae hsupr0
    linarith
  -- *** Corner case B: log d ≤ 0 (i.e., d = 1) ***
  -- Max over Fin 1 equals X 0, whose mean is 0. RHS = σ · √(2·0) = 0.
  rcases le_or_gt (Real.log (d : ℝ)) 0 with hlog | hlog
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_neZero d)
    have hd_le_one : (d : ℝ) ≤ 1 := by
      rwa [← Real.log_le_log_iff hd_pos one_pos, Real.log_one]
    have hd1 : d = 1 :=
      Nat.le_antisymm (by exact_mod_cast hd_le_one) (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
    subst hd1
    simp only [Nat.cast_one, Real.log_one, mul_zero, Real.sqrt_zero, mul_zero]
    have : ∀ ω, ⨆ j : Fin 1, X j ω = X 0 ω := fun ω => by
      simp [ciSup_unique]
    simp_rw [this]; linarith [hcenter 0]
  -- *** Main case: log d > 0 and σ² > 0 ***
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_neZero d)
  have hσ_pos : (0 : ℝ) < (σ2 : ℝ) :=
    NNReal.coe_pos.mpr (lt_of_le_of_ne (zero_le) (Ne.symm hσ0))
  -- Integrability pieces not depending on lam.
  have hint_Xj : ∀ j, Integrable (X j) μ := fun j => (hsg j).integrable
  have hint_max : Integrable (fun ω => ⨆ j, X j ω) μ :=
    integrable_ciSup_fin hint_Xj
  -- Choose the optimal multiplier lam = √(2 log d / σ²) > 0.
  -- We parameterise by two helper variables a = √σ², b = √(2 log d) so that lam = b/a.
  set a := Real.sqrt (σ2 : ℝ) with ha_def
  set b := Real.sqrt (2 * Real.log (d : ℝ)) with hb_def
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hσ_pos
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have ha_sq : a ^ 2 = σ2 := Real.sq_sqrt hσ_pos.le
  have hb_sq : b ^ 2 = 2 * Real.log (d : ℝ) := Real.sq_sqrt (by linarith)
  set lam := b / a with hlam_def
  have hlam_pos : 0 < lam := div_pos hb_pos ha_pos
  -- Integrability pieces depending on lam.
  have hint_exp_Xj : ∀ j, Integrable (fun ω => Real.exp (lam * X j ω)) μ :=
    fun j => (hsg j).integrable_exp_mul lam
  -- Integrability of exp(lam · max): dominated by sum of exp(lam · X_j).
  have hint_sum_exp : Integrable (fun ω => ∑ j : Fin d, Real.exp (lam * X j ω)) μ :=
    integrable_finsetSum _ (fun j _ => hint_exp_Xj j)
  have hint_exp_max : Integrable (fun ω => Real.exp (lam * ⨆ j, X j ω)) μ := by
    apply Integrable.mono' hint_sum_exp
    · exact continuous_exp.comp_aestronglyMeasurable
        ((hint_max.const_mul lam).aestronglyMeasurable)
    · filter_upwards with ω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact exp_mul_ciSup_le_sum_exp hlam_pos (fun j => X j ω)
  -- ** Step 1: Jensen's inequality ** exp(lam · E[max]) ≤ E[exp(lam · max)]
  have hJensen : Real.exp (lam * ∫ ω, ⨆ j, X j ω ∂μ) ≤
      ∫ ω, Real.exp (lam * ⨆ j, X j ω) ∂μ := by
    have h := convexOn_exp.map_integral_le Real.continuousOn_exp isClosed_univ
      (Filter.Eventually.of_forall fun ω => Set.mem_univ _)
      (hint_max.const_mul lam) hint_exp_max
    rwa [integral_const_mul] at h
  -- ** Step 2: max ≤ sum bound ** E[exp(lam · max)] ≤ ∑_j E[exp(lam · X_j)]
  have h_int_bound : ∫ ω, Real.exp (lam * ⨆ j, X j ω) ∂μ ≤
      ∑ j : Fin d, ∫ ω, Real.exp (lam * X j ω) ∂μ := by
    rw [← integral_finsetSum _ (fun j _ => hint_exp_Xj j)]
    exact integral_mono hint_exp_max hint_sum_exp
      (fun ω => exp_mul_ciSup_le_sum_exp hlam_pos (fun j => X j ω))
  -- ** Step 3: MGF bound ** ∑_j E[exp(lam · X_j)] ≤ d · exp(σ² lam² / 2)
  have h_mgf : ∀ j, ∫ ω, Real.exp (lam * X j ω) ∂μ ≤
      Real.exp ((σ2 : ℝ) * lam ^ 2 / 2) := fun j => (hsg j).mgf_le lam
  have h_upper : Real.exp (lam * ∫ ω, ⨆ j, X j ω ∂μ) ≤
      (d : ℝ) * Real.exp ((σ2 : ℝ) * lam ^ 2 / 2) :=
    calc Real.exp (lam * ∫ ω, ⨆ j, X j ω ∂μ)
        ≤ ∫ ω, Real.exp (lam * ⨆ j, X j ω) ∂μ := hJensen
      _ ≤ ∑ j : Fin d, ∫ ω, Real.exp (lam * X j ω) ∂μ := h_int_bound
      _ ≤ ∑ _j : Fin d, Real.exp ((σ2 : ℝ) * lam ^ 2 / 2) :=
          Finset.sum_le_sum (fun j _ => h_mgf j)
      _ = (d : ℝ) * Real.exp ((σ2 : ℝ) * lam ^ 2 / 2) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- ** Step 4: Take log ** lam · E[max] ≤ log d + σ² lam² / 2
  have h_log_bound : lam * ∫ ω, ⨆ j, X j ω ∂μ ≤
      Real.log (d : ℝ) + (σ2 : ℝ) * lam ^ 2 / 2 := by
    have hrhs : (d : ℝ) * Real.exp ((σ2 : ℝ) * lam ^ 2 / 2) =
        Real.exp (Real.log (d : ℝ) + (σ2 : ℝ) * lam ^ 2 / 2) := by
      rw [Real.exp_add, Real.exp_log hd_pos]
    rw [hrhs] at h_upper
    exact Real.exp_le_exp.mp h_upper
  -- ** Step 5: Divide by lam ** E[max] ≤ log d / lam + σ² lam / 2
  have h_div_bound : ∫ ω, ⨆ j, X j ω ∂μ ≤
      Real.log (d : ℝ) / lam + (σ2 : ℝ) * lam / 2 := by
    rw [show Real.log (d : ℝ) / lam + (σ2 : ℝ) * lam / 2 =
        (Real.log (d : ℝ) + (σ2 : ℝ) * lam ^ 2 / 2) / lam from by
      field_simp [hlam_pos.ne']]
    exact (le_div_iff₀ hlam_pos).mpr (by linarith [mul_comm lam (∫ ω, ⨆ j, X j ω ∂μ)])
  -- ** Step 6: Algebra ** log d / lam + σ² lam / 2 = a · b = √σ² · √(2 log d)
  -- With lam = b/a: log d/(b/a) + σ²·(b/a)/2 = (b²/2)·a/b + a²·(b/a)/2 = ab/2+ab/2 = ab.
  have h_alg : Real.log (d : ℝ) / lam + (σ2 : ℝ) * lam / 2 = a * b := by
    rw [hlam_def]
    have ha_ne : a ≠ 0 := ha_pos.ne'
    have hb_ne : b ≠ 0 := hb_pos.ne'
    have hlog_eq : Real.log (d : ℝ) = b ^ 2 / 2 := by linarith [hb_sq]
    have hσ_eq : (σ2 : ℝ) = a ^ 2 := by linarith [ha_sq]
    rw [hlog_eq, hσ_eq]
    field_simp [ha_ne, hb_ne]
    ring
  -- ** Conclusion **
  calc ∫ ω, ⨆ j, X j ω ∂μ
      ≤ Real.log (d : ℝ) / lam + (σ2 : ℝ) * lam / 2 := h_div_bound
    _ = a * b := h_alg
    _ = Real.sqrt (σ2 : ℝ) * Real.sqrt (2 * Real.log ↑d) := rfl

end StatLean.ConcentrationInequalities

end

section
/- Source module StatLean.ConcentrationInequalities.Symmetrization.GaussianMax -/

/-!
# Expected maximum of independent standard Gaussians

For $g_1, \dots, g_N$ i.i.d. standard Gaussians ($N \ge 1$),
$$ \mathbb{E}\,\max_{i \le N} |g_i| \;\le\; \sqrt{2 \log (2N)}, $$
equivalently $\mathbb{E}\,\|g\|_\infty \le \sqrt{2\log(2N)}$ for the Pi
sup-norm on $\mathrm{Fin}\,N \to \mathbb{R}$. This is the explicit-constant
replacement for the book's "$\mathbb{E}\|g\|_\infty \le C\sqrt{\log N}$"
(cited from Exercise 2.38(a)) in the lower bound of Lemma 6.6.2.

**Reference.** Roman Vershynin, *High-Dimensional Probability*, 2nd ed.,
Cambridge University Press, §6.6, p. 186 (in the proof of Lemma 6.6.2);
the underlying maximal inequality is §2.5, Exercise 2.38(a).

**Proof formalization notes.** We reuse our
`Maximal/FiniteMaximal.expectation_max_le` **verbatim** on the `2N`-fold
one-sided family `(gᵢ, −gᵢ)` reindexed along `finSumFinEquiv` (each member
centered sub-Gaussian with `σ² = 1` by
`isSubGaussian_eval_gaussVec`/`isSubGaussian_neg_eval_gaussVec`), giving
`√1·√(2 log(2N))`. **Documented deviation:** the `2N` inside the logarithm
(vs. the book's unnamed `C√(log N)`) is the standard union-bound cost of the
two-sided maximum; the `N ≥ 2` corollary consumed by
`gaussian_symmetrization_lower_log` absorbs it via `log(2N) ≤ 2 log N`.
The Pi-norm ↔ `ciSup`-of-abs bridge `pi_norm_eq_ciSup_abs` is `LEAN-ONLY`
glue (`pi_norm_le_iff_of_nonneg` + `norm_le_pi_norm`).

**Bibliographic comments.** The $\sqrt{2\log N}$ growth of Gaussian maxima is
classical extreme-value theory (Cramér, 1946); the sub-Gaussian
maximal-inequality route used here is the standard argument of
Boucheron–Lugosi–Massart, *Concentration Inequalities* (2013), §2.5.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace StatLean.ConcentrationInequalities

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The `Fintype` Pi norm on `ι → ℝ` is the supremum of the coordinate
absolute values. -/
-- LEAN-ONLY: norm/ciSup bridge; via pi_norm_le_iff_of_nonneg + norm_le_pi_norm.
theorem pi_norm_eq_ciSup_abs {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) :
    ‖v‖ = ⨆ i, |v i| := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (Real.iSup_nonneg (fun i => abs_nonneg _))).mpr (fun i => ?_)
    rw [Real.norm_eq_abs]
    exact le_ciSup (Finite.bddAbove_range fun k => |v k|) i
  · exact ciSup_le (fun i => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v i)

/-- The two-sided reindexing equivalence `Fin (2N) ≃ Fin N ⊕ Fin N`. -/
private def twoSidedEquiv (N : ℕ) : Fin (2 * N) ≃ Fin N ⊕ Fin N :=
  (finCongr (two_mul N)).trans finSumFinEquiv.symm

/-- The `2N`-fold one-sided family `(gᵢ, −gᵢ)` on `Fin N → ℝ`. -/
private noncomputable def twoSidedFam (N : ℕ) : Fin (2 * N) → (Fin N → ℝ) → ℝ :=
  fun j g => Sum.elim (fun i => g i) (fun i => -g i) (twoSidedEquiv N j)

private theorem twoSided_center (N : ℕ) (j : Fin (2 * N)) :
    ∫ g, twoSidedFam N j g ∂(gaussVec N) = 0 := by
  unfold twoSidedFam
  rcases h : twoSidedEquiv N j with i | i
  · simp only [Sum.elim_inl]; exact integral_eval_gaussVec N i
  · simp only [Sum.elim_inr]
    rw [integral_neg, integral_eval_gaussVec, neg_zero]

private theorem twoSided_subG (N : ℕ) (j : Fin (2 * N)) :
    IsSubGaussian (twoSidedFam N j) 1 (gaussVec N) := by
  unfold twoSidedFam
  rcases h : twoSidedEquiv N j with i | i
  · simp only [Sum.elim_inl]; exact isSubGaussian_eval_gaussVec N i
  · simp only [Sum.elim_inr]; exact isSubGaussian_neg_eval_gaussVec N i

/-- **Expected two-sided Gaussian maximum** (HDP §6.6, p. 186, explicit
constant): `E max_i |gᵢ| ≤ √(2 log(2N))`. The `2N` is the union-bound cost of
two-sidedness (documented deviation from the book's `C√(log N)`). Reuses
`expectation_max_le` on the `2N`-family `(gᵢ, −gᵢ)`. -/
theorem integral_ciSup_abs_gaussVec_le (N : ℕ) [NeZero N] :
    ∫ g, ⨆ i, |g i| ∂(gaussVec N) ≤ Real.sqrt (2 * Real.log (2 * N)) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (Nat.pos_of_neZero N)
  have : NeZero (2 * N) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne N)⟩
  -- Pointwise: `⨆ᵢ |gᵢ| = ⨆ⱼ (two-sided family)ⱼ`.
  have hpt : ∀ g : Fin N → ℝ, ⨆ i, |g i| = ⨆ j, twoSidedFam N j g := by
    intro g
    apply le_antisymm
    · refine ciSup_le (fun i => ?_)
      rcases le_total 0 (g i) with hg | hg
      · rw [abs_of_nonneg hg]
        refine le_ciSup_of_le (Finite.bddAbove_range _) ((twoSidedEquiv N).symm (Sum.inl i)) ?_
        simp [twoSidedFam, Equiv.apply_symm_apply]
      · rw [abs_of_nonpos hg]
        refine le_ciSup_of_le (Finite.bddAbove_range _) ((twoSidedEquiv N).symm (Sum.inr i)) ?_
        simp [twoSidedFam, Equiv.apply_symm_apply]
    · refine ciSup_le (fun j => ?_)
      rcases h : twoSidedEquiv N j with i | i
      · have hval : twoSidedFam N j g = g i := by simp [twoSidedFam, h]
        rw [hval]
        exact (le_abs_self _).trans (le_ciSup (Finite.bddAbove_range fun k : Fin N => |g k|) i)
      · have hval : twoSidedFam N j g = -g i := by simp [twoSidedFam, h]
        rw [hval]
        exact (neg_le_abs _).trans (le_ciSup (Finite.bddAbove_range fun k : Fin N => |g k|) i)
  simp_rw [hpt]
  refine (expectation_max_le (twoSided_center N) (twoSided_subG N)).trans_eq ?_
  rw [NNReal.coe_one, Real.sqrt_one, one_mul]
  congr 1
  push_cast
  ring

/-- **Expected sup-norm of the Gaussian vector** (HDP §6.6, p. 186):
`E‖g‖_∞ ≤ √(2 log(2N))`; the Pi-norm phrasing of
`integral_ciSup_abs_gaussVec_le`. -/
theorem integral_pi_norm_gaussVec_le (N : ℕ) [NeZero N] :
    ∫ g, ‖g‖ ∂(gaussVec N) ≤ Real.sqrt (2 * Real.log (2 * N)) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (Nat.pos_of_neZero N)
  simp_rw [pi_norm_eq_ciSup_abs]
  exact integral_ciSup_abs_gaussVec_le N

end StatLean.ConcentrationInequalities

end

section
/- Source module StatLean.ConcentrationInequalities.Symmetrization.Empirical -/

/-!
# Symmetrization for empirical processes (HDP Exercise 8.11)

For i.i.d. data $X_1, \dots, X_n \sim P$ and a uniformly bounded class of
functions $\{f_k\}_{k \in \iota}$ with $|f_k| \le 1$,
$$ \mathbb{E}\,\sup_{k}\Bigl|\frac1n \sum_{i=1}^n f_k(X_i)
     - \mathbb{E}_P f_k\Bigr|
   \;\le\; 2\, \mathbb{E}\,\sup_{k}\Bigl|\frac1n \sum_{i=1}^n
     \varepsilon_i f_k(X_i)\Bigr|, $$
with the book's factor `2` exactly; the signs live on the product extension
`μ.prod (signVec n)`. Finite-index core plus a `Countable`-index lift. **The RHS is deliberately
uncentered** — this is the point of the exercise.

**Reference.** Roman Vershynin, *High-Dimensional Probability*, 2nd ed.,
Cambridge University Press, §8.3, Exercise 8.11 (Symmetrization for empirical
processes).

**Proof formalization notes.** Instantiate `symmetrization_upper_pi` at
`E := ι → ℝ` with the `Fintype` Pi sup-norm (Mathlib's default norm on a
finite Pi type *is* the sup norm — no `PiLp ∞` machinery) and vectors
`Zᵢ(ω) := fun k => n⁻¹ · f_k(Xᵢ(ω))`: the centering constant cancels in
`Zᵢ − Zᵢ'`, which is exactly the book's "modify the proof of Lemma 6.3.2" and
why the RHS is uncentered. Transport by `ForMathlib/IndepTransport`; norm ↔
`iSup` bridge as in `GaussianMax.pi_norm_eq_ciSup_abs`; coordinates of the
Bochner mean via `ContinuousLinearMap.proj` + `integral_comp_comm`. The
i.i.d. hypothesis is `iIndepFun X μ` + per-index pushforward `μ.map (Xᵢ) = P`
with `P` explicit (Mathlib's `HasLaw` is absent at our pin), since
`∫ f_k dP` appears in the statement. `[NeZero n]` is genuine: the statement
is **false** at `n = 0` (LHS is the sup of population means, RHS is `0`).
We state `|f_k| ≤ 1` rather than `{0,1}`-valued — free mild generality over
the book's Boolean class. Countable lift by `exists_surjective_nat` +
monotone convergence of finite sups (`tendsto_atTop_ciSup`) + dominated
convergence with constant dominators `2` resp. `1` from the class bound.
Consumer note (VC cluster, Theorem 8.3.15): a `Finset` class is consumed as
the subtype `↥s` with `F := Subtype.val`; the RHS integral over
`μ.prod (signVec n)` is designed to be Fubini'd (`integral_prod`) and
attacked per-`ω` by `FiniteMaximal` over the sign coordinate.

**Bibliographic comments.** Symmetrization of empirical processes is the
Giné–Zinn school's basic tool, going back to V. N. Vapnik and A. Ya.
Chervonenkis (1971) and formalized in E. Giné and J. Zinn, "Some limit
theorems for empirical processes," *Ann. Probab.* 12 (1984), 929–989; the
canonical treatment is van der Vaart–Wellner, *Weak Convergence and Empirical
Processes* (1996), §2.3.2.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace StatLean.ConcentrationInequalities

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Symmetrization for empirical processes, finite class** (HDP §8.3,
Exercise 8.11): `E sup_k |n⁻¹ ∑ᵢ f_k(Xᵢ) − E_P f_k| ≤ 2 E sup_k |n⁻¹ ∑ᵢ εᵢ
f_k(Xᵢ)|`, signs on the product extension `μ.prod (signVec n)`. The RHS is
deliberately uncentered. -/
theorem empirical_symmetrization {α : Type*} [MeasurableSpace α] {ι : Type*}
    [Fintype ι] [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    [NeZero n] {X : Fin n → Ω → α} {P : Measure α} [IsProbabilityMeasure P]
    -- LEAN-ONLY: measurability of the data
    (hX_meas : ∀ i, Measurable (X i))
    -- USER-INPUT: independent sample; HDP Exercise 8.11
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    -- USER-INPUT: identically distributed with law P; HDP Exercise 8.11
    (hX_law : ∀ i, μ.map (X i) = P)
    {F : ι → α → ℝ}
    -- LEAN-ONLY: measurability of the class members
    (hF_meas : ∀ k, Measurable (F k))
    -- USER-INPUT: uniformly bounded (Boolean) class, |f_k| ≤ 1; HDP Exercise 8.11
    (hF_bdd : ∀ k x, |F k x| ≤ 1) :
    ∫ ω, ⨆ k, |(n : ℝ)⁻¹ * (∑ i, F k (X i ω)) - ∫ x, F k x ∂P| ∂μ
      ≤ 2 * ∫ p, ⨆ k, |(n : ℝ)⁻¹ * ∑ i, p.2 i * F k (X i p.1)|
          ∂(μ.prod (signVec n)) := by
  classical
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  -- The `E := ι → ℝ`-valued data `Zᵢ(ω) = fun k => n⁻¹ · f_k(Xᵢ ω)`.
  set Z : Fin n → Ω → (ι → ℝ) := fun i ω k => (n : ℝ)⁻¹ * F k (X i ω) with hZ
  have hZ_meas : ∀ i, Measurable (Z i) := by
    intro i
    rw [measurable_pi_iff]
    intro k
    exact measurable_const.mul ((hF_meas k).comp (hX_meas i))
  have hZ_indep : iIndepFun Z μ := by
    rw [hZ]
    exact hX_indep.comp (fun (_ : Fin n) (a : α) (k : ι) => (n : ℝ)⁻¹ * F k a)
      (fun _ => by rw [measurable_pi_iff]; intro k; exact measurable_const.mul (hF_meas k))
  have hνp : ∀ i, IsProbabilityMeasure (μ.map (Z i)) :=
    fun i => μ.isProbabilityMeasure_map (hZ_meas i).aemeasurable
  -- Boundedness ⇒ integrability of the class members and of `Zᵢ`.
  have hFX_int : ∀ i k, Integrable (fun ω => F k (X i ω)) μ := by
    intro i k
    refine Integrable.of_mem_Icc (-1) 1 ((hF_meas k).comp (hX_meas i)).aemeasurable ?_
    filter_upwards with ω
    exact Set.mem_Icc.mpr (abs_le.mp (hF_bdd k (X i ω)))
  have hZ_int : ∀ i, Integrable (Z i) μ := by
    intro i
    rw [integrable_pi_iff]
    intro k
    simp only [hZ]
    exact (hFX_int i k).const_mul _
  have hν_int : ∀ i, Integrable id (μ.map (Z i)) := fun i =>
    (integrable_map_measure aestronglyMeasurable_id (hZ_meas i).aemeasurable).mpr
      (by simpa using hZ_int i)
  have hev : ∀ i, ∀ j : ι, Integrable (fun z : ι → ℝ => z j) (μ.map (Z i)) := by
    intro i j
    simpa using (integrable_pi_iff.mp (hν_int i)) j
  -- The coordinate mean is `n⁻¹ ∫ f_k dP` (law transfer).
  have hc : ∀ i (k : ι), (∫ z, z ∂(μ.map (Z i))) k = (n : ℝ)⁻¹ * ∫ x, F k x ∂P := by
    intro i k
    rw [eval_integral (hev i) k,
      integral_map (hZ_meas i).aemeasurable (measurable_pi_apply k).aestronglyMeasurable]
    simp only [hZ]
    rw [integral_const_mul]
    congr 1
    rw [← hX_law i, integral_map (hX_meas i).aemeasurable (hF_meas k).aestronglyMeasurable]
  -- Pointwise: the LHS integrand is the centered-sum norm on `ι → ℝ`.
  have hpt_L : ∀ ω, ⨆ k, |(n : ℝ)⁻¹ * (∑ i, F k (X i ω)) - ∫ x, F k x ∂P|
      = ‖∑ i, (Z i ω - ∫ z, z ∂(μ.map (Z i)))‖ := by
    intro ω
    rw [pi_norm_eq_ciSup_abs]
    refine iSup_congr fun k => ?_
    congr 1
    have e1 : ∀ i : Fin n, (Z i ω - ∫ z, z ∂(μ.map (Z i))) k
        = (n : ℝ)⁻¹ * F k (X i ω) - (n : ℝ)⁻¹ * ∫ x, F k x ∂P := by
      intro i
      rw [Pi.sub_apply, hc i k]
    rw [Finset.sum_apply, Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_sub_distrib,
      Finset.sum_const, ← Finset.mul_sum, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  -- Pointwise: the RHS integrand is the sign-randomized sum norm.
  have hpt_R : ∀ p : Ω × (Fin n → ℝ),
      ⨆ k, |(n : ℝ)⁻¹ * ∑ i, p.2 i * F k (X i p.1)| = ‖∑ i, p.2 i • Z i p.1‖ := by
    intro p
    rw [pi_norm_eq_ciSup_abs]
    refine iSup_congr fun k => ?_
    congr 1
    rw [Finset.sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply, smul_eq_mul]
    simp only [hZ]
    ring
  -- Measurability of the two integrands over the canonical products.
  have hG : AEStronglyMeasurable
      (fun y : Fin n → (ι → ℝ) => ‖∑ i, (y i - ∫ z, z ∂(μ.map (Z i)))‖)
      (Measure.pi fun i => μ.map (Z i)) := by
    have hm : Measurable
        (fun y : Fin n → (ι → ℝ) => ∑ i, (y i - ∫ z, z ∂(μ.map (Z i)))) :=
      Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).sub measurable_const)
    exact hm.norm.aestronglyMeasurable
  have hH : AEStronglyMeasurable
      (fun q : (Fin n → (ι → ℝ)) × (Fin n → ℝ) => ‖∑ i, q.2 i • q.1 i‖)
      ((Measure.pi fun i => μ.map (Z i)).prod (signVec n)) := by
    have hm : Measurable
        (fun q : (Fin n → (ι → ℝ)) × (Fin n → ℝ) => ∑ i, q.2 i • q.1 i) := by
      apply Finset.measurable_sum
      intro i _
      exact ((measurable_pi_apply i).comp measurable_snd).smul
        ((measurable_pi_apply i).comp measurable_fst)
    exact hm.norm.aestronglyMeasurable
  -- Transport both sides to the canonical product laws.
  have hLHS : ∫ ω, ⨆ k, |(n : ℝ)⁻¹ * (∑ i, F k (X i ω)) - ∫ x, F k x ∂P| ∂μ
      = ∫ y, ‖∑ i, (y i - ∫ z, z ∂(μ.map (Z i)))‖
          ∂(Measure.pi fun i => μ.map (Z i)) := by
    rw [integral_congr_ae (ae_of_all _ hpt_L)]
    exact integral_eq_integral_pi_map (fun i => (hZ_meas i).aemeasurable) hZ_indep hG
  have hRHS : ∫ p, ⨆ k, |(n : ℝ)⁻¹ * ∑ i, p.2 i * F k (X i p.1)| ∂(μ.prod (signVec n))
      = ∫ q, ‖∑ i, q.2 i • q.1 i‖
          ∂((Measure.pi fun i => μ.map (Z i)).prod (signVec n)) := by
    rw [integral_congr_ae (ae_of_all _ hpt_R)]
    exact integral_prod_eq_integral_pi_prod hZ_meas hZ_indep hH
  rw [hLHS, hRHS]
  exact symmetrization_upper_pi (fun i => μ.map (Z i)) hν_int

/-- Subtype-indexed `iSup` over a `Finset` equals `Finset.sup'` (no junk value,
since the index is exactly the finite carrier). Bridges the finite core's
`⨆ k : ↥s` output to the `Finset.sup'` form used by the monotone-convergence
exhaustion machinery. -/
private lemma biSup_coe_finset_eq_sup' {ι : Type*} {s : Finset ι} (hne : s.Nonempty)
    (f : ι → ℝ) :
    (⨆ (k : {x // x ∈ s}), f k.val) = s.sup' hne f := by
  have : Nonempty {x // x ∈ s} := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  have hbdd : BddAbove (Set.range fun k : {x // x ∈ s} => f k.val) := by
    refine ⟨s.sup' hne f, ?_⟩
    rintro y ⟨⟨x, hx⟩, rfl⟩
    exact Finset.le_sup' f hx
  apply le_antisymm
  · exact ciSup_le (fun k => Finset.le_sup' f k.2)
  · exact Finset.sup'_le hne f (fun x hx => le_ciSup hbdd ⟨x, hx⟩)

/-- **Symmetrization for empirical processes, countable class** (HDP §8.3,
Exercise 8.11): the `Countable ι` lift of `empirical_symmetrization`, by
exhaustion along a surjective enumeration + dominated convergence (constant
dominators from the class bound). -/
theorem empirical_symmetrization_countable {α : Type*} [MeasurableSpace α]
    {ι : Type*} [Countable ι] [Nonempty ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} [NeZero n] {X : Fin n → Ω → α}
    {P : Measure α} [IsProbabilityMeasure P]
    -- LEAN-ONLY: measurability of the data
    (hX_meas : ∀ i, Measurable (X i))
    -- USER-INPUT: independent sample; HDP Exercise 8.11
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    -- USER-INPUT: identically distributed with law P; HDP Exercise 8.11
    (hX_law : ∀ i, μ.map (X i) = P)
    {F : ι → α → ℝ}
    -- LEAN-ONLY: measurability of the class members
    (hF_meas : ∀ k, Measurable (F k))
    -- USER-INPUT: uniformly bounded (Boolean) class, |f_k| ≤ 1; HDP Exercise 8.11
    (hF_bdd : ∀ k x, |F k x| ≤ 1) :
    ∫ ω, ⨆ k, |(n : ℝ)⁻¹ * (∑ i, F k (X i ω)) - ∫ x, F k x ∂P| ∂μ
      ≤ 2 * ∫ p, ⨆ k, |(n : ℝ)⁻¹ * ∑ i, p.2 i * F k (X i p.1)|
          ∂(μ.prod (signVec n)) := by
  classical
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  -- Surjective enumeration of the countable index and its prefix Finsets.
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  set Fm : ℕ → Finset ι := fun m => (Finset.range (m + 1)).image e with hFm_def
  have hFm_ne : ∀ m, (Fm m).Nonempty := fun m =>
    ⟨e 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos m), rfl⟩⟩
  have hFm_mono : Monotone Fm := by
    intro m m' hmm
    apply Finset.image_subset_image
    intro x hx; rw [Finset.mem_range] at hx ⊢
    exact lt_of_lt_of_le hx (Nat.succ_le_succ hmm)
  -- Integrability of the class members under `P`, and `|∫ f_k dP| ≤ 1`.
  have hFk_int : ∀ k, Integrable (F k) P := fun k =>
    (integrable_const (1 : ℝ)).mono' (hF_meas k).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hF_bdd k x))
  have hint_abs_le : ∀ k, |∫ x, F k x ∂P| ≤ 1 := by
    intro k
    calc |∫ x, F k x ∂P| ≤ ∫ x, |F k x| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _x, (1 : ℝ) ∂P := integral_mono (hFk_int k).abs (integrable_const 1)
            (fun x => hF_bdd k x)
      _ = 1 := by simp
  -- The LHS integrand summands are in `[0, 2]`.
  have hLg_le2 : ∀ k ω, |(n : ℝ)⁻¹ * (∑ i, F k (X i ω)) - ∫ x, F k x ∂P| ≤ 2 := by
    intro k ω
    have hA : |(n : ℝ)⁻¹ * (∑ i, F k (X i ω))| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity)]
      have hsum : |∑ i, F k (X i ω)| ≤ (n : ℝ) := by
        calc |∑ i, F k (X i ω)| ≤ ∑ i, |F k (X i ω)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hF_bdd k (X i ω))
          _ = (n : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      calc (n : ℝ)⁻¹ * |∑ i, F k (X i ω)| ≤ (n : ℝ)⁻¹ * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 1 := inv_mul_cancel₀ hn
    have hB : |∫ x, F k x ∂P| ≤ 1 := hint_abs_le k
    calc |(n : ℝ)⁻¹ * (∑ i, F k (X i ω)) - ∫ x, F k x ∂P|
        ≤ |(n : ℝ)⁻¹ * (∑ i, F k (X i ω))| + |∫ x, F k x ∂P| := by
          rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      _ ≤ 1 + 1 := add_le_add hA hB
      _ = 2 := by norm_num
  have hLg_meas : ∀ k, Measurable
      (fun ω => |(n : ℝ)⁻¹ * (∑ i, F k (X i ω)) - ∫ x, F k x ∂P|) := by
    intro k
    apply Measurable.abs
    apply Measurable.sub _ measurable_const
    apply Measurable.const_mul
    exact Finset.measurable_sum Finset.univ (fun i _ => (hF_meas k).comp (hX_meas i))
  have hbddL : ∀ ω, BddAbove
      (Set.range fun k => |(n : ℝ)⁻¹ * (∑ i, F k (X i ω)) - ∫ x, F k x ∂P|) :=
    fun ω => ⟨2, by rintro y ⟨k, rfl⟩; exact hLg_le2 k ω⟩
  have hL_int : Integrable
      (fun ω => ⨆ k, |(n : ℝ)⁻¹ * (∑ i, F k (X i ω)) - ∫ x, F k x ∂P|) μ := by
    have haem : AEMeasurable
        (fun ω => ⨆ k, |(n : ℝ)⁻¹ * (∑ i, F k (X i ω)) - ∫ x, F k x ∂P|) μ :=
      AEMeasurable.iSup (fun k => (hLg_meas k).aemeasurable)
    refine Integrable.mono' (integrable_const (2 : ℝ)) haem.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun ω => ?_))
    have h0 : (0 : ℝ) ≤ ⨆ k, |(n : ℝ)⁻¹ * (∑ i, F k (X i ω)) - ∫ x, F k x ∂P| :=
      le_ciSup_of_le (hbddL ω) (Classical.arbitrary ι) (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact ciSup_le (fun k => hLg_le2 k ω)
  -- Finite prefix maxima on the LHS.
  set netL : ℕ → Ω → ℝ :=
    fun m ω => (Fm m).sup' (hFm_ne m)
      (fun k => |(n : ℝ)⁻¹ * (∑ i, F k (X i ω)) - ∫ x, F k x ∂P|) with hnetL
  have hnetL_nonneg : ∀ m ω, 0 ≤ netL m ω := by
    intro m ω; simp only [hnetL]
    obtain ⟨k, hk⟩ := hFm_ne m
    exact le_trans (abs_nonneg _) (Finset.le_sup'
      (fun k => |(n : ℝ)⁻¹ * (∑ i, F k (X i ω)) - ∫ x, F k x ∂P|) hk)
  have hnetL_le2 : ∀ m ω, netL m ω ≤ 2 := by
    intro m ω; simp only [hnetL]
    exact Finset.sup'_le (hFm_ne m) _ (fun k _ => hLg_le2 k ω)
  have hnetL_meas : ∀ m, Measurable (netL m) := by
    intro m
    have hEq : netL m = (Fm m).sup' (hFm_ne m)
        (fun k => fun ω => |(n : ℝ)⁻¹ * (∑ i, F k (X i ω)) - ∫ x, F k x ∂P|) := by
      funext ω; simp only [hnetL, Finset.sup'_apply]
    rw [hEq]
    exact Finset.measurable_sup' (hFm_ne m) (fun k _ => hLg_meas k)
  have hnetL_int : ∀ m, Integrable (netL m) μ := by
    intro m
    refine Integrable.mono' (integrable_const (2 : ℝ)) (hnetL_meas m).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun ω => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hnetL_nonneg m ω)]
    exact hnetL_le2 m ω
  have hnetL_mono : ∀ ω, Monotone (fun m => netL m ω) := by
    intro ω m m' hmm; simp only [hnetL]
    exact Finset.sup'_mono _ (hFm_mono hmm) (hFm_ne m)
  have hbddNetL : ∀ ω, BddAbove (Set.range fun m => netL m ω) :=
    fun ω => ⟨2, by rintro y ⟨m, rfl⟩; exact hnetL_le2 m ω⟩
  have hsupL : ∀ ω,
      (⨆ k, |(n : ℝ)⁻¹ * (∑ i, F k (X i ω)) - ∫ x, F k x ∂P|) = ⨆ m, netL m ω := by
    intro ω
    apply le_antisymm
    · refine ciSup_le (fun k => ?_)
      obtain ⟨j, rfl⟩ := he k
      refine le_ciSup_of_le (hbddNetL ω) j ?_
      simp only [hnetL]
      exact Finset.le_sup' (fun k => |(n : ℝ)⁻¹ * (∑ i, F k (X i ω)) - ∫ x, F k x ∂P|)
        (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), rfl⟩)
    · refine ciSup_le (fun m => ?_)
      simp only [hnetL]
      exact Finset.sup'_le (hFm_ne m) _ (fun k _ => le_ciSup (hbddL ω) k)
  -- The RHS: a.e. the sign coordinates are `±1`, so the integrand summands are in `[0, 1]`.
  have hRg_meas : ∀ k, Measurable
      (fun p : Ω × (Fin n → ℝ) => |(n : ℝ)⁻¹ * ∑ i, p.2 i * F k (X i p.1)|) := by
    intro k
    apply Measurable.abs
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro i _
    exact ((measurable_pi_apply i).comp measurable_snd).mul
      ((hF_meas k).comp ((hX_meas i).comp measurable_fst))
  have hbddR : ∀ p : Ω × (Fin n → ℝ), BddAbove
      (Set.range fun k => |(n : ℝ)⁻¹ * ∑ i, p.2 i * F k (X i p.1)|) := by
    intro p
    refine ⟨(n : ℝ)⁻¹ * ∑ i, |p.2 i|, ?_⟩
    rintro y ⟨k, rfl⟩
    dsimp only
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc |∑ i, p.2 i * F k (X i p.1)| ≤ ∑ i, |p.2 i * F k (X i p.1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |p.2 i| := Finset.sum_le_sum (fun i _ => by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hF_bdd k (X i p.1)))
  have hae_pm := (Measure.quasiMeasurePreserving_snd
    (μ := μ) (ν := signVec n)).tendsto_ae.eventually (signVec_ae_pm n)
  have hR_bound_ae : ∀ᵐ p ∂(μ.prod (signVec n)),
      (⨆ k, |(n : ℝ)⁻¹ * ∑ i, p.2 i * F k (X i p.1)|) ≤ 1 := by
    filter_upwards [hae_pm] with p hp
    refine ciSup_le (fun k => ?_)
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity)]
    have hs : |∑ i, p.2 i * F k (X i p.1)| ≤ (n : ℝ) := by
      calc |∑ i, p.2 i * F k (X i p.1)| ≤ ∑ i, |p.2 i * F k (X i p.1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            rw [abs_mul]
            have h1 : |p.2 i| = 1 := by rcases hp i with h | h <;> rw [h] <;> norm_num
            rw [h1, one_mul]; exact hF_bdd k (X i p.1)
        _ = (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    calc (n : ℝ)⁻¹ * |∑ i, p.2 i * F k (X i p.1)| ≤ (n : ℝ)⁻¹ * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 1 := inv_mul_cancel₀ hn
  have hR_int : Integrable
      (fun p => ⨆ k, |(n : ℝ)⁻¹ * ∑ i, p.2 i * F k (X i p.1)|) (μ.prod (signVec n)) := by
    have haem : AEMeasurable
        (fun p => ⨆ k, |(n : ℝ)⁻¹ * ∑ i, p.2 i * F k (X i p.1)|) (μ.prod (signVec n)) :=
      AEMeasurable.iSup (fun k => (hRg_meas k).aemeasurable)
    refine Integrable.mono' (integrable_const (1 : ℝ)) haem.aestronglyMeasurable ?_
    filter_upwards [hR_bound_ae] with p hp
    rw [Real.norm_eq_abs,
      abs_of_nonneg (le_ciSup_of_le (hbddR p) (Classical.arbitrary ι) (abs_nonneg _))]
    exact hp
  -- Finite prefix maxima on the RHS.
  set netR : ℕ → (Ω × (Fin n → ℝ)) → ℝ :=
    fun m p => (Fm m).sup' (hFm_ne m)
      (fun k => |(n : ℝ)⁻¹ * ∑ i, p.2 i * F k (X i p.1)|) with hnetR
  have hnetR_nonneg : ∀ m p, 0 ≤ netR m p := by
    intro m p; simp only [hnetR]
    obtain ⟨k, hk⟩ := hFm_ne m
    exact le_trans (abs_nonneg _) (Finset.le_sup'
      (fun k => |(n : ℝ)⁻¹ * ∑ i, p.2 i * F k (X i p.1)|) hk)
  have hnetR_le : ∀ m p,
      netR m p ≤ ⨆ k, |(n : ℝ)⁻¹ * ∑ i, p.2 i * F k (X i p.1)| := by
    intro m p; simp only [hnetR]
    exact Finset.sup'_le (hFm_ne m) _ (fun k _ => le_ciSup (hbddR p) k)
  have hnetR_meas : ∀ m, Measurable (netR m) := by
    intro m
    have hEq : netR m = (Fm m).sup' (hFm_ne m)
        (fun k => fun p => |(n : ℝ)⁻¹ * ∑ i, p.2 i * F k (X i p.1)|) := by
      funext p; simp only [hnetR, Finset.sup'_apply]
    rw [hEq]
    exact Finset.measurable_sup' (hFm_ne m) (fun k _ => hRg_meas k)
  have hnetR_int : ∀ m, Integrable (netR m) (μ.prod (signVec n)) := by
    intro m
    refine hR_int.mono' (hnetR_meas m).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hnetR_nonneg m p)]
    exact hnetR_le m p
  have hRint_mono : ∀ m,
      ∫ p, netR m p ∂(μ.prod (signVec n))
        ≤ ∫ p, ⨆ k, |(n : ℝ)⁻¹ * ∑ i, p.2 i * F k (X i p.1)| ∂(μ.prod (signVec n)) :=
    fun m => integral_mono (hnetR_int m) hR_int (hnetR_le m)
  -- The finite core applied to each prefix subtype.
  have hfin_step : ∀ m,
      ∫ ω, netL m ω ∂μ ≤ 2 * ∫ p, netR m p ∂(μ.prod (signVec n)) := by
    intro m
    have : Nonempty {x // x ∈ Fm m} := ⟨⟨(hFm_ne m).choose, (hFm_ne m).choose_spec⟩⟩
    have hcore := empirical_symmetrization (μ := μ) (P := P) (n := n) (X := X)
      (ι := {x // x ∈ Fm m}) hX_meas hX_indep hX_law
      (F := fun k : {x // x ∈ Fm m} => F k.val)
      (fun k => hF_meas k.val) (fun k x => hF_bdd k.val x)
    have eL : ∫ ω, netL m ω ∂μ
        = ∫ ω, ⨆ (k : {x // x ∈ Fm m}),
            |(n : ℝ)⁻¹ * (∑ i, F k.val (X i ω)) - ∫ x, F k.val x ∂P| ∂μ := by
      apply integral_congr_ae; filter_upwards with ω
      simp only [hnetL]
      exact (biSup_coe_finset_eq_sup' (hFm_ne m) _).symm
    have eR : ∫ p, netR m p ∂(μ.prod (signVec n))
        = ∫ p, ⨆ (k : {x // x ∈ Fm m}),
            |(n : ℝ)⁻¹ * ∑ i, p.2 i * F k.val (X i p.1)| ∂(μ.prod (signVec n)) := by
      apply integral_congr_ae; filter_upwards with p
      simp only [hnetR]
      exact (biSup_coe_finset_eq_sup' (hFm_ne m) _).symm
    rw [eL, eR]; exact hcore
  -- Each prefix bound is dominated by the (countable) RHS target.
  have key : ∀ m, ∫ ω, netL m ω ∂μ
      ≤ 2 * ∫ p, ⨆ k, |(n : ℝ)⁻¹ * ∑ i, p.2 i * F k (X i p.1)| ∂(μ.prod (signVec n)) :=
    fun m => (hfin_step m).trans
      (mul_le_mul_of_nonneg_left (hRint_mono m) (by norm_num))
  -- Monotone convergence lifts the prefix bounds to the countable sup.
  have hlim := integral_tendsto_of_tendsto_of_monotone (μ := μ) (f := fun m ω => netL m ω)
    (F := fun ω => ⨆ k, |(n : ℝ)⁻¹ * (∑ i, F k (X i ω)) - ∫ x, F k x ∂P|)
    hnetL_int hL_int (Filter.Eventually.of_forall hnetL_mono)
    (Filter.Eventually.of_forall (fun ω => by
      rw [hsupL ω]; exact tendsto_atTop_ciSup (hnetL_mono ω) (hbddNetL ω)))
  exact le_of_tendsto hlim (Filter.Eventually.of_forall key)

end StatLean.ConcentrationInequalities

end

section
/- Source module StatLean.StatisticalLearning.Rademacher.Symmetrization -/

/-!
# Symmetrization: representativeness ≤ 2 × expected Rademacher complexity

SSBD Lemma 26.2: `E_{S∼Dⁿ}[Rep_D(𝓕,S)] ≤ 2 E_{S∼Dⁿ}[R(𝓕∘S)]`, where
`Rep_D(𝓕,S) = sup_{f∈𝓕}(L_D(f) − L_S(f))` — the one-sided, non-absolute
ghost-sample symmetrization that powers all of Ch. 26's generalization bounds.

**Reference.** SSBD §26.1, Lemma 26.2 (Eqs. (26.6)–(26.9)).

**Formalization notes.** The project's
`StatLean/ConcentrationInequalities/Symmetrization/Empirical.lean` proves the
*absolute-value* form; SSBD's constants in Theorem 26.5 need this one-sided
non-absolute form, so it is proved here afresh by the book's argument: ghost
sample `S' ∼ Dⁿ` + Jensen (sup of expectation ≤ expectation of sup), per-
coordinate swap invariance introducing the signs, and the `σ ≍ −σ` split
giving the factor 2. The per-coordinate swap is the project's
`StatLean/ConcentrationInequalities/Symmetrization/SignFlip.lean` brick
`measurePreserving_condSwap`, applied on `(sampleLaw D n).prod (sampleLaw D n)` with `ν i = D`. The
sign average is bridged to the `signVec` product measure by `signAvg_eq_integral_signVec`,
proved at the *measure* level: `signVec N = ∑_σ 2⁻ᴺ δ_{signOf σ}`
(`Measure.pi_eq` tested on boxes, the two-atom `radLaw` masses expanding by
`Fintype.prod_sum`), so `integral_dirac` disposes of every measurability side
condition and the identity holds for an arbitrary `g`. Index sets are countable
and sups are `sSup`-of-image with a uniform bound `c`.
-/

open MeasureTheory ProbabilityTheory StatLean.ConcentrationInequalities
open scoped ENNReal BigOperators

namespace StatLean.StatisticalLearning

variable {Z ι : Type*} [MeasurableSpace Z] {D : Measure Z}
  [IsProbabilityMeasure D] {n : ℕ}

/-! ### LEAN-ONLY: the finitely-atomic description of `signVec` -/

/-- Product-of-indicators reading of the indicator of a measurable box
(LEAN-ONLY bookkeeping for `signVec_eq_sum_dirac`). -/
private theorem indicator_univ_pi {N : ℕ} (t : Fin N → Set ℝ) (x : Fin N → ℝ) :
    (Set.univ.pi t).indicator (1 : (Fin N → ℝ) → ℝ≥0∞) x
      = ∏ i, (t i).indicator (1 : ℝ → ℝ≥0∞) (x i) := by
  classical
  simp only [Set.indicator_apply, Pi.one_apply, Set.mem_univ_pi]
  rw [Finset.prod_boole]
  simp

/-- `radLaw` of a set, expanded as a two-term `Bool`-sum (LEAN-ONLY). -/
private theorem radLaw_apply_eq_sum_bool (t : Set ℝ) :
    radLaw t = ∑ b : Bool, (2 : ℝ≥0∞)⁻¹ * t.indicator 1 (if b then (1 : ℝ) else -1) := by
  rw [Fintype.sum_bool, radLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply, Measure.dirac_apply, smul_eq_mul, smul_eq_mul]
  simp

/-- **The sign vector is the uniform law on the `2ⁿ` sign atoms** (LEAN-ONLY):
`signVec N = ∑_σ 2⁻ᴺ δ_{signOf σ}`. Proved by testing on measurable boxes
(`Measure.pi_eq`): the product of the two-atom `radLaw` masses expands into the
sum over sign patterns (`Fintype.prod_sum`). -/
private theorem signVec_eq_sum_dirac (N : ℕ) :
    signVec N = Measure.sum
      (fun σ : Fin N → Bool => (2 ^ N : ℝ≥0∞)⁻¹ • Measure.dirac (signOf σ)) := by
  classical
  rw [Measure.sum_fintype]
  refine Measure.pi_eq ?_
  intro t _
  rw [Measure.finsetSum_apply]
  rw [Finset.prod_congr rfl (fun i (_ : i ∈ Finset.univ) => radLaw_apply_eq_sum_bool (t i)),
    Fintype.prod_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply, indicator_univ_pi,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.inv_pow]
  rfl

/-- Bridge between the finite sign average and the `signVec` product law
(LEAN-ONLY): `signAvg n g = ∫ ε, g ε ∂(signVec n)` for every `g` — the law
`signVec n` is supported on the `2ⁿ` sign atoms with equal mass, so every
function is a.e.-strongly measurable and the integral is the finite average. -/
theorem signAvg_eq_integral_signVec (g : (Fin n → ℝ) → ℝ) :
    signAvg n g = ∫ ε, g ε ∂(signVec n) := by
  classical
  rw [signVec_eq_sum_dirac,
    integral_sum_measure (integrable_sum_dirac (fun _ => by simp) Summable.of_finite),
    tsum_fintype]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  rw [signAvg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  simp [ENNReal.toReal_inv]

/-! ### LEAN-ONLY toolkit: countable `sSup`-of-image, sign sums, bounded integrands -/

/-- The `sSup`-of-image spelling as an `iSup` over the subtype — the bridge to
Mathlib's countable-`iSup` measurability lemma. -/
private lemma sSup_image_eq_iSup (f : ι → ℝ) (K : Set ι) :
    sSup (f '' K) = ⨆ k : K, f k := by
  rw [Set.image_eq_range]
  rfl

/-- A uniform upper bound on the family bounds the image above. -/
private lemma bddAbove_image {f : ι → ℝ} {K : Set ι} {M : ℝ} (h : ∀ k ∈ K, f k ≤ M) :
    BddAbove (f '' K) := ⟨M, by rintro y ⟨k, hk, rfl⟩; exact h k hk⟩

/-- `csSup_le` in `sSup`-of-image form. -/
private lemma sSup_image_le {f : ι → ℝ} {K : Set ι} {M : ℝ} (hne : K.Nonempty)
    (h : ∀ k ∈ K, f k ≤ M) : sSup (f '' K) ≤ M :=
  csSup_le (hne.image f) (by rintro y ⟨k, hk, rfl⟩; exact h k hk)

/-- `le_csSup` in `sSup`-of-image form, boundedness supplied by a uniform bound. -/
private lemma le_sSup_image {f : ι → ℝ} {K : Set ι} {M : ℝ} {k : ι} (hk : k ∈ K)
    (hb : ∀ j ∈ K, f j ≤ M) : f k ≤ sSup (f '' K) :=
  le_csSup (bddAbove_image hb) ⟨k, hk, rfl⟩

/-- A uniform two-sided bound on the family transfers to the sup (one witness in
`K` supplies the lower bound). -/
private lemma abs_sSup_image_le {f : ι → ℝ} {K : Set ι} {M : ℝ} {k₀ : ι} (hk₀ : k₀ ∈ K)
    (h : ∀ k ∈ K, |f k| ≤ M) : |sSup (f '' K)| ≤ M := by
  have hub : ∀ k ∈ K, f k ≤ M := fun k hk => (abs_le.1 (h k hk)).2
  refine abs_le.2 ⟨?_, sSup_image_le ⟨k₀, hk₀⟩ hub⟩
  exact ((abs_le.1 (h k₀ hk₀)).1).trans (le_sSup_image hk₀ hub)

/-- Rademacher signs have modulus one. -/
private lemma abs_signOf {n : ℕ} (σ : Fin n → Bool) (i : Fin n) : |signOf σ i| = 1 := by
  rcases h : σ i <;> simp [signOf, h]

/-- A sign-weighted sum of `n` terms of modulus `≤ M` has modulus `≤ n M`. -/
private lemma abs_sum_signOf_le {n : ℕ} (σ : Fin n → Bool) (g : Fin n → ℝ) {M : ℝ}
    (h : ∀ i, |g i| ≤ M) : |∑ i, signOf σ i * g i| ≤ n * M := by
  calc |∑ i, signOf σ i * g i| ≤ ∑ i, |signOf σ i * g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_signOf, one_mul]; exact h i
    _ = n * M := by simp [mul_comm]

/-- Reindexing a sign-pattern sum by the global flip `σ ↦ ¬σ` (an involution). -/
private lemma sum_bool_flip {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    ∑ σ : Fin n → Bool, g (fun i => !(σ i)) = ∑ σ : Fin n → Bool, g σ :=
  Fintype.sum_bijective (fun σ i => !(σ i))
    (Function.Involutive.bijective fun σ => funext fun i => Bool.not_not (σ i)) _ _ fun _ => rfl

/-- A countable `sSup`-of-image of measurable functions is measurable. -/
private lemma measurable_sSup_image {X : Type*} [MeasurableSpace X] {K : Set ι}
    (hKc : K.Countable) {g : ι → X → ℝ} (hg : ∀ k, Measurable (g k)) :
    Measurable fun x => sSup ((fun k => g k x) '' K) := by
  have := hKc.to_subtype
  have h : (fun x => sSup ((fun k => g k x) '' K)) = fun x => ⨆ k : K, g k x := by
    funext x; exact sSup_image_eq_iSup _ _
  rw [h]
  exact Measurable.iSup fun k => hg k

/-- A bounded measurable function is integrable against a finite measure. -/
private lemma integrable_of_abs_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] {f : X → ℝ} (hm : Measurable f) {M : ℝ} (h : ∀ x, |f x| ≤ M) :
    Integrable f ν :=
  (integrable_const M).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using h x)

/-- **SSBD Lemma 26.2** (one-sided symmetrization, countable family): for a
countable index type and a uniformly bounded measurable family `F`,
`E_{S∼Dⁿ} sup_{k∈K} (L_D(F k) − L_S(F k)) ≤ 2 E_{S∼Dⁿ} R(F ∘ S)`. -/
theorem integral_sup_risk_sub_empRisk_le_two_mul_integral_empRad
    (F : ι → Z → ℝ) (K : Set ι) {c : ℝ}
    -- LEAN-ONLY: countable family, so the supremum is measurable
    (hKc : K.Countable)
    -- USER-INPUT: nonempty family; SSBD §26.1 (implicit)
    (hK : K.Nonempty)
    -- USER-INPUT: measurability of the family; SSBD Remark 3.1
    (hmeas : ∀ k, Measurable (F k))
    -- USER-INPUT: uniform bound `|f| ≤ c` on the family; SSBD Thm 26.5
    -- setting (supplies integrability of the sups)
    (hbdd : ∀ k ∈ K, ∀ z, |F k z| ≤ c)
    -- USER-INPUT: at least one example; SSBD §26.1 (implicit)
    (hn : 1 ≤ n) :
    ∫ s, sSup ((fun k => risk D F k - empRisk F s k) '' K)
        ∂(sampleLaw D n) ≤
      2 * ∫ s, empRad F K s ∂(sampleLaw D n) := by
  classical
  obtain ⟨k₀, hk₀⟩ := hK
  -- `Z` is nonempty because `D` is a probability measure.
  have hZ : Nonempty Z := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 : D Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.2 h, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨z₀⟩ := hZ
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hbdd k₀ hk₀ z₀)
  have hnpos : 0 < n := hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  -- basic bounds
  have hIcc : ∀ k ∈ K, ∀ z, F k z ∈ Set.Icc (-c) c := fun k hk z => abs_le.1 (hbdd k hk z)
  have hFint : ∀ k ∈ K, Integrable (F k) D := fun k hk =>
    integrable_of_abs_le (hmeas k) (hbdd k hk)
  have hempmeas : ∀ k, Measurable fun s : Sample Z n => empRisk F s k := fun k =>
    measurable_empRisk (hmeas k)
  have hemp : ∀ k ∈ K, ∀ s : Sample Z n, |empRisk F s k| ≤ c := fun k hk s =>
    abs_le.2 (Set.mem_Icc.1 (empRisk_mem_Icc (hIcc k hk) hn s))
  have hrisk : ∀ k ∈ K, |risk D F k| ≤ c := fun k hk =>
    abs_le.2 (Set.mem_Icc.1 (risk_mem_Icc (hIcc k hk) (hmeas k)))
  set μ : Measure (Sample Z n) := sampleLaw D n with hμdef
  -- ### the three integrands
  -- `G s = sup_k (L_D k - L_s k)`
  have hGmeas : Measurable fun s : Sample Z n =>
      sSup ((fun k => risk D F k - empRisk F s k) '' K) :=
    measurable_sSup_image hKc fun k => measurable_const.sub (hempmeas k)
  have hGbdd : ∀ s : Sample Z n,
      |sSup ((fun k => risk D F k - empRisk F s k) '' K)| ≤ 2 * c := by
    intro s
    have hub : ∀ k ∈ K, risk D F k - empRisk F s k ≤ 2 * c := by
      intro k hk
      have h1 := abs_le.1 (hrisk k hk)
      have h2 := abs_le.1 (hemp k hk s)
      linarith [h1.2, h2.1]
    refine abs_le.2 ⟨?_, sSup_image_le ⟨k₀, hk₀⟩ hub⟩
    have h1 := abs_le.1 (hrisk k₀ hk₀)
    have h2 := abs_le.1 (hemp k₀ hk₀ s)
    have : -(2 * c) ≤ risk D F k₀ - empRisk F s k₀ := by linarith [h1.1, h2.2]
    exact this.trans (le_sSup_image hk₀ hub)
  have hGint : Integrable (fun s : Sample Z n =>
      sSup ((fun k => risk D F k - empRisk F s k) '' K)) μ :=
    integrable_of_abs_le hGmeas hGbdd
  -- `H w = sup_k (L_{w.2} k - L_{w.1} k)`
  have hHmeas : Measurable fun w : Sample Z n × Sample Z n =>
      sSup ((fun k => empRisk F w.2 k - empRisk F w.1 k) '' K) :=
    measurable_sSup_image hKc fun k =>
      ((hempmeas k).comp measurable_snd).sub ((hempmeas k).comp measurable_fst)
  have hHbdd : ∀ w : Sample Z n × Sample Z n,
      |sSup ((fun k => empRisk F w.2 k - empRisk F w.1 k) '' K)| ≤ 2 * c := by
    intro w
    have hub : ∀ k ∈ K, empRisk F w.2 k - empRisk F w.1 k ≤ 2 * c := by
      intro k hk
      have h1 := abs_le.1 (hemp k hk w.2)
      have h2 := abs_le.1 (hemp k hk w.1)
      linarith [h1.2, h2.1]
    refine abs_le.2 ⟨?_, sSup_image_le ⟨k₀, hk₀⟩ hub⟩
    have h1 := abs_le.1 (hemp k₀ hk₀ w.2)
    have h2 := abs_le.1 (hemp k₀ hk₀ w.1)
    have : -(2 * c) ≤ empRisk F w.2 k₀ - empRisk F w.1 k₀ := by linarith [h1.1, h2.2]
    exact this.trans (le_sSup_image hk₀ hub)
  have hHint : Integrable (fun w : Sample Z n × Sample Z n =>
      sSup ((fun k => empRisk F w.2 k - empRisk F w.1 k) '' K)) (μ.prod μ) :=
    integrable_of_abs_le hHmeas hHbdd
  -- ### Step A: Jensen / sup of expectation ≤ expectation of sup
  have hstepA : ∀ s : Sample Z n,
      sSup ((fun k => risk D F k - empRisk F s k) '' K) ≤
        ∫ s', sSup ((fun k => empRisk F s' k - empRisk F s k) '' K) ∂μ := by
    intro s
    refine csSup_le (Set.Nonempty.image _ ⟨k₀, hk₀⟩) ?_
    rintro y ⟨k, hk, rfl⟩
    have hub : ∀ (s' : Sample Z n), ∀ j ∈ K, empRisk F s' j - empRisk F s j ≤ 2 * c := by
      intro s' j hj
      have h1 := abs_le.1 (hemp j hj s')
      have h2 := abs_le.1 (hemp j hj s)
      linarith [h1.2, h2.1]
    have hint1 : Integrable (fun s' : Sample Z n => empRisk F s' k - empRisk F s k) μ :=
      integrable_of_abs_le (M := 2 * c) ((hempmeas k).sub measurable_const) (fun s' => by
        have h1 := abs_le.1 (hemp k hk s')
        have h2 := abs_le.1 (hemp k hk s)
        exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩)
    have hint2 : Integrable (fun s' : Sample Z n =>
        sSup ((fun j => empRisk F s' j - empRisk F s j) '' K)) μ :=
      integrable_of_abs_le
        (measurable_sSup_image hKc fun j => (hempmeas j).sub measurable_const)
        (fun s' => hHbdd (s, s'))
    have heq : risk D F k - empRisk F s k
        = ∫ s', (empRisk F s' k - empRisk F s k) ∂μ := by
      rw [integral_sub (integrable_of_abs_le (hempmeas k) (hemp k hk)) (integrable_const _),
        hμdef, integral_empRisk (hFint k hk) hn, integral_const]
      simp
    change risk D F k - empRisk F s k ≤
      ∫ s', sSup ((fun j => empRisk F s' j - empRisk F s j) '' K) ∂μ
    rw [heq]
    refine integral_mono hint1 hint2 fun s' => ?_
    exact le_sSup_image hk (hub s')
  -- ### Step B: to the product measure
  have hstepB : ∫ s, sSup ((fun k => risk D F k - empRisk F s k) '' K) ∂μ ≤
      ∫ w, sSup ((fun k => empRisk F w.2 k - empRisk F w.1 k) '' K) ∂(μ.prod μ) := by
    rw [integral_prod _ hHint]
    exact integral_mono hGint hHint.integral_prod_left hstepA
  -- ### Step C: the conditional swap turns the ghost gap into a signed gap
  have hstepC : ∀ σ : Fin n → Bool,
      ∫ w, sSup ((fun k => empRisk F w.2 k - empRisk F w.1 k) '' K) ∂(μ.prod μ)
        = ∫ w, sSup ((fun k => (n : ℝ)⁻¹ *
              ∑ i, signOf σ i * (F k (w.2 i) - F k (w.1 i))) '' K) ∂(μ.prod μ) := by
    intro σ
    have hT : MeasurePreserving
        (fun w : Sample Z n × Sample Z n =>
          ((fun i => if σ i then w.1 i else w.2 i : Sample Z n),
           (fun i => if σ i then w.2 i else w.1 i : Sample Z n)))
        (μ.prod μ) (μ.prod μ) := measurePreserving_condSwap (fun _ => D) σ
    have hmap : ∫ w, sSup ((fun k => empRisk F w.2 k - empRisk F w.1 k) '' K) ∂(μ.prod μ)
        = ∫ w, sSup ((fun k => empRisk F (fun i => if σ i then w.2 i else w.1 i) k
              - empRisk F (fun i => if σ i then w.1 i else w.2 i) k) '' K) ∂(μ.prod μ) := by
      conv_lhs => rw [← hT.map_eq]
      exact integral_map hT.measurable.aemeasurable
        (hT.map_eq.symm ▸ hHmeas.aestronglyMeasurable)
    rw [hmap]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    refine congrArg sSup (Set.image_congr' fun k => ?_)
    rw [empRisk, empRisk, ← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rcases hσi : σ i with _ | _ <;> simp [signOf, hσi]
  -- ### the signed sup, and `empRad` in sign-average form
  have hAmeas : ∀ σ : Fin n → Bool, Measurable fun s : Sample Z n =>
      sSup ((fun k => ∑ i, signOf σ i * F k (s i)) '' K) := fun σ =>
    measurable_sSup_image hKc fun k =>
      Finset.measurable_sum _ fun i _ => ((hmeas k).comp (measurable_pi_apply i)).const_mul _
  have hAbdd : ∀ (σ : Fin n → Bool) (s : Sample Z n),
      |sSup ((fun k => ∑ i, signOf σ i * F k (s i)) '' K)| ≤ n * c := fun σ s =>
    abs_sSup_image_le hk₀ fun k hk => abs_sum_signOf_le σ _ fun i => hbdd k hk (s i)
  have hempRad_eq : ∀ s : Sample Z n, empRad F K s
      = (n : ℝ)⁻¹ * ((2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
          sSup ((fun k => ∑ i, signOf σ i * F k (s i)) '' K)) := by
    intro s
    simp only [empRad, radComplexity, signAvg, evalFamily, Set.image_image]
  have hRadmeas : Measurable fun s : Sample Z n => empRad F K s := by
    have h : (fun s : Sample Z n => empRad F K s)
        = fun s : Sample Z n => (n : ℝ)⁻¹ * ((2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
            sSup ((fun k => ∑ i, signOf σ i * F k (s i)) '' K)) := funext hempRad_eq
    rw [h]
    exact measurable_const.mul
      (measurable_const.mul (Finset.measurable_sum _ fun σ _ => hAmeas σ))
  have hRadbdd : ∀ s : Sample Z n, |empRad F K s| ≤ c := by
    intro s
    rw [hempRad_eq s, abs_mul, abs_mul]
    have hsum : |∑ σ : Fin n → Bool, sSup ((fun k => ∑ i, signOf σ i * F k (s i)) '' K)|
        ≤ (2 ^ n : ℝ) * (n * c) := by
      calc |∑ σ : Fin n → Bool, sSup ((fun k => ∑ i, signOf σ i * F k (s i)) '' K)|
          ≤ ∑ σ : Fin n → Bool, |sSup ((fun k => ∑ i, signOf σ i * F k (s i)) '' K)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _σ : Fin n → Bool, (n : ℝ) * c :=
            Finset.sum_le_sum fun σ _ => hAbdd σ s
        _ = (2 ^ n : ℝ) * (n * c) := by simp [Finset.sum_const, mul_comm]
    have h2 : |(2 ^ n : ℝ)⁻¹| = (2 ^ n : ℝ)⁻¹ := abs_of_nonneg (by positivity)
    have h1 : |(n : ℝ)⁻¹| = (n : ℝ)⁻¹ := abs_of_nonneg (by positivity)
    rw [h1, h2]
    have hstep : (2 ^ n : ℝ)⁻¹ *
        |∑ σ : Fin n → Bool, sSup ((fun k => ∑ i, signOf σ i * F k (s i)) '' K)|
          ≤ (2 ^ n : ℝ)⁻¹ * ((2 ^ n : ℝ) * (n * c)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    calc (n : ℝ)⁻¹ * ((2 ^ n : ℝ)⁻¹ *
          |∑ σ : Fin n → Bool, sSup ((fun k => ∑ i, signOf σ i * F k (s i)) '' K)|)
        ≤ (n : ℝ)⁻¹ * ((2 ^ n : ℝ)⁻¹ * ((2 ^ n : ℝ) * (n * c))) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = c := by field_simp
  -- ### Step D: average the swap identity over all sign patterns
  have hKσbdd : ∀ (σ : Fin n → Bool) (w : Sample Z n × Sample Z n),
      |sSup ((fun k => (n : ℝ)⁻¹ *
          ∑ i, signOf σ i * (F k (w.2 i) - F k (w.1 i))) '' K)| ≤ 2 * c := by
    intro σ w
    refine abs_sSup_image_le hk₀ fun k hk => ?_
    have hb : |∑ i, signOf σ i * (F k (w.2 i) - F k (w.1 i))| ≤ (n : ℝ) * (2 * c) :=
      abs_sum_signOf_le σ _ fun i => by
        have h1 := abs_le.1 (hbdd k hk (w.2 i))
        have h2 := abs_le.1 (hbdd k hk (w.1 i))
        exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
    calc (n : ℝ)⁻¹ * |∑ i, signOf σ i * (F k (w.2 i) - F k (w.1 i))|
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (2 * c)) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 2 * c := by field_simp
  have hKσmeas : ∀ σ : Fin n → Bool, Measurable fun w : Sample Z n × Sample Z n =>
      sSup ((fun k => (n : ℝ)⁻¹ *
        ∑ i, signOf σ i * (F k (w.2 i) - F k (w.1 i))) '' K) := fun σ =>
    measurable_sSup_image hKc fun k =>
      (Finset.measurable_sum _ fun i _ =>
        ((((hmeas k).comp (measurable_pi_apply i)).comp measurable_snd).sub
          (((hmeas k).comp (measurable_pi_apply i)).comp measurable_fst)).const_mul _).const_mul _
  have hKσint : ∀ σ : Fin n → Bool, Integrable (fun w : Sample Z n × Sample Z n =>
      sSup ((fun k => (n : ℝ)⁻¹ *
        ∑ i, signOf σ i * (F k (w.2 i) - F k (w.1 i))) '' K)) (μ.prod μ) := fun σ =>
    integrable_of_abs_le (hKσmeas σ) (hKσbdd σ)
  have hHavg : ∫ w, sSup ((fun k => empRisk F w.2 k - empRisk F w.1 k) '' K) ∂(μ.prod μ)
      = ∫ w, ((2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
          sSup ((fun k => (n : ℝ)⁻¹ *
            ∑ i, signOf σ i * (F k (w.2 i) - F k (w.1 i))) '' K)) ∂(μ.prod μ) := by
    rw [integral_const_mul, integral_finsetSum _ fun σ _ => hKσint σ,
      Finset.sum_congr rfl fun σ (_ : σ ∈ Finset.univ) => (hstepC σ).symm,
      Finset.sum_const, Finset.card_univ]
    have hcard : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by simp
    rw [nsmul_eq_mul, hcard]
    field_simp
  -- ### Step E: split the signed sup and identify the two Rademacher averages
  have hstepE : ∀ w : Sample Z n × Sample Z n,
      (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
          sSup ((fun k => (n : ℝ)⁻¹ *
            ∑ i, signOf σ i * (F k (w.2 i) - F k (w.1 i))) '' K)
        ≤ empRad F K w.2 + empRad F K w.1 := by
    intro w
    have hper : ∀ σ : Fin n → Bool,
        sSup ((fun k => (n : ℝ)⁻¹ *
            ∑ i, signOf σ i * (F k (w.2 i) - F k (w.1 i))) '' K)
          ≤ (n : ℝ)⁻¹ * sSup ((fun k => ∑ i, signOf σ i * F k (w.2 i)) '' K)
            + (n : ℝ)⁻¹ *
                sSup ((fun k => ∑ i, signOf (fun j => !(σ j)) i * F k (w.1 i)) '' K) := by
      intro σ
      refine csSup_le (Set.Nonempty.image _ ⟨k₀, hk₀⟩) ?_
      rintro y ⟨k, hk, rfl⟩
      have hsplit : ∑ i, signOf σ i * (F k (w.2 i) - F k (w.1 i))
          = (∑ i, signOf σ i * F k (w.2 i))
            + ∑ i, signOf (fun j => !(σ j)) i * F k (w.1 i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases hσi : σ i with _ | _ <;> simp [signOf, hσi] <;> ring
      have hb2 : ∑ i, signOf σ i * F k (w.2 i)
          ≤ sSup ((fun k => ∑ i, signOf σ i * F k (w.2 i)) '' K) :=
        le_sSup_image hk fun j hj =>
          (abs_le.1 (abs_sum_signOf_le σ _ fun i => hbdd j hj (w.2 i))).2
      have hb1 : ∑ i, signOf (fun j => !(σ j)) i * F k (w.1 i)
          ≤ sSup ((fun k => ∑ i, signOf (fun j => !(σ j)) i * F k (w.1 i)) '' K) :=
        le_sSup_image hk fun j hj =>
          (abs_le.1 (abs_sum_signOf_le _ _ fun i => hbdd j hj (w.1 i))).2
      change (n : ℝ)⁻¹ * ∑ i, signOf σ i * (F k (w.2 i) - F k (w.1 i))
          ≤ (n : ℝ)⁻¹ * sSup ((fun k => ∑ i, signOf σ i * F k (w.2 i)) '' K)
            + (n : ℝ)⁻¹ *
                sSup ((fun k => ∑ i, signOf (fun j => !(σ j)) i * F k (w.1 i)) '' K)
      rw [hsplit, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_left hb2 (by positivity))
        (mul_le_mul_of_nonneg_left hb1 (by positivity))
    have hsum := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => hper σ
    have hmono := mul_le_mul_of_nonneg_left hsum
      (by positivity : (0 : ℝ) ≤ (2 ^ n : ℝ)⁻¹)
    refine hmono.trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib]
    have hflip : ∑ σ : Fin n → Bool, (n : ℝ)⁻¹ *
          sSup ((fun k => ∑ i, signOf (fun j => !(σ j)) i * F k (w.1 i)) '' K)
        = ∑ σ : Fin n → Bool, (n : ℝ)⁻¹ *
            sSup ((fun k => ∑ i, signOf σ i * F k (w.1 i)) '' K) :=
      sum_bool_flip (fun σ => (n : ℝ)⁻¹ *
        sSup ((fun k => ∑ i, signOf σ i * F k (w.1 i)) '' K))
    rw [hflip, hempRad_eq w.2, hempRad_eq w.1, mul_add, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  -- ### Step F: marginalize
  have hRadint2 : Integrable (fun w : Sample Z n × Sample Z n =>
      empRad F K w.2 + empRad F K w.1) (μ.prod μ) :=
    integrable_of_abs_le (M := 2 * c)
      ((hRadmeas.comp measurable_snd).add (hRadmeas.comp measurable_fst)) fun w => by
        have h1 := abs_le.1 (hRadbdd w.2)
        have h2 := abs_le.1 (hRadbdd w.1)
        exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  have hRadint1 : Integrable (fun s : Sample Z n => empRad F K s) μ :=
    integrable_of_abs_le hRadmeas hRadbdd
  have hHavgint : Integrable (fun w : Sample Z n × Sample Z n =>
      (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        sSup ((fun k => (n : ℝ)⁻¹ *
          ∑ i, signOf σ i * (F k (w.2 i) - F k (w.1 i))) '' K)) (μ.prod μ) :=
    (integrable_finsetSum _ fun σ _ => hKσint σ).const_mul _
  have hmarg : ∫ w : Sample Z n × Sample Z n,
      (empRad F K w.2 + empRad F K w.1) ∂(μ.prod μ) = 2 * ∫ s, empRad F K s ∂μ := by
    rw [integral_prod _ hRadint2]
    have hinner : ∀ s : Sample Z n, ∫ s', (empRad F K s' + empRad F K s) ∂μ
        = (∫ s', empRad F K s' ∂μ) + empRad F K s := by
      intro s
      rw [integral_add hRadint1 (integrable_const _), integral_const]
      simp
    rw [integral_congr_ae (Filter.Eventually.of_forall hinner),
      integral_add (integrable_const _) hRadint1, integral_const]
    simp
    ring
  calc ∫ s, sSup ((fun k => risk D F k - empRisk F s k) '' K) ∂μ
      ≤ ∫ w, sSup ((fun k => empRisk F w.2 k - empRisk F w.1 k) '' K) ∂(μ.prod μ) := hstepB
    _ = ∫ w, ((2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
          sSup ((fun k => (n : ℝ)⁻¹ *
            ∑ i, signOf σ i * (F k (w.2 i) - F k (w.1 i))) '' K)) ∂(μ.prod μ) := hHavg
    _ ≤ ∫ w, (empRad F K w.2 + empRad F K w.1) ∂(μ.prod μ) :=
        integral_mono hHavgint hRadint2 hstepE
    _ = 2 * ∫ s, empRad F K s ∂μ := hmarg


end StatLean.StatisticalLearning

end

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

section
/- Source module StatLean.StatisticalLearning.Rademacher.Generalization -/

/-!
# Rademacher generalization bounds

The ERM bounds in expectation and via Markov (SSBD Theorem 26.3) and the
high-probability generalization bounds (SSBD Theorem 26.5, parts 1–3, exact
constants): for a family uniformly bounded by `c`, with probability `≥ 1 − δ`,
* (1) `∀f: L_D(f) − L_S(f) ≤ 2 E_{S'} R(𝓕∘S') + c√(2 ln(2/δ)/n)`;
* (2) `∀f: L_D(f) − L_S(f) ≤ 2 R(𝓕∘S) + 4c√(2 ln(4/δ)/n)`;
* (3) ERM vs any fixed `f⋆`: `≤ 2 R(𝓕∘S) + 5c√(2 ln(8/δ)/n)`.

**Reference.** SSBD §26.1, Theorems 26.3 and 26.5, Lemma 26.4 (McDiarmid).

**Formalization notes.** McDiarmid comes from
`StatLean/ConcentrationInequalities/McDiarmid/McDiarmid.lean` (bounded differences
`2c/n` for both `sup_k(L_D − L_S)` and `R(𝓕∘S)` as functions of the sample;
this forces the LEAN-ONLY `StandardBorelSpace Z`/`Nonempty Z` instances that
the repo's McDiarmid carries). Part 3's deviation of the fixed competitor
(SSBD Eq. (26.11)) is taken from the *same* McDiarmid brick applied to
`s ↦ L_S(k⋆)` — which has the same `2c/n` bounded differences and mean
`L_D(k⋆)` (`integral_empRisk`) — rather than from a separate Hoeffding bound;
the three deviations are combined by a union bound at `δ/8` each, which lands
inside the book's frozen `5c√(2 log(8/δ)/n)`. The three high-probability
statements degenerate at `c = 0` (every loss vanishes, both sides are `0`), a
case split the McDiarmid tail calibration `exp(−n t²/(2c²)) = δ/a` needs.
Countable index (measurable suprema) + `sSup`-image sups + uniform bound.
-/

open MeasureTheory ProbabilityTheory StatLean.ConcentrationInequalities
open scoped ENNReal BigOperators

namespace StatLean.StatisticalLearning

variable {Z ι : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
  {D : Measure Z} [IsProbabilityMeasure D] {n : ℕ}
  {F : ι → Z → ℝ} {K : Set ι} {c : ℝ}

/-! ### LEAN-ONLY toolkit: countable `sSup`-of-image, bounded integrands, coordinate
perturbations, and the McDiarmid/Markov wrappers used by all six theorems.

These mirror the private helpers of `StatLean/StatisticalLearning/Rademacher/Symmetrization.lean`
(private
declarations are file-scoped, so the shared ones are restated here). -/

/-- The `sSup`-of-image spelling as an `iSup` over the subtype — the bridge to
Mathlib's countable-`iSup` measurability lemma. -/
private lemma sSup_image_eq_iSup_generalization (f : ι → ℝ) (K : Set ι) :
    sSup (f '' K) = ⨆ k : K, f k := by
  rw [Set.image_eq_range]
  rfl

/-- A uniform upper bound on the family bounds the image above. -/
private lemma bddAbove_image_generalization {f : ι → ℝ} {K : Set ι} {M : ℝ} (h : ∀ k ∈ K, f k ≤ M) :
    BddAbove (f '' K) := ⟨M, by rintro y ⟨k, hk, rfl⟩; exact h k hk⟩

/-- `csSup_le` in `sSup`-of-image form. -/
private lemma sSup_image_le_generalization {f : ι → ℝ} {K : Set ι} {M : ℝ} (hne : K.Nonempty)
    (h : ∀ k ∈ K, f k ≤ M) : sSup (f '' K) ≤ M :=
  csSup_le (hne.image f) (by rintro y ⟨k, hk, rfl⟩; exact h k hk)

/-- `le_csSup` in `sSup`-of-image form, boundedness supplied by a uniform bound. -/
private lemma le_sSup_image_generalization {f : ι → ℝ} {K : Set ι} {M : ℝ} {k : ι} (hk : k ∈ K)
    (hb : ∀ j ∈ K, f j ≤ M) : f k ≤ sSup (f '' K) :=
  le_csSup (bddAbove_image_generalization hb) ⟨k, hk, rfl⟩

/-- A uniform two-sided bound on the family transfers to the sup (one witness in
`K` supplies the lower bound). -/
private lemma abs_sSup_image_le_generalization {f : ι → ℝ} {K : Set ι} {M : ℝ} {k₀ : ι} (hk₀ : k₀ ∈ K)
    (h : ∀ k ∈ K, |f k| ≤ M) : |sSup (f '' K)| ≤ M := by
  have hub : ∀ k ∈ K, f k ≤ M := fun k hk => (abs_le.1 (h k hk)).2
  refine abs_le.2 ⟨?_, sSup_image_le_generalization ⟨k₀, hk₀⟩ hub⟩
  exact ((abs_le.1 (h k₀ hk₀)).1).trans (le_sSup_image_generalization hk₀ hub)

/-- Uniformly `d`-close families have `d`-close sups — the sup stability behind the
bounded-differences estimates. -/
private lemma abs_sSup_image_sub_le {f g : ι → ℝ} {K : Set ι} {d M : ℝ} (hne : K.Nonempty)
    (hf : ∀ k ∈ K, f k ≤ M) (hg : ∀ k ∈ K, g k ≤ M) (h : ∀ k ∈ K, |f k - g k| ≤ d) :
    |sSup (f '' K) - sSup (g '' K)| ≤ d := by
  have h1 : sSup (f '' K) ≤ sSup (g '' K) + d :=
    sSup_image_le_generalization hne fun k hk => by
      have h2 := (abs_le.1 (h k hk)).2
      have h3 : g k ≤ sSup (g '' K) := le_sSup_image_generalization hk hg
      linarith
  have h4 : sSup (g '' K) ≤ sSup (f '' K) + d :=
    sSup_image_le_generalization hne fun k hk => by
      have h2 := (abs_le.1 (h k hk)).1
      have h3 : f k ≤ sSup (f '' K) := le_sSup_image_generalization hk hf
      linarith
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- Rademacher signs have modulus one. -/
private lemma abs_signOf_generalization (σ : Fin n → Bool) (i : Fin n) : |signOf σ i| = 1 := by
  rcases h : σ i <;> simp [signOf, h]

/-- A sign-weighted sum of `n` terms of modulus `≤ M` has modulus `≤ n M`. -/
private lemma abs_sum_signOf_le_generalization (σ : Fin n → Bool) (g : Fin n → ℝ) {M : ℝ}
    (h : ∀ i, |g i| ≤ M) : |∑ i, signOf σ i * g i| ≤ n * M := by
  calc |∑ i, signOf σ i * g i| ≤ ∑ i, |signOf σ i * g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_signOf_generalization, one_mul]; exact h i
    _ = n * M := by simp [mul_comm]

/-- A countable `sSup`-of-image of measurable functions is measurable. -/
private lemma measurable_sSup_image_generalization {X : Type*} [MeasurableSpace X] {K : Set ι}
    (hKc : K.Countable) {g : ι → X → ℝ} (hg : ∀ k, Measurable (g k)) :
    Measurable fun x => sSup ((fun k => g k x) '' K) := by
  have := hKc.to_subtype
  have h : (fun x => sSup ((fun k => g k x) '' K)) = fun x => ⨆ k : K, g k x := by
    funext x; exact sSup_image_eq_iSup_generalization _ _
  rw [h]
  exact Measurable.iSup fun k => hg k

/-- A bounded measurable function is integrable against a finite measure. -/
private lemma integrable_of_abs_le_generalization {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] {f : X → ℝ} (hm : Measurable f) {M : ℝ} (h : ∀ x, |f x| ≤ M) :
    Integrable f ν :=
  (integrable_const M).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using h x)

/-! ### coordinate perturbation -/

omit [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] in
/-- Updating one coordinate changes a coordinatewise sum only through that
coordinate. -/
private lemma sum_sub_sum_update (h : Fin n → Z → ℝ) (x : Sample Z n) (j : Fin n) (y : Z) :
    (∑ i, h i (x i)) - (∑ i, h i (Function.update x j y i)) = h j (x j) - h j y := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [Function.update_of_ne hij]
    ring
  · simp

/-! ### `empRad` as a sign average -/

omit [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] in
/-- `empRad` written out as the explicit `2ⁿ`-term sign average of sups — the form
used for measurability, boundedness and bounded differences. -/
private lemma empRad_eq_signAvg (F : ι → Z → ℝ) (K : Set ι) (s : Sample Z n) :
    empRad F K s = (n : ℝ)⁻¹ * ((2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
      sSup ((fun k => ∑ i, signOf σ i * F k (s i)) '' K)) := by
  simp only [empRad, radComplexity, signAvg, evalFamily, Set.image_image]

omit [StandardBorelSpace Z] [Nonempty Z] in
/-- The empirical Rademacher complexity is measurable in the sample (finite sum of
countable sups of measurable functions). -/
private lemma measurable_empRad (hKc : K.Countable) (hmeas : ∀ k, Measurable (F k)) :
    Measurable fun s : Sample Z n => empRad F K s := by
  have h : (fun s : Sample Z n => empRad F K s)
      = fun s : Sample Z n => (n : ℝ)⁻¹ * ((2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
          sSup ((fun k => ∑ i, signOf σ i * F k (s i)) '' K)) :=
    funext (empRad_eq_signAvg F K)
  rw [h]
  exact measurable_const.mul (measurable_const.mul (Finset.measurable_sum _ fun σ _ =>
    measurable_sSup_image_generalization hKc fun k =>
      Finset.measurable_sum _ fun i _ => ((hmeas k).comp (measurable_pi_apply i)).const_mul _))

omit [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] in
/-- The empirical Rademacher complexity of a family bounded by `c` is bounded by
`c`. -/
private lemma abs_empRad_le (hK : K.Nonempty) (hbdd : ∀ k ∈ K, ∀ z, |F k z| ≤ c) (hn : 1 ≤ n)
    (s : Sample Z n) : |empRad F K s| ≤ c := by
  obtain ⟨k₀, hk₀⟩ := hK
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hA : ∀ σ : Fin n → Bool,
      |sSup ((fun k => ∑ i, signOf σ i * F k (s i)) '' K)| ≤ n * c := fun σ =>
    abs_sSup_image_le_generalization hk₀ fun k hk => abs_sum_signOf_le_generalization σ _ fun i => hbdd k hk (s i)
  rw [empRad_eq_signAvg F K s, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 ^ n : ℝ)⁻¹)]
  have hsum : |∑ σ : Fin n → Bool, sSup ((fun k => ∑ i, signOf σ i * F k (s i)) '' K)|
      ≤ (2 ^ n : ℝ) * ((n : ℝ) * c) := by
    calc |∑ σ : Fin n → Bool, sSup ((fun k => ∑ i, signOf σ i * F k (s i)) '' K)|
        ≤ ∑ σ : Fin n → Bool, |sSup ((fun k => ∑ i, signOf σ i * F k (s i)) '' K)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Fin n → Bool, (n : ℝ) * c := Finset.sum_le_sum fun σ _ => hA σ
      _ = (2 ^ n : ℝ) * ((n : ℝ) * c) := by simp [mul_comm]
  calc (n : ℝ)⁻¹ * ((2 ^ n : ℝ)⁻¹ *
        |∑ σ : Fin n → Bool, sSup ((fun k => ∑ i, signOf σ i * F k (s i)) '' K)|)
      ≤ (n : ℝ)⁻¹ * ((2 ^ n : ℝ)⁻¹ * ((2 ^ n : ℝ) * ((n : ℝ) * c))) := by
        gcongr
    _ = c := by field_simp

/-! ### risk / empirical-risk bounds -/

omit [StandardBorelSpace Z] [Nonempty Z] in
/-- Empirical risks of a family bounded by `c` are bounded by `c`. -/
private lemma abs_empRisk_le (hbdd : ∀ k ∈ K, ∀ z, |F k z| ≤ c) (hn : 1 ≤ n) {k : ι}
    (hk : k ∈ K) (s : Sample Z n) : |empRisk F s k| ≤ c :=
  abs_le.2 (Set.mem_Icc.1 (empRisk_mem_Icc (fun z => abs_le.1 (hbdd k hk z)) hn s))

omit [StandardBorelSpace Z] [Nonempty Z] in
/-- True risks of a family bounded by `c` are bounded by `c`. -/
private lemma abs_risk_le (hmeas : ∀ k, Measurable (F k)) (hbdd : ∀ k ∈ K, ∀ z, |F k z| ≤ c)
    {k : ι} (hk : k ∈ K) : |risk D F k| ≤ c :=
  abs_le.2 (Set.mem_Icc.1 (risk_mem_Icc (fun z => abs_le.1 (hbdd k hk z)) (hmeas k)))

omit [StandardBorelSpace Z] [Nonempty Z] in
/-- The representativeness gap of a single hypothesis is bounded by `2c`. -/
private lemma abs_risk_sub_empRisk_le (hmeas : ∀ k, Measurable (F k))
    (hbdd : ∀ k ∈ K, ∀ z, |F k z| ≤ c) (hn : 1 ≤ n) {k : ι} (hk : k ∈ K) (s : Sample Z n) :
    |risk D F k - empRisk F s k| ≤ 2 * c := by
  have h1 := abs_le.1 (abs_risk_le (D := D) hmeas hbdd hk)
  have h2 := abs_le.1 (abs_empRisk_le hbdd hn hk s)
  exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

omit [StandardBorelSpace Z] [Nonempty Z] [IsProbabilityMeasure D] in
/-- The representativeness functional `s ↦ sup_k (L_D(k) − L_s(k))` is measurable. -/
private lemma measurable_gap (hKc : K.Countable) (hmeas : ∀ k, Measurable (F k)) :
    Measurable fun s : Sample Z n => sSup ((fun k => risk D F k - empRisk F s k) '' K) :=
  measurable_sSup_image_generalization hKc fun k => measurable_const.sub (measurable_empRisk (hmeas k))

omit [StandardBorelSpace Z] [Nonempty Z] in
/-- The representativeness functional is bounded by `2c`. -/
private lemma abs_gap_le (hK : K.Nonempty) (hmeas : ∀ k, Measurable (F k))
    (hbdd : ∀ k ∈ K, ∀ z, |F k z| ≤ c) (hn : 1 ≤ n) (s : Sample Z n) :
    |sSup ((fun k => risk D F k - empRisk F s k) '' K)| ≤ 2 * c := by
  obtain ⟨k₀, hk₀⟩ := hK
  exact abs_sSup_image_le_generalization hk₀ fun k hk => abs_risk_sub_empRisk_le hmeas hbdd hn hk s

omit [StandardBorelSpace Z] [Nonempty Z] in
/-- The representativeness functional is integrable (bounded and measurable). -/
private lemma integrable_gap (hKc : K.Countable) (hK : K.Nonempty)
    (hmeas : ∀ k, Measurable (F k)) (hbdd : ∀ k ∈ K, ∀ z, |F k z| ≤ c) (hn : 1 ≤ n) :
    Integrable (fun s : Sample Z n =>
      sSup ((fun k => risk D F k - empRisk F s k) '' K)) (sampleLaw D n) :=
  integrable_of_abs_le_generalization (measurable_gap hKc hmeas) (abs_gap_le hK hmeas hbdd hn)

/-! ### bounded differences -/

omit [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] in
/-- **Bounded differences for the empirical risk**: changing one example moves
`L_S(k)` by at most `2c/n`. -/
private lemma abs_empRisk_sub_update_le (hbdd : ∀ k ∈ K, ∀ z, |F k z| ≤ c) (hn : 1 ≤ n)
    {k : ι} (hk : k ∈ K) (j : Fin n) (x : Sample Z n) (y : Z) :
    |empRisk F x k - empRisk F (Function.update x j y) k| ≤ 2 * c / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hd : |F k (x j) - F k y| ≤ 2 * c := by
    have h1 := abs_le.1 (hbdd k hk (x j))
    have h2 := abs_le.1 (hbdd k hk y)
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  rw [empRisk, empRisk, ← mul_sub, sum_sub_sum_update (fun _ z => F k z) x j y, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
  calc (n : ℝ)⁻¹ * |F k (x j) - F k y| ≤ (n : ℝ)⁻¹ * (2 * c) := by gcongr
    _ = 2 * c / n := by field_simp

omit [StandardBorelSpace Z] [Nonempty Z] in
/-- **Bounded differences for the representativeness functional** (SSBD Thm 26.5,
the `2c/n` of Lemma 26.4's application): changing one example moves every
element of the sup's image by `≤ 2c/n`, hence the sup itself. -/
private lemma abs_gap_sub_update_le (hK : K.Nonempty) (hmeas : ∀ k, Measurable (F k))
    (hbdd : ∀ k ∈ K, ∀ z, |F k z| ≤ c) (hn : 1 ≤ n) (j : Fin n) (x : Sample Z n) (y : Z) :
    |sSup ((fun k => risk D F k - empRisk F x k) '' K)
        - sSup ((fun k => risk D F k - empRisk F (Function.update x j y) k) '' K)|
      ≤ 2 * c / n := by
  refine abs_sSup_image_sub_le (M := 2 * c) hK
    (fun k hk => (abs_le.1 (abs_risk_sub_empRisk_le hmeas hbdd hn hk x)).2)
    (fun k hk => (abs_le.1 (abs_risk_sub_empRisk_le hmeas hbdd hn hk _)).2) fun k hk => ?_
  have he : (risk D F k - empRisk F x k)
      - (risk D F k - empRisk F (Function.update x j y) k)
      = -(empRisk F x k - empRisk F (Function.update x j y) k) := by ring
  rw [he, abs_neg]
  exact abs_empRisk_sub_update_le hbdd hn hk j x y

omit [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] in
/-- **Bounded differences for the empirical Rademacher complexity**: changing one
example moves `R(F∘S)` by at most `2c/n` (each `ε`-sup moves by `≤ 2c`, and the
average carries the `n⁻¹`). -/
private lemma abs_empRad_sub_update_le (hK : K.Nonempty)
    (hbdd : ∀ k ∈ K, ∀ z, |F k z| ≤ c) (hn : 1 ≤ n) (j : Fin n) (x : Sample Z n) (y : Z) :
    |empRad F K x - empRad F K (Function.update x j y)| ≤ 2 * c / n := by
  obtain ⟨k₀, hk₀⟩ := hK
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hbdd k₀ hk₀ (x j))
  have hper : ∀ σ : Fin n → Bool,
      |sSup ((fun k => ∑ i, signOf σ i * F k (x i)) '' K)
        - sSup ((fun k => ∑ i, signOf σ i * F k (Function.update x j y i)) '' K)|
        ≤ 2 * c := by
    intro σ
    refine abs_sSup_image_sub_le (M := (n : ℝ) * c) ⟨k₀, hk₀⟩
      (fun k hk => (abs_le.1 (abs_sum_signOf_le_generalization σ _ fun i => hbdd k hk (x i))).2)
      (fun k hk => (abs_le.1 (abs_sum_signOf_le_generalization σ _ fun i => hbdd k hk _)).2) fun k hk => ?_
    rw [sum_sub_sum_update (fun i z => signOf σ i * F k z) x j y]
    have he : signOf σ j * F k (x j) - signOf σ j * F k y
        = signOf σ j * (F k (x j) - F k y) := by ring
    rw [he, abs_mul, abs_signOf_generalization, one_mul]
    have h1 := abs_le.1 (hbdd k hk (x j))
    have h2 := abs_le.1 (hbdd k hk y)
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  rw [empRad_eq_signAvg F K x, empRad_eq_signAvg F K (Function.update x j y), ← mul_sub,
    ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 ^ n : ℝ)⁻¹)]
  have hsum : |∑ σ : Fin n → Bool, (sSup ((fun k => ∑ i, signOf σ i * F k (x i)) '' K)
        - sSup ((fun k => ∑ i, signOf σ i * F k (Function.update x j y i)) '' K))|
      ≤ (2 ^ n : ℝ) * (2 * c) := by
    calc |∑ σ : Fin n → Bool, (sSup ((fun k => ∑ i, signOf σ i * F k (x i)) '' K)
            - sSup ((fun k => ∑ i, signOf σ i * F k (Function.update x j y i)) '' K))|
        ≤ ∑ σ : Fin n → Bool, |sSup ((fun k => ∑ i, signOf σ i * F k (x i)) '' K)
            - sSup ((fun k => ∑ i, signOf σ i * F k (Function.update x j y i)) '' K)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Fin n → Bool, 2 * c := Finset.sum_le_sum fun σ _ => hper σ
      _ = (2 ^ n : ℝ) * (2 * c) := by simp [mul_comm]
  calc (n : ℝ)⁻¹ * ((2 ^ n : ℝ)⁻¹ * |∑ σ : Fin n → Bool,
        (sSup ((fun k => ∑ i, signOf σ i * F k (x i)) '' K)
          - sSup ((fun k => ∑ i, signOf σ i * F k (Function.update x j y i)) '' K))|)
      ≤ (n : ℝ)⁻¹ * ((2 ^ n : ℝ)⁻¹ * ((2 ^ n : ℝ) * (2 * c))) := by gcongr
    _ = 2 * c / n := by field_simp

/-! ### McDiarmid on the sample law, and the tail arithmetic -/

/-- McDiarmid (`ConcentrationInequalities.McDiarmid`) specialized to the i.i.d.
sample law with the uniform bounded-differences constant `2c/n`; the exponent
`−2t²/∑ₖcₖ²` becomes the book's `−n t²/(2c²)`. -/
private lemma mcdiarmid_sampleLaw {f : Sample Z n → ℝ} (hf : Measurable f)
    (hint : Integrable f (sampleLaw D n))
    (hbd : ∀ (j : Fin n) (x : Sample Z n) (y : Z),
      |f x - f (Function.update x j y)| ≤ 2 * c / n)
    (hc : 0 ≤ c) (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    sampleLaw D n {s | t < f s - ∫ s', f s' ∂(sampleLaw D n)}
      ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * t ^ 2 / (2 * c ^ 2))) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hmc := McDiarmid (μ := sampleLaw D n) (β := fun _ : Fin n => Z)
    (fun (i : Fin n) (s : Sample Z n) => s i) (fun i => measurable_pi_apply i) f hf
    (fun _ => 2 * c / n) (fun _ => div_nonneg (by linarith) hnR.le) hbd
    iIndepFun_eval_sampleLaw hint ht
  have hexp : Real.exp (-2 * t ^ 2 / (∑ _k : Fin n, (2 * c / n) ^ 2))
      = Real.exp (-(n : ℝ) * t ^ 2 / (2 * c ^ 2)) := by
    congr 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
      field_simp
  rw [hexp] at hmc
  exact hmc

/-- The book's threshold calibration: at `t = c √(2 log(a/δ)/n)` the McDiarmid tail
`exp(−n t²/(2c²))` equals `δ/a` (SSBD Thm 26.5's choice of constants). -/
private lemma exp_tail_eq {a δ t : ℝ} (hc : 0 < c) (hn : 1 ≤ n) (ha : 0 < a) (hδ : 0 < δ)
    (hL : 0 ≤ Real.log (a / δ)) (ht : t = c * Real.sqrt (2 * Real.log (a / δ) / n)) :
    Real.exp (-(n : ℝ) * t ^ 2 / (2 * c ^ 2)) = δ / a := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hnn : (0 : ℝ) ≤ 2 * Real.log (a / δ) / n := div_nonneg (by linarith) hnR.le
  have hsq : t ^ 2 = c ^ 2 * (2 * Real.log (a / δ) / n) := by
    rw [ht, mul_pow, Real.sq_sqrt hnn]
  have hkey : -(n : ℝ) * t ^ 2 / (2 * c ^ 2) = -Real.log (a / δ) := by
    rw [hsq]
    field_simp
  rw [hkey, Real.exp_neg, Real.exp_log (by positivity), inv_div]

/-- A small complement gives a `1 − δ` lower bound on the (possibly non-measurable,
outer-measure) event, by subadditivity. -/
private lemma prob_ge_of_compl_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {E : Set X} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ν Eᶜ ≤ ENNReal.ofReal δ) : ENNReal.ofReal (1 - δ) ≤ ν E := by
  have h1 : (1 : ℝ≥0∞) ≤ ν E + ν Eᶜ := by
    have h2 := measure_union_le (μ := ν) E Eᶜ
    rwa [Set.union_compl_self, measure_univ] at h2
  have h3 : (1 : ℝ≥0∞) ≤ ν E + ENNReal.ofReal δ := h1.trans (add_le_add le_rfl h)
  rw [ENNReal.ofReal_sub _ hδ, ENNReal.ofReal_one]
  exact tsub_le_iff_right.2 h3

/-- **Markov's inequality** in the `1 − δ` form used by SSBD Thm 26.3: a nonnegative
integrable `f` with `E f ≤ R` satisfies `f ≤ R/δ` with probability `≥ 1 − δ`.
The degenerate `R = 0` case is handled by `f =ᵐ 0`. -/
private lemma markov_prob {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {f : X → ℝ} {R δ : ℝ} (hf : Integrable f ν) (hnn : ∀ x, 0 ≤ f x)
    (hR : ∫ x, f x ∂ν ≤ R) (hδ : 0 < δ) :
    ENNReal.ofReal (1 - δ) ≤ ν {x | f x ≤ R / δ} := by
  refine prob_ge_of_compl_le hδ.le ?_
  have hI : 0 ≤ ∫ x, f x ∂ν := integral_nonneg hnn
  have hR0 : 0 ≤ R := hI.trans hR
  rcases eq_or_lt_of_le hR0 with hR' | hRpos
  · have hI0 : ∫ x, f x ∂ν = 0 := le_antisymm (hR.trans hR'.symm.le) hI
    have hae := (integral_eq_zero_iff_of_nonneg hnn hf).1 hI0
    have hnull : ν {x | ¬ (f x = 0)} = 0 := ae_iff.1 hae
    have hsub : {x | f x ≤ R / δ}ᶜ ⊆ {x | ¬ (f x = 0)} := by
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
      have hx' : R / δ < f x := hx
      rw [← hR', zero_div] at hx'
      exact fun h => absurd h (ne_of_gt hx')
    calc ν {x | f x ≤ R / δ}ᶜ ≤ ν {x | ¬ (f x = 0)} := measure_mono hsub
      _ = 0 := hnull
      _ ≤ ENNReal.ofReal δ := zero_le
  · have hsub : {x | f x ≤ R / δ}ᶜ ⊆ {x | R / δ ≤ f x} := by
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
      exact hx.le
    have hpos : 0 < R / δ := div_pos hRpos hδ
    have hmark := mul_meas_ge_le_integral_of_nonneg (μ := ν)
      (Filter.Eventually.of_forall hnn) hf (R / δ)
    have h2 : (R / δ) * ν.real {x | R / δ ≤ f x} ≤ (R / δ) * δ := by
      rw [div_mul_cancel₀ R hδ.ne']
      exact hmark.trans hR
    have hreal : ν.real {x | R / δ ≤ f x} ≤ δ := le_of_mul_le_mul_left h2 hpos
    calc ν {x | f x ≤ R / δ}ᶜ ≤ ν {x | R / δ ≤ f x} := measure_mono hsub
      _ = ENNReal.ofReal (ν.real {x | R / δ ≤ f x}) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hreal

/-- The good event of SSBD Thm 26.5: `f` exceeds its mean by more than
`c √(2 log(a/δ)/n)` with probability at most `δ/a`. -/
private lemma mcdiarmid_event {f : Sample Z n → ℝ} (hf : Measurable f)
    (hint : Integrable f (sampleLaw D n))
    (hbd : ∀ (j : Fin n) (x : Sample Z n) (y : Z),
      |f x - f (Function.update x j y)| ≤ 2 * c / n)
    (hc : 0 < c) (hn : 1 ≤ n) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hle : δ ≤ a) :
    sampleLaw D n {s | f s ≤ (∫ s', f s' ∂(sampleLaw D n))
        + c * Real.sqrt (2 * Real.log (a / δ) / n)}ᶜ ≤ ENNReal.ofReal (δ / a) := by
  have hL : 0 ≤ Real.log (a / δ) := Real.log_nonneg ((one_le_div hδ).2 hle)
  have ht : 0 ≤ c * Real.sqrt (2 * Real.log (a / δ) / n) :=
    mul_nonneg hc.le (Real.sqrt_nonneg _)
  have hsub : {s : Sample Z n | f s ≤ (∫ s', f s' ∂(sampleLaw D n))
        + c * Real.sqrt (2 * Real.log (a / δ) / n)}ᶜ
      ⊆ {s | c * Real.sqrt (2 * Real.log (a / δ) / n)
            < f s - ∫ s', f s' ∂(sampleLaw D n)} := by
    intro s hs
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hs
    simp only [Set.mem_ofPred_eq]
    linarith
  calc sampleLaw D n {s | f s ≤ (∫ s', f s' ∂(sampleLaw D n))
          + c * Real.sqrt (2 * Real.log (a / δ) / n)}ᶜ
      ≤ sampleLaw D n {s | c * Real.sqrt (2 * Real.log (a / δ) / n)
          < f s - ∫ s', f s' ∂(sampleLaw D n)} := measure_mono hsub
    _ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) *
          (c * Real.sqrt (2 * Real.log (a / δ) / n)) ^ 2 / (2 * c ^ 2))) :=
        mcdiarmid_sampleLaw hf hint hbd hc.le hn ht
    _ = ENNReal.ofReal (δ / a) := by rw [exp_tail_eq hc hn ha hδ hL rfl]

/-- **SSBD Theorem 26.3 (first display)**: an ERM-style selector's expected
overfitting gap is at most twice the expected Rademacher complexity:
`E_S[L_D(A(S)) − L_S(A(S))] ≤ 2 E_S R(F∘S)` whenever `A` selects in `K`. -/
theorem integral_risk_sub_empRisk_le_two_mul_integral_empRad
    {A : Sample Z n → ι}
    -- USER-INPUT: nonempty family; SSBD §26.1 (implicit)
    -- LEAN-ONLY: countable family, so the supremum is measurable
    (hKc : K.Countable)
    (hK : K.Nonempty)
    -- USER-INPUT: measurability of the family; SSBD Remark 3.1
    (hmeas : ∀ k, Measurable (F k))
    -- USER-INPUT: uniform bound `|f| ≤ c`; SSBD Thm 26.5 setting
    (hbdd : ∀ k ∈ K, ∀ z, |F k z| ≤ c)
    -- USER-INPUT: the selector stays in the family; SSBD §26.1 (ERM ∈ 𝓗)
    (hA : ∀ s, A s ∈ K)
    -- LEAN-ONLY: a.e.-strong measurability of the selected risk/empirical
    -- gap in the sample (the book's `E[…]` presupposes it)
    (hAmeas : AEStronglyMeasurable
      (fun s => risk D F (A s) - empRisk F s (A s)) (sampleLaw D n))
    -- USER-INPUT: at least one example; SSBD §26.1 (implicit)
    (hn : 1 ≤ n) :
    ∫ s, (risk D F (A s) - empRisk F s (A s)) ∂(sampleLaw D n) ≤
      2 * ∫ s, empRad F K s ∂(sampleLaw D n) := by
  have hAint : Integrable (fun s => risk D F (A s) - empRisk F s (A s)) (sampleLaw D n) :=
    (integrable_const (2 * c)).mono' hAmeas (Filter.Eventually.of_forall fun s => by
      simpa [Real.norm_eq_abs] using abs_risk_sub_empRisk_le hmeas hbdd hn (hA s) s)
  calc ∫ s, (risk D F (A s) - empRisk F s (A s)) ∂(sampleLaw D n)
      ≤ ∫ s, sSup ((fun k => risk D F k - empRisk F s k) '' K) ∂(sampleLaw D n) :=
        integral_mono hAint (integrable_gap hKc hK hmeas hbdd hn) fun s =>
          le_sSup_image_generalization (hA s) fun k hk =>
            (abs_le.1 (abs_risk_sub_empRisk_le hmeas hbdd hn hk s)).2
    _ ≤ 2 * ∫ s, empRad F K s ∂(sampleLaw D n) :=
        integral_sup_risk_sub_empRisk_le_two_mul_integral_empRad F K hKc hK hmeas hbdd hn


/-- **SSBD Theorem 26.3 (second display)**: for an ERM selector `A` and any
competitor `kStar ∈ K`,
`E_S[L_D(A(S))] − L_D(kStar) ≤ 2 E_S R(F∘S)`. -/
theorem integral_risk_erm_sub_risk_le_two_mul_integral_empRad
    {A : Sample Z n → ι} {kStar : ι}
    -- LEAN-ONLY: countable family, so the supremum is measurable
    (hKc : K.Countable)
    (hK : K.Nonempty)
    (hmeas : ∀ k, Measurable (F k))
    (hbdd : ∀ k ∈ K, ∀ z, |F k z| ≤ c)
    -- USER-INPUT: `A` is an ERM selector over `K`; SSBD Thm 26.3
    (hA : ∀ s, A s ∈ K ∧ ∀ k ∈ K, empRisk F s (A s) ≤ empRisk F s k)
    -- USER-INPUT: the competitor lies in the family; SSBD Thm 26.3
    (hkStar : kStar ∈ K)
    -- LEAN-ONLY: a.e.-strong measurability of the selected risk
    (hAmeas : AEStronglyMeasurable
      (fun s => risk D F (A s)) (sampleLaw D n))
    (hn : 1 ≤ n) :
    ∫ s, risk D F (A s) ∂(sampleLaw D n) - risk D F kStar ≤
      2 * ∫ s, empRad F K s ∂(sampleLaw D n) := by
  have hAint : Integrable (fun s => risk D F (A s)) (sampleLaw D n) :=
    (integrable_const c).mono' hAmeas (Filter.Eventually.of_forall fun s => by
      simpa [Real.norm_eq_abs] using abs_risk_le (D := D) hmeas hbdd (hA s).1)
  have hkint : Integrable (fun s : Sample Z n => empRisk F s kStar) (sampleLaw D n) :=
    integrable_of_abs_le_generalization (measurable_empRisk (hmeas kStar)) (abs_empRisk_le hbdd hn hkStar)
  have hgapint := integrable_gap (D := D) hKc hK hmeas hbdd hn
  have hptw : ∀ s : Sample Z n, risk D F (A s) ≤
      sSup ((fun k => risk D F k - empRisk F s k) '' K) + empRisk F s kStar := by
    intro s
    have h1 : risk D F (A s) - empRisk F s (A s)
        ≤ sSup ((fun k => risk D F k - empRisk F s k) '' K) :=
      le_sSup_image_generalization (hA s).1 fun k hk =>
        (abs_le.1 (abs_risk_sub_empRisk_le hmeas hbdd hn hk s)).2
    have h2 : empRisk F s (A s) ≤ empRisk F s kStar := (hA s).2 kStar hkStar
    linarith
  have hstep : ∫ s, risk D F (A s) ∂(sampleLaw D n)
      ≤ (∫ s, sSup ((fun k => risk D F k - empRisk F s k) '' K) ∂(sampleLaw D n))
        + risk D F kStar := by
    calc ∫ s, risk D F (A s) ∂(sampleLaw D n)
        ≤ ∫ s, (sSup ((fun k => risk D F k - empRisk F s k) '' K) + empRisk F s kStar)
            ∂(sampleLaw D n) := integral_mono hAint (hgapint.add hkint) hptw
      _ = (∫ s, sSup ((fun k => risk D F k - empRisk F s k) '' K) ∂(sampleLaw D n))
            + risk D F kStar := by
          rw [integral_add hgapint hkint,
            integral_empRisk (integrable_of_abs_le_generalization (hmeas kStar) (hbdd kStar hkStar)) hn]
  have h262 := integral_sup_risk_sub_empRisk_le_two_mul_integral_empRad (D := D) F K hKc hK
    hmeas hbdd hn
  linarith


/-- **SSBD Theorem 26.3 (third display, Markov)**: with probability `≥ 1 − δ`,
the ERM excess risk over the best competitor is at most
`2 E_{S'} R(F∘S')/δ`. -/
theorem measure_erm_excess_le_two_mul_integral_empRad_div
    {A : Sample Z n → ι} {kStar : ι} {δ : ℝ}
    -- LEAN-ONLY: countable family, so the supremum is measurable
    (hKc : K.Countable)
    (hK : K.Nonempty)
    (hmeas : ∀ k, Measurable (F k))
    (hbdd : ∀ k ∈ K, ∀ z, |F k z| ≤ c)
    (hA : ∀ s, A s ∈ K ∧ ∀ k ∈ K, empRisk F s (A s) ≤ empRisk F s k)
    -- USER-INPUT: `kStar` is a risk minimizer of the family (so the excess is
    -- nonnegative and Markov applies); SSBD Thm 26.3
    (hkStar : kStar ∈ K) (hmin : ∀ k ∈ K, risk D F kStar ≤ risk D F k)
    (hAmeas : AEStronglyMeasurable
      (fun s => risk D F (A s)) (sampleLaw D n))
    (hn : 1 ≤ n)
    -- USER-INPUT: `δ ∈ (0,1)`; SSBD Thm 26.3
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    ENNReal.ofReal (1 - δ) ≤
      sampleLaw D n {s | risk D F (A s) - risk D F kStar ≤
        2 * (∫ s', empRad F K s' ∂(sampleLaw D n)) / δ} := by
  have hAint : Integrable (fun s => risk D F (A s)) (sampleLaw D n) :=
    (integrable_const c).mono' hAmeas (Filter.Eventually.of_forall fun s => by
      simpa [Real.norm_eq_abs] using abs_risk_le (D := D) hmeas hbdd (hA s).1)
  have hXint : Integrable (fun s => risk D F (A s) - risk D F kStar) (sampleLaw D n) :=
    hAint.sub (integrable_const _)
  have hXnn : ∀ s : Sample Z n, 0 ≤ risk D F (A s) - risk D F kStar := fun s =>
    sub_nonneg.2 (hmin _ (hA s).1)
  have hXR : ∫ s, (risk D F (A s) - risk D F kStar) ∂(sampleLaw D n)
      ≤ 2 * ∫ s', empRad F K s' ∂(sampleLaw D n) := by
    rw [integral_sub hAint (integrable_const _), integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    exact integral_risk_erm_sub_risk_le_two_mul_integral_empRad hKc hK hmeas hbdd hA
      hkStar hAmeas hn
  exact markov_prob hXint hXnn hXR hδ


/-- **SSBD Theorem 26.5, part 1**: with probability `≥ 1 − δ`, simultaneously
for every `k ∈ K`,
`L_D(F k) − L_S(F k) ≤ 2 E_{S'∼Dⁿ} R(F∘S') + c √(2 ln(2/δ)/n)`. -/
theorem rademacher_generalization_expected {δ : ℝ}
    -- LEAN-ONLY: countable family, so the supremum is measurable
    (hKc : K.Countable)
    (hK : K.Nonempty)
    (hmeas : ∀ k, Measurable (F k))
    -- USER-INPUT: uniform bound `|ℓ(h,z)| ≤ c`; SSBD Thm 26.5
    (hbdd : ∀ k ∈ K, ∀ z, |F k z| ≤ c)
    (hn : 1 ≤ n)
    -- USER-INPUT: `δ ∈ (0,1)`; SSBD Thm 26.5
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    ENNReal.ofReal (1 - δ) ≤
      sampleLaw D n {s | ∀ k ∈ K,
        risk D F k - empRisk F s k ≤
          2 * (∫ s', empRad F K s' ∂(sampleLaw D n)) +
            c * Real.sqrt (2 * Real.log (2 / δ) / n)} := by
  obtain ⟨k₀, hk₀⟩ := hK
  have hK' : K.Nonempty := ⟨k₀, hk₀⟩
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hbdd k₀ hk₀ (Classical.arbitrary Z))
  rcases eq_or_lt_of_le hc0 with hc | hcpos
  · have hF0 : ∀ k ∈ K, ∀ z, F k z = 0 := by
      intro k hk z
      have h := hbdd k hk z
      rw [← hc] at h
      exact abs_eq_zero.1 (le_antisymm h (abs_nonneg _))
    have hrisk0 : ∀ k ∈ K, risk D F k = 0 := fun k hk => by simp [risk, hF0 k hk]
    have hemp0 : ∀ (s : Sample Z n) (k : ι), k ∈ K → empRisk F s k = 0 := fun s k hk => by
      simp [empRisk, hF0 k hk]
    have hrad0 : ∀ s : Sample Z n, empRad F K s = 0 := by
      intro s
      rw [empRad_eq_signAvg]
      have hz : ∀ σ : Fin n → Bool,
          sSup ((fun k => ∑ i, signOf σ i * F k (s i)) '' K) = 0 := by
        intro σ
        have himg : (fun k => ∑ i, signOf σ i * F k (s i)) '' K = (fun _ : ι => (0 : ℝ)) '' K :=
          Set.image_congr fun k hk => by simp [hF0 k hk]
        rw [himg, Set.Nonempty.image_const hK', csSup_singleton]
      simp [hz]
    have hset : {s : Sample Z n | ∀ k ∈ K, risk D F k - empRisk F s k ≤
        2 * (∫ s', empRad F K s' ∂(sampleLaw D n)) +
          c * Real.sqrt (2 * Real.log (2 / δ) / n)} = Set.univ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro k hk
      rw [hrisk0 k hk, hemp0 s k hk, ← hc]
      simp [hrad0]
    rw [hset, measure_univ]
    exact ENNReal.ofReal_le_one.2 (by linarith)
  · have hev := mcdiarmid_event (D := D)
      (f := fun s : Sample Z n => sSup ((fun k => risk D F k - empRisk F s k) '' K))
      (measurable_gap hKc hmeas) (integrable_gap (D := D) hKc hK' hmeas hbdd hn)
      (fun j x y => abs_gap_sub_update_le hK' hmeas hbdd hn j x y) hcpos hn
      (a := 2) two_pos hδ (by linarith)
    have h262 := integral_sup_risk_sub_empRisk_le_two_mul_integral_empRad (D := D) F K hKc hK'
      hmeas hbdd hn
    have hgood : ENNReal.ofReal (1 - δ) ≤ sampleLaw D n
        {s : Sample Z n | sSup ((fun k => risk D F k - empRisk F s k) '' K)
          ≤ (∫ s', sSup ((fun k => risk D F k - empRisk F s' k) '' K) ∂(sampleLaw D n))
            + c * Real.sqrt (2 * Real.log (2 / δ) / n)} :=
      prob_ge_of_compl_le hδ.le (hev.trans (ENNReal.ofReal_le_ofReal (by linarith)))
    refine hgood.trans (measure_mono fun s hs k hk => ?_)
    have h1 : risk D F k - empRisk F s k
        ≤ sSup ((fun k => risk D F k - empRisk F s k) '' K) :=
      le_sSup_image_generalization hk fun j hj => (abs_le.1 (abs_risk_sub_empRisk_le hmeas hbdd hn hj s)).2
    have h2 : sSup ((fun k => risk D F k - empRisk F s k) '' K)
        ≤ (∫ s', sSup ((fun k => risk D F k - empRisk F s' k) '' K) ∂(sampleLaw D n))
          + c * Real.sqrt (2 * Real.log (2 / δ) / n) := hs
    linarith


/-- **SSBD Theorem 26.5, part 2** (data-dependent bound): with probability
`≥ 1 − δ`, simultaneously for every `k ∈ K`,
`L_D(F k) − L_S(F k) ≤ 2 R(F∘S) + 4c √(2 ln(4/δ)/n)`. -/
theorem rademacher_generalization_empirical {δ : ℝ}
    -- LEAN-ONLY: countable family, so the supremum is measurable
    (hKc : K.Countable)
    (hK : K.Nonempty)
    (hmeas : ∀ k, Measurable (F k))
    (hbdd : ∀ k ∈ K, ∀ z, |F k z| ≤ c)
    (hn : 1 ≤ n)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    ENNReal.ofReal (1 - δ) ≤
      sampleLaw D n {s | ∀ k ∈ K,
        risk D F k - empRisk F s k ≤
          2 * empRad F K s + 4 * c * Real.sqrt (2 * Real.log (4 / δ) / n)} := by
  obtain ⟨k₀, hk₀⟩ := hK
  have hK' : K.Nonempty := ⟨k₀, hk₀⟩
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hbdd k₀ hk₀ (Classical.arbitrary Z))
  rcases eq_or_lt_of_le hc0 with hc | hcpos
  · have hF0 : ∀ k ∈ K, ∀ z, F k z = 0 := by
      intro k hk z
      have h := hbdd k hk z
      rw [← hc] at h
      exact abs_eq_zero.1 (le_antisymm h (abs_nonneg _))
    have hrisk0 : ∀ k ∈ K, risk D F k = 0 := fun k hk => by simp [risk, hF0 k hk]
    have hemp0 : ∀ (s : Sample Z n) (k : ι), k ∈ K → empRisk F s k = 0 := fun s k hk => by
      simp [empRisk, hF0 k hk]
    have hrad0 : ∀ s : Sample Z n, empRad F K s = 0 := by
      intro s
      rw [empRad_eq_signAvg]
      have hz : ∀ σ : Fin n → Bool,
          sSup ((fun k => ∑ i, signOf σ i * F k (s i)) '' K) = 0 := by
        intro σ
        have himg : (fun k => ∑ i, signOf σ i * F k (s i)) '' K = (fun _ : ι => (0 : ℝ)) '' K :=
          Set.image_congr fun k hk => by simp [hF0 k hk]
        rw [himg, Set.Nonempty.image_const hK', csSup_singleton]
      simp [hz]
    have hset : {s : Sample Z n | ∀ k ∈ K, risk D F k - empRisk F s k ≤
        2 * empRad F K s + 4 * c * Real.sqrt (2 * Real.log (4 / δ) / n)} = Set.univ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro k hk
      rw [hrisk0 k hk, hemp0 s k hk, ← hc]
      simp [hrad0]
    rw [hset, measure_univ]
    exact ENNReal.ofReal_le_one.2 (by linarith)
  · have hu : 0 ≤ c * Real.sqrt (2 * Real.log (4 / δ) / n) :=
      mul_nonneg hcpos.le (Real.sqrt_nonneg _)
    have hRmeas : Measurable fun s : Sample Z n => empRad F K s := measurable_empRad hKc hmeas
    have hRint : Integrable (fun s : Sample Z n => empRad F K s) (sampleLaw D n) :=
      integrable_of_abs_le_generalization hRmeas (abs_empRad_le hK' hbdd hn)
    have hev1 := mcdiarmid_event (D := D)
      (f := fun s : Sample Z n => sSup ((fun k => risk D F k - empRisk F s k) '' K))
      (measurable_gap hKc hmeas) (integrable_gap (D := D) hKc hK' hmeas hbdd hn)
      (fun j x y => abs_gap_sub_update_le hK' hmeas hbdd hn j x y) hcpos hn
      (a := 4) (by norm_num) hδ (by linarith)
    have hev2 := mcdiarmid_event (D := D) (f := fun s : Sample Z n => -empRad F K s)
      hRmeas.neg hRint.neg
      (fun j x y => by
        have h : -empRad F K x - -empRad F K (Function.update x j y)
            = -(empRad F K x - empRad F K (Function.update x j y)) := by ring
        rw [h, abs_neg]
        exact abs_empRad_sub_update_le hK' hbdd hn j x y) hcpos hn
      (a := 4) (by norm_num) hδ (by linarith)
    have h262 := integral_sup_risk_sub_empRisk_le_two_mul_integral_empRad (D := D) F K hKc hK'
      hmeas hbdd hn
    have hbound : sampleLaw D n
        ({s : Sample Z n | sSup ((fun k => risk D F k - empRisk F s k) '' K)
            ≤ (∫ s', sSup ((fun k => risk D F k - empRisk F s' k) '' K) ∂(sampleLaw D n))
              + c * Real.sqrt (2 * Real.log (4 / δ) / n)}
          ∩ {s : Sample Z n | -empRad F K s
            ≤ (∫ s', -empRad F K s' ∂(sampleLaw D n))
              + c * Real.sqrt (2 * Real.log (4 / δ) / n)})ᶜ ≤ ENNReal.ofReal δ := by
      rw [Set.compl_inter]
      refine (measure_union_le _ _).trans ?_
      refine (add_le_add hev1 hev2).trans ?_
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    refine (prob_ge_of_compl_le hδ.le hbound).trans (measure_mono fun s hs k hk => ?_)
    have h1 : risk D F k - empRisk F s k
        ≤ sSup ((fun k => risk D F k - empRisk F s k) '' K) :=
      le_sSup_image_generalization hk fun j hj => (abs_le.1 (abs_risk_sub_empRisk_le hmeas hbdd hn hj s)).2
    have h2 : sSup ((fun k => risk D F k - empRisk F s k) '' K)
        ≤ (∫ s', sSup ((fun k => risk D F k - empRisk F s' k) '' K) ∂(sampleLaw D n))
          + c * Real.sqrt (2 * Real.log (4 / δ) / n) := hs.1
    have h3 : -empRad F K s ≤ (∫ s', -empRad F K s' ∂(sampleLaw D n))
          + c * Real.sqrt (2 * Real.log (4 / δ) / n) := hs.2
    rw [integral_neg] at h3
    linarith


/-- **SSBD Theorem 26.5, part 3** (ERM excess risk, data-dependent): for an
ERM selector `A` and any fixed `kStar ∈ K`, with probability `≥ 1 − δ`,
`L_D(A(S)) − L_D(kStar) ≤ 2 R(F∘S) + 5c √(2 ln(8/δ)/n)`. -/
theorem rademacher_erm_excess {A : Sample Z n → ι} {kStar : ι} {δ : ℝ}
    -- LEAN-ONLY: countable family, so the supremum is measurable
    (hKc : K.Countable)
    (hK : K.Nonempty)
    (hmeas : ∀ k, Measurable (F k))
    (hbdd : ∀ k ∈ K, ∀ z, |F k z| ≤ c)
    -- USER-INPUT: `A` is an ERM selector over `K`; SSBD Thm 26.5(3)
    (hA : ∀ s, A s ∈ K ∧ ∀ k ∈ K, empRisk F s (A s) ≤ empRisk F s k)
    -- USER-INPUT: fixed competitor; SSBD Thm 26.5(3) ("for any h⋆")
    (hkStar : kStar ∈ K)
    (hn : 1 ≤ n)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    ENNReal.ofReal (1 - δ) ≤
      sampleLaw D n {s |
        risk D F (A s) - risk D F kStar ≤
          2 * empRad F K s + 5 * c * Real.sqrt (2 * Real.log (8 / δ) / n)} := by
  obtain ⟨k₀, hk₀⟩ := hK
  have hK' : K.Nonempty := ⟨k₀, hk₀⟩
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hbdd k₀ hk₀ (Classical.arbitrary Z))
  rcases eq_or_lt_of_le hc0 with hc | hcpos
  · have hF0 : ∀ k ∈ K, ∀ z, F k z = 0 := by
      intro k hk z
      have h := hbdd k hk z
      rw [← hc] at h
      exact abs_eq_zero.1 (le_antisymm h (abs_nonneg _))
    have hrisk0 : ∀ k ∈ K, risk D F k = 0 := fun k hk => by simp [risk, hF0 k hk]
    have hrad0 : ∀ s : Sample Z n, empRad F K s = 0 := by
      intro s
      rw [empRad_eq_signAvg]
      have hz : ∀ σ : Fin n → Bool,
          sSup ((fun k => ∑ i, signOf σ i * F k (s i)) '' K) = 0 := by
        intro σ
        have himg : (fun k => ∑ i, signOf σ i * F k (s i)) '' K = (fun _ : ι => (0 : ℝ)) '' K :=
          Set.image_congr fun k hk => by simp [hF0 k hk]
        rw [himg, Set.Nonempty.image_const hK', csSup_singleton]
      simp [hz]
    have hset : {s : Sample Z n | risk D F (A s) - risk D F kStar ≤
        2 * empRad F K s + 5 * c * Real.sqrt (2 * Real.log (8 / δ) / n)} = Set.univ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [hrisk0 _ (hA s).1, hrisk0 _ hkStar, ← hc]
      simp [hrad0]
    rw [hset, measure_univ]
    exact ENNReal.ofReal_le_one.2 (by linarith)
  · have hv : 0 ≤ c * Real.sqrt (2 * Real.log (8 / δ) / n) :=
      mul_nonneg hcpos.le (Real.sqrt_nonneg _)
    have hRmeas : Measurable fun s : Sample Z n => empRad F K s := measurable_empRad hKc hmeas
    have hRint : Integrable (fun s : Sample Z n => empRad F K s) (sampleLaw D n) :=
      integrable_of_abs_le_generalization hRmeas (abs_empRad_le hK' hbdd hn)
    have hev1 := mcdiarmid_event (D := D)
      (f := fun s : Sample Z n => sSup ((fun k => risk D F k - empRisk F s k) '' K))
      (measurable_gap hKc hmeas) (integrable_gap (D := D) hKc hK' hmeas hbdd hn)
      (fun j x y => abs_gap_sub_update_le hK' hmeas hbdd hn j x y) hcpos hn
      (a := 8) (by norm_num) hδ (by linarith)
    have hev2 := mcdiarmid_event (D := D) (f := fun s : Sample Z n => -empRad F K s)
      hRmeas.neg hRint.neg
      (fun j x y => by
        have h : -empRad F K x - -empRad F K (Function.update x j y)
            = -(empRad F K x - empRad F K (Function.update x j y)) := by ring
        rw [h, abs_neg]
        exact abs_empRad_sub_update_le hK' hbdd hn j x y) hcpos hn
      (a := 8) (by norm_num) hδ (by linarith)
    have hev3 := mcdiarmid_event (D := D) (f := fun s : Sample Z n => empRisk F s kStar)
      (measurable_empRisk (hmeas kStar))
      (integrable_of_abs_le_generalization (measurable_empRisk (hmeas kStar)) (abs_empRisk_le hbdd hn hkStar))
      (fun j x y => abs_empRisk_sub_update_le hbdd hn hkStar j x y) hcpos hn
      (a := 8) (by norm_num) hδ (by linarith)
    have h262 := integral_sup_risk_sub_empRisk_le_two_mul_integral_empRad (D := D) F K hKc hK'
      hmeas hbdd hn
    have hbound : sampleLaw D n
        ({s : Sample Z n | sSup ((fun k => risk D F k - empRisk F s k) '' K)
            ≤ (∫ s', sSup ((fun k => risk D F k - empRisk F s' k) '' K) ∂(sampleLaw D n))
              + c * Real.sqrt (2 * Real.log (8 / δ) / n)}
          ∩ ({s : Sample Z n | -empRad F K s
            ≤ (∫ s', -empRad F K s' ∂(sampleLaw D n))
              + c * Real.sqrt (2 * Real.log (8 / δ) / n)}
          ∩ {s : Sample Z n | empRisk F s kStar
            ≤ (∫ s', empRisk F s' kStar ∂(sampleLaw D n))
              + c * Real.sqrt (2 * Real.log (8 / δ) / n)}))ᶜ ≤ ENNReal.ofReal δ := by
      rw [Set.compl_inter, Set.compl_inter]
      refine (measure_union_le _ _).trans ?_
      refine (add_le_add hev1 ((measure_union_le _ _).trans (add_le_add hev2 hev3))).trans ?_
      rw [← ENNReal.ofReal_add (by linarith) (by linarith),
        ← ENNReal.ofReal_add (by linarith) (by linarith)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    refine (prob_ge_of_compl_le hδ.le hbound).trans (measure_mono fun s hs => ?_)
    have h1 : risk D F (A s) - empRisk F s (A s)
        ≤ sSup ((fun k => risk D F k - empRisk F s k) '' K) :=
      le_sSup_image_generalization (hA s).1 fun j hj =>
        (abs_le.1 (abs_risk_sub_empRisk_le hmeas hbdd hn hj s)).2
    have h2 : sSup ((fun k => risk D F k - empRisk F s k) '' K)
        ≤ (∫ s', sSup ((fun k => risk D F k - empRisk F s' k) '' K) ∂(sampleLaw D n))
          + c * Real.sqrt (2 * Real.log (8 / δ) / n) := hs.1
    have h3 : -empRad F K s ≤ (∫ s', -empRad F K s' ∂(sampleLaw D n))
          + c * Real.sqrt (2 * Real.log (8 / δ) / n) := hs.2.1
    rw [integral_neg] at h3
    have h4 : empRisk F s kStar ≤ (∫ s', empRisk F s' kStar ∂(sampleLaw D n))
          + c * Real.sqrt (2 * Real.log (8 / δ) / n) := hs.2.2
    rw [integral_empRisk (integrable_of_abs_le_generalization (hmeas kStar) (hbdd kStar hkStar)) hn] at h4
    have h5 : empRisk F s (A s) ≤ empRisk F s kStar := (hA s).2 kStar hkStar
    simp only [Set.mem_ofPred_eq]
    linarith


end StatLean.StatisticalLearning

end

section
/- Source module StatLean.StatisticalLearning.Core.ERM -/

/-!
# ERM on a representative sample, and uniform convergence ⇒ agnostic PAC

The deterministic heart of learning via uniform convergence: on an
`ε/2`-representative sample every (approximate) empirical risk minimizer is
`ε`-optimal in true risk (SSBD Lemma 4.2), and hence a class with the uniform
convergence property is agnostically PAC learnable by any ERM selector with
`m(ε,δ) ≤ m^{UC}(ε/2, δ)` (SSBD Corollary 4.4).

**Reference.** SSBD §4.1 (Lemma 4.2, Corollary 4.4).

**Formalization notes.** Lemma 4.2's three-inequality chain
`L_D(h_S) ≤ L_S(h_S) + ε/2 ≤ L_S(g) + ε/2 ≤ L_D(g) + ε` is verbatim; the
`sInf`-image form of the best-in-class risk requires a `BddBelow` side
condition, discharged from loss nonnegativity in the corollaries. The ERM
*selector* `A` is data (the book's `ERM_𝓗` paradigm — a choice function),
per the repo's hypothesis discipline for minimizers.
-/

open MeasureTheory
open scoped ENNReal BigOperators

namespace StatLean.StatisticalLearning

variable {Z H : Type*} [MeasurableSpace Z] {D : Measure Z}
  [IsProbabilityMeasure D] {n : ℕ} {𝓗 : Set H} {ℓ : H → Z → ℝ}

/-- **SSBD Lemma 4.2** (`ε/2`-representative ⇒ ERM is `ε`-good): on an
`ε/2`-representative sample, any empirical risk minimizer `h` satisfies
`L_D(h) ≤ inf_{g∈𝓗} L_D(g) + ε`. -/
theorem risk_le_bestRisk_add_of_isERM_of_uniformDeviation {s : Sample Z n}
    {h : H} {ε : ℝ}
    -- USER-INPUT: the sample is `ε/2`-representative; SSBD Lemma 4.2
    (hrep : UniformDeviationLE D 𝓗 ℓ s (ε / 2))
    -- USER-INPUT: `h` is an ERM hypothesis; SSBD Lemma 4.2 (`h_S ∈ argmin`)
    (hERM : IsERM 𝓗 ℓ s h)
    -- LEAN-ONLY: bounded-below risk image, so the `sInf` is genuine
    (hbdd : BddBelow (risk D ℓ '' 𝓗)) :
    risk D ℓ h ≤ bestRisk D 𝓗 ℓ + ε := by
  have key : risk D ℓ h - ε ≤ bestRisk D 𝓗 ℓ := by
    refine le_csInf ⟨risk D ℓ h, ⟨h, hERM.1, rfl⟩⟩ ?_
    rintro x ⟨g, hg, rfl⟩
    -- `L_D(h) ≤ L_S(h) + ε/2`
    have h1 : risk D ℓ h ≤ empRisk ℓ s h + ε / 2 := by
      have := (abs_sub_le_iff.mp (hrep h hERM.1)).2
      linarith
    -- `L_S(h) ≤ L_S(g)`
    have h2 : empRisk ℓ s h ≤ empRisk ℓ s g := hERM.2 g hg
    -- `L_S(g) ≤ L_D(g) + ε/2`
    have h3 : empRisk ℓ s g ≤ risk D ℓ g + ε / 2 := by
      have := (abs_sub_le_iff.mp (hrep g hg)).1
      linarith
    linarith
  linarith

/-- **SSBD Lemma 4.2, approximate-ERM form**: an `η`-approximate empirical risk
minimizer on an `ε/2`-representative sample is `(ε + η)`-optimal. -/
theorem risk_le_bestRisk_add_of_isApproxERM_of_uniformDeviation
    {s : Sample Z n} {h : H} {ε η : ℝ}
    -- USER-INPUT: the sample is `ε/2`-representative; SSBD Lemma 4.2
    (hrep : UniformDeviationLE D 𝓗 ℓ s (ε / 2))
    -- USER-INPUT: `h` is an `η`-approximate ERM; SSBD §2.3 (approximate form)
    (hERM : IsApproxERM 𝓗 ℓ s η h)
    -- LEAN-ONLY: bounded-below risk image, so the `sInf` is genuine
    (hbdd : BddBelow (risk D ℓ '' 𝓗)) :
    risk D ℓ h ≤ bestRisk D 𝓗 ℓ + (ε + η) := by
  have key : risk D ℓ h - (ε + η) ≤ bestRisk D 𝓗 ℓ := by
    refine le_csInf ⟨risk D ℓ h, ⟨h, hERM.1, rfl⟩⟩ ?_
    rintro x ⟨g, hg, rfl⟩
    have h1 : risk D ℓ h ≤ empRisk ℓ s h + ε / 2 := by
      have := (abs_sub_le_iff.mp (hrep h hERM.1)).2
      linarith
    have h2 : empRisk ℓ s h ≤ empRisk ℓ s g + η := hERM.2 g hg
    have h3 : empRisk ℓ s g ≤ risk D ℓ g + ε / 2 := by
      have := (abs_sub_le_iff.mp (hrep g hg)).1
      linarith
    linarith
  linarith

/-- **SSBD Corollary 4.4** (uniform convergence ⇒ agnostic PAC via ERM): if
`𝓗` has the uniform convergence property with witness `mUC`, then any ERM
selector `A` is an agnostic PAC learner with `mSC ε δ = mUC (ε/2) δ`. -/
theorem isAgnosticPACLearnerWith_of_hasUniformConvergenceWith
    {mUC : ℝ → ℝ → ℕ} {A : ∀ m : ℕ, Sample Z m → H}
    -- USER-INPUT: the class has uniform convergence with witness `mUC`;
    -- SSBD Definition 4.3
    (hUC : HasUniformConvergenceWith 𝓗 ℓ mUC)
    -- USER-INPUT: `A` is an ERM selector (the book's `ERM_𝓗` choice
    -- function is data); SSBD §2.3
    (hA : ∀ (m : ℕ) (s : Sample Z m), IsERM 𝓗 ℓ s (A m s))
    -- USER-INPUT: nonnegative loss; SSBD §3.2.1 (`ℓ : 𝓗 × Z → ℝ₊`) —
    -- supplies `BddBelow` of every risk image
    (hpos : ∀ h z, 0 ≤ ℓ h z) :
    IsAgnosticPACLearnerWith 𝓗 ℓ A (fun ε δ => mUC (ε / 2) δ) := by
  intro D hD ε δ hε hδ hδ1 m hm
  have := hD
  -- the risk image is bounded below by `0`, so the `sInf` is genuine
  have hbdd : BddBelow (risk D ℓ '' 𝓗) := by
    refine ⟨0, ?_⟩
    rintro x ⟨g, _, rfl⟩
    exact risk_nonneg (hpos g)
  -- every `ε/2`-representative sample makes the ERM output `ε`-optimal
  have hsub : {s : Sample Z m | UniformDeviationLE D 𝓗 ℓ s (ε / 2)} ⊆
      {s : Sample Z m | risk D ℓ (A m s) ≤ bestRisk D 𝓗 ℓ + ε} := fun s hs =>
    risk_le_bestRisk_add_of_isERM_of_uniformDeviation hs (hA m s) hbdd
  exact le_trans (hUC D hD (ε / 2) δ (by linarith) hδ hδ1 m hm)
    (measure_mono hsub)

end StatLean.StatisticalLearning

end

section
/- Source module StatLean.StatisticalLearning.VC.AgnosticPAC -/

/-!
# Finite VC dimension ⇒ agnostic PAC learnability (upper bound)

The agnostic upper bound of the Fundamental Theorem of learning theory
(SSBD Theorem 6.7 direction 6→1→2→3; Theorem 6.8 items 1–2 up to the book's
own `log(d/ε)` looseness), by the Massart route of SSBD §28.1:

* Sauer–Shelah bounds the loss-pattern count by `(en/d)^d` (`VC/Bridge`);
* Massart's lemma turns that into `R(𝓕∘S) ≤ √(2d log(en/d)/n)` pointwise;
* Theorem 26.5(1) on the loss family and its negation plus a union bound give,
  w.p. `≥ 1 − δ`: `∀h ∈ 𝓗, |L_D(h) − L_S(h)| ≤ √(8d log(en/d)/n) +
  √(2 log(4/δ)/n)` (SSBD §28.1 step 4);
* the log-inversion Lemma A.2 yields the explicit sufficient sample size
  `m ≥ (128d/ε²)·log(64d/ε²) + (8/ε²)(8d log(e/d) + 2 log(4/δ))`
  (SSBD p. 341, exact constants frozen).

**Reference.** SSBD §28.1; Lemma A.2.

**Formalization notes.** `Countable 𝓗` is LEAN-ONLY (the book quantifies over arbitrary
classes); the `StandardBorelSpace X` instance is inherited from the McDiarmid engine behind
Theorem 26.5. The VC
hypothesis is `vcDim (setClassOf 𝓗) ≤ d` (set-class dictionary). This is the
`log(d/ε)`-loose form the book actually proves — the tight `d/ε²` of
Theorem 6.8 requires chaining and is out of scope (SSBD's own remark). -/

open MeasureTheory StatLean.ConcentrationInequalities
open scoped ENNReal BigOperators

namespace StatLean.StatisticalLearning

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  {n : ℕ} {d : ℕ}

/-- **SSBD Lemma A.2** (log inversion): for `a ≥ 1`, `b > 0`, every
`x ≥ 4a log(2a) + 2b` satisfies `x ≥ a log x + b`. -/
theorem ge_log_bound_of_ge (a b x : ℝ)
    -- USER-INPUT: `a ≥ 1`; SSBD Lemma A.2
    (ha : 1 ≤ a)
    -- USER-INPUT: `b > 0`; SSBD Lemma A.2
    (hb : 0 < b)
    (hx : 4 * a * Real.log (2 * a) + 2 * b ≤ x) :
    a * Real.log x + b ≤ x := by
  have ha0 : (0 : ℝ) < a := lt_of_lt_of_le zero_lt_one ha
  have h2a : (1 : ℝ) ≤ 2 * a := by linarith
  have hlog2a : 0 ≤ Real.log (2 * a) := Real.log_nonneg h2a
  have hmul : 0 ≤ a * Real.log (2 * a) := mul_nonneg ha0.le hlog2a
  have hxpos : 0 < x := by nlinarith
  -- concavity of `log` at `2a`: `log x ≤ log (2a) + x/(2a) − 1`
  have hkey : Real.log (x / (2 * a)) ≤ x / (2 * a) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hsplit : Real.log (x / (2 * a)) = Real.log x - Real.log (2 * a) :=
    Real.log_div (ne_of_gt hxpos) (by positivity)
  have h1 : Real.log x ≤ Real.log (2 * a) + x / (2 * a) - 1 := by
    rw [hsplit] at hkey; linarith
  have hxa : a * (x / (2 * a)) = x / 2 := by field_simp
  have h2 : a * Real.log x ≤ a * Real.log (2 * a) + x / 2 - a := by
    have := mul_le_mul_of_nonneg_left h1 ha0.le
    nlinarith [this]
  linarith

/-- **Pointwise VC bound on the empirical Rademacher complexity**
(SSBD §28.1 step 2): if `vcDim (setClassOf 𝓗) ≤ d`, `1 ≤ d`, `d + 1 < n`,
then for every sample, `R(ℓ₀₁∘𝓗∘S) ≤ √(2 d log(en/d)/n)`. -/
theorem vc_empRad_le (𝓗 : Set (X → Bool)) (s : Sample (X × Bool) n)
    -- USER-INPUT: nonempty class; SSBD §28.1 (implicit)
    (h𝓗 : 𝓗.Nonempty)
    -- USER-INPUT: VC dimension bound; SSBD Thm 6.8 / §28.1
    (hd : vcDim (setClassOf 𝓗) ≤ (d : ℕ∞))
    -- USER-INPUT: `1 ≤ d`; SSBD Lemma 6.10 side condition
    (hd1 : 1 ≤ d)
    -- USER-INPUT: `d + 1 < n`; SSBD Lemma 6.10 (`m > d + 1`)
    (hn : d + 1 < n) :
    empRad zeroOneLoss 𝓗 s ≤
      Real.sqrt (2 * d * Real.log (Real.exp 1 * n / d) / n) := by
  classical
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hfin := finite_evalFamily_zeroOneLoss 𝓗 s
  have hAcoe : (↑hfin.toFinset : Set (Fin n → ℝ)) = evalFamily zeroOneLoss 𝓗 s :=
    hfin.coe_toFinset
  have hEne : (evalFamily zeroOneLoss 𝓗 s).Nonempty := h𝓗.image _
  have hAne : hfin.toFinset.Nonempty := (Set.Finite.toFinset_nonempty hfin).mpr hEne
  -- every loss vector lies in the Euclidean ball of radius `√n` around `0`
  have hr : ∀ a ∈ hfin.toFinset,
      Real.sqrt (∑ i, (a i - (0 : Fin n → ℝ) i) ^ 2) ≤ Real.sqrt n := by
    intro a ha
    have ha' : a ∈ evalFamily zeroOneLoss 𝓗 s := by
      rw [← hAcoe]; exact ha
    obtain ⟨h, -, rfl⟩ := ha'
    refine Real.sqrt_le_sqrt ?_
    have hone : ∀ i : Fin n,
        ((fun i => zeroOneLoss h (s i)) i - (0 : Fin n → ℝ) i) ^ 2 ≤ (1 : ℝ) := by
      intro i
      by_cases hp : h (s i).1 = (s i).2 <;> simp [zeroOneLoss, hp]
    calc ∑ i, ((fun i => zeroOneLoss h (s i)) i - (0 : Fin n → ℝ) i) ^ 2
        ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hone i
      _ = (n : ℝ) := by simp
  have hmassart := radComplexity_le_of_dist_center_le hfin.toFinset 0 hAne hr
  rw [hAcoe] at hmassart
  -- Sauer–Shelah bounds the loss-pattern count
  have hNcard : (evalFamily zeroOneLoss 𝓗 s).ncard = hfin.toFinset.card := by
    rw [← Set.ncard_coe_finset hfin.toFinset, hAcoe]
  have hN1 : 1 ≤ hfin.toFinset.card := Finset.card_pos.mpr hAne
  have hN1R : (1 : ℝ) ≤ (hfin.toFinset.card : ℝ) := by exact_mod_cast hN1
  have hpow : ((hfin.toFinset.card : ℕ) : ℝ) ≤ (Real.exp 1 * n / d) ^ d := by
    have := ncard_evalFamily_zeroOneLoss_le_pow 𝓗 s hd hd1 hn
    rwa [hNcard] at this
  have hlogN : Real.log (hfin.toFinset.card) ≤ d * Real.log (Real.exp 1 * n / d) := by
    calc Real.log (hfin.toFinset.card)
        ≤ Real.log ((Real.exp 1 * n / d) ^ d) :=
          Real.log_le_log (by linarith) hpow
      _ = d * Real.log (Real.exp 1 * n / d) := by rw [Real.log_pow]
  have hlogNnn : 0 ≤ Real.log (hfin.toFinset.card) := Real.log_nonneg hN1R
  -- the sqrt bookkeeping `√n · √(2 log N)/n = √(2 log N / n)`
  have hsqrtn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  have hnn : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hnR.le
  have halg : Real.sqrt n * Real.sqrt (2 * Real.log (hfin.toFinset.card)) / n
      = Real.sqrt (2 * Real.log (hfin.toFinset.card) / n) := by
    rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * Real.log (hfin.toFinset.card)) ((n : ℝ)),
      div_eq_div_iff (ne_of_gt hnR) (ne_of_gt hsqrtn)]
    calc Real.sqrt n * Real.sqrt (2 * Real.log (hfin.toFinset.card)) * Real.sqrt n
        = Real.sqrt (2 * Real.log (hfin.toFinset.card)) * (Real.sqrt n * Real.sqrt n) := by
          ring
      _ = Real.sqrt (2 * Real.log (hfin.toFinset.card)) * (n : ℝ) := by rw [hnn]
  rw [empRad]
  refine hmassart.trans ?_
  rw [halg]
  refine Real.sqrt_le_sqrt ?_
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hLnn : 0 ≤ Real.log (Real.exp 1 * n / d) := by
    have : Real.log (hfin.toFinset.card) ≤ (d : ℝ) * Real.log (Real.exp 1 * n / d) := hlogN
    nlinarith
  refine (div_le_div_iff_of_pos_right hnR).mpr ?_
  nlinarith

omit [StandardBorelSpace X] [Nonempty X] in
/-- The 0–1 loss is the indicator of the error set, hence measurable
(LEAN-ONLY regularity, via the `VC/Bridge` dictionary). -/
private theorem measurable_zeroOneLoss {h : X → Bool}
    (hmeas : MeasurableSet (errSet h)) : Measurable (zeroOneLoss h) := by
  have hfun : (zeroOneLoss h : X × Bool → ℝ) = (errSet h).indicator 1 := by
    funext p
    by_cases hp : h p.1 = p.2
    · have : p ∉ errSet h := by simpa [errSet] using hp
      simp [zeroOneLoss, hp, this]
    · have : p ∈ errSet h := by simpa [errSet] using hp
      simp [zeroOneLoss, hp, this]
  rw [hfun]
  exact measurable_const.indicator hmeas

omit [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] in
private theorem zeroOneLoss_nonneg (h : X → Bool) (p : X × Bool) :
    0 ≤ zeroOneLoss h p := by
  simp only [zeroOneLoss]; split <;> norm_num

omit [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] in
private theorem zeroOneLoss_le_one (h : X → Bool) (p : X × Bool) :
    zeroOneLoss h p ≤ 1 := by
  simp only [zeroOneLoss]; split <;> norm_num

omit [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] in
private theorem abs_zeroOneLoss_le_one (h : X → Bool) (p : X × Bool) :
    |zeroOneLoss h p| ≤ 1 :=
  abs_le.mpr ⟨by linarith [zeroOneLoss_nonneg h p], zeroOneLoss_le_one h p⟩

/-- A pointwise bound survives the Bochner junk value when the bound is
nonnegative (LEAN-ONLY: no integrability hypothesis is available for
`s ↦ R(𝓕∘S)`). -/
private theorem integral_le_of_forall_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ x, f x ≤ M) : ∫ x, f x ∂μ ≤ M := by
  by_cases hint : Integrable f μ
  · calc ∫ x, f x ∂μ ≤ ∫ _x, M ∂μ := integral_mono hint (integrable_const M) hf
      _ = M := by simp
  · rw [integral_undef hint]; exact hM

omit [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] in
/-- Re-indexing the evaluated family by the subtype of the class (LEAN-ONLY:
Theorem 26.5 asks for measurability of `F k` at *every* index, so the class is
consumed as `↥𝓗` with `K = univ`). -/
private theorem evalFamily_subtype (𝓗 : Set (X → Bool)) (s : Sample (X × Bool) n) :
    evalFamily (fun k : ↥𝓗 => zeroOneLoss (k : X → Bool)) Set.univ s
      = evalFamily zeroOneLoss 𝓗 s := by
  ext v
  constructor
  · rintro ⟨k, -, rfl⟩; exact ⟨(k : X → Bool), k.2, rfl⟩
  · rintro ⟨h, hh, rfl⟩; exact ⟨⟨h, hh⟩, Set.mem_univ _, rfl⟩

omit [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] in
/-- The evaluated family of the negated loss is the negation of the evaluated
family (LEAN-ONLY: feeds `radComplexity_neg` for the second, mirrored
application of Theorem 26.5). -/
private theorem evalFamily_neg_subtype (𝓗 : Set (X → Bool))
    (s : Sample (X × Bool) n) :
    evalFamily (fun (k : ↥𝓗) p => -zeroOneLoss (k : X → Bool) p) Set.univ s
      = (fun a => -a) '' evalFamily zeroOneLoss 𝓗 s := by
  ext v
  constructor
  · rintro ⟨k, -, rfl⟩
    exact ⟨fun i => zeroOneLoss (k : X → Bool) (s i), ⟨(k : X → Bool), k.2, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨⟨h, hh⟩, Set.mem_univ _, rfl⟩

/-- **VC uniform deviation, high probability** (SSBD §28.1 step 4): for a
countable class of VC dimension `≤ d`, with probability `≥ 1 − δ`,
simultaneously for every `h ∈ 𝓗`,
`|L_D(h) − L_S(h)| ≤ √(8 d log(en/d)/n) + √(2 log(4/δ)/n)`. -/
theorem vc_uniformDeviation_hp (𝓗 : Set (X → Bool))
    (D : Measure (X × Bool)) [IsProbabilityMeasure D] {δ : ℝ}
    -- LEAN-ONLY: countable class, so the supremum is measurable
    (hc : 𝓗.Countable)
    -- USER-INPUT: nonempty class; SSBD §28.1 (implicit)
    (h𝓗 : 𝓗.Nonempty)
    -- USER-INPUT: measurable error sets; SSBD Remark 3.1
    (hmeas : ∀ h ∈ 𝓗, MeasurableSet (errSet h))
    -- USER-INPUT: VC dimension bound; SSBD Thm 6.8 / §28.1
    (hd : vcDim (setClassOf 𝓗) ≤ (d : ℕ∞))
    -- USER-INPUT: `1 ≤ d`; SSBD Lemma 6.10 side condition
    (hd1 : 1 ≤ d)
    -- USER-INPUT: `d + 1 < n`; SSBD Lemma 6.10 (`m > d + 1`)
    (hn : d + 1 < n)
    -- USER-INPUT: `δ ∈ (0,1)`; SSBD §28.1
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    ENNReal.ofReal (1 - δ) ≤
      sampleLaw D n {s | ∀ h ∈ 𝓗,
        |empRisk zeroOneLoss s h - risk D zeroOneLoss h| ≤
          Real.sqrt (8 * d * Real.log (Real.exp 1 * n / d) / n) +
            Real.sqrt (2 * Real.log (4 / δ) / n)} := by
  classical
  have : Countable ↥𝓗 := hc.to_subtype
  have : Nonempty ↥𝓗 := h𝓗.to_subtype
  have hn1 : 1 ≤ n := by omega
  have hδ2 : 0 < δ / 2 := by linarith
  have hδ2' : δ / 2 < 1 := by linarith
  set M : ℝ := Real.sqrt (2 * d * Real.log (Real.exp 1 * n / d) / n) with hMdef
  set B : ℝ := Real.sqrt (8 * d * Real.log (Real.exp 1 * n / d) / n) +
      Real.sqrt (2 * Real.log (4 / δ) / n) with hBdef
  have hMnn : 0 ≤ M := Real.sqrt_nonneg _
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have h2M : 2 * M = Real.sqrt (8 * d * Real.log (Real.exp 1 * n / d) / n) := by
    rw [hMdef, show (8 : ℝ) * d * Real.log (Real.exp 1 * n / d) / n
        = 4 * (2 * d * Real.log (Real.exp 1 * n / d) / n) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
  have hδlog : (2 : ℝ) / (δ / 2) = 4 / δ := by
    rw [div_div_eq_mul_div]; norm_num
  -- the two one-sided events
  have hmeasSet : ∀ (c : ℝ) (g : (X → Bool) → ℝ)
      (G : (X → Bool) → Sample (X × Bool) n → ℝ),
      (∀ h ∈ 𝓗, Measurable (G h)) →
      MeasurableSet {s : Sample (X × Bool) n | ∀ h ∈ 𝓗, g h - G h s ≤ c} := by
    intro c g G hG
    have hEq : {s : Sample (X × Bool) n | ∀ h ∈ 𝓗, g h - G h s ≤ c}
        = ⋂ h ∈ 𝓗, {s : Sample (X × Bool) n | g h - G h s ≤ c} := by
      ext s; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hEq]
    exact MeasurableSet.biInter hc fun h hh =>
      measurableSet_le (measurable_const.sub (hG h hh)) measurable_const
  have hGmeas : ∀ h ∈ 𝓗,
      Measurable fun s : Sample (X × Bool) n => empRisk zeroOneLoss s h :=
    fun h hh => measurable_empRisk (measurable_zeroOneLoss (hmeas h hh))
  have hE1meas : MeasurableSet {s : Sample (X × Bool) n | ∀ h ∈ 𝓗,
      risk D zeroOneLoss h - empRisk zeroOneLoss s h ≤ B} :=
    hmeasSet B (fun h => risk D zeroOneLoss h)
      (fun h s => empRisk zeroOneLoss s h) hGmeas
  have hE2meas : MeasurableSet {s : Sample (X × Bool) n | ∀ h ∈ 𝓗,
      -risk D zeroOneLoss h - -empRisk zeroOneLoss s h ≤ B} :=
    hmeasSet B (fun h => -risk D zeroOneLoss h)
      (fun h s => -empRisk zeroOneLoss s h)
      (fun h hh => (hGmeas h hh).neg)
  -- the empirical Rademacher complexity is bounded by `M` on every sample
  have hradF : ∀ s' : Sample (X × Bool) n,
      empRad (fun k : ↥𝓗 => zeroOneLoss (k : X → Bool)) Set.univ s' ≤ M := by
    intro s'
    rw [empRad, evalFamily_subtype, ← empRad]
    exact vc_empRad_le 𝓗 s' h𝓗 hd hd1 hn
  have hradG : ∀ s' : Sample (X × Bool) n,
      empRad (fun (k : ↥𝓗) p => -zeroOneLoss (k : X → Bool) p) Set.univ s' ≤ M := by
    intro s'
    rw [empRad, evalFamily_neg_subtype, radComplexity_neg, ← empRad]
    exact vc_empRad_le 𝓗 s' h𝓗 hd hd1 hn
  have hintF : ∫ s', empRad (fun k : ↥𝓗 => zeroOneLoss (k : X → Bool)) Set.univ s'
      ∂(sampleLaw D n) ≤ M := integral_le_of_forall_le _ hMnn hradF
  have hintG : ∫ s', empRad (fun (k : ↥𝓗) p => -zeroOneLoss (k : X → Bool) p)
      Set.univ s' ∂(sampleLaw D n) ≤ M := integral_le_of_forall_le _ hMnn hradG
  -- Theorem 26.5(1) on the loss family
  have hE1 : ENNReal.ofReal (1 - δ / 2) ≤
      sampleLaw D n {s : Sample (X × Bool) n | ∀ h ∈ 𝓗,
        risk D zeroOneLoss h - empRisk zeroOneLoss s h ≤ B} := by
    refine le_trans (rademacher_generalization_expected
      (D := D) (n := n) (K := (Set.univ : Set ↥𝓗)) (c := 1)
      (F := fun k : ↥𝓗 => zeroOneLoss (k : X → Bool))
      Set.countable_univ Set.univ_nonempty
      (fun k => measurable_zeroOneLoss (hmeas _ k.2))
      (fun k _ z => abs_zeroOneLoss_le_one _ z) hn1 hδ2 hδ2') (measure_mono ?_)
    intro s hs h hh
    have hk := hs ⟨h, hh⟩ (Set.mem_univ _)
    have hbnd : 2 * (∫ s', empRad (fun k : ↥𝓗 => zeroOneLoss (k : X → Bool))
          Set.univ s' ∂(sampleLaw D n)) +
        1 * Real.sqrt (2 * Real.log (2 / (δ / 2)) / n) ≤ B := by
      rw [hδlog, hBdef, ← h2M]
      have : (0 : ℝ) ≤ Real.sqrt (2 * Real.log (4 / δ) / n) := Real.sqrt_nonneg _
      linarith
    exact le_trans hk hbnd
  -- Theorem 26.5(1) on the negated loss family
  have hE2 : ENNReal.ofReal (1 - δ / 2) ≤
      sampleLaw D n {s : Sample (X × Bool) n | ∀ h ∈ 𝓗,
        -risk D zeroOneLoss h - -empRisk zeroOneLoss s h ≤ B} := by
    refine le_trans (rademacher_generalization_expected
      (D := D) (n := n) (K := (Set.univ : Set ↥𝓗)) (c := 1)
      (F := fun (k : ↥𝓗) p => -zeroOneLoss (k : X → Bool) p)
      Set.countable_univ Set.univ_nonempty
      (fun k => (measurable_zeroOneLoss (hmeas _ k.2)).neg)
      (fun k _ z => by
        rw [abs_neg]; exact abs_zeroOneLoss_le_one _ z) hn1 hδ2 hδ2') (measure_mono ?_)
    intro s hs h hh
    have hk := hs ⟨h, hh⟩ (Set.mem_univ _)
    have hrisk : risk D (fun (k : ↥𝓗) p => -zeroOneLoss (k : X → Bool) p) ⟨h, hh⟩
        = -risk D zeroOneLoss h := by
      simp [risk, integral_neg]
    have hemp : empRisk (fun (k : ↥𝓗) p => -zeroOneLoss (k : X → Bool) p) s ⟨h, hh⟩
        = -empRisk zeroOneLoss s h := by
      simp [empRisk, Finset.sum_neg_distrib]
    rw [hrisk, hemp] at hk
    refine le_trans hk ?_
    rw [hδlog, hBdef, ← h2M]
    have : (0 : ℝ) ≤ Real.sqrt (2 * Real.log (4 / δ) / n) := Real.sqrt_nonneg _
    linarith
  -- union bound on the complements
  have hcomplbnd : ∀ (E : Set (Sample (X × Bool) n)), MeasurableSet E →
      ENNReal.ofReal (1 - δ / 2) ≤ sampleLaw D n E →
      sampleLaw D n Eᶜ ≤ ENNReal.ofReal (δ / 2) := by
    intro E hEm hE
    rw [prob_compl_eq_one_sub hEm]
    calc (1 : ℝ≥0∞) - sampleLaw D n E ≤ 1 - ENNReal.ofReal (1 - δ / 2) :=
        tsub_le_tsub_left hE 1
      _ = ENNReal.ofReal (δ / 2) := by
        rw [← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub _ (by linarith : (0 : ℝ) ≤ 1 - δ / 2)]
        norm_num
  have hc1 := hcomplbnd _ hE1meas hE1
  have hc2 := hcomplbnd _ hE2meas hE2
  have hcompl : sampleLaw D n
      ({s : Sample (X × Bool) n | ∀ h ∈ 𝓗,
          risk D zeroOneLoss h - empRisk zeroOneLoss s h ≤ B} ∩
        {s : Sample (X × Bool) n | ∀ h ∈ 𝓗,
          -risk D zeroOneLoss h - -empRisk zeroOneLoss s h ≤ B})ᶜ
      ≤ ENNReal.ofReal δ := by
    rw [Set.compl_inter]
    refine (measure_union_le _ _).trans ?_
    calc sampleLaw D n {s : Sample (X × Bool) n | ∀ h ∈ 𝓗,
            risk D zeroOneLoss h - empRisk zeroOneLoss s h ≤ B}ᶜ +
          sampleLaw D n {s : Sample (X × Bool) n | ∀ h ∈ 𝓗,
            -risk D zeroOneLoss h - -empRisk zeroOneLoss s h ≤ B}ᶜ
        ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hc1 hc2
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
          norm_num
  have hinter : ENNReal.ofReal (1 - δ) ≤ sampleLaw D n
      ({s : Sample (X × Bool) n | ∀ h ∈ 𝓗,
          risk D zeroOneLoss h - empRisk zeroOneLoss s h ≤ B} ∩
        {s : Sample (X × Bool) n | ∀ h ∈ 𝓗,
          -risk D zeroOneLoss h - -empRisk zeroOneLoss s h ≤ B}) := by
    rw [prob_compl_eq_one_sub (hE1meas.inter hE2meas)] at hcompl
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal δ + sampleLaw D n
        ({s : Sample (X × Bool) n | ∀ h ∈ 𝓗,
            risk D zeroOneLoss h - empRisk zeroOneLoss s h ≤ B} ∩
          {s : Sample (X × Bool) n | ∀ h ∈ 𝓗,
            -risk D zeroOneLoss h - -empRisk zeroOneLoss s h ≤ B}) :=
      tsub_le_iff_right.mp hcompl
    calc ENNReal.ofReal (1 - δ) = 1 - ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hδ.le]
      _ ≤ (ENNReal.ofReal δ + sampleLaw D n
            ({s : Sample (X × Bool) n | ∀ h ∈ 𝓗,
                risk D zeroOneLoss h - empRisk zeroOneLoss s h ≤ B} ∩
              {s : Sample (X × Bool) n | ∀ h ∈ 𝓗,
                -risk D zeroOneLoss h - -empRisk zeroOneLoss s h ≤ B})) -
            ENNReal.ofReal δ := tsub_le_tsub_right h1 _
      _ = _ := by rw [ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
  refine hinter.trans (measure_mono ?_)
  rintro s ⟨hs1, hs2⟩ h hh
  have h1 := hs1 h hh
  have h2 := hs2 h hh
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The sample-size arithmetic behind SSBD §28.1 step 5, in abstract form:
with `a = 64d/ε²`, `e1 = log(e/d)`, `W = (8/ε²) log(4/δ)` and `x = m`, the
book's `m ≥ 2a log a + a·e1 + 2W` forces `(√P + √W)² ≤ m` for the *halved*
target `P = (a/2)·log(em/d)` — i.e. the `ε/2`-representativeness that
Lemma 4.2 consumes, not merely `ε`-representativeness. The two regimes
`m ≤ a²` (where `2P ≤ 2a log a + a·e1`) and `m > a²` (where `m` itself pays
for the logarithm) are separated because no single Cauchy–Schwarz split
covers both. -/
private theorem sqrt_add_sq_le_of_ge {a e1 W x : ℝ}
    (ha : 64 ≤ a) (he1 : e1 ≤ 1) (hW : 0 ≤ W) (hx0 : 0 < x)
    (hL : 0 ≤ e1 + Real.log x)
    (hnn : 0 ≤ 2 * a * Real.log a + a * e1)
    (hx : 2 * a * Real.log a + a * e1 + 2 * W ≤ x) :
    (Real.sqrt ((a / 2) * (e1 + Real.log x)) + Real.sqrt W) ^ 2 ≤ x := by
  have ha0 : (0 : ℝ) < a := by linarith
  have hPnn : 0 ≤ (a / 2) * (e1 + Real.log x) := by positivity
  have hsqP : Real.sqrt ((a / 2) * (e1 + Real.log x)) ^ 2
      = (a / 2) * (e1 + Real.log x) := Real.sq_sqrt hPnn
  have hsqW : Real.sqrt W ^ 2 = W := Real.sq_sqrt hW
  have hexp : (Real.sqrt ((a / 2) * (e1 + Real.log x)) + Real.sqrt W) ^ 2
      = (a / 2) * (e1 + Real.log x) +
        2 * (Real.sqrt ((a / 2) * (e1 + Real.log x)) * Real.sqrt W) + W := by
    have hring : (Real.sqrt ((a / 2) * (e1 + Real.log x)) + Real.sqrt W) ^ 2
        = Real.sqrt ((a / 2) * (e1 + Real.log x)) ^ 2 +
          2 * (Real.sqrt ((a / 2) * (e1 + Real.log x)) * Real.sqrt W) +
          Real.sqrt W ^ 2 := by ring
    rw [hring, hsqP, hsqW]
  rw [hexp]
  rcases le_or_gt x (a ^ 2) with hcase | hcase
  · -- low regime: the `κ = 1` split, `2P ≤ 2a log a + a·e1`
    have hlogx : Real.log x ≤ 2 * Real.log a := by
      have h1 : Real.log x ≤ Real.log (a ^ 2) := Real.log_le_log hx0 hcase
      have h2 : Real.log (a ^ 2) = 2 * Real.log a := by
        rw [Real.log_pow]; norm_num
      rw [h2] at h1; exact h1
    have hmul := mul_le_mul_of_nonneg_left hlogx ha0.le
    have h2P : 2 * ((a / 2) * (e1 + Real.log x)) ≤ 2 * a * Real.log a + a * e1 := by
      nlinarith [hmul]
    have hAM : 2 * (Real.sqrt ((a / 2) * (e1 + Real.log x)) * Real.sqrt W)
        ≤ (a / 2) * (e1 + Real.log x) + W := by
      nlinarith [sq_nonneg (Real.sqrt ((a / 2) * (e1 + Real.log x)) - Real.sqrt W),
        hsqP, hsqW]
    linarith
  · -- high regime: `x > a²`, the `κ = 1/3` split
    have hAM : 2 * (Real.sqrt ((a / 2) * (e1 + Real.log x)) * Real.sqrt W)
        ≤ 3 * ((a / 2) * (e1 + Real.log x)) + W / 3 := by
      nlinarith [sq_nonneg (3 * Real.sqrt ((a / 2) * (e1 + Real.log x)) - Real.sqrt W),
        hsqP, hsqW]
    -- `12 log a ≤ (29/32) a` for `a ≥ 64`
    have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hlog64 : Real.log 64 = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hloga : Real.log a ≤ a / 64 + Real.log 64 - 1 := by
      have h1 : Real.log (a / 64) ≤ a / 64 - 1 :=
        Real.log_le_sub_one_of_pos (by linarith)
      rw [Real.log_div (ne_of_gt ha0) (by norm_num : (64 : ℝ) ≠ 0)] at h1
      linarith
    have h12 : 12 * Real.log a ≤ (29 / 32) * a := by linarith
    -- `4P ≤ x/3`
    have ha2 : (0 : ℝ) < a ^ 2 := by positivity
    have hlogdiv : Real.log (x / a ^ 2) ≤ x / a ^ 2 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hsplitx : Real.log (x / a ^ 2) = Real.log x - 2 * Real.log a := by
      rw [Real.log_div (ne_of_gt hx0) (ne_of_gt ha2), Real.log_pow]; norm_num
    have hlogx : Real.log x ≤ x / a ^ 2 - 1 + 2 * Real.log a := by
      rw [hsplitx] at hlogdiv; linarith
    have hstep : 4 * ((a / 2) * (e1 + Real.log x))
        ≤ 2 * x / a + 4 * a * Real.log a := by
      have hmul := mul_le_mul_of_nonneg_left
        (show e1 + Real.log x ≤ x / a ^ 2 + 2 * Real.log a by linarith)
        (by linarith : (0 : ℝ) ≤ 2 * a)
      calc 4 * ((a / 2) * (e1 + Real.log x)) = 2 * a * (e1 + Real.log x) := by ring
        _ ≤ 2 * a * (x / a ^ 2 + 2 * Real.log a) := hmul
        _ = 2 * x / a + 4 * a * Real.log a := by field_simp; ring
    have hxa : 2 * x / a ≤ x / 32 := by
      have hstep2 : 2 * x / a ≤ 2 * x / 64 := by gcongr
      linarith
    have he2 : 4 * a * Real.log a ≤ (29 / 96) * a ^ 2 := by nlinarith [h12]
    have he3 : (29 / 96) * a ^ 2 ≤ (29 / 96) * x := by nlinarith
    have h4P : 4 * ((a / 2) * (e1 + Real.log x)) ≤ x / 3 := by linarith
    linarith

end StatLean.StatisticalLearning

end

/-
Upstream LICENSE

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

/-
Upstream LICENSES/formal-learning-theory-kernel-Apache-2.0.txt

                              Apache License
                        Version 2.0, January 2004
                     http://www.apache.org/licenses/

TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

1. Definitions.

   "License" shall mean the terms and conditions for use, reproduction,
   and distribution as defined by Sections 1 through 9 of this document.

   "Licensor" shall mean the copyright owner or entity authorized by the
   copyright owner that is granting the License.

   "Legal Entity" shall mean the union of the acting entity and all other
   entities that control, are controlled by, or are under common control
   with that entity.

   "You" (or "Your") shall mean an individual or Legal Entity exercising
   permissions granted by this License.

   "Source" form shall mean the preferred form for making modifications.

   "Object" form shall mean any form resulting from mechanical transformation
   or translation of a Source form.

   "Work" shall mean the work of authorship made available under the License.

   "Derivative Works" shall mean any work that is based on the Work.

   "Contribution" shall mean any work of authorship submitted to the Licensor
   for inclusion in the Work.

   "Contributor" shall mean Licensor and any Legal Entity on behalf of whom
   a Contribution has been received by the Licensor.

2. Grant of Copyright License. Subject to the terms and conditions of this
   License, each Contributor hereby grants to You a perpetual, worldwide,
   non-exclusive, no-charge, royalty-free, irrevocable copyright license to
   reproduce, prepare Derivative Works of, publicly display, publicly
   perform, sublicense, and distribute the Work and such Derivative Works
   in Source or Object form.

3. Grant of Patent License. Subject to the terms and conditions of this
   License, each Contributor hereby grants to You a perpetual, worldwide,
   non-exclusive, no-charge, royalty-free, irrevocable patent license to
   make, have made, use, offer to sell, sell, import, and otherwise transfer
   the Work.

4. Redistribution. You may reproduce and distribute copies of the Work or
   Derivative Works thereof in any medium, with or without modifications,
   and in Source or Object form, provided that You meet the following
   conditions:

   (a) You must give any other recipients of the Work or Derivative Works
       a copy of this License; and

   (b) You must cause any modified files to carry prominent notices stating
       that You changed the files; and

   (c) You must retain, in the Source form of any Derivative Works that You
       distribute, all copyright, patent, trademark, and attribution notices
       from the Source form of the Work; and

   (d) If the Work includes a "NOTICE" text file, You must include a
       readable copy of the attribution notices contained within such
       NOTICE file.

5. Submission of Contributions. Unless You explicitly state otherwise, any
   Contribution intentionally submitted for inclusion in the Work by You to
   the Licensor shall be under the terms and conditions of this License.

6. Trademarks. This License does not grant permission to use the trade
   names, trademarks, service marks, or product names of the Licensor.

7. Disclaimer of Warranty. The Work is provided on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND.

8. Limitation of Liability. In no event shall any Contributor be liable to
   You for damages, including any direct, indirect, special, incidental, or
   consequential damages of any character arising as a result of this
   License or out of the use or inability to use the Work.

9. Accepting Warranty or Additional Liability. While redistributing the
   Work or Derivative Works thereof, You may choose to offer, and charge a
   fee for, acceptance of support, warranty, indemnity, or other liability
   obligations consistent with this License.

END OF TERMS AND CONDITIONS

Copyright (c) 2026 Dhruv Gupta

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. See the License for the specific language governing
permissions and limitations under the License.

===========================================================================
NOTICE: PRIOR ART DISCLOSURE AND CITATION REQUEST
===========================================================================

This repository constitutes prior art in the following domains as of the
dates recorded in the git history (earliest commit: March 18, 2026):

1. FORMAL VERIFICATION OF LEARNING THEORY
   Machine-checked proofs of the Fundamental Theorem of Statistical
   Learning (5-way equivalence), the Littlestone characterization of
   online learnability, Gold's theorem on identification in the limit,
   and all paradigm separation theorems with constructive witnesses.

2. TYPE-THEORETIC STRUCTURE OF COMPUTATIONAL LEARNING
   Discovery and formal documentation of structural fractures and
   design tradeoffs in the type theory of computational learning,
   revealed by forcing the field through a dependently typed proof
   assistant.

3. MEASURE-THEORETIC CORRECTIONS TO TEXTBOOK LEARNING THEORY
   Formal proofs that: (a) the No-Free-Lunch theorem is provably false
   for finite domains; (b) the standard branch-wise Littlestone tree
   definition admits a counterexample; (c) uniform convergence for
   uncountable concept classes requires NullMeasurableSet, not
   MeasurableSet; (d) quantifier ordering in uniform convergence is
   load-bearing for distribution-free guarantees.

4. AI-ASSISTED FORMAL MATHEMATICS METHODOLOGY
   The methodology of type-architecture-first proof discovery using
   frontier language models (premise creation followed by supervised
   proof search within a pre-validated type structure).

5. FORMALIZATION TECHNIQUES FOR UNCOUNTABLE STRUCTURES
   The measurable inner event pattern, NullMeasurableSet integration
   lemmas, 7/12-fraction Chebyshev boosting, doubled-count arithmetic
   normalization, and three-step pullback chains for product-space
   measure transport.

CITATION: If you use, adapt, or build upon this work in any publication,
software, or derivative work, please cite:

  Gupta, D. (2026). Formal Learning Theory Kernel: Lean4 Formalization
  of the Fundamental Theorem of Statistical Learning.
  https://github.com/Zetetic-Dhruv/formal-learning-theory-kernel

  @software{gupta2026flt_kernel,
    author = {Gupta, Dhruv},
    title  = {Formal Learning Theory Kernel: {Lean4} Formalization
              of the Fundamental Theorem of Statistical Learning},
    year   = {2026},
    url    = {https://github.com/Zetetic-Dhruv/formal-learning-theory-kernel}
  }

-/

end

section

/-!
# Agnostic selection from pairwise probability tests

This is the classical selection step for robust heterodyne tomography in Theorem 3.2 of
Arulandu, Chen, Chen, Li and Ma (arXiv:2610.06810). The countable construction adapts the
measurable search in the earlier BosonicResources minimum-distance decoder. Testing is confined
to pairwise distinguishing sets, so an empirical law may be used even for continuous data.
The finite-family result also proves the uniform frequency bound from independent sampling.
-/

open MeasureTheory ProbabilityTheory MarkovChainCLT Set
open scoped NNReal ENNReal

namespace AgnGaussTomo

/-- The empirical frequency of a measurable event in a sample of length `N`. -/
noncomputable def empiricalEventFrequency {X : Type*} {N : ℕ}
    (A : Set X) (x : Fin N → X) : ℝ :=
  (∑ i, A.indicator (fun _ => (1 : ℝ)) (x i)) / N

private theorem measurable_frequency {X : Type*} [MeasurableSpace X] {A : Set X}
    (hA : MeasurableSet A) (N : ℕ) :
    Measurable (empiricalEventFrequency (N := N) A) := by
  unfold empiricalEventFrequency
  exact (Finset.measurable_fun_sum _ fun i _ =>
    (measurable_const.indicator hA).comp (measurable_pi_apply i)).div_const _

private theorem event_difference_le_tv {X : Type*} [MeasurableSpace X]
    (P Q : ProbabilityMeasure X) {A : Set X} (hA : MeasurableSet A) :
    |(P : Measure X).real A - (Q : Measure X).real A| ≤ tvDist (P : Measure X) Q := by
  unfold tvDist
  refine le_csSup ?_ ⟨A, hA, rfl⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨s, _, rfl⟩
  change |(P : Measure X).real s - (Q : Measure X).real s| ≤ 1
  have hP : (P : Measure X).real s ≤ 1 := measureReal_le_one
  have hQ : (Q : Measure X).real s ≤ 1 := measureReal_le_one
  rw [abs_le]
  constructor <;> linarith [measureReal_nonneg (μ := (P : Measure X)) (s := s),
    measureReal_nonneg (μ := (Q : Measure X)) (s := s)]

private theorem abs_sub_triangle (a b c : ℝ) : |a - c| ≤ |a - b| + |b - c| := by
  simpa only [Real.dist_eq] using dist_triangle a b c

/-- Search a countable candidate family at the smallest feasible discrepancy on
a grid of width η. The grid and the selected law use only the observations. -/
private theorem empirical_scheffe_oracle {X ι : Type*} [MeasurableSpace X] [MeasurableSpace ι]
    [Nonempty ι] [Countable ι] (P : ι → ProbabilityMeasure X) (A : ι → ι → Set X)
    (hA : ∀ i j, MeasurableSet (A i j)) (η ε : ℝ) (hη : 0 < η)
    (hsep : ∀ i j, tvDist (P i : Measure X) (P j) ≤
      |(P i : Measure X).real (A i j) - (P j : Measure X).real (A i j)| + 0) (N : ℕ) :
    ∃ select : (Fin N → X) → ι, Measurable select ∧
      ∀ (Q : ProbabilityMeasure X) (b : ι) (x : Fin N → X),
        (∀ i j, |empiricalEventFrequency (A i j) x - (Q : Measure X).real (A i j)| ≤ ε) →
        tvDist (P (select x) : Measure X) (P b) ≤
          2 * (tvDist (P b : Measure X) Q + ε) + η := by
  classical
  obtain ⟨enum, henum⟩ := exists_surjective_nat ι
  let fits (x : Fin N → X) (b : ι) (k : ℕ) :=
    ∀ i j, |(P b : Measure X).real (A i j) - empiricalEventFrequency (A i j) x| ≤ (k : ℝ) * η
  have mfit (b : ι) (k : (Fin N → X) → ℕ) (mk : Measurable k) :
      MeasurableSet {x | fits x b (k x)} := by
    simp only [fits, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_le ((measurable_const.sub (measurable_frequency (hA i j) N)).abs)
        (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp mk).mul_const _)
  let levelOK (x : Fin N → X) (k : ℕ) := (∃ b, fits x b k) ∨ ¬ ∃ l b, fits x b l
  have hex (x) : ∃ k, levelOK x k := by
    by_cases h : ∃ l b, fits x b l
    · obtain ⟨l,b,hb⟩ := h
      exact ⟨l,Or.inl ⟨b,hb⟩⟩
    · exact ⟨0,Or.inr h⟩
  have mex (k : ℕ) : MeasurableSet {x | levelOK x k} := by
    have eqn : {x | levelOK x k} = (⋃ b, {x | fits x b k}) ∪ (⋃ l, ⋃ b, {x | fits x b l})ᶜ := by
      ext x
      simp [levelOK]
    rw [eqn]
    exact (MeasurableSet.iUnion fun b => mfit b _ measurable_const).union
      (MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun b => mfit b _ measurable_const).compl
  let level x := Nat.find (hex x)
  have ml : Measurable level := measurable_find hex mex
  let ok (x : Fin N → X) (j : ℕ) := fits x (enum j) (level x) ∨ ¬ ∃ b, fits x b (level x)
  have hfind (x) : ∃ j, ok x j := by
    by_cases h : ∃ b, fits x b (level x)
    · obtain ⟨b,hb⟩ := h
      obtain ⟨j,rfl⟩ := henum b
      exact ⟨j,Or.inl hb⟩
    · exact ⟨0,Or.inr h⟩
  have mok (j : ℕ) : MeasurableSet {x | ok x j} := by
    have eqn : {x | ok x j} = {x | fits x (enum j) (level x)} ∪ (⋃ b, {x | fits x b (level x)})ᶜ := by
      ext x
      simp [ok]
    rw [eqn]
    exact (mfit _ _ ml).union (MeasurableSet.iUnion fun b => mfit b _ ml).compl
  let select x := enum (Nat.find (hfind x))
  refine ⟨select,(measurable_of_countable enum).comp (measurable_find hfind mok),?_⟩
  intro Q b x hx
  let r := tvDist (P b : Measure X) Q + ε
  have hfit (i j) : |(P b : Measure X).real (A i j) - empiricalEventFrequency (A i j) x| ≤ r := by
    have he := hx i j
    rw [abs_sub_comm] at he
    exact (abs_sub_triangle _ ((Q : Measure X).real (A i j)) _).trans
      (add_le_add (event_difference_le_tv (P b) Q (hA i j)) he)
  have hr : 0 ≤ r := (abs_nonneg _).trans (hfit b b)
  let k := ⌈r / η⌉₊
  have hlow : r ≤ (k : ℝ) * η := (div_le_iff₀ hη).mp (Nat.le_ceil _)
  have hupp : (k : ℝ) * η ≤ r + η := by
    have hb := Nat.ceil_lt_add_one (div_nonneg hr hη.le)
    have hu := mul_lt_mul_of_pos_right hb hη
    simpa only [add_mul,div_mul_cancel₀ _ hη.ne',one_mul] using hu.le
  have hf : fits x b k := fun i j => (hfit i j).trans hlow
  have hl : level x ≤ k := Nat.find_min' (hex x) (Or.inl ⟨b,hf⟩)
  have he := (Nat.find_spec (hex x)).resolve_right (fun hn => hn ⟨k,b,hf⟩)
  have hs : fits x (select x) (level x) := (Nat.find_spec (hfind x)).resolve_right (fun hn => hn he)
  have hfirst := (hs (select x) b).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hη.le).trans hupp)
  have hlast := hfit (select x) b
  rw [abs_sub_comm] at hlast
  have htri := abs_sub_triangle ((P (select x) : Measure X).real (A (select x) b))
    (empiricalEventFrequency (A (select x) b) x) ((P b : Measure X).real (A (select x) b))
  have hc := hsep (select x) b
  change tvDist _ _ ≤ 2*r + η
  linarith

/-- A Hahn positive set realizes total variation for two probability laws. -/
theorem hahn_set_bounds_tv {X : Type*} [MeasurableSpace X] (P Q : ProbabilityMeasure X)
    {A : Set X} (hA : MeasurableSet A)
    (hpos : ∀ B, MeasurableSet B → B ⊆ A → (Q : Measure X) B ≤ (P : Measure X) B)
    (hneg : ∀ B, MeasurableSet B → B ⊆ Aᶜ → (P : Measure X) B ≤ (Q : Measure X) B) :
    tvDist (P : Measure X) Q ≤ (P : Measure X).real A - (Q : Measure X).real A := by
  have hu (B : Set X) (hB : MeasurableSet B) :
      (P : Measure X).real B - (Q : Measure X).real B ≤
      (P : Measure X).real A - (Q : Measure X).real A := by
    have hab := ENNReal.toReal_mono (measure_ne_top _ _)
      (hpos (A \ B) (hA.diff hB) sdiff_subset)
    have hba := ENNReal.toReal_mono (measure_ne_top _ _)
      (hneg (B \ A) (hB.diff hA) fun _ hx => hx.2)
    change (Q : Measure X).real (A \ B) ≤ (P : Measure X).real (A \ B) at hab
    change (P : Measure X).real (B \ A) ≤ (Q : Measure X).real (B \ A) at hba
    have hPB := measureReal_inter_add_sdiff (μ := (P : Measure X)) (s := B) hA
    have hQB := measureReal_inter_add_sdiff (μ := (Q : Measure X)) (s := B) hA
    have hPA := measureReal_inter_add_sdiff (μ := (P : Measure X)) (s := A) hB
    have hQA := measureReal_inter_add_sdiff (μ := (Q : Measure X)) (s := A) hB
    rw [inter_comm B A] at hPB hQB
    linarith
  refine csSup_le ⟨_, ∅, MeasurableSet.empty, rfl⟩ ?_
  rintro _ ⟨B,hB,rfl⟩
  change |(P : Measure X).real B - (Q : Measure X).real B| ≤ _
  have hc := hu Bᶜ hB.compl
  simp only [measureReal_compl hB, probReal_univ] at hc
  exact abs_le.mpr ⟨by linarith, hu B hB⟩

/-- For laws with densities, the region on which the first density is larger is a
measurable total-variation witness. This permits a prescribed test class. -/
theorem density_comparison_bounds_tv {X : Type*} [MeasurableSpace X] (P Q : ProbabilityMeasure X)
    (ν : Measure X) (f g : X → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hp : (P : Measure X) = ν.withDensity f) (hq : (Q : Measure X) = ν.withDensity g) :
    tvDist (P : Measure X) Q ≤
      (P : Measure X).real {x | g x ≤ f x} - (Q : Measure X).real {x | g x ≤ f x} := by
  apply hahn_set_bounds_tv _ _ (measurableSet_le hg hf)
  · intro B hB hsub
    rw [hp, hq, withDensity_apply _ hB, withDensity_apply _ hB]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hB] with x hx using hsub hx
  · intro B hB hsub
    rw [hp, hq, withDensity_apply _ hB, withDensity_apply _ hB]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hB] with x hx using le_of_not_ge (hsub hx)



end AgnGaussTomo

end

section

/-!
# Agnostic estimation of a multivariate Gaussian for robust heterodyne tomography

The public result is `AgnGaussTomo.gaussian_oracle_estimator`. Pairwise Gaussian
log-densities compare by linear thresholds on the features `(1, x) ⊗ (1, x)`. Their VC
dimension is at most `(d+1)²`. Uniform control of the empirical frequencies on those
tests suffices for the countable Scheffé selector. Separability of the densities in L¹
extends the bound to every positive definite covariance matrix and every mean.
-/

section
open scoped BigOperators

namespace AgnGaussTomo

/-- If homogeneous real linear thresholds on features realize every labeling, the features
are linearly independent. Membership uses the weak inequality, with ties on the positive side. -/
theorem independent_of_shattered_features {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℝ V] (v : ι → V)
    (hshatter : ∀ B : Set ι, ∃ L : V →ₗ[ℝ] ℝ, ∀ i, i ∈ B ↔ 0 ≤ L (v i)) :
    LinearIndependent ℝ v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hsum j
  by_contra hj
  obtain ⟨L, hL⟩ := hshatter {i | c j * c i ≤ 0}
  have hsign (i : ι) : c j * c i * L (v i) ≤ 0 := by
    by_cases h : c j * c i ≤ 0
    · exact mul_nonpos_of_nonpos_of_nonneg h ((hL i).mp h)
    · exact mul_nonpos_of_nonneg_of_nonpos (le_of_not_ge h)
        (le_of_not_ge fun h' => h ((hL i).mpr h'))
  have hstrict : c j * c j * L (v j) < 0 := by
    have hp : 0 < c j * c j := mul_self_pos.mpr hj
    exact mul_neg_of_pos_of_neg hp (lt_of_not_ge fun h' => hp.not_ge ((hL j).mpr h'))
  have hnegative : ∑ i, c j * c i * L (v i) < 0 := by
    calc ∑ i, c j * c i * L (v i) < ∑ _ : ι, (0 : ℝ) :=
          Finset.sum_lt_sum (fun i _ => hsign i) ⟨j, Finset.mem_univ j, hstrict⟩
      _ = 0 := by simp
  have hzero : ∑ i, c i * L (v i) = 0 := by
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using congrArg L hsum
  simp only [mul_assoc, ← Finset.mul_sum, hzero, mul_zero, lt_self_iff_false] at hnegative

/-- Any family of tests representable by linear thresholds on `V` has VC dimension at
most the real dimension of `V`, stated for an arbitrary shattered finite set. -/
theorem card_shattered_le_feature_dimension {X V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] (z : X → V) (C : Set (Set X))
    (hrep : ∀ A ∈ C, ∃ L : V →ₗ[ℝ] ℝ, ∀ x, x ∈ A ↔ 0 ≤ L (z x)) (s : Finset X)
    (hsh : ∀ t : Finset X, t ⊆ s → ∃ A ∈ C, (s : Set X) ∩ A = (t : Set X)) :
    s.card ≤ Module.finrank ℝ V := by
  classical
  rw [← Fintype.card_coe]
  apply LinearIndependent.fintype_card_le_finrank
    (b := fun i : s => z (i : X))
  apply independent_of_shattered_features
  intro B
  let t := s.filter fun x => ∃ hx : x ∈ s, (⟨x, hx⟩ : s) ∈ B
  obtain ⟨A, hA, hst⟩ := hsh t (Finset.filter_subset _ _)
  obtain ⟨L, hL⟩ := hrep A hA
  refine ⟨L, fun i => ?_⟩
  have he : (i : X) ∈ (t : Set X) ↔ (i : X) ∈ A := by
    rw [← hst]
    simp
  rw [← hL, ← he]
  simp [t, i.property]

end AgnGaussTomo

end

section
open Matrix
open scoped BigOperators

namespace AgnGaussTomo

private def augmentedCoord {d : Type*} (x : d → ℝ) : Option d → ℝ
  | none => 1
  | some i => x i

/-- Quadratic features, including the constant and the linear coordinates. -/
def quadraticFeatures {d : Type*} (x : d → ℝ) (ij : Option d × Option d) : ℝ :=
  augmentedCoord x ij.1 * augmentedCoord x ij.2

/-- The logarithm of an unnormalized Gaussian density with log-normalizer `c` and
precision matrix `A`. -/
noncomputable def quadraticLogScore {d : Type*} [Fintype d] (c : ℝ) (u : d → ℝ) (A : Matrix d d ℝ)
    (x : d → ℝ) : ℝ := c - (1 / 2) * ((x - u) ⬝ᵥ A *ᵥ (x - u))

private noncomputable def liftedLogScore {d : Type*} [Fintype d] (c : ℝ) (u : d → ℝ)
    (A : Matrix d d ℝ) : ((Option d × Option d) → ℝ) →ₗ[ℝ] ℝ :=
  let e (i j : Option d) : ((Option d × Option d) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (i,j)
  c • e none none - (1 / 2 : ℝ) •
    ∑ i, ∑ j, A i j • (e (some i) (some j) - u j • e (some i) none -
      u i • e none (some j) + (u i * u j) • e none none)

private theorem liftedLogScore_apply {d : Type*} [Fintype d] (c : ℝ) (u : d → ℝ)
    (A : Matrix d d ℝ) (x : d → ℝ) :
    liftedLogScore c u A (quadraticFeatures x) = quadraticLogScore c u A x := by
  simp only [liftedLogScore, quadraticLogScore, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.add_apply, LinearMap.proj_apply, quadraticFeatures,
    augmentedCoord, one_mul, mul_one, smul_eq_mul, dotProduct, mulVec, Pi.sub_apply,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- A shattered set for any collection of pairwise Gaussian log-likelihood comparisons in
`d` coordinates has at most `(d+1)²` points. The bound is independent of the number of
candidates, means and covariances. -/
theorem gaussian_comparison_shatter_bound {X d κ : Type*} [Fintype d]
    (x : X → d → ℝ) (c : κ → ℝ) (u : κ → d → ℝ) (A : κ → Matrix d d ℝ) (s : Finset X)
    (hsh : ∀ t : Finset X, t ⊆ s → ∃ i j : κ, (s : Set X) ∩
      {w | quadraticLogScore (c i) (u i) (A i) (x w) ≤
           quadraticLogScore (c j) (u j) (A j) (x w)} = (t : Set X)) :
    s.card ≤ (Fintype.card d + 1) ^ 2 := by
  let region (p : κ × κ) := {w | quadraticLogScore (c p.1) (u p.1) (A p.1) (x w) ≤
      quadraticLogScore (c p.2) (u p.2) (A p.2) (x w)}
  have h := card_shattered_le_feature_dimension (fun w => quadraticFeatures (x w))
    (Set.range region) (fun B hB => ?_) s (fun t ht => ?_)
  · simpa [Module.finrank_pi, Fintype.card_prod, sq] using h
  · obtain ⟨⟨i,j⟩, rfl⟩ := hB
    refine ⟨liftedLogScore (c j) (u j) (A j) - liftedLogScore (c i) (u i) (A i), ?_⟩
    intro w
    simp [region, liftedLogScore_apply]
  · obtain ⟨i,j,ht⟩ := hsh t ht
    exact ⟨region (i,j), Set.mem_range_self _, ht⟩

end AgnGaussTomo

end

section
open MeasureTheory ProbabilityTheory Set
open StatLean.StatisticalLearning StatLean.ConcentrationInequalities
open scoped ENNReal

namespace AgnGaussTomo

/-- A uniform event-frequency bound for a countable class, with the VC dimension hypothesis
expressed concretely as a bound on every shattered finite set. -/
theorem uniform_iid_event_frequency {X κ : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [Countable κ] [Nonempty κ] (A : κ → Set X) (hA : ∀ i, MeasurableSet (A i))
    {D N : ℕ} (hD : 1 ≤ D) (hN : D + 1 < N) (Q : ProbabilityMeasure X)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hsh : ∀ s : Finset X,
      (∀ t : Finset X, t ⊆ s → ∃ i, (s : Set X) ∩ A i = (t : Set X)) → s.card ≤ D) :
    ENNReal.ofReal (1 - δ) ≤ (Measure.pi fun _ : Fin N => (Q : Measure X))
      {x | ∀ i, |empiricalEventFrequency (A i) x - (Q : Measure X).real (A i)| ≤
        Real.sqrt (8 * D * Real.log (Real.exp 1 * N / D) / N) +
          Real.sqrt (2 * Real.log (4 / δ) / N)} := by
  classical
  let b (i : κ) (x : X) : Bool := if x ∈ A i then true else false
  let H := Set.range b
  let addLabel (x : X) := (x, false)
  have hlabel : Measurable addLabel := measurable_id.prodMk measurable_const
  let μ := (Q : Measure X).map addLabel
  let : IsProbabilityMeasure μ := (Q : Measure X).isProbabilityMeasure_map hlabel.aemeasurable
  have hbool (i) : Measurable (b i) := measurable_const.ite (hA i) measurable_const
  have herr (i) : MeasurableSet (errSet (b i)) :=
    (measurableSet_eq_fun ((hbool i).comp measurable_fst) measurable_snd).compl
  have hVC : vcDim (setClassOf H) ≤ (D : ℕ∞) := by
    apply vcDim_le_iff.mpr
    intro s hs
    exact_mod_cast hsh s (fun t ht => by
      obtain ⟨B, ⟨h, ⟨i, rfl⟩, rfl⟩, hB⟩ := hs t ht
      exact ⟨i, by simpa [b] using hB⟩)
  have hprob := vc_uniformDeviation_hp (n := N) H μ (Set.countable_range _) (Set.range_nonempty _)
    (by rintro _ ⟨i,rfl⟩; exact herr i) hVC hD hN hδ hδ1
  let M := Real.sqrt (8 * D * Real.log (Real.exp 1 * N / D) / N) +
    Real.sqrt (2 * Real.log (4 / δ) / N)
  let G : Set (Fin N → X × Bool) :=
    {z | ∀ i, |empRisk zeroOneLoss z (b i) - risk μ zeroOneLoss (b i)| ≤ M}
  have hG : MeasurableSet G := by
    dsimp only [G]
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    apply measurableSet_le _ measurable_const
    apply Measurable.abs
    apply Measurable.sub _ measurable_const
    apply measurable_empRisk
    unfold zeroOneLoss
    exact measurable_const.ite (measurableSet_eq_fun ((hbool i).comp measurable_fst) measurable_snd)
      measurable_const
  have hgood : ENNReal.ofReal (1-δ) ≤ sampleLaw μ N G :=
    hprob.trans (measure_mono fun _ hz i => hz _ (Set.mem_range_self i))
  have mp := measurePreserving_pi (fun _ : Fin N => (Q : Measure X)) (fun _ : Fin N => μ)
    (fun _ => hlabel.measurePreserving (Q : Measure X))
  have hpre (i : κ) : addLabel ⁻¹' errSet (b i) = A i := by
    ext x
    simp [errSet, b, addLabel]
  have hr (i : κ) : risk μ zeroOneLoss (b i) = (Q : Measure X).real (A i) := by
    rw [risk_zeroOneLoss_eq μ (b i) (herr i)]
    simp [μ, Measure.real, Measure.map_apply hlabel (herr i), hpre]
  have he (i) (x : Fin N → X) :
      empRisk zeroOneLoss (fun k => addLabel (x k)) (b i) = empiricalEventFrequency (A i) x := by
    rw [empRisk, empiricalEventFrequency, div_eq_inv_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    by_cases hx : x k ∈ A i <;> simp [zeroOneLoss, addLabel, b, hx]
  rw [show sampleLaw μ N G = (Measure.pi fun _ : Fin N => μ) G from rfl,
    ← mp.measure_preimage hG.nullMeasurableSet] at hgood
  refine hgood.trans (measure_mono ?_)
  intro x hx i
  have h := hx i
  change |empRisk zeroOneLoss (fun k => addLabel (x k)) (b i) - risk μ zeroOneLoss (b i)| ≤ M at h
  rwa [he, hr] at h

end AgnGaussTomo

end

section
open MeasureTheory ProbabilityTheory MarkovChainCLT Set
open scoped ENNReal

namespace AgnGaussTomo

/-- Joint estimation of a countable family of possibly ill-conditioned Gaussian densities
under arbitrary TV contamination. The sample complexity is independent of the number,
scale, displacement, and eccentricity of the candidates. -/
theorem quadratic_density_oracle {X d κ : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [Fintype d] [Countable κ] [Nonempty κ] [MeasurableSpace κ]
    (z : X → d → ℝ) (c : κ → ℝ) (u : κ → d → ℝ) (A : κ → Matrix d d ℝ)
    (scoreMeas : ∀ i, Measurable fun w => quadraticLogScore (c i) (u i) (A i) (z w))
    (P : κ → ProbabilityMeasure X) (ν : Measure X)
    (hP : ∀ i, (P i : Measure X) = ν.withDensity (fun w =>
      ENNReal.ofReal (Real.exp (quadraticLogScore (c i) (u i) (A i) (z w)))))
    (N : ℕ) (η δ : ℝ) (hη : 0 < η) (hN : (Fintype.card d + 1) ^ 2 + 1 < N) (hδ : 0 < δ) (hδ1 : δ < 1) :
    let D : ℕ := (Fintype.card d + 1) ^ 2
    let ε := Real.sqrt (8 * D * Real.log (Real.exp 1 * N / D) / N) +
      Real.sqrt (2 * Real.log (4 / δ) / N)
    ∃ select : (Fin N → X) → κ, Measurable select ∧ ∀ Q : ProbabilityMeasure X,
      ∃ G : Set (Fin N → X), MeasurableSet G ∧
        ENNReal.ofReal (1 - δ) ≤ (Measure.pi fun _ : Fin N => (Q : Measure X)) G ∧
        ∀ x ∈ G, ∀ b, tvDist (P (select x) : Measure X) (P b) ≤
          2 * (tvDist (P b : Measure X) Q + ε) + η := by
  classical
  dsimp only
  let D : ℕ := (Fintype.card d + 1) ^ 2
  let ε := Real.sqrt (8 * D * Real.log (Real.exp 1 * N / D) / N) +
    Real.sqrt (2 * Real.log (4 / δ) / N)
  let q (i : κ) (w : X) := quadraticLogScore (c i) (u i) (A i) (z w)
  let test (i j : κ) := {w | q j w ≤ q i w}
  have hm (i j : κ) : MeasurableSet (test i j) := measurableSet_le (scoreMeas j) (scoreMeas i)
  have hsep (i j : κ) : tvDist (P i : Measure X) (P j) ≤
      |(P i : Measure X).real (test i j) - (P j : Measure X).real (test i j)| + 0 := by
    let f (i : κ) (w : X) := ENNReal.ofReal (Real.exp (q i w))
    have hf (i) : Measurable (f i) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (scoreMeas i))
    have hs : {w | f j w ≤ f i w} = test i j := by
      ext w
      simp only [test, f, mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _),
        Real.exp_le_exp]
    have h := density_comparison_bounds_tv (P i) (P j) ν (f i) (f j) (hf i) (hf j) (hP i) (hP j)
    rw [hs] at h
    exact (h.trans (le_abs_self _)).trans_eq (add_zero _).symm
  obtain ⟨select, hsel, hs⟩ := empirical_scheffe_oracle P test hm η ε hη hsep N
  refine ⟨select, hsel, ?_⟩
  intro Q
  let G := {x : Fin N → X | ∀ i j,
      |empiricalEventFrequency (test i j) x - (Q : Measure X).real (test i j)| ≤ ε}
  have hG : MeasurableSet G := by
    dsimp only [G]
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    apply measurableSet_le _ measurable_const
    apply Measurable.abs
    apply Measurable.sub _ measurable_const
    unfold empiricalEventFrequency
    exact (Finset.measurable_fun_sum _ fun k _ =>
      (measurable_const.indicator (hm _ _)).comp (measurable_pi_apply k)).div_const _
  have hD : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr (by dsimp [D]; positivity)
  have hprob := uniform_iid_event_frequency (fun p : κ × κ => test p.1 p.2)
    (fun p => hm _ _) hD hN Q hδ hδ1 (fun s h => by
      apply gaussian_comparison_shatter_bound z c u A s
      intro t ht
      obtain ⟨⟨i,j⟩, h⟩ := h t ht
      exact ⟨j,i,h⟩)
  refine ⟨G, hG, hprob.trans (measure_mono fun x hx i j => hx (i,j)), ?_⟩
  intro x hx b
  exact hs Q b x hx

end AgnGaussTomo

end

section
open MeasureTheory ProbabilityTheory MarkovChainCLT Set TopologicalSpace
open scoped ENNReal Matrix

namespace AgnGaussTomo

/-- The countability argument reuses the density embedding from the BosonicResources
minimum-distance decoder. -/
private noncomputable def densityL1 {X : Type*} [MeasurableSpace X] (m ν : Measure X)
    [IsFiniteMeasure ν] : X →₁[m] ℝ :=
  Measure.integrable_toReal_rnDeriv.toL1 (fun x => (ν.rnDeriv m x).toReal)

private theorem tv_le_density_dist {X : Type*} [MeasurableSpace X] (m P Q : Measure X)
    [SigmaFinite m] [IsFiniteMeasure P] [IsFiniteMeasure Q] (hP : P ≪ m) (hQ : Q ≪ m) :
    tvDist P Q ≤ dist (densityL1 m P) (densityL1 m Q) := by
  let f := fun x => (P.rnDeriv m x).toReal
  let g := fun x => (Q.rnDeriv m x).toReal
  have hf : Integrable f m := Measure.integrable_toReal_rnDeriv
  have hg : Integrable g m := Measure.integrable_toReal_rnDeriv
  have hd : dist (densityL1 m P) (densityL1 m Q) = ∫ x, ‖f x - g x‖ ∂m := by
    change dist (hf.toL1 f) (hg.toL1 g) = _
    rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]
    rfl
  rw [hd]
  unfold tvDist
  refine csSup_le ?_ ?_
  · exact ⟨0, ∅, MeasurableSet.empty, by simp⟩
  rintro v ⟨s, _, rfl⟩
  change |P.real s - Q.real s| ≤ _
  rw [← Measure.setIntegral_toReal_rnDeriv hP s, ← Measure.setIntegral_toReal_rnDeriv hQ s]
  change |(∫ x in s, f x ∂m) - (∫ x in s, g x ∂m)| ≤ _
  rw [← integral_sub hf.integrableOn hg.integrableOn, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans <|
    integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun _ => norm_nonneg _)) (hf.sub hg).norm

private theorem dense_dominated_family {X ι : Type*} [MeasurableSpace X] [Nonempty ι]
    (ν : Measure X) [SigmaFinite ν] [SecondCountableTopology (X →₁[ν] ℝ)]
    (P : ι → ProbabilityMeasure X) (hP : ∀ i, (P i : Measure X) ≪ ν) :
    ∃ seq : ℕ → ι, ∀ (i : ι) (t : ℝ), 0 < t → ∃ k,
      tvDist (P (seq k) : Measure X) (P i) < t := by
  classical
  let F (i : ι) := densityL1 ν (P i)
  let R := Set.range F
  let _ : Nonempty R := (Set.range_nonempty F).to_subtype
  let q := denseSeq R
  choose seq hseq using fun k => (q k).property
  refine ⟨seq, ?_⟩
  intro i t ht
  obtain ⟨k,hk⟩ := (denseRange_denseSeq R).exists_dist_lt (⟨F i, Set.mem_range_self i⟩ : R) ht
  refine ⟨k, (tv_le_density_dist ν _ _ (hP _) (hP _)).trans_lt ?_⟩
  change dist (F (seq k)) (F i) < t
  rw [hseq k, dist_comm]
  exact hk

private theorem tv_triangle_prob {X : Type*} [MeasurableSpace X] (P Q R : ProbabilityMeasure X) :
    tvDist (P : Measure X) R ≤ tvDist (P : Measure X) Q + tvDist (Q : Measure X) R := by
  have gap (U V : ProbabilityMeasure X) {A : Set X} (hA : MeasurableSet A) :
      |(U : Measure X).real A - (V : Measure X).real A| ≤ tvDist (U : Measure X) V := by
    unfold tvDist
    refine le_csSup ?_ ⟨A, hA, rfl⟩
    refine ⟨1, ?_⟩
    rintro _ ⟨B, _, rfl⟩
    change |(U : Measure X).real B - (V : Measure X).real B| ≤ 1
    have hU : (U : Measure X).real B ≤ 1 := measureReal_le_one
    have hV : (V : Measure X).real B ≤ 1 := measureReal_le_one
    rw [abs_le]
    constructor <;> linarith [measureReal_nonneg (μ := (U : Measure X)) (s := B),
      measureReal_nonneg (μ := (V : Measure X)) (s := B)]
  refine csSup_le ⟨_, ∅, MeasurableSet.empty, rfl⟩ ?_
  rintro _ ⟨B,hB,rfl⟩
  change |(P : Measure X).real B - (R : Measure X).real B| ≤ _
  have h : |(P : Measure X).real B - (R : Measure X).real B| ≤
      |(P : Measure X).real B - (Q : Measure X).real B| +
      |(Q : Measure X).real B - (R : Measure X).real B| := by
    simpa only [Real.dist_eq] using dist_triangle ((P : Measure X).real B)
      ((Q : Measure X).real B) ((R : Measure X).real B)
  exact h.trans (add_le_add (gap P Q hB) (gap Q R hB))

/-- A nondegenerate Gaussian's mean and covariance on `d` real coordinates. -/
structure GaussianParameters (d : ℕ) where
  mean : EuclideanSpace ℝ (Fin d)
  covariance : Matrix (Fin d) (Fin d) ℝ
  posDef : covariance.PosDef

instance {d : ℕ} : MeasurableSpace (GaussianParameters d) :=
  MeasurableSpace.comap (fun p : GaussianParameters d => (p.mean, fun i j => p.covariance i j)) inferInstance

/-- The probability law represented by the two parameters. -/
noncomputable def parameterLaw {d : ℕ} (p : GaussianParameters d) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
  ⟨multivariateGaussian p.mean p.covariance, inferInstance⟩

/-- The estimated Gaussian satisfies an oracle inequality simultaneously for all Gaussian comparators. -/
theorem gaussian_oracle_deviation (d N : ℕ) (o δ : ℝ) (ho : 0 < o)
    (hN : (d + 1) ^ 2 + 1 < N) (hδ : 0 < δ) (hδ1 : δ < 1) :
    let D : ℕ := (d + 1) ^ 2
    let ε := Real.sqrt (8 * D * Real.log (Real.exp 1 * N / D) / N) +
      Real.sqrt (2 * Real.log (4 / δ) / N)
    ∃ est : (Fin N → EuclideanSpace ℝ (Fin d)) → GaussianParameters d,
      Measurable est ∧ ∀ Q : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      ∃ G : Set (Fin N → EuclideanSpace ℝ (Fin d)), MeasurableSet G ∧
        ENNReal.ofReal (1 - δ) ≤ (Measure.pi fun _ : Fin N => (Q : Measure _)) G ∧
        ∀ x ∈ G, ∀ p : GaussianParameters d,
          tvDist (parameterLaw (est x) : Measure (EuclideanSpace ℝ (Fin d))) (parameterLaw p) ≤
            2 * tvDist (parameterLaw p : Measure (EuclideanSpace ℝ (Fin d))) Q + 4 * o + 2 * ε := by
  classical
  let X := EuclideanSpace ℝ (Fin d)
  let Θ := GaussianParameters d
  let P : Θ → ProbabilityMeasure X := parameterLaw
  let c (p : Θ) := Real.log (1 / Real.sqrt ((2 * Real.pi) ^ d * p.covariance.det))
  let u (p : Θ) := WithLp.ofLp p.mean
  let A (p : Θ) := p.covariance⁻¹
  let z : X → Fin d → ℝ := WithLp.ofLp
  have hscore (p : Θ) : Measurable fun w => quadraticLogScore (c p) (u p) (A p) (z w) := by
    have hz : Measurable z := WithLp.measurable_ofLp 2 _
    have hq : Measurable (quadraticLogScore (c p) (u p) (A p)) := by
      unfold quadraticLogScore Matrix.mulVec dotProduct
      fun_prop
    exact hq.comp hz
  have hP (p : Θ) : (P p : Measure X) = volume.withDensity
      (fun w => ENNReal.ofReal (Real.exp (quadraticLogScore (c p) (u p) (A p) (z w)))) := by
    change multivariateGaussian p.mean p.covariance = _
    rw [BosonicResources.multivariateGaussian_density p.mean p.covariance p.posDef]
    congr 1
    funext w
    dsimp [quadraticLogScore,c,u,A,z]
    rw [Real.exp_sub, Real.exp_log (by
      have hdet := p.posDef.det_pos
      positivity)]
    simp only [Fintype.card_fin, neg_mul, Real.exp_neg, div_eq_mul_inv]
  have hAC (p : Θ) : (P p : Measure X) ≪ volume := by
    rw [hP]
    exact withDensity_absolutelyContinuous _ _
  let : Nonempty Θ := ⟨⟨0, 1, Matrix.PosDef.one⟩⟩
  let : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  obtain ⟨seq, hseq⟩ := dense_dominated_family volume P hAC
  have h := quadratic_density_oracle z (c ∘ seq) (u ∘ seq) (A ∘ seq)
    (fun i => hscore (seq i)) (P ∘ seq) volume (fun i => hP (seq i))
    N o δ ho (by simpa using hN) hδ hδ1
  obtain ⟨select, hm, hs⟩ := h
  refine ⟨seq ∘ select, (measurable_of_countable seq).comp hm, ?_⟩
  intro Q
  obtain ⟨G,hG,hpr,hgood⟩ := hs Q
  refine ⟨G,hG,hpr,?_⟩
  intro x hx p
  obtain ⟨b,hb⟩ := hseq p o ho
  have hcomp := tv_triangle_prob (P (seq b)) (P p) Q
  have h1 := hgood x hx b
  have h2 := tv_triangle_prob (P (seq (select x))) (P (seq b)) (P p)
  simp only [Function.comp_apply, Fintype.card_fin] at h1
  change tvDist (P (seq (select x)) : Measure X) (P p) ≤ 2 * tvDist (P p : Measure X) Q + 4 * o + _
  linarith

end AgnGaussTomo

end

section
namespace AgnGaussTomo

/-- Explicit inversion of the VC deviation bound for `(d+1)²` quadratic features. -/
theorem gaussian_vc_sample_size (d : ℕ) (hd : 1 ≤ d) (o δ : ℝ)
    (ho : 0 < o) (ho1 : o ≤ 1) (hδ : 0 < δ) :
    let D : ℕ := (d + 1)^2
    let L := Real.log (Real.exp 1 + d + 1 / δ + 1 / o)
    ∃ N : ℕ, D + 1 < N ∧ (N : ℝ) ≤ 32768 * (d : ℝ)^2 * L / o^2 ∧
        Real.sqrt (8 * D * Real.log (Real.exp 1 * N / D) / N) +
          Real.sqrt (2 * Real.log (4 / δ) / N) ≤ o := by
  let D : ℕ := (d+1)^2
  let H := Real.exp 1 + d + 1 / δ + 1 / o
  let L := Real.log H
  let R := (D : ℝ) * L / o^2
  let N := ⌈4096 * R⌉₊
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : (1 : ℝ) ≤ D := by
    change (1 : ℝ) ≤ ((d + 1)^2 : ℕ)
    norm_cast
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hDpos : (0 : ℝ) < D := by linarith
  have heH : Real.exp 1 ≤ H := by
    dsimp [H]
    linarith [one_div_pos.mpr hδ, one_div_pos.mpr ho, Real.exp_pos 1]
  have hL : 1 ≤ L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) heH
  have hLpos : 0 < L := by linarith
  have ho2 : o^2 ≤ 1 := by nlinarith [mul_nonneg ho.le (sub_nonneg.mpr ho1)]
  have hR : (D : ℝ) ≤ R := by
    apply (le_div_iff₀ (sq_pos_of_pos ho)).mpr
    gcongr
    exact ho2.trans hL
  have hceil := Nat.le_ceil (4096 * R)
  have hceil' := Nat.ceil_lt_add_one (by linarith : 0 ≤ 4096 * R)
  change 4096 * R ≤ (N : ℝ) at hceil
  change (N : ℝ) < 4096 * R + 1 at hceil'
  have hlarge : D + 1 < N := by
    exact_mod_cast (by linarith : (D : ℝ) + 1 < N)
  have hN : (0 : ℝ) < N := by linarith
  have hupper : (N : ℝ) ≤ 8192 * R := by linarith
  have hDupper : (D : ℝ) ≤ 4 * (d : ℝ)^2 := by
    dsimp [D]
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ (d:ℝ)-1 by linarith)
      (show 0 ≤ 3*(d:ℝ)+1 by positivity)]
  refine ⟨N, hlarge, ?_, ?_⟩
  · change (N : ℝ) ≤ 32768 * (d:ℝ)^2 * L / o^2
    calc (N : ℝ) ≤ 8192 * R := hupper
      _ = 8192 * (D : ℝ) * L / o^2 := by dsimp [R]; ring
      _ ≤ 8192 * (4 * (d:ℝ)^2) * L / o^2 := by gcongr
      _ = _ := by ring
  have hInvO : 1 / o ≤ H := by
    dsimp [H]
    linarith [one_div_pos.mpr hδ, one_div_pos.mpr ho, Real.exp_pos 1]
  have hInvδ : 1 / δ ≤ H := by
    dsimp [H]
    linarith [one_div_pos.mpr hδ, one_div_pos.mpr ho, Real.exp_pos 1]
  have hlo := Real.log_le_log (by positivity : 0 < 1/o) hInvO
  have hld := Real.log_le_log (by positivity : 0 < 1/δ) hInvδ
  have hlog2 : Real.log 2 ≤ 1 := by
    exact (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
  have hlog8192 : Real.log 8192 ≤ 13 := by
    rw [show (8192 : ℝ) = 2^13 by norm_num, Real.log_pow]
    norm_num
    linarith
  have hratio : Real.exp 1 * N / D ≤ Real.exp 1 * 8192 * L * (1/o)^2 := by
    apply (div_le_iff₀ hDpos).mpr
    calc Real.exp 1 * N ≤ Real.exp 1 * (8192 * R) := by gcongr
      _ = _ := by dsimp [R]; ring
  have hlog := Real.log_le_log (by positivity : 0 < Real.exp 1 * N / D) hratio
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hLpos.ne',
    Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp, Real.log_pow] at hlog
  have hlogN : Real.log (Real.exp 1 * N / D) ≤ 18 * L := by
    change Real.log (1/o) ≤ L at hlo
    linarith [Real.log_le_self hLpos.le]
  have hlog4δ : Real.log (4/δ) ≤ 3 * L := by
    rw [show (4:ℝ)/δ = 2^2 * (1/δ) by ring,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    change Real.log (1/δ) ≤ L at hld
    linarith
  have hbudget : 4096 * (D : ℝ) * L ≤ N * o^2 := by
    apply (div_le_iff₀ (sq_pos_of_pos ho)).mp
    simpa only [R, mul_div_assoc', mul_assoc] using hceil
  have hterm1 : Real.sqrt (8 * D * Real.log (Real.exp 1 * N / D) / N) ≤ o/2 := by
    apply (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    apply (div_le_iff₀ hN).mpr
    have h := mul_le_mul_of_nonneg_left hlogN (by positivity : 0 ≤ 8 * (D : ℝ))
    nlinarith [mul_pos hDpos hLpos]
  have hterm2 : Real.sqrt (2 * Real.log (4/δ) / N) ≤ o/2 := by
    apply (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    apply (div_le_iff₀ hN).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hD) hLpos.le]
  change Real.sqrt (8 * D * Real.log (Real.exp 1 * N / D) / N) +
    Real.sqrt (2 * Real.log (4 / δ) / N) ≤ o
  linarith only [hterm1, hterm2]

end AgnGaussTomo

end

section
open MeasureTheory ProbabilityTheory MarkovChainCLT
open scoped ENNReal

namespace AgnGaussTomo

/-- A single estimator competes simultaneously with every nondegenerate Gaussian. -/
theorem gaussian_oracle_estimator (d : ℕ) (hd : 1 ≤ d) (δ o : ℝ)
    (hδ : 0 < δ) (hδ1 : δ < 1) (ho : 0 < o) (ho1 : o ≤ 1) :
    ∃ (N : ℕ) (est : (Fin N → EuclideanSpace ℝ (Fin d)) → GaussianParameters d),
      (N : ℝ) ≤ 32768 * (d : ℝ)^2 * Real.log (Real.exp 1 + d + 1/δ + 1/o) / o^2 ∧
      Measurable est ∧ ∀ P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
        ∃ G : Set (Fin N → EuclideanSpace ℝ (Fin d)), MeasurableSet G ∧
          ENNReal.ofReal (1 - δ) ≤ (Measure.pi fun _ : Fin N => (P : Measure _)) G ∧
          ∀ x ∈ G, ∀ (μ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ),
            S.PosDef →
            tvDist (multivariateGaussian (est x).mean (est x).covariance)
              (multivariateGaussian μ S) ≤ 2 * tvDist (P : Measure _) (multivariateGaussian μ S) + 7 * o := by
  obtain ⟨N, hlarge, hN, hdev⟩ := gaussian_vc_sample_size d hd o δ ho ho1 hδ
  obtain ⟨est, hm, hs⟩ := gaussian_oracle_deviation d N o δ ho hlarge hδ hδ1
  refine ⟨N, est, hN, hm, ?_⟩
  intro P
  obtain ⟨G,hG,hprob,hgood⟩ := hs P
  refine ⟨G,hG,hprob,?_⟩
  intro x hx μ S hS
  have flip (U V : Measure (EuclideanSpace ℝ (Fin d))) : tvDist U V = tvDist V U := by
    unfold tvDist
    congr 1
    ext r
    constructor <;> rintro ⟨B,hB,hv⟩ <;> exact ⟨B,hB,hv.trans (abs_sub_comm _ _)⟩
  have h := hgood x hx ⟨μ,S,hS⟩
  change tvDist _ (multivariateGaussian μ S) ≤ 2 * tvDist (multivariateGaussian μ S) (P : Measure _) + 4 * o + _ at h
  rw [flip (multivariateGaussian μ S) P] at h
  exact h.trans (by linarith only [hdev,ho])

end AgnGaussTomo

end

section
open MeasureTheory ProbabilityTheory MarkovChainCLT
open scoped ENNReal

namespace AgnGaussTomo


end AgnGaussTomo
end

end

open MeasureTheory ProbabilityTheory MarkovChainCLT AgnGaussTomo
open scoped ENNReal


/-- **Gaussian estimation under total variation contamination.** The estimates are functions
of the observed samples, and work uniformly over all underlying distributions. -/
theorem solution (d : ℕ) (hd : 1 ≤ d) (δ η : ℝ)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ (N : ℕ)
      (meanEst : (Fin N → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
      (covEst : (Fin N → EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin d) ℝ),
      (N : ℝ) ≤ 32768 * (d : ℝ)^2 * Real.log (Real.exp 1 + d + 1/δ + 1/η) / η^2 ∧
      Measurable meanEst ∧ (∀ i j, Measurable (fun x => covEst x i j)) ∧
      (∀ x, (covEst x).PosDef) ∧
      ∀ P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
        ∃ G : Set (Fin N → EuclideanSpace ℝ (Fin d)), MeasurableSet G ∧
          ENNReal.ofReal (1 - δ) ≤ (Measure.pi fun _ : Fin N => (P : Measure _)) G ∧
          ∀ x ∈ G, ∀ (μ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ),
            S.PosDef →
            tvDist (multivariateGaussian (meanEst x) (covEst x)) (multivariateGaussian μ S) ≤
              2 * tvDist (P : Measure _) (multivariateGaussian μ S) + 7 * η := by
  obtain ⟨N,est,hN,hm,hs⟩ := gaussian_oracle_estimator d hd δ η hδ hδ1 hη hη1
  have hpar : Measurable (fun p : GaussianParameters d =>
      (p.mean, fun i j => p.covariance i j)) := comap_measurable _
  have h := hpar.comp hm
  exact ⟨N, fun x => (est x).mean, fun x => (est x).covariance, hN, measurable_fst.comp h,
    fun i j => (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_snd.comp h)),
    fun x => (est x).posDef, hs⟩

