-- Prove2me | solution 1 for FeinbergPOMDP.WStar.Supplement.theorem_6_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:16:55.341882+00:00
-- url     : https://prove2.me/submissions/502bae20-bc55-4679-8d07-39489415a6c6

import Mathlib
import Definitions.hex_f7.hex_3e.Def_FeinbergPOMDP_WStar_Model
import Definitions.hex_95.hex_63.Def_FeinbergPOMDP_WStar_Supplement_MDPValues

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter FeinbergPOMDP.WStar

open FeinbergPOMDP
open FeinbergPOMDP.WStar
open FeinbergPOMDP.WStar.Supplement

/-- Feinberg, Kasyanov, Zgurovsky, arXiv:1401.2168v2, **Theorem 6.3** (p. 24; proof p. 24): if
`c(x, a)` is inf-compact in `a ∈ 𝔸` for each `x ∈ 𝕏` and bounded below on `𝕏 × 𝔸`, then
`c̄(z, a) = ∫ c(x, a) z(dx)` (3.8) is inf-compact in `a ∈ 𝔸` for each `z ∈ ℙ(𝕏)` and bounded below
on `ℙ(𝕏) × 𝔸`.

Formalization Note. `𝕏, 𝔸` are separable metrizable spaces with their Borel σ-algebras (Borel
subsets of Polish spaces are such spaces). The bounded-below Borel cost is written
`c(x, a) = lower + f x a` with `lower : ℝ` and `f : 𝕏 → 𝔸 → [0, ∞]` Borel; every bounded-below
Borel function into `ℝ ∪ {+∞}` has this form, so the hypothesis "bounded below" is carried by the
encoding. `c̄(z, a) = lower + beliefCost f z a`, and the conclusion "bounded below" is stated
explicitly (it holds with the constant `lower`). No joint continuity or `𝕂`-inf-compactness is
assumed. -/
theorem solution {X A : Type*}
    [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace A] [TopologicalSpace.MetrizableSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (lower : ℝ) (f : X → A → ℝ≥0∞) (hf : Measurable (Function.uncurry f))
    (hc : ∀ x : X, InfCompact (fun a : A => (lower : EReal) + (f x a : EReal))) :
    (∀ z : ProbabilityMeasure X,
      InfCompact (fun a : A => (lower : EReal) + (beliefCost f z a : EReal))) ∧
    ∃ K : ℝ, ∀ (z : ProbabilityMeasure X) (a : A),
      (K : EReal) ≤ (lower : EReal) + (beliefCost f z a : EReal) := by
        have hcancel : ∀ y z : EReal, (lower : EReal) + y ≤ lower + z ↔ y ≤ z := by
          intro y z
          constructor
          · intro h
            have h2 := add_le_add_right h ((-lower : ℝ) : EReal)
            have e : ∀ w : EReal, ((-lower : ℝ) : EReal) + ((lower : EReal) + w) = w := by
              intro w
              rw [← add_assoc, ← EReal.coe_add]; simp
            rwa [e, e] at h2
          · intro h; gcongr
        have hiff : ∀ (y : ℝ≥0∞) (t : ℝ≥0),
            (lower : EReal) + (y : EReal) ≤ ((lower + t : ℝ) : EReal) ↔ y ≤ t := by
          intro y t
          rw [EReal.coe_add, hcancel, ← EReal.coe_nnreal_eq_coe_real, EReal.coe_ennreal_le_coe_ennreal_iff]
        -- from inf-compactness to compact sublevel sets
        have hto : ∀ g : A → ℝ≥0∞, InfCompact (fun a => (lower : EReal) + (g a : EReal)) →
            ∀ t : ℝ≥0, IsCompact {a | g a ≤ t} := by
          intro g hg t
          have hset : {a | g a ≤ (t : ℝ≥0∞)} =
              {a | (lower : EReal) + (g a : EReal) ≤ ((lower + t : ℝ) : EReal)} := by
            ext a; exact (hiff (g a) t).symm
          rw [hset]; exact hg (lower + t)
        have hfrom : ∀ g : A → ℝ≥0∞, (∀ t : ℝ≥0, IsCompact {a | g a ≤ t}) →
            InfCompact (fun a => (lower : EReal) + (g a : EReal)) := by
          intro g hg l
          by_cases hl : l < lower
          · convert isCompact_empty
            ext a
            simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
            calc ((l : ℝ) : EReal) < lower := by exact_mod_cast hl
              _ ≤ (lower : EReal) + (g a : EReal) :=
                le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)
          · push_neg at hl
            let t : ℝ≥0 := ⟨l - lower, by linarith⟩
            have ht : (lower + t : ℝ) = l := by show lower + (l - lower) = l; ring
            have hset : {a | (lower : EReal) + (g a : EReal) ≤ (l : EReal)} = {a | g a ≤ (t : ℝ≥0∞)} := by
              ext a
              have h' := hiff (g a) t
              rw [ht] at h'
              exact h'
            show IsCompact {a | (lower : EReal) + (g a : EReal) ≤ (l : EReal)}
            rw [hset]; exact hg t
        have hK : ∀ x (t : ℝ≥0), IsCompact {a | f x a ≤ t} := fun x => hto _ (hc x)
        have hmeas : ∀ a, Measurable (fun x => f x a) := fun a => hf.of_uncurry_right
        -- lower semicontinuity along sequences
        have hlsc : ∀ (x : X) (b : ℕ → A) (a : A), Tendsto b atTop (𝓝 a) →
            f x a ≤ liminf (fun n => f x (b n)) atTop := by
          intro x b a hb
          by_contra h
          push_neg at h
          obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
          have hfr : ∃ᶠ n in atTop, f x (b n) < r := frequently_lt_of_liminf_lt (by isBoundedDefault) hr1
          have hmem : a ∈ {a | f x a ≤ r} :=
            (hK x r).isClosed.mem_of_frequently_of_tendsto (hfr.mono fun n hn => le_of_lt hn) hb
          exact absurd hmem (not_le.mpr hr2)
        have hmain : ∀ (z : ProbabilityMeasure X) (t : ℝ≥0), IsCompact {a | beliefCost f z a ≤ t} := by
          intro z t
          apply IsSeqCompact.isCompact
          intro u hu
          simp only [Set.mem_setOf_eq, beliefCost] at hu
          -- some x with finite liminf
          have hex : ∃ x, liminf (fun n => f x (u n)) atTop < ∞ := by
            by_contra hne
            push_neg at hne
            have h1 : ∫⁻ x, liminf (fun n => f x (u n)) atTop ∂(z : Measure X) = ∞ := by
              have : (fun x => liminf (fun n => f x (u n)) atTop) = fun _ => ∞ :=
                funext fun x => top_le_iff.mp (hne x)
              rw [this]; simp
            have h2 := lintegral_liminf_le (μ := (z : Measure X)) (u := atTop)
              (f := fun n x => f x (u n)) (fun n => hmeas (u n))
            have h3 : liminf (fun n => ∫⁻ x, f x (u n) ∂(z : Measure X)) atTop ≤ t :=
              liminf_le_of_frequently_le' (Frequently.of_forall hu)
            rw [h1] at h2
            exact absurd (h2.trans h3) (by simp)
          obtain ⟨x, hx⟩ := hex
          obtain ⟨r, hr1, -⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hx
          have hfr : ∃ᶠ n in atTop, f x (u n) < r := frequently_lt_of_liminf_lt (by isBoundedDefault) hr1
          obtain ⟨φ, hφ, hφmem⟩ := extraction_of_frequently_atTop hfr
          obtain ⟨a, -, ψ, hψ, hlim⟩ := (hK x r).isSeqCompact (fun n => le_of_lt (hφmem n))
          refine ⟨a, ?_, φ ∘ ψ, hφ.comp hψ, hlim⟩
          simp only [Set.mem_setOf_eq, beliefCost]
          calc ∫⁻ x', f x' a ∂(z : Measure X)
              ≤ ∫⁻ x', liminf (fun n => f x' ((u ∘ φ ∘ ψ) n)) atTop ∂(z : Measure X) :=
                lintegral_mono fun x' => hlsc x' _ a hlim
            _ ≤ liminf (fun n => ∫⁻ x', f x' ((u ∘ φ ∘ ψ) n) ∂(z : Measure X)) atTop :=
                lintegral_liminf_le (fun n => hmeas _)
            _ ≤ t := liminf_le_of_frequently_le' (Frequently.of_forall fun n => hu _)
        refine ⟨fun z => hfrom _ (hmain z), lower, fun z a => ?_⟩
        exact le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)
