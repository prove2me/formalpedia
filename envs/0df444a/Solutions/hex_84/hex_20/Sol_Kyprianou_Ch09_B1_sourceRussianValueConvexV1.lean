-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianValueConvexV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:31:55.398568+00:00
-- url     : https://prove2.me/submissions/9aedcaa9-abcd-4fef-9e0b-a2569ce4fa76

import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch09.B1

/-- Convexity of the actual Russian value follows by integrating the
pointwise convex gain and taking the supremum over the same stopping
class at each initial level. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (q : ℝ)
    (hInt : ∀ (x : ℝ) (τ : Ω → WithTop ℝ≥0), 0 ≤ x →
      AdmissibleFiniteStop P F τ → Integrable (russianGain X q x τ) P)
    (hBound : ∀ x : ℝ, 0 ≤ x → BddAbove {z : ℝ |
      ∃ τ : Ω → WithTop ℝ≥0, AdmissibleFiniteStop P F τ ∧
        z = ∫ ω, russianGain X q x τ ω ∂P}) :
    ConvexOn ℝ (Ici 0) (russianValue P F X q) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  simp only [smul_eq_mul]
  have hxy : 0 ≤ a * x + b * y :=
    add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have h0 : AdmissibleFiniteStop P F (fun _ => 0) := by
    constructor
    · intro t
      have hset : {ω : Ω | (0 : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = univ := by
        apply Set.eq_univ_of_forall
        intro ω
        exact WithTop.coe_le_coe.mpr bot_le
      rw [hset]
      exact @MeasurableSet.univ Ω (F t)
    · exact Eventually.of_forall (fun _ => by simp)
  unfold russianValue
  apply csSup_le
  · exact ⟨_, fun _ => 0, h0, rfl⟩
  rintro _ ⟨τ, hτ, rfl⟩
  have hix := hInt x τ hx hτ
  have hiy := hInt y τ hy hτ
  have hiz := hInt (a * x + b * y) τ hxy hτ
  have hmix : ∀ ω,
      russianGain X q (a * x + b * y) τ ω ≤
        a * russianGain X q x τ ω + b * russianGain X q y τ ω := by
    intro ω
    cases ht : τ ω with
    | top => simp [russianGain, ht]
    | coe t =>
      simp only [russianGain, ht]
      let u := pathSupAt X (↑t : WithTop ℝ≥0) ω
      let c := -q * (t : ℝ)
      change Real.exp (c + max (a * x + b * y) u) ≤
        a * Real.exp (c + max x u) + b * Real.exp (c + max y u)
      have hmax : max (a * x + b * y) u ≤
          a * max x u + b * max y u := by
        refine max_le (add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)) ?_
        calc
          u = a * u + b * u := by rw [← add_mul, hab, one_mul]
          _ ≤ _ := add_le_add
            (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      calc
        Real.exp (c + max (a * x + b * y) u)
            ≤ Real.exp (a * (c + max x u) + b * (c + max y u)) := by
              apply Real.exp_le_exp.mpr
              have hce : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
              linarith
        _ ≤ _ := by
          simpa only [smul_eq_mul] using
            convexOn_exp.2 (Set.mem_univ (c + max x u))
              (Set.mem_univ (c + max y u)) ha hb hab
  have hIa := hix.const_mul a
  have hIb := hiy.const_mul b
  have hE := integral_mono_ae hiz (hIa.add hIb) (Eventually.of_forall hmix)
  rw [integral_add' hIa hIb, integral_const_mul, integral_const_mul] at hE
  have hL := le_csSup (hBound x hx) (show (∫ ω, russianGain X q x τ ω ∂P) ∈ _ from
    ⟨τ, hτ, rfl⟩)
  have hR := le_csSup (hBound y hy) (show (∫ ω, russianGain X q y τ ω ∂P) ∈ _ from
    ⟨τ, hτ, rfl⟩)
  exact hE.trans (add_le_add (mul_le_mul_of_nonneg_left hL ha)
    (mul_le_mul_of_nonneg_left hR hb))
