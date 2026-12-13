-- Prove2me | solution 1 for TailRiskTheory.Generator.theorem_1_ii_of_indep_bernoulli
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-13T05:31:37.488817+00:00
-- url     : https://prove2.me/submissions/d96ad041-d887-4769-9670-a89d69c24198

import Mathlib
import Definitions.hex_4d.hex_f3.Def_TailRiskTheory_Generator_Model
import Definitions.hex_25.hex_0e.Def_StochasticOrders_Convex_ConvexOrder

/-!
# Direct proof of `TailRiskTheory.Generator.theorem_1_ii_of_indep_bernoulli` (consolidated gated Theorem 1 (ii))

The transfer steps (`subadditive_transfer`, `convex_transfer`, `cxmonotone_transfer` via
`rhoStar_eq_rho`), the bottom-mass machinery (Eq. (14), essential-infimum calculus, `Linf`
closure) are inlined verbatim from the banked sorry-free development
`actuarial_work/tailrisk/attempt_1ii/Solution_theorem_1_ii.lean` (Mathlib `0df444a`), and the
convex-order preservation lemmas (`integrable_comp_of_Linf`, `integral_bottomMix_split`,
`bottomMix_cx_order`) verbatim from the round-4 gated cx kernel file. The consolidated
assembly at the end is the new code: it discharges the `≺cx` leg's preservation hypothesis
that the banked file carried as an assumption. No platform imports are needed.

Argument order: platform `IsPTailOf P p X Z := distFn Z = tailDistFn X`; all banked
`isPTailOf_bottomMix` conclusions match the kernel form `IsPTailOf P p (rep) (base)` verbatim.
-/

namespace TailRiskTheory.Generator

open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ## Basic closure properties of `Linf P` -/

theorem mem_Linf_const (c : ℝ) : (fun _ : Ω => c) ∈ Linf P := by
  refine ⟨measurable_const, ⟨|c|, ?_⟩⟩
  filter_upwards with ω
  simp

theorem Linf_add {X Y : Ω → ℝ} (hX : X ∈ Linf P) (hY : Y ∈ Linf P) :
    (fun ω => X ω + Y ω) ∈ Linf P := by
  obtain ⟨hXm, C, hC⟩ := hX
  obtain ⟨hYm, D, hD⟩ := hY
  refine ⟨hXm.add hYm, ⟨C + D, ?_⟩⟩
  filter_upwards [hC, hD] with ω h1 h2
  calc |X ω + Y ω| ≤ |X ω| + |Y ω| := abs_add_le _ _
    _ ≤ C + D := by linarith

theorem Linf_convex {X Y : Ω → ℝ} (hX : X ∈ Linf P) (hY : Y ∈ Linf P) (lam : ℝ)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    (fun ω => lam * X ω + (1 - lam) * Y ω) ∈ Linf P := by
  obtain ⟨hXm, C, hC⟩ := hX
  obtain ⟨hYm, D, hD⟩ := hY
  refine ⟨?_, ⟨lam * C + (1 - lam) * D, ?_⟩⟩
  · exact (hXm.const_mul lam).add (hYm.const_mul (1 - lam))
  · have h1 : (0:ℝ) ≤ 1 - lam := by linarith
    filter_upwards [hC, hD] with ω h1' h2
    have hXle : |X ω| ≤ C := h1'
    have hYle : |Y ω| ≤ D := h2
    calc |lam * X ω + (1 - lam) * Y ω|
        ≤ |lam * X ω| + |(1 - lam) * Y ω| := abs_add_le _ _
      _ = lam * |X ω| + (1 - lam) * |Y ω| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hl0, abs_of_nonneg h1]
      _ ≤ lam * C + (1 - lam) * D := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hXle hl0
          · exact mul_le_mul_of_nonneg_left hYle h1

/-! ## The transfer step: `ρ*` at `X` is `ρ` at any tail-realiser of `X` -/

/-- The generator of a `p`-tail pair reads off `ρ` at any `p`-tail representative. -/
theorem rhoStar_eq_rho {p : ℝ} {rho rhoStar : (Ω → ℝ) → ℝ} (hpair : IsPTailPair P p rho rhoStar)
    {X Xt : Ω → ℝ} (hXt : Xt ∈ Linf P) (hX : X ∈ Linf P) (h : IsPTailOf P p Xt X) :
    rhoStar X = rho Xt :=
  (hpair.2 Xt hXt X hX h).symm

/-! ## Transfer of the three properties -/

/-- **Reduction for subadditivity.** If every pair of risks is dominated, tail-wise, by a pair
whose sum has the tail law of the sum, then subadditivity passes from `ρ` to `ρ*`. -/
theorem subadditive_transfer {p : ℝ} {rho rhoStar : (Ω → ℝ) → ℝ} (hpair : IsPTailPair P p rho rhoStar)
    (hSub : IsSubadditive P rho)
    (hreal : ∀ X ∈ Linf P, ∀ Y ∈ Linf P, ∃ Xt ∈ Linf P, ∃ Yt ∈ Linf P,
      IsPTailOf P p Xt X ∧ IsPTailOf P p Yt Y ∧
        IsPTailOf P p (fun ω => Xt ω + Yt ω) (fun ω => X ω + Y ω)) :
    IsSubadditive P rhoStar := by
  intro X hX Y hY
  obtain ⟨Xt, hXt, Yt, hYt, h1, h2, h3⟩ := hreal X hX Y hY
  have hsumX : (fun ω => X ω + Y ω) ∈ Linf P := Linf_add hX hY
  have hsumT : (fun ω => Xt ω + Yt ω) ∈ Linf P := Linf_add hXt hYt
  calc rhoStar (fun ω => X ω + Y ω) = rho (fun ω => Xt ω + Yt ω) :=
        rhoStar_eq_rho hpair hsumT hsumX h3
    _ ≤ rho Xt + rho Yt := hSub Xt hXt Yt hYt
    _ = rhoStar X + rhoStar Y := by
        rw [rhoStar_eq_rho hpair hXt hX h1, rhoStar_eq_rho hpair hYt hY h2]

/-- **Reduction for convexity.** -/
theorem convex_transfer {p : ℝ} {rho rhoStar : (Ω → ℝ) → ℝ} (hpair : IsPTailPair P p rho rhoStar)
    (hConv : IsConvexRM P rho)
    (hreal : ∀ X ∈ Linf P, ∀ Y ∈ Linf P, ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
      ∃ Xt ∈ Linf P, ∃ Yt ∈ Linf P,
        IsPTailOf P p Xt X ∧ IsPTailOf P p Yt Y ∧
          IsPTailOf P p (fun ω => lam * Xt ω + (1 - lam) * Yt ω)
            (fun ω => lam * X ω + (1 - lam) * Y ω)) :
    IsConvexRM P rhoStar := by
  intro X hX Y hY lam hl0 hl1
  obtain ⟨Xt, hXt, Yt, hYt, h1, h2, h3⟩ := hreal X hX Y hY lam hl0 hl1
  have hcX : (fun ω => lam * X ω + (1 - lam) * Y ω) ∈ Linf P := Linf_convex hX hY lam hl0 hl1
  have hcT : (fun ω => lam * Xt ω + (1 - lam) * Yt ω) ∈ Linf P := Linf_convex hXt hYt lam hl0 hl1
  calc rhoStar (fun ω => lam * X ω + (1 - lam) * Y ω)
        = rho (fun ω => lam * Xt ω + (1 - lam) * Yt ω) := rhoStar_eq_rho hpair hcT hcX h3
    _ ≤ lam * rho Xt + (1 - lam) * rho Yt := hConv Xt hXt Yt hYt lam hl0 hl1
    _ = lam * rhoStar X + (1 - lam) * rhoStar Y := by
        rw [rhoStar_eq_rho hpair hXt hX h1, rhoStar_eq_rho hpair hYt hY h2]

/-- **Reduction for `≺cx`-monotonicity.** -/
theorem cxmonotone_transfer {p : ℝ} {rho rhoStar : (Ω → ℝ) → ℝ} (hpair : IsPTailPair P p rho rhoStar)
    (hCx : IsCxMonotone P rho)
    (hreal : ∀ X ∈ Linf P, ∀ Y ∈ Linf P, CxOrder P X Y →
      ∃ Xt ∈ Linf P, ∃ Yt ∈ Linf P,
        IsPTailOf P p Xt X ∧ IsPTailOf P p Yt Y ∧ CxOrder P Xt Yt) :
    IsCxMonotone P rhoStar := by
  intro X hX Y hY hXY
  obtain ⟨Xt, hXt, Yt, hYt, h1, h2, h3⟩ := hreal X hX Y hY hXY
  calc rhoStar X = rho Xt := rhoStar_eq_rho hpair hXt hX h1
    _ ≤ rho Yt := hCx Xt hXt Yt hYt h3
    _ = rhoStar Y := (rhoStar_eq_rho hpair hYt hY h2).symm

end TailRiskTheory.Generator


namespace TailRiskTheory.Generator

open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ## Elementary facts about `distFn` -/

theorem distFn_mono {X : Ω → ℝ} {x y : ℝ} (h : x ≤ y) : distFn P X x ≤ distFn P X y :=
  measureReal_mono (Set.ofPred_subset_ofPred.mpr (fun ω hω => le_trans hω h))

theorem distFn_nonneg (X : Ω → ℝ) (x : ℝ) : 0 ≤ distFn P X x := measureReal_nonneg

/-! ## Two-sided control of `distFn` from an essential bound -/

/-- If `|X| ≤ C` a.e. then `F_X` is already `1` at `C`, hence positive there. -/
theorem distFn_pos_of_ae_abs_le {X : Ω → ℝ} (hXm : Measurable X) {C : ℝ}
    (hC : ∀ᵐ ω ∂P, |X ω| ≤ C) : 0 < distFn P X C := by
  set s : Set Ω := {ω | |X ω| ≤ C} with hs
  have hsm : MeasurableSet s := hXm.abs measurableSet_Iic
  have hnull : P sᶜ = 0 := by
    rw [show sᶜ = {ω | ¬ |X ω| ≤ C} from rfl, ← ae_iff]
    exact hC
  have hone : P s = 1 := by
    have h := measure_union (μ := P) (s₁ := s) (s₂ := sᶜ) disjoint_compl_right hsm.compl
    rw [Set.union_compl_self, hnull, add_zero] at h
    rw [← h, measure_univ]
  have hsub : s ⊆ {ω | X ω ≤ C} := by
    intro ω hω
    simp only [hs, Set.mem_ofPred_eq] at hω
    simp only [Set.mem_ofPred_eq]
    exact (abs_le.mp hω).2
  have hle : distFn P X C ≥ P.real s := measureReal_mono hsub
  have h1 : P.real s = 1 := by
    rw [MeasureTheory.measureReal_def, hone]
    norm_num
  rw [h1] at hle
  linarith

/-- If `|X| ≤ C` a.e. then `F_X` vanishes strictly below `-C`. -/
theorem distFn_eq_zero_of_lt_neg {X : Ω → ℝ} {C : ℝ} (hC : ∀ᵐ ω ∂P, |X ω| ≤ C) {x : ℝ}
    (hx : x < -C) : distFn P X x = 0 := by
  unfold distFn
  refine measureReal_mono_null (s₁ := {ω | X ω ≤ x}) (s₂ := {ω | C < |X ω|}) ?_ ?_
  · intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h2 : X ω < -C := lt_of_le_of_lt hω hx
    have h5 : -X ω ≤ |X ω| := neg_le_abs (X ω)
    linarith
  · have h : P {ω | ¬ |X ω| ≤ C} = 0 := ae_iff.mp hC
    rw [measureReal_eq_zero_iff]
    rwa [show {ω | C < |X ω|} = {ω | ¬ |X ω| ≤ C} from by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor <;> intro hh <;> linarith]

/-- For an essentially bounded `X` the set `{x : 0 < F_X x}` is bounded below. -/
theorem bddBelow_distFn_pos {X : Ω → ℝ} {C : ℝ} (hC : ∀ᵐ ω ∂P, |X ω| ≤ C) :
    BddBelow {x : ℝ | 0 < distFn P X x} := by
  refine ⟨-C, ?_⟩
  intro x hx
  by_contra hlt
  rw [not_le] at hlt
  have hx' : 0 < distFn P X x := hx
  have hz := distFn_eq_zero_of_lt_neg hC hlt
  rw [hz] at hx'
  exact lt_irrefl 0 hx'

/-- Any point where the distribution function is positive lies to the right of `essInfRV`. -/
theorem essInfRV_le_of_pos {X : Ω → ℝ} {C : ℝ} (hC : ∀ᵐ ω ∂P, |X ω| ≤ C) {x : ℝ}
    (h : 0 < distFn P X x) : essInfRV P X ≤ x :=
  csInf_le (bddBelow_distFn_pos hC) h

/-- Below `essInfRV` the distribution function vanishes. -/
theorem distFn_eq_zero_of_lt_essInfRV {X : Ω → ℝ} {C : ℝ} (hC : ∀ᵐ ω ∂P, |X ω| ≤ C) {x : ℝ}
    (h : x < essInfRV P X) : distFn P X x = 0 := by
  by_contra hne
  have hpos : 0 < distFn P X x := lt_of_le_of_ne (distFn_nonneg X x) (Ne.symm hne)
  exact absurd (essInfRV_le_of_pos hC hpos) (not_le.mpr h)

/-! ## `essInfRV` is a lower bound almost surely -/

theorem ae_essInfRV_le {X : Ω → ℝ} {C : ℝ} (hC : ∀ᵐ ω ∂P, |X ω| ≤ C) :
    ∀ᵐ ω ∂P, essInfRV P X ≤ X ω := by
  have key : ∀ x : ℝ, x < essInfRV P X → distFn P X x = 0 := fun x hx =>
    distFn_eq_zero_of_lt_essInfRV hC hx
  rw [ae_iff]
  have hsub : {ω | ¬ essInfRV P X ≤ X ω}
      ⊆ ⋃ n : ℕ, {ω | X ω ≤ essInfRV P X - 1 / ((n : ℝ) + 1)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_le] at hω ⊢
    have hε : 0 < essInfRV P X - X ω := by linarith
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (K := ℝ) hε
    exact Set.mem_iUnion.mpr ⟨N, by
      simp only [Set.mem_ofPred_eq]
      linarith⟩
  refine measure_mono_null hsub ?_
  rw [measure_iUnion_null_iff]
  intro n
  have hlt : essInfRV P X - 1 / ((n : ℝ) + 1) < essInfRV P X := by
    have hpos : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hz : distFn P X (essInfRV P X - 1 / ((n : ℝ) + 1)) = 0 := key _ hlt
  unfold distFn at hz
  rw [measureReal_eq_zero_iff] at hz
  exact hz

/-! ## Superadditivity of the essential infimum -/

/-- `essInfRV` is superadditive: `essInfRV X + essInfRV Y ≤ essInfRV (X+Y)`. -/
theorem essInfRV_add_le {X Y : Ω → ℝ} (hXm : Measurable X) (hYm : Measurable Y) {C D : ℝ}
    (hC : ∀ᵐ ω ∂P, |X ω| ≤ C) (hD : ∀ᵐ ω ∂P, |Y ω| ≤ D) :
    essInfRV P X + essInfRV P Y ≤ essInfRV P (fun ω => X ω + Y ω) := by
  have hsumm : Measurable (fun ω => X ω + Y ω) := hXm.add hYm
  have hsumC : ∀ᵐ ω ∂P, |(fun ω => X ω + Y ω) ω| ≤ C + D := by
    filter_upwards [hC, hD] with ω h1 h2
    calc |X ω + Y ω| ≤ |X ω| + |Y ω| := abs_add_le _ _
      _ ≤ C + D := by linarith
  refine le_csInf ⟨C + D, distFn_pos_of_ae_abs_le hsumm hsumC⟩ ?_
  intro z hz
  by_contra hlt
  rw [not_le] at hlt
  have hnullX : P {ω | X ω < essInfRV P X} = 0 := by
    have h := ae_iff.mp (ae_essInfRV_le (P := P) hC)
    rwa [show {ω | ¬ essInfRV P X ≤ X ω} = {ω | X ω < essInfRV P X} from by
      ext ω; simp only [Set.mem_ofPred_eq, not_le]] at h
  have hnullY : P {ω | Y ω < essInfRV P Y} = 0 := by
    have h := ae_iff.mp (ae_essInfRV_le (P := P) hD)
    rwa [show {ω | ¬ essInfRV P Y ≤ Y ω} = {ω | Y ω < essInfRV P Y} from by
      ext ω; simp only [Set.mem_ofPred_eq, not_le]] at h
  have hzero : P {ω | (fun ω => X ω + Y ω) ω ≤ z} = 0 := by
    refine measure_mono_null (t := {ω | X ω < essInfRV P X} ∪ {ω | Y ω < essInfRV P Y}) ?_ ?_
    · intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra hcon
      simp only [not_or, not_lt] at hcon
      obtain ⟨h1, h2⟩ := hcon
      linarith
    · exact measure_union_null hnullX hnullY
  have hz0 : distFn P (fun ω => X ω + Y ω) z = 0 := by
    unfold distFn
    rw [measureReal_eq_zero_iff]
    exact hzero
  have hz' : 0 < distFn P (fun ω => X ω + Y ω) z := hz
  rw [hz0] at hz'
  exact lt_irrefl 0 hz'

end TailRiskTheory.Generator


namespace TailRiskTheory.Generator

open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ## Lower bound for convex combinations of essential infima -/

theorem essInfRV_convex_le {X Y : Ω → ℝ} (hXm : Measurable X) (hYm : Measurable Y) {C D : ℝ}
    (hC : ∀ᵐ ω ∂P, |X ω| ≤ C) (hD : ∀ᵐ ω ∂P, |Y ω| ≤ D) {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    lam * essInfRV P X + (1 - lam) * essInfRV P Y ≤
      essInfRV P (fun ω => lam * X ω + (1 - lam) * Y ω) := by
  set a := essInfRV P X with ha
  set b := essInfRV P Y with hb
  set W : Ω → ℝ := fun ω => lam * X ω + (1 - lam) * Y ω with hW
  have hWm : Measurable W := (hXm.const_mul lam).add (hYm.const_mul (1 - lam))
  have hWD : ∀ᵐ ω ∂P, |W ω| ≤ lam * C + (1 - lam) * D := by
    have h1 : (0:ℝ) ≤ 1 - lam := by linarith
    filter_upwards [hC, hD] with ω h1' h2'
    have hXle : |X ω| ≤ C := h1'
    have hYle : |Y ω| ≤ D := h2'
    calc |W ω| = |lam * X ω + (1 - lam) * Y ω| := rfl
      _ ≤ |lam * X ω| + |(1 - lam) * Y ω| := abs_add_le _ _
      _ = lam * |X ω| + (1 - lam) * |Y ω| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hl0, abs_of_nonneg h1]
      _ ≤ lam * C + (1 - lam) * D := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hXle hl0
          · exact mul_le_mul_of_nonneg_left hYle h1
  refine le_csInf ⟨lam * C + (1 - lam) * D, distFn_pos_of_ae_abs_le hWm hWD⟩ ?_
  intro z hz
  by_contra hlt
  rw [not_le] at hlt
  have hnullX : P {ω | X ω < a} = 0 := by
    have h := ae_iff.mp (ae_essInfRV_le (P := P) hC)
    rwa [show {ω | ¬ a ≤ X ω} = {ω | X ω < a} from by
      ext ω; simp only [Set.mem_ofPred_eq, not_le]] at h
  have hnullY : P {ω | Y ω < b} = 0 := by
    have h := ae_iff.mp (ae_essInfRV_le (P := P) hD)
    rwa [show {ω | ¬ b ≤ Y ω} = {ω | Y ω < b} from by
      ext ω; simp only [Set.mem_ofPred_eq, not_le]] at h
  have hzero : P {ω | W ω ≤ z} = 0 := by
    refine measure_mono_null (t := {ω | X ω < a} ∪ {ω | Y ω < b}) ?_ ?_
    · intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra hcon
      simp only [not_or, not_lt] at hcon
      obtain ⟨h1, h2⟩ := hcon
      have h3 : W ω = lam * X ω + (1 - lam) * Y ω := rfl
      have h4 : (0:ℝ) ≤ 1 - lam := by linarith
      nlinarith
    · exact measure_union_null hnullX hnullY
  have hz0 : distFn P W z = 0 := by
    unfold distFn
    rw [measureReal_eq_zero_iff]
    exact hzero
  have hz' : 0 < distFn P W z := hz
  rw [hz0] at hz'
  exact lt_irrefl 0 hz'

/-! ## The missing existence hypothesis, stated precisely -/

/-- The tail-realisation hypothesis needed for Theorem 1 (ii), for all three properties. -/
structure TailRealizable (P : Measure Ω) (p : ℝ) : Prop where
  /-- a pair of risks with a prescribed sum law has a tail-realising pair whose sum realises
  the sum's tail law -/
  add : ∀ X ∈ Linf P, ∀ Y ∈ Linf P, ∃ Xt ∈ Linf P, ∃ Yt ∈ Linf P,
    IsPTailOf P p Xt X ∧ IsPTailOf P p Yt Y ∧
      IsPTailOf P p (fun ω => Xt ω + Yt ω) (fun ω => X ω + Y ω)
  /-- the same for convex combinations -/
  convex : ∀ X ∈ Linf P, ∀ Y ∈ Linf P, ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
    ∃ Xt ∈ Linf P, ∃ Yt ∈ Linf P,
      IsPTailOf P p Xt X ∧ IsPTailOf P p Yt Y ∧
        IsPTailOf P p (fun ω => lam * Xt ω + (1 - lam) * Yt ω)
          (fun ω => lam * X ω + (1 - lam) * Y ω)
  /-- tail realisers that preserve the convex order -/
  cx : ∀ X ∈ Linf P, ∀ Y ∈ Linf P, CxOrder P X Y →
    ∃ Xt ∈ Linf P, ∃ Yt ∈ Linf P,
      IsPTailOf P p Xt X ∧ IsPTailOf P p Yt Y ∧ CxOrder P Xt Yt

/-- **Theorem 1 (ii), reduced to the tail-realisation hypothesis.** -/
theorem theorem_1_ii_of_tailRealizable {p : ℝ} {rho rhoStar : (Ω → ℝ) → ℝ}
    (hpair : IsPTailPair P p rho rhoStar) (hreal : TailRealizable P p) :
    (IsSubadditive P rho → IsSubadditive P rhoStar) ∧
    (IsConvexRM P rho → IsConvexRM P rhoStar) ∧
    (IsCxMonotone P rho → IsCxMonotone P rhoStar) :=
  ⟨fun h => subadditive_transfer hpair h hreal.add,
   fun h => convex_transfer hpair h hreal.convex,
   fun h => cxmonotone_transfer hpair h hreal.cx⟩

end TailRiskTheory.Generator


namespace TailRiskTheory.Generator

open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ## Moving `p` mass to (or below) the bottom does not change the `p`-tail -/

/-- Paper Eq. (14) at the level of distribution functions: for `B ∼ Bern(p)` independent of `X`
and any `c ≤ ess-inf X`, the `p`-tail of `c·B + X·(1-B)` is the law of `X` itself. -/
theorem distFn_cdf_mixture {B X : Ω → ℝ} {C : ℝ} {p c : ℝ}
    (hBm : Measurable B) (hB01 : ∀ ω, B ω = 0 ∨ B ω = 1)
    (hBp : P.real {ω | B ω = 1} = p)
    (hXm : Measurable X) (hind : IndepFun B X P)
    (hbound : ∀ᵐ ω ∂P, |X ω| ≤ C) (hc : c ≤ essInfRV P X) (x : ℝ) :
    distFn P (fun ω => c * B ω + X ω * (1 - B ω)) x
      = p * (if c ≤ x then 1 else 0) + (1 - p) * distFn P X x := by
  set S1 : Set Ω := {ω | B ω = 1} with hS1
  set S0 : Set Ω := {ω | B ω = 0} with hS0
  set SX : Set Ω := {ω | X ω ≤ x} with hSX
  have hS1m : MeasurableSet S1 := hBm (measurableSet_singleton 1)
  have hS0m : MeasurableSet S0 := hBm (measurableSet_singleton 0)
  have hSXm : MeasurableSet SX := hXm measurableSet_Iic
  have hdisj : Disjoint S1 S0 := by
    rw [Set.disjoint_left]
    intro ω h1 h0
    rw [hS1, Set.mem_ofPred_eq] at h1
    rw [hS0, Set.mem_ofPred_eq] at h0
    rw [h1] at h0
    exact one_ne_zero h0
  have hunion : S1 ∪ S0 = Set.univ := by
    ext ω
    simp only [hS1, hS0, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases hB01 ω with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hp1 : P.real S1 = p := hBp
  have hp0 : P.real S0 = 1 - p := by
    have h := measureReal_union (μ := P) (s₁ := S1) (s₂ := S0) hdisj hS0m
    rw [hunion] at h
    have hone : P.real Set.univ = 1 := by
      rw [MeasureTheory.measureReal_def, measure_univ]
      norm_num
    rw [hone] at h
    linarith
  have hInd : P (S0 ∩ SX) = P S0 * P SX := by
    have h := hind.measure_inter_preimage_eq_mul (s := ({0} : Set ℝ)) (t := Set.Iic x)
      (measurableSet_singleton 0) measurableSet_Iic
    simpa [hS0, hSX, Set.preimage, Set.mem_singleton_iff, Set.mem_Iic] using h
  have hpind : P.real (S0 ∩ SX) = (1 - p) * distFn P X x := by
    have h1 : P.real (S0 ∩ SX) = P.real S0 * P.real SX := by
      rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
        MeasureTheory.measureReal_def, hInd, ENNReal.toReal_mul]
    have h2 : P.real SX = distFn P X x := rfl
    rw [h1, hp0, h2]
  by_cases hcx : c ≤ x
  · -- the level set is `S1 ∪ (S0 ∩ SX)`
    have hset : {ω | c * B ω + X ω * (1 - B ω) ≤ x} = S1 ∪ (S0 ∩ SX) := by
      ext ω
      simp only [hS1, hS0, hSX, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
      constructor
      · intro h
        rcases hB01 ω with hb | hb
        · right
          refine ⟨hb, ?_⟩
          have hV : c * B ω + X ω * (1 - B ω) = X ω := by simp [hb]
          rwa [hV] at h
        · left
          exact hb
      · rintro (hb | ⟨hb, hx⟩)
        · have hV : c * B ω + X ω * (1 - B ω) = c := by simp [hb]
          rw [hV]; exact hcx
        · have hV : c * B ω + X ω * (1 - B ω) = X ω := by simp [hb]
          rw [hV]; exact hx
    have hdisj2 : Disjoint S1 (S0 ∩ SX) := hdisj.mono_right Set.inter_subset_left
    have hmeas2 : MeasurableSet (S0 ∩ SX) := hS0m.inter hSXm
    calc distFn P (fun ω => c * B ω + X ω * (1 - B ω)) x
        = P.real (S1 ∪ (S0 ∩ SX)) := by
          unfold distFn; rw [hset]
      _ = P.real S1 + P.real (S0 ∩ SX) := measureReal_union hdisj2 hmeas2
      _ = p * (if c ≤ x then 1 else 0) + (1 - p) * distFn P X x := by
          rw [hp1, hpind, if_pos hcx]; ring
  · -- the level set is `S0 ∩ SX`
    have hset : {ω | c * B ω + X ω * (1 - B ω) ≤ x} = S0 ∩ SX := by
      ext ω
      simp only [hS0, hSX, Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · intro h
        rcases hB01 ω with hb | hb
        · refine ⟨hb, ?_⟩
          have hV : c * B ω + X ω * (1 - B ω) = X ω := by simp [hb]
          rwa [hV] at h
        · exfalso
          have hV : c * B ω + X ω * (1 - B ω) = c := by simp [hb]
          rw [hV] at h
          exact hcx h
      · rintro ⟨hb, hx⟩
        have hV : c * B ω + X ω * (1 - B ω) = X ω := by simp [hb]
        rw [hV]; exact hx
    calc distFn P (fun ω => c * B ω + X ω * (1 - B ω)) x
        = P.real (S0 ∩ SX) := by
          unfold distFn; rw [hset]
      _ = p * (if c ≤ x then 1 else 0) + (1 - p) * distFn P X x := by
          rw [hpind, if_neg hcx]; ring

/-- Paper Eq. (14): the `p`-tail of `c·B + X·(1-B)` has the law of `X`. -/
theorem isPTailOf_of_bottom_mass {B X : Ω → ℝ} {C : ℝ} {p c : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hBm : Measurable B) (hB01 : ∀ ω, B ω = 0 ∨ B ω = 1)
    (hBp : P.real {ω | B ω = 1} = p)
    (hXm : Measurable X) (hind : IndepFun B X P)
    (hbound : ∀ᵐ ω ∂P, |X ω| ≤ C) (hc : c ≤ essInfRV P X) :
    IsPTailOf P p (fun ω => c * B ω + X ω * (1 - B ω)) X := by
  intro x
  have hcdf := distFn_cdf_mixture hBm hB01 hBp hXm hind hbound hc x
  unfold tailDistFn
  rw [hcdf]
  rcases le_or_gt (essInfRV P X) x with hge | hlt
  · -- above the essential infimum: the mixture CDF exceeds `p`
    have hcx : c ≤ x := le_trans hc hge
    have hFX : 0 ≤ distFn P X x := distFn_nonneg X x
    rw [if_pos hcx]
    have hsub : p * 1 + (1 - p) * distFn P X x - p = (1 - p) * distFn P X x := by ring
    rw [hsub, max_eq_left (by nlinarith)]
    have hne : (1:ℝ) - p ≠ 0 := by linarith
    field_simp
  · -- below the essential infimum: `F_X` vanishes and the CDF stays at most `p`
    have hFX : distFn P X x = 0 := distFn_eq_zero_of_lt_essInfRV hbound hlt
    rw [hFX]
    have hle1 : (if c ≤ x then (1:ℝ) else 0) ≤ 1 := by split <;> norm_num
    have hnp : p * (if c ≤ x then (1:ℝ) else 0) + (1 - p) * 0 - p ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hle1 (le_of_lt hp0)]
    rw [max_eq_right hnp]
    simp

end TailRiskTheory.Generator


namespace TailRiskTheory.Generator

open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The paper's construction `ω ↦ c·B(ω) + X(ω)·(1-B(ω))`: place mass `p` at (or below) `c`. -/
noncomputable def bottomMix (B : Ω → ℝ) (c : ℝ) (X : Ω → ℝ) : Ω → ℝ :=
  fun ω => c * B ω + X ω * (1 - B ω)

theorem bottomMix_add (B : Ω → ℝ) (c d : ℝ) (X Y : Ω → ℝ) :
    (fun ω => bottomMix B c X ω + bottomMix B d Y ω)
      = bottomMix B (c + d) (fun ω => X ω + Y ω) := by
  funext ω
  simp only [bottomMix]
  ring

theorem bottomMix_convex (B : Ω → ℝ) (c d lam : ℝ) (X Y : Ω → ℝ) :
    (fun ω => lam * bottomMix B c X ω + (1 - lam) * bottomMix B d Y ω)
      = bottomMix B (lam * c + (1 - lam) * d) (fun ω => lam * X ω + (1 - lam) * Y ω) := by
  funext ω
  simp only [bottomMix]
  ring

theorem bottomMix_mem_Linf {B X : Ω → ℝ} (hBm : Measurable B) (hB01 : ∀ ω, B ω = 0 ∨ B ω = 1)
    {c : ℝ} (hX : X ∈ Linf P) : bottomMix B c X ∈ Linf P := by
  obtain ⟨hXm, D, hD⟩ := hX
  refine ⟨?_, ⟨|c| + |D|, ?_⟩⟩
  · exact ((measurable_const.mul hBm)).add (hXm.mul (measurable_const.sub hBm))
  · filter_upwards [hD] with ω hω
    have hXle : |X ω| ≤ D := hω
    rcases hB01 ω with hb | hb
    · have h1 : bottomMix B c X ω = X ω := by simp [bottomMix, hb]
      rw [h1]
      have hD' : D ≤ |D| := le_abs_self D
      have hc' : (0:ℝ) ≤ |c| := abs_nonneg c
      linarith
    · have h1 : bottomMix B c X ω = c := by simp [bottomMix, hb]
      rw [h1]
      have hD' : (0:ℝ) ≤ |D| := abs_nonneg D
      linarith [le_abs_self c]

theorem isPTailOf_bottomMix {B X : Ω → ℝ} {C c p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hBm : Measurable B) (hB01 : ∀ ω, B ω = 0 ∨ B ω = 1)
    (hBp : P.real {ω | B ω = 1} = p) (hXm : Measurable X) (hind : IndepFun B X P)
    (hbound : ∀ᵐ ω ∂P, |X ω| ≤ C) (hc : c ≤ essInfRV P X) :
    IsPTailOf P p (bottomMix B c X) X :=
  isPTailOf_of_bottom_mass hp0 hp1 hBm hB01 hBp hXm hind hbound hc

/-! ## Theorem 1 (ii) from an independent `Bern(p)` variable -/

/-- The richness assumption the paper leaves implicit: for every pair of essentially bounded risks
there is a `Bern(p)` variable independent of the pair.  (On a rich atomless probability space this
is available; it is *not* a consequence of atomlessness alone.) -/
def HasIndepBernoulli (P : Measure Ω) (p : ℝ) : Prop :=
  ∀ X ∈ Linf P, ∀ Y ∈ Linf P, ∃ B : Ω → ℝ,
    IsBernoulli P p B ∧ IndepFun B (fun ω => (X ω, Y ω)) P

theorem indep_fst {B X Y : Ω → ℝ} (hind : IndepFun B (fun ω => (X ω, Y ω)) P) :
    IndepFun B X P :=
  hind.comp (φ := id) (ψ := Prod.fst) measurable_id measurable_fst

theorem indep_snd {B X Y : Ω → ℝ} (hind : IndepFun B (fun ω => (X ω, Y ω)) P) :
    IndepFun B Y P :=
  hind.comp (φ := id) (ψ := Prod.snd) measurable_id measurable_snd

theorem indep_sum {B X Y : Ω → ℝ} (hind : IndepFun B (fun ω => (X ω, Y ω)) P) :
    IndepFun B (fun ω => X ω + Y ω) P :=
  hind.comp (φ := id) (ψ := fun q : ℝ × ℝ => q.1 + q.2) measurable_id
    (measurable_fst.add measurable_snd)

theorem indep_convex {B X Y : Ω → ℝ} (lam : ℝ)
    (hind : IndepFun B (fun ω => (X ω, Y ω)) P) :
    IndepFun B (fun ω => lam * X ω + (1 - lam) * Y ω) P :=
  hind.comp (φ := id) (ψ := fun q : ℝ × ℝ => lam * q.1 + (1 - lam) * q.2) measurable_id
    ((measurable_fst.const_mul lam).add (measurable_snd.const_mul (1 - lam)))

/-- **Theorem 1 (ii) under the paper's (implicit) richness assumption.**  If for every pair of
essentially bounded risks the space carries a `Bern(p)` variable independent of the pair, then
subadditivity and convexity pass from `ρ` to `ρ*`; `≺cx`-monotonicity passes as well provided the
construction `X ↦ ess-inf(X)·B + X(1-B)` also preserves the convex order (the standard
convex-order transfer, which is not formalised here). -/
theorem theorem_1_ii_of_indep_bernoulli_banked {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {rho rhoStar : (Ω → ℝ) → ℝ} (hpair : IsPTailPair P p rho rhoStar)
    (hrich : HasIndepBernoulli P p)
    (hcx : ∀ X ∈ Linf P, ∀ Y ∈ Linf P, CxOrder P X Y → ∃ (B : Ω → ℝ) (c : ℝ),
      IsBernoulli P p B ∧ IndepFun B (fun ω => (X ω, Y ω)) P ∧
        c ≤ essInfRV P X ∧ c ≤ essInfRV P Y ∧
        CxOrder P (bottomMix B c X) (bottomMix B c Y)) :
    (IsSubadditive P rho → IsSubadditive P rhoStar) ∧
    (IsConvexRM P rho → IsConvexRM P rhoStar) ∧
    (IsCxMonotone P rho → IsCxMonotone P rhoStar) := by
  have hkey : ∀ (B X : Ω → ℝ), IsBernoulli P p B → IndepFun B X P → X ∈ Linf P →
      IsPTailOf P p (bottomMix B (essInfRV P X) X) X := by
    intro B X hB hind hX
    obtain ⟨hBm, hB01, hBp⟩ := hB
    obtain ⟨hXm, C, hC⟩ := hX
    exact isPTailOf_bottomMix hp0 hp1 hBm hB01 hBp hXm hind hC (le_refl _)
  have hkeyc : ∀ (B X : Ω → ℝ) (c : ℝ), IsBernoulli P p B → IndepFun B X P → X ∈ Linf P →
      c ≤ essInfRV P X → IsPTailOf P p (bottomMix B c X) X := by
    intro B X c hB hind hX hc
    obtain ⟨hBm, hB01, hBp⟩ := hB
    obtain ⟨hXm, C, hC⟩ := hX
    exact isPTailOf_bottomMix hp0 hp1 hBm hB01 hBp hXm hind hC hc
  have hmem : ∀ (B : Ω → ℝ), (∀ ω, B ω = 0 ∨ B ω = 1) → Measurable B → ∀ (X : Ω → ℝ),
      X ∈ Linf P → bottomMix B (essInfRV P X) X ∈ Linf P := by
    intro B hB01 hBm X hX
    exact bottomMix_mem_Linf hBm hB01 hX
  have hreal : TailRealizable P p := by
    refine ⟨?_, ?_, ?_⟩
    · -- subadditivity
      intro X hX Y hY
      obtain ⟨hXm, C, hC⟩ := hX
      obtain ⟨hYm, D, hD⟩ := hY
      have hXmem : X ∈ Linf P := ⟨hXm, C, hC⟩
      have hYmem : Y ∈ Linf P := ⟨hYm, D, hD⟩
      obtain ⟨B, hB, hind⟩ := hrich X hXmem Y hYmem
      obtain ⟨hBm, hB01, hBp⟩ := hB
      refine ⟨bottomMix B (essInfRV P X) X, hmem B hB01 hBm X hXmem,
              bottomMix B (essInfRV P Y) Y, hmem B hB01 hBm Y hYmem,
              hkey B X ⟨hBm, hB01, hBp⟩ (indep_fst hind) hXmem,
              hkey B Y ⟨hBm, hB01, hBp⟩ (indep_snd hind) hYmem, ?_⟩
      have hsum : (fun ω => X ω + Y ω) ∈ Linf P := Linf_add hXmem hYmem
      have hpt : (fun ω => bottomMix B (essInfRV P X) X ω + bottomMix B (essInfRV P Y) Y ω)
          = bottomMix B (essInfRV P X + essInfRV P Y) (fun ω => X ω + Y ω) :=
        bottomMix_add B _ _ X Y
      rw [hpt]
      exact hkeyc B (fun ω => X ω + Y ω) _ ⟨hBm, hB01, hBp⟩ (indep_sum hind) hsum
        (essInfRV_add_le hXm hYm hC hD)
    · -- convexity
      intro X hX Y hY lam hl0 hl1
      obtain ⟨hXm, C, hC⟩ := hX
      obtain ⟨hYm, D, hD⟩ := hY
      have hXmem : X ∈ Linf P := ⟨hXm, C, hC⟩
      have hYmem : Y ∈ Linf P := ⟨hYm, D, hD⟩
      obtain ⟨B, hB, hind⟩ := hrich X hXmem Y hYmem
      obtain ⟨hBm, hB01, hBp⟩ := hB
      refine ⟨bottomMix B (essInfRV P X) X, hmem B hB01 hBm X hXmem,
              bottomMix B (essInfRV P Y) Y, hmem B hB01 hBm Y hYmem,
              hkey B X ⟨hBm, hB01, hBp⟩ (indep_fst hind) hXmem,
              hkey B Y ⟨hBm, hB01, hBp⟩ (indep_snd hind) hYmem, ?_⟩
      have hcomb : (fun ω => lam * X ω + (1 - lam) * Y ω) ∈ Linf P :=
        Linf_convex hXmem hYmem lam hl0 hl1
      have hpt : (fun ω => lam * bottomMix B (essInfRV P X) X ω
            + (1 - lam) * bottomMix B (essInfRV P Y) Y ω)
          = bottomMix B (lam * essInfRV P X + (1 - lam) * essInfRV P Y)
              (fun ω => lam * X ω + (1 - lam) * Y ω) :=
        bottomMix_convex B _ _ lam X Y
      rw [hpt]
      exact hkeyc B (fun ω => lam * X ω + (1 - lam) * Y ω) _ ⟨hBm, hB01, hBp⟩
        (indep_convex lam hind) hcomb (essInfRV_convex_le hXm hYm hC hD hl0 hl1)
    · -- convex-order monotonicity: a *common* bottom level `c` is needed, since a `≺cx`-smaller
      -- risk may have a strictly larger essential infimum
      intro X hX Y hY hXY
      obtain ⟨B, c, hB, hind, hcX, hcY, hord⟩ := hcx X hX Y hY hXY
      obtain ⟨hBm, hB01, hBp⟩ := hB
      exact ⟨bottomMix B c X, bottomMix_mem_Linf hBm hB01 hX,
             bottomMix B c Y, bottomMix_mem_Linf hBm hB01 hY,
             hkeyc B X c ⟨hBm, hB01, hBp⟩ (indep_fst hind) hX hcX,
             hkeyc B Y c ⟨hBm, hB01, hBp⟩ (indep_snd hind) hY hcY, hord⟩
  exact theorem_1_ii_of_tailRealizable hpair hreal

/-! ## Convex-order preservation under a common bottom-mass mixture (new in this round) -/

set_option maxHeartbeats 1600000 in
/-- **A convex function of a bounded risk is integrable.**
`X ∈ Linf P` has essential range inside `[-C, C]` for some `C`; a convex `φ : ℝ → ℝ` is
continuous, hence bounded by some `K` on `[-C, C]`; so `φ ∘ X` is a.e. bounded, measurable,
hence integrable (on any finite measure). -/
theorem integrable_comp_of_Linf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {φ : ℝ → ℝ}
    (hφconv : ConvexOn ℝ Set.univ φ) (hXm : Measurable X) (hX : X ∈ Linf P) :
    Integrable (fun ω => φ (X ω)) P := by
  obtain ⟨-, C, hC⟩ := hX
  have hφcont : Continuous φ := by
    have h := hφconv.continuousOn (C := Set.univ) isOpen_univ
    exact continuousOn_univ.mp h
  -- K := max |φ| on [-C, C] via compactness
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ x ∈ Set.Icc (-C) C, |φ x| ≤ K := by
    have hcompact := isCompact_Icc (a := -C) (b := C)
    obtain ⟨K, hK⟩ := hcompact.exists_bound_of_continuousOn hφcont.continuousOn
    exact ⟨K, fun x hx => by
      have := hK x hx
      simpa [Real.norm_eq_abs] using this⟩
  have hCnn : (0 : ℝ) ≤ C := by
    by_contra hneg
    push_neg at hneg
    have hnull : ∀ᵐ ω ∂P, False := by
      filter_upwards [hC] with ω hω
      have h1 : (0 : ℝ) ≤ |X ω| := abs_nonneg _
      linarith
    have := (ae_iff.mp hnull)
    simp at this
  have hKnn : (0 : ℝ) ≤ K := by
    have hmem : (0 : ℝ) ∈ Set.Icc (-C) C := ⟨by linarith [neg_nonpos.mpr hCnn], hCnn⟩
    exact le_trans (abs_nonneg _) (hK 0 hmem) |>.trans_eq (by simp)
  refine Integrable.of_bound (hφcont.measurable.comp hXm).aestronglyMeasurable K ?_
  filter_upwards [hC] with ω hω
  have hXω : X ω ∈ Set.Icc (-C) C := by
    have := abs_le.mp hω
    exact ⟨this.1, this.2⟩
  exact hK (X ω) hXω

set_option maxHeartbeats 1600000 in
/-- **The integral split for a bottom-mass mixture under independence.** -/
theorem integral_bottomMix_split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p c : ℝ} {B01 X : Ω → ℝ} {φ : ℝ → ℝ}
    (hBm : Measurable B01) (hB01 : ∀ ω, B01 ω = 0 ∨ B01 ω = 1)
    (hBp : P.real {ω | B01 ω = 1} = p) (hind : IndepFun B01 X P)
    (hφ : Measurable φ) (hXm : Measurable X)
    (hint_mix : Integrable (fun ω => φ (bottomMix B01 c X ω)) P)
    (hintX : Integrable (fun ω => φ (X ω)) P) :
    ∫ ω, φ (bottomMix B01 c X ω) ∂P = p * φ c + (1 - p) * ∫ ω, φ (X ω) ∂P := by
  set S1 : Set Ω := {ω | B01 ω = 1} with hS1def
  have hS1m : MeasurableSet S1 := hBm (measurableSet_singleton 1)
  have hcompl : S1ᶜ = {ω | B01 ω = 0} := by
    ext ω
    simp only [hS1def, Set.mem_compl_iff, Set.mem_setOf_eq]
    constructor
    · intro hne
      rcases hB01 ω with h | h
      · exact h
      · exact absurd h hne
    · intro h0 h1
      rw [h0] at h1
      norm_num at h1
  have hmix1 : ∀ ω ∈ S1, bottomMix B01 c X ω = c := by
    intro ω hω
    simp only [hS1def, Set.mem_setOf_eq] at hω
    simp [bottomMix, hω]
  have hmix0 : ∀ ω ∈ S1ᶜ, bottomMix B01 c X ω = X ω := by
    intro ω hω
    rw [hcompl] at hω
    simp only [Set.mem_setOf_eq] at hω
    simp [bottomMix, hω]
  have hsplit : ∫ ω, φ (bottomMix B01 c X ω) ∂P
      = (∫ ω in S1, φ (bottomMix B01 c X ω) ∂P)
        + ∫ ω in S1ᶜ, φ (bottomMix B01 c X ω) ∂P := by
    rw [← MeasureTheory.integral_add_compl hS1m hint_mix]
  have hcell1 : ∫ ω in S1, φ (bottomMix B01 c X ω) ∂P = p * φ c := by
    rw [setIntegral_congr_fun hS1m (fun ω hω => by rw [hmix1 ω hω])]
    rw [setIntegral_const, hBp]
    simp [smul_eq_mul, mul_comm]
  have hcell0 : ∫ ω in S1ᶜ, φ (bottomMix B01 c X ω) ∂P
      = (1 - p) * ∫ ω, φ (X ω) ∂P := by
    rw [setIntegral_congr_fun hS1m.compl (fun ω hω => by rw [hmix0 ω hω])]
    have hcellX : ∫ ω in S1, φ (X ω) ∂P = p * ∫ ω, φ (X ω) ∂P := by
      have hS1eq : S1 = B01 ⁻¹' ({1} : Set ℝ) := by
        ext ω
        simp [hS1def]
      -- ∫ over S1 of φ∘X = ∫ (indicator S1) * (φ∘X); independence factorizes it:
      -- the indicator of S1 is (fun b => b) ∘ B01 composed... precisely it is g ∘ B01
      -- with g = Set.indicator {1} 1, and φ∘X = φ ∘ X; use the product-integral lemma.
      have hrew : (∫ ω in S1, φ (X ω) ∂P)
          = ∫ ω, (Set.indicator {1} (1 : ℝ → ℝ) (B01 ω)) * φ (X ω) ∂P := by
        rw [← integral_indicator hS1m]
        refine integral_congr_ae (ae_of_all P (fun ω => ?_))
        by_cases hω : ω ∈ S1
        · have hB : B01 ω = 1 := by
            have := hω
            simp only [hS1def, Set.mem_setOf_eq] at this
            exact this
          simp [Set.indicator, hω, hB]
        · have hB : B01 ω ≠ 1 := by
            intro h1
            apply hω
            simp only [hS1def, Set.mem_setOf_eq]
            exact h1
          simp [Set.indicator, hω, hB]
      rw [hrew]
      -- factorize: indicator∘B01 independent of φ∘X since B01 independent of X
      have hIndMeas : Measurable (Set.indicator ({1} : Set ℝ) (1 : ℝ → ℝ)) :=
        measurable_const.indicator (measurableSet_singleton 1)
      have hind_ind : IndepFun (fun ω => Set.indicator ({1} : Set ℝ) (1 : ℝ → ℝ) (B01 ω))
          (fun ω => φ (X ω)) P :=
        (hind.comp (φ := fun b : ℝ => Set.indicator ({1} : Set ℝ) (1 : ℝ → ℝ) b)
          (ψ := φ) hIndMeas hφ)
      have hsm1 : AEStronglyMeasurable
          (fun ω => Set.indicator ({1} : Set ℝ) (1 : ℝ → ℝ) (B01 ω)) P :=
        (hIndMeas.comp hBm).aestronglyMeasurable
      have hsm2 : AEStronglyMeasurable (fun ω => φ (X ω)) P :=
        (hφ.comp hXm).aestronglyMeasurable
      rw [hind_ind.integral_fun_mul_eq_mul_integral hsm1 hsm2]
      have hIntInd : ∫ ω, Set.indicator ({1} : Set ℝ) (1 : ℝ → ℝ) (B01 ω) ∂P = p := by
        have hform : (fun ω => Set.indicator ({1} : Set ℝ) (1 : ℝ → ℝ) (B01 ω))
            = S1.indicator 1 := by
          funext ω
          by_cases hω : ω ∈ S1
          · have hB : B01 ω = 1 := by
              have := hω
              simp only [hS1def, Set.mem_setOf_eq] at this
              exact this
            simp [Set.indicator, hω, hB]
          · have hB : B01 ω ≠ 1 := by
              intro h1
              apply hω
              simp only [hS1def, Set.mem_setOf_eq]
              exact h1
            simp [Set.indicator, hω, hB]
        rw [hform, integral_indicator hS1m]
        have h1fun : (∫ x in S1, (1 : Ω → ℝ) x ∂P) = ∫ _x in S1, (1 : ℝ) ∂P := rfl
        rw [h1fun, setIntegral_const, hBp]
        simp [smul_eq_mul]
      rw [hIntInd]
    have htotal : ∫ ω, φ (X ω) ∂P
        = (∫ ω in S1, φ (X ω) ∂P) + ∫ ω in S1ᶜ, φ (X ω) ∂P :=
      (MeasureTheory.integral_add_compl hS1m hintX).symm
    rw [hcellX] at htotal
    linarith
  rw [hsplit, hcell1, hcell0]

/-- **A common bottom-mass mixture preserves the convex order.**
For `B01 ~ Bern(p)` independent of the pair `(X, Y)`, any common level `c`, and
`X ≺cx Y` (in the expectation sense, for `X, Y ∈ Linf P`), both mixtures keep the order:
`bottomMix B01 c X ≺cx bottomMix B01 c Y`. -/
theorem bottomMix_cx_order {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p c : ℝ} {B01 X Y : Ω → ℝ}
    (hp1 : p < 1) (hBm : Measurable B01) (hB01 : ∀ ω, B01 ω = 0 ∨ B01 ω = 1)
    (hBp : P.real {ω | B01 ω = 1} = p)
    (hind : IndepFun B01 (fun ω => (X ω, Y ω)) P)
    (hXm : Measurable X) (hYm : Measurable Y)
    (hXmem : X ∈ Linf P) (hYmem : Y ∈ Linf P)
    (hcx : StochasticOrders.Convex.ConvexOrder P P X Y)
    (φ : ℝ → ℝ) (hφconv : ConvexOn ℝ Set.univ φ)
    (hintXmix : Integrable (fun ω => φ (bottomMix B01 c X ω)) P)
    (hintYmix : Integrable (fun ω => φ (bottomMix B01 c Y ω)) P) :
    ∫ ω, φ (bottomMix B01 c X ω) ∂P ≤ ∫ ω, φ (bottomMix B01 c Y ω) ∂P := by
  have hindX : IndepFun B01 X P :=
    hind.comp (φ := id) (ψ := Prod.fst) measurable_id measurable_fst
  have hindY : IndepFun B01 Y P :=
    hind.comp (φ := id) (ψ := Prod.snd) measurable_id measurable_snd
  have hφcont : Continuous φ :=
    continuousOn_univ.mp (hφconv.continuousOn (C := Set.univ) isOpen_univ)
  have hφm : Measurable φ := hφcont.measurable
  have hφintX : Integrable (fun ω => φ (X ω)) P := integrable_comp_of_Linf hφconv hXm hXmem
  have hφintY : Integrable (fun ω => φ (Y ω)) P := integrable_comp_of_Linf hφconv hYm hYmem
  have hle : ∫ ω, φ (X ω) ∂P ≤ ∫ ω, φ (Y ω) ∂P := hcx φ hφconv hφintX hφintY
  have hsplitX : ∫ ω, φ (bottomMix B01 c X ω) ∂P
      = p * φ c + (1 - p) * ∫ ω, φ (X ω) ∂P :=
    integral_bottomMix_split hBm hB01 hBp hindX hφm hXm hintXmix hφintX
  have hsplitY : ∫ ω, φ (bottomMix B01 c Y ω) ∂P
      = p * φ c + (1 - p) * ∫ ω, φ (Y ω) ∂P :=
    integral_bottomMix_split hBm hB01 hBp hindY hφm hYm hintYmix hφintY
  rw [hsplitX, hsplitY]
  have h1p : (0 : ℝ) ≤ 1 - p := by linarith
  linarith [mul_le_mul_of_nonneg_left hle h1p]

/-! ## Consolidated gated Theorem 1 (ii) (the new assembly of this round) -/

set_option maxHeartbeats 1600000 in
/-- **Theorem 1 (ii) under the independent-Bernoulli richness hypothesis.**
Given a `p`-tail pair `(rho, rhoStar)` and, for every bounded pair, a `Bern(p)` variable
independent of the pair, subadditivity, convexity and `≺cx`-monotonicity all pass from
`rho` to `rhoStar`. The three legs use the banked transfers fed by bottom-mass
representatives from a single Bernoulli variable per pair; the `≺cx` leg uses the common
bottom level `min (essInf X) (essInf Y)` and the preservation lemma `bottomMix_cx_order`. -/
theorem theorem_1_ii_gated {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho rhoStar : (Ω → ℝ) → ℝ) (hpair : IsPTailPair P p rho rhoStar)
    (hrich : ∀ X ∈ Linf P, ∀ Y ∈ Linf P, ∃ B01 : Ω → ℝ,
      IsBernoulli P p B01 ∧ IndepFun B01 (fun ω => (X ω, Y ω)) P) :
    (IsSubadditive P rho → IsSubadditive P rhoStar) ∧
    (IsConvexRM P rho → IsConvexRM P rhoStar) ∧
    (IsCxMonotone P rho → IsCxMonotone P rhoStar) := by
  -- key Eq. (14) facts in the two needed forms
  have hkey : ∀ (B X : Ω → ℝ) (c : ℝ), IsBernoulli P p B → IndepFun B X P → X ∈ Linf P →
      c ≤ essInfRV P X → IsPTailOf P p (bottomMix B c X) X := by
    intro B X c hB hind hX hc
    obtain ⟨hBm, hB01, hBp⟩ := hB
    obtain ⟨hXm, C, hC⟩ := hX
    exact isPTailOf_bottomMix hp0 hp1 hBm hB01 hBp hXm hind hC hc
  have hmem : ∀ (B : Ω → ℝ), (∀ ω, B ω = 0 ∨ B ω = 1) → Measurable B → ∀ (X : Ω → ℝ) (c : ℝ),
      X ∈ Linf P → bottomMix B c X ∈ Linf P := by
    intro B hB01 hBm X c hX
    exact bottomMix_mem_Linf hBm hB01 hX
  refine ⟨?_, ?_, ?_⟩
  · -- subadditivity
    intro hSub
    refine subadditive_transfer hpair hSub ?_
    intro X hX Y hY
    have hXsave : X ∈ Linf P := hX
    have hYsave : Y ∈ Linf P := hY
    obtain ⟨B, hBern, hind⟩ := hrich X hX Y hY
    obtain ⟨hBm, hB01, hBp⟩ := hBern
    have hBern' : IsBernoulli P p B := ⟨hBm, hB01, hBp⟩
    refine ⟨bottomMix B (essInfRV P X) X, hmem B hB01 hBm X _ hX,
      bottomMix B (essInfRV P Y) Y, hmem B hB01 hBm Y _ hY,
      hkey B X _ hBern' (indep_fst hind) hX (le_refl _),
      hkey B Y _ hBern' (indep_snd hind) hY (le_refl _), ?_⟩
    rw [bottomMix_add]
    obtain ⟨hXm, C, hC⟩ := hX
    obtain ⟨hYm, D, hD⟩ := hY
    exact hkey B (fun ω => X ω + Y ω) _ hBern' (indep_sum hind) (Linf_add hXsave hYsave)
      (essInfRV_add_le hXm hYm hC hD)
  · -- convexity
    intro hConv
    refine convex_transfer hpair hConv ?_
    intro X hX Y hY lam hl0 hl1
    have hXsave : X ∈ Linf P := hX
    have hYsave : Y ∈ Linf P := hY
    obtain ⟨B, hBern, hind⟩ := hrich X hX Y hY
    obtain ⟨hBm, hB01, hBp⟩ := hBern
    have hBern' : IsBernoulli P p B := ⟨hBm, hB01, hBp⟩
    refine ⟨bottomMix B (essInfRV P X) X, hmem B hB01 hBm X _ hX,
      bottomMix B (essInfRV P Y) Y, hmem B hB01 hBm Y _ hY,
      hkey B X _ hBern' (indep_fst hind) hX (le_refl _),
      hkey B Y _ hBern' (indep_snd hind) hY (le_refl _), ?_⟩
    rw [bottomMix_convex]
    obtain ⟨hXm, C, hC⟩ := hX
    obtain ⟨hYm, D, hD⟩ := hY
    exact hkey B (fun ω => lam * X ω + (1 - lam) * Y ω) _ hBern' (indep_convex lam hind)
      (Linf_convex hXsave hYsave lam hl0 hl1) (essInfRV_convex_le hXm hYm hC hD hl0 hl1)
  · -- ≺cx-monotonicity: common bottom level + preservation lemma
    intro hCx
    refine cxmonotone_transfer hpair hCx ?_
    intro X hX Y hY hXY
    have hXsave : X ∈ Linf P := hX
    have hYsave : Y ∈ Linf P := hY
    obtain ⟨B, hBern, hind⟩ := hrich X hX Y hY
    obtain ⟨hBm, hB01, hBp⟩ := hBern
    have hBern' : IsBernoulli P p B := ⟨hBm, hB01, hBp⟩
    obtain ⟨hXm, C, hC⟩ := hX
    obtain ⟨hYm, D, hD⟩ := hY
    set c : ℝ := min (essInfRV P X) (essInfRV P Y) with hcdef
    refine ⟨bottomMix B c X, hmem B hB01 hBm X c hXsave,
      bottomMix B c Y, hmem B hB01 hBm Y c hYsave,
      hkey B X c hBern' (indep_fst hind) hXsave (min_le_left _ _),
      hkey B Y c hBern' (indep_snd hind) hYsave (min_le_right _ _), ?_⟩
    obtain ⟨hintX, hintY, hord⟩ := hXY
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨hm, Cb, hb⟩ := hmem B hB01 hBm X c hXsave
      refine Integrable.of_bound hm.aestronglyMeasurable Cb ?_
      filter_upwards [hb] with ω hω
      rw [Real.norm_eq_abs]
      exact hω
    · obtain ⟨hm, Cb, hb⟩ := hmem B hB01 hBm Y c hYsave
      refine Integrable.of_bound hm.aestronglyMeasurable Cb ?_
      filter_upwards [hb] with ω hω
      rw [Real.norm_eq_abs]
      exact hω
    · intro φ hφconv hintXmix hintYmix
      exact bottomMix_cx_order hp1 hBm hB01 hBp hind hXm hYm hXsave hYsave hord φ hφconv
        hintXmix hintYmix

end TailRiskTheory.Generator


open MeasureTheory ProbabilityTheory
open TailRiskTheory.Generator
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

/-- **Theorem 1 (ii) under an independent-Bernoulli richness hypothesis.** -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho rhoStar : (Ω → ℝ) → ℝ) (hpair : IsPTailPair P p rho rhoStar)
    (hrich : ∀ X ∈ Linf P, ∀ Y ∈ Linf P, ∃ B01 : Ω → ℝ,
      IsBernoulli P p B01 ∧ IndepFun B01 (fun ω => (X ω, Y ω)) P) :
    (IsSubadditive P rho → IsSubadditive P rhoStar) ∧
    (IsConvexRM P rho → IsConvexRM P rhoStar) ∧
    (IsCxMonotone P rho → IsCxMonotone P rhoStar) :=
  @TailRiskTheory.Generator.theorem_1_ii_gated Ω _ P _ p hp0 hp1 rho rhoStar hpair hrich

#print axioms solution
