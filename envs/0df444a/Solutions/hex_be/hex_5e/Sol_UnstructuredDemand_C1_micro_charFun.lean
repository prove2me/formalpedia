-- Prove2me | solution 1 for UnstructuredDemand.C1.micro_charFun
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T15:53:58.884932+00:00
-- url     : https://prove2.me/submissions/392edc9f-6d27-4525-bfa0-345434bb72d9

import Mathlib
import Definitions.hex_6f.hex_22.Def_UnstructuredDemand_Asymptotics
import Definitions.hex_81.hex_8e.Def_UnstructuredDemand_Case1
import Definitions.hex_f2.hex_c2.Def_UnstructuredDemand_Asymptotics_v2
import Definitions.hex_bb.hex_7c.Def_UnstructuredDemand_Case1Lin

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.style.longLine false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.P2K
section PI
variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]
/-- Pull-out in integrated form. -/
lemma integral_mul_condExp (hm : m ≤ mΩ) {Z g : Ω → ℝ} (hZ : MemLp Z 2 μ) (hg : MemLp g 2 μ)
    (hgm : AEStronglyMeasurable[m] g μ) :
    ∫ w, Z w * g w ∂μ = ∫ w, (μ[Z | m]) w * g w ∂μ := by
  have hZg : Integrable (Z * g) μ := hZ.integrable_mul hg
  have h1 := condExp_mul_of_aestronglyMeasurable_right hgm hZg (hZ.integrable one_le_two)
  have h2 := integral_condExp (μ := μ) (f := Z * g) hm
  have h3 : ∫ w, (μ[Z * g | m]) w ∂μ = ∫ w, (μ[Z | m]) w * g w ∂μ :=
    integral_congr_ae h1
  rw [← h3, h2]; rfl
/-- The product identity `E[S T] = E[E[S|m] E[T|m]]`. -/
def PI (μ : Measure Ω) (m : MeasurableSpace Ω) (S T : Ω → ℝ) : Prop :=
  ∫ w, S w * T w ∂μ = ∫ w, (μ[S | m]) w * (μ[T | m]) w ∂μ
lemma centered_zero (hm : m ≤ mΩ) {S T : Ω → ℝ} (hS : MemLp S 2 μ) (hT : MemLp T 2 μ)
    (h : PI μ m S T) :
    ∫ w, (S w - (μ[S | m]) w) * (T w - (μ[T | m]) w) ∂μ = 0 := by
  have hSc : MemLp (μ[S | m]) 2 μ := hS.condExp one_le_two
  have hTc : MemLp (μ[T | m]) 2 μ := hT.condExp one_le_two
  have hSm : AEStronglyMeasurable[m] (μ[S | m]) μ :=
    stronglyMeasurable_condExp.aestronglyMeasurable
  have hTm : AEStronglyMeasurable[m] (μ[T | m]) μ :=
    stronglyMeasurable_condExp.aestronglyMeasurable
  have e1 := integral_mul_condExp hm hS hTc hTm
  have e2 : ∫ w, (μ[S | m]) w * T w ∂μ = ∫ w, (μ[S | m]) w * (μ[T | m]) w ∂μ := by
    have := integral_mul_condExp hm hT hSc hSm
    simpa [mul_comm] using this
  have i1 : Integrable (fun w => S w * T w) μ := hS.integrable_mul hT
  have i2 : Integrable (fun w => S w * (μ[T | m]) w) μ := hS.integrable_mul hTc
  have i3 : Integrable (fun w => (μ[S | m]) w * T w) μ := hSc.integrable_mul hT
  have i4 : Integrable (fun w => (μ[S | m]) w * (μ[T | m]) w) μ := hSc.integrable_mul hTc
  have hexp : (fun w => (S w - (μ[S | m]) w) * (T w - (μ[T | m]) w)) =
      fun w => S w * T w - S w * (μ[T | m]) w - (μ[S | m]) w * T w +
        (μ[S | m]) w * (μ[T | m]) w := by
    funext w; ring
  have k1 := integral_add ((i1.sub i2).sub i3) i4
  have k2 := integral_sub (i1.sub i2) i3
  have k3 := integral_sub i1 i2
  simp only [Pi.sub_apply] at k1 k2 k3
  rw [hexp, k1, k2, k3, e1, e2, h]
  ring
/-- `E[(S - E[S|m])^2] ≤ E[S^2]`. -/
lemma centered_sq_le (hm : m ≤ mΩ) {S : Ω → ℝ} (hS : MemLp S 2 μ) :
    ∫ w, (S w - (μ[S | m]) w) ^ 2 ∂μ ≤ ∫ w, S w ^ 2 ∂μ := by
  have hSc : MemLp (μ[S | m]) 2 μ := hS.condExp one_le_two
  have hSm : AEStronglyMeasurable[m] (μ[S | m]) μ :=
    stronglyMeasurable_condExp.aestronglyMeasurable
  have e1 := integral_mul_condExp hm hS hSc hSm
  have i1 : Integrable (fun w => S w * S w) μ := hS.integrable_mul hS
  have i2 : Integrable (fun w => S w * (μ[S | m]) w) μ := hS.integrable_mul hSc
  have i4 : Integrable (fun w => (μ[S | m]) w * (μ[S | m]) w) μ := hSc.integrable_mul hSc
  have hexp : (fun w => (S w - (μ[S | m]) w) ^ 2) =
      fun w => S w * S w - 2 * (S w * (μ[S | m]) w) + (μ[S | m]) w * (μ[S | m]) w := by
    funext w; ring
  have hsq : (fun w => S w ^ 2) = fun w => S w * S w := by funext w; ring
  have k1 := integral_add (i1.sub (i2.const_mul 2)) i4
  have k2 := integral_sub i1 (i2.const_mul 2)
  simp only [Pi.sub_apply] at k1 k2
  rw [hexp, hsq, k1, k2, integral_const_mul, e1]
  have : 0 ≤ ∫ w, (μ[S | m]) w * (μ[S | m]) w ∂μ :=
    integral_nonneg fun w => mul_self_nonneg _
  linarith
lemma PI_sum {α β : Type*} (F : Finset α) (G : Finset β) (c : α → ℝ) (d : β → ℝ)
    (S : α → Ω → ℝ) (T : β → Ω → ℝ) (hS : ∀ a, MemLp (S a) 2 μ) (hT : ∀ b, MemLp (T b) 2 μ)
    (h : ∀ a b, PI μ m (S a) (T b)) :
    PI μ m (fun w => ∑ a ∈ F, c a * S a w) (fun w => ∑ b ∈ G, d b * T b w) := by
  unfold PI at *
  have hcS : μ[(fun w => ∑ a ∈ F, c a * S a w) | m] =ᵐ[μ]
      fun w => ∑ a ∈ F, c a * (μ[S a | m]) w := by
    have h1 := condExp_finsetSum (μ := μ) (m := m) (s := F)
      (f := fun a => fun w => c a * S a w)
      (fun a _ => ((hS a).integrable one_le_two).const_mul (c a))
    refine (condExp_congr_ae ?_).trans (h1.trans ?_)
    · exact Eventually.of_forall fun w => by simp [Finset.sum_apply]
    · have h2 : ∀ a, μ[(fun w => c a * S a w) | m] =ᵐ[μ] fun w => c a * (μ[S a | m]) w :=
        fun a => by
          have := condExp_smul (μ := μ) (c a) (S a) m
          exact this
      have h3 : ∀ᵐ w ∂μ, ∀ a ∈ F, (μ[(fun w => c a * S a w) | m]) w = c a * (μ[S a | m]) w := by
        rw [Filter.eventually_all_finset]
        exact fun a _ => h2 a
      filter_upwards [h3] with w hw
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl hw
  have hdT : μ[(fun w => ∑ b ∈ G, d b * T b w) | m] =ᵐ[μ]
      fun w => ∑ b ∈ G, d b * (μ[T b | m]) w := by
    have h1 := condExp_finsetSum (μ := μ) (m := m) (s := G)
      (f := fun b => fun w => d b * T b w)
      (fun b _ => ((hT b).integrable one_le_two).const_mul (d b))
    refine (condExp_congr_ae ?_).trans (h1.trans ?_)
    · exact Eventually.of_forall fun w => by simp [Finset.sum_apply]
    · have h2 : ∀ b, μ[(fun w => d b * T b w) | m] =ᵐ[μ] fun w => d b * (μ[T b | m]) w :=
        fun b => by
          have := condExp_smul (μ := μ) (d b) (T b) m
          exact this
      have h3 : ∀ᵐ w ∂μ, ∀ b ∈ G, (μ[(fun w => d b * T b w) | m]) w = d b * (μ[T b | m]) w := by
        rw [Filter.eventually_all_finset]
        exact fun b _ => h2 b
      filter_upwards [h3] with w hw
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl hw
  have hcong : ∫ w, (μ[(fun w => ∑ a ∈ F, c a * S a w) | m]) w *
      (μ[(fun w => ∑ b ∈ G, d b * T b w) | m]) w ∂μ =
      ∫ w, ((fun w => ∑ a ∈ F, c a * (μ[S a | m]) w) * fun w => ∑ b ∈ G, d b * (μ[T b | m]) w) w ∂μ :=
    integral_congr_ae (hcS.mul hdT)
  rw [hcong]
  simp only []
  have hexp1 : (fun w => (∑ a ∈ F, c a * S a w) * ∑ b ∈ G, d b * T b w) =
      fun w => ∑ a ∈ F, ∑ b ∈ G, (c a * d b) * (S a w * T b w) := by
    funext w; rw [Finset.sum_mul_sum]; congr 1; funext a; congr 1; funext b; ring
  have hexp2 : ((fun w => ∑ a ∈ F, c a * (μ[S a | m]) w) * fun w => ∑ b ∈ G, d b * (μ[T b | m]) w) =
      fun w => ∑ a ∈ F, ∑ b ∈ G, (c a * d b) * ((μ[S a | m]) w * (μ[T b | m]) w) := by
    funext w; simp only [Pi.mul_apply]
    rw [Finset.sum_mul_sum]; congr 1; funext a; congr 1; funext b; ring
  rw [hexp1, hexp2]
  simp only []
  have L1 := integral_finsetSum (μ := μ) F
    (f := fun a w => ∑ b ∈ G, (c a * d b) * (S a w * T b w))
    (fun a _ => integrable_finsetSum _ fun b _ => ((hS a).integrable_mul (hT b)).const_mul _)
  have L2 := integral_finsetSum (μ := μ) F
    (f := fun a w => ∑ b ∈ G, (c a * d b) * ((μ[S a | m]) w * (μ[T b | m]) w))
    (fun a _ => integrable_finsetSum _ fun b _ =>
      (((hS a).condExp one_le_two).integrable_mul ((hT b).condExp one_le_two)).const_mul _)
  rw [L1, L2]
  refine Finset.sum_congr rfl fun a _ => ?_
  have M1 := integral_finsetSum (μ := μ) G
    (f := fun b w => (c a * d b) * (S a w * T b w))
    (fun b _ => ((hS a).integrable_mul (hT b)).const_mul _)
  have M2 := integral_finsetSum (μ := μ) G
    (f := fun b w => (c a * d b) * ((μ[S a | m]) w * (μ[T b | m]) w))
    (fun b _ => (((hS a).condExp one_le_two).integrable_mul ((hT b).condExp one_le_two)).const_mul _)
  rw [M1, M2]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, integral_const_mul, h a b]
end PI
end UnstructuredDemand.P2K
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.P2K
/-- Grid truncation: `⌊M y⌋ / M` on `[-M, M)`, zero outside. -/
noncomputable def grid (M : ℕ) (y : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico (-((M : ℤ) * M)) ((M : ℤ) * M),
    ((j : ℝ) / M) * (Set.Ico ((j : ℝ) / M) (((j : ℝ) + 1) / M)).indicator (fun _ => (1 : ℝ)) y
lemma mem_Ico_iff_floor {M : ℕ} (hM : 0 < M) (y : ℝ) (j : ℤ) :
    y ∈ Set.Ico ((j : ℝ) / M) (((j : ℝ) + 1) / M) ↔ ⌊(M : ℝ) * y⌋ = j := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [Int.floor_eq_iff, Set.mem_Ico, div_le_iff₀ hM', lt_div_iff₀ hM']
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
lemma grid_eq {M : ℕ} (hM : 0 < M) (y : ℝ) :
    grid M y = if -(M : ℝ) ≤ y ∧ y < M then (⌊(M : ℝ) * y⌋ : ℝ) / M else 0 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  unfold grid
  split_ifs with hy
  · have hmem : ⌊(M : ℝ) * y⌋ ∈ Finset.Ico (-((M : ℤ) * M)) ((M : ℤ) * M) := by
      rw [Finset.mem_Ico]
      constructor
      · rw [Int.le_floor]; push_cast; nlinarith [hy.1]
      · rw [Int.floor_lt]; push_cast; nlinarith [hy.2]
    rw [Finset.sum_eq_single_of_mem _ hmem]
    · rw [Set.indicator_of_mem ((mem_Ico_iff_floor hM y _).2 rfl)]; ring
    · intro j _ hj
      rw [Set.indicator_of_notMem]
      · ring
      · rw [mem_Ico_iff_floor hM]; exact fun h => hj h.symm
  · refine Finset.sum_eq_zero fun j hj => ?_
    rw [Set.indicator_of_notMem]
    · ring
    · rw [mem_Ico_iff_floor hM]
      intro h
      apply hy
      rw [Finset.mem_Ico] at hj
      have h1 := Int.floor_le ((M : ℝ) * y)
      have h2 := Int.lt_floor_add_one ((M : ℝ) * y)
      rw [h] at h1 h2
      have hj1 : (-((M : ℝ) * M)) ≤ (j : ℝ) := by exact_mod_cast hj.1
      have hj2 : (j : ℝ) + 1 ≤ (M : ℝ) * M := by exact_mod_cast hj.2
      constructor
      · nlinarith
      · nlinarith
lemma abs_grid_le {M : ℕ} (hM : 0 < M) (y : ℝ) : |grid M y| ≤ |y| + 1 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rw [grid_eq hM]
  split_ifs with hy
  · have h1 := Int.floor_le ((M : ℝ) * y)
    have h2 := Int.lt_floor_add_one ((M : ℝ) * y)
    rw [abs_div, abs_of_pos hM', div_le_iff₀ hM']
    have hy' : |y| * M = |(M : ℝ) * y| := by rw [abs_mul, abs_of_pos hM']; ring
    have a1 : -|(M : ℝ) * y| ≤ (M : ℝ) * y := neg_abs_le _
    have a2 : (M : ℝ) * y ≤ |(M : ℝ) * y| := le_abs_self _
    rw [abs_le]
    constructor <;> nlinarith
  · simp; positivity
lemma abs_sub_grid_le {M : ℕ} (hM : 0 < M) {q : ℝ} (hq : 1 ≤ q) (y : ℝ) :
    |y - grid M y| ≤ 1 / M + |y| ^ q / (M : ℝ) ^ (q - 1) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hpos : 0 ≤ |y| ^ q / (M : ℝ) ^ (q - 1) := by positivity
  rw [grid_eq hM]
  split_ifs with hy
  · have h1 := Int.floor_le ((M : ℝ) * y)
    have h2 := Int.lt_floor_add_one ((M : ℝ) * y)
    have : |y - (⌊(M : ℝ) * y⌋ : ℝ) / M| ≤ 1 / M := by
      rw [show y - (⌊(M : ℝ) * y⌋ : ℝ) / M = ((M : ℝ) * y - ⌊(M : ℝ) * y⌋) / M by
        field_simp]
      rw [abs_div, abs_of_pos hM']
      exact div_le_div_of_nonneg_right (by rw [abs_le]; constructor <;> linarith) hM'.le
    linarith
  · simp only [sub_zero]
    have hyM : (M : ℝ) ≤ |y| := by
      by_contra hc; push Not at hc
      exact hy ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
    have hy0 : 0 < |y| := lt_of_lt_of_le hM' hyM
    have : |y| ≤ |y| ^ q / (M : ℝ) ^ (q - 1) := by
      rw [le_div_iff₀ (by positivity)]
      have e : |y| ^ q = |y| * |y| ^ (q - 1) := by
        rw [← Real.rpow_one_add' hy0.le (by linarith)]; ring_nf
      rw [e]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM'.le hyM (by linarith)) hy0.le
    have : (0 : ℝ) ≤ 1 / M := by positivity
    linarith
lemma measurable_grid (M : ℕ) : Measurable (grid M) := by
  unfold grid
  refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
  exact measurable_const.indicator measurableSet_Ico
end UnstructuredDemand.P2K
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.P2K
lemma abs_grid_le_M {M : ℕ} (hM : 0 < M) (y : ℝ) : |grid M y| ≤ M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [grid_eq hM]
  split_ifs with hy
  · have h1 := Int.floor_le ((M : ℝ) * y)
    have h2 := Int.lt_floor_add_one ((M : ℝ) * y)
    have k1 : -((M : ℤ) * M) ≤ ⌊(M : ℝ) * y⌋ := Int.le_floor.2 (by push_cast; nlinarith [hy.1])
    have k1' : -((M : ℝ) * M) ≤ (⌊(M : ℝ) * y⌋ : ℝ) := by exact_mod_cast k1
    rw [abs_div, abs_of_pos hM', div_le_iff₀ hM', abs_le]
    constructor <;> nlinarith [hy.1, hy.2]
  · simp
variable {Ω E : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
/-- Pairwise conditional independence of `X i`, `X k` given `m`, for indicator events. -/
def PairCI (μ : Measure Ω) (m : MeasurableSpace Ω) (X : ℕ → Ω → E) : Prop :=
  ∀ i k, i ≠ k → ∀ B B' : Set E, MeasurableSet B → MeasurableSet B' →
    μ[({ω | X i ω ∈ B} ∩ {ω | X k ω ∈ B'}).indicator (fun _ => (1 : ℝ)) | m] =ᵐ[μ]
      μ[{ω | X i ω ∈ B}.indicator (fun _ => (1 : ℝ)) | m] *
        μ[{ω | X k ω ∈ B'}.indicator (fun _ => (1 : ℝ)) | m]
lemma memLp_ind {X : Ω → E} (hX : Measurable X) {B : Set E} (hB : MeasurableSet B) :
    MemLp ({ω | X ω ∈ B}.indicator (fun _ => (1 : ℝ))) 2 μ := by
  refine MemLp.of_bound ?_ 1 (Eventually.of_forall fun w => ?_)
  · exact (measurable_const.indicator (hX hB)).aestronglyMeasurable
  · by_cases h : w ∈ {ω | X ω ∈ B} <;> simp [Set.indicator_apply, h]
lemma PI_ind (hm : m ≤ mΩ) {X : ℕ → Ω → E} (hX : ∀ i, Measurable (X i)) (hci : PairCI μ m X)
    {i k : ℕ} (hik : i ≠ k) {B B' : Set E} (hB : MeasurableSet B) (hB' : MeasurableSet B') :
    PI μ m ({ω | X i ω ∈ B}.indicator (fun _ => (1 : ℝ)))
      ({ω | X k ω ∈ B'}.indicator (fun _ => (1 : ℝ))) := by
  unfold PI
  have e : (fun w => {ω | X i ω ∈ B}.indicator (fun _ => (1 : ℝ)) w *
      {ω | X k ω ∈ B'}.indicator (fun _ => (1 : ℝ)) w) =
      ({ω | X i ω ∈ B} ∩ {ω | X k ω ∈ B'}).indicator (fun _ => (1 : ℝ)) := by
    funext w
    by_cases h1 : w ∈ {ω | X i ω ∈ B} <;> by_cases h2 : w ∈ {ω | X k ω ∈ B'} <;>
      simp [Set.indicator_apply, h1, h2]
  rw [e, ← integral_condExp hm]
  exact integral_congr_ae (hci i k hik B B' hB hB')
/-- Sum of squares of pairwise orthogonal variables. -/
lemma integral_sq_sum (N : ℕ) (Z : ℕ → Ω → ℝ) (hZ : ∀ i, MemLp (Z i) 2 μ)
    (h0 : ∀ i k, i ≠ k → ∫ w, Z i w * Z k w ∂μ = 0) :
    ∫ w, (∑ i ∈ Finset.range N, Z i w) ^ 2 ∂μ = ∑ i ∈ Finset.range N, ∫ w, Z i w ^ 2 ∂μ := by
  have e : (fun w => (∑ i ∈ Finset.range N, Z i w) ^ 2) =
      fun w => ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N, Z i w * Z k w := by
    funext w; rw [sq, Finset.sum_mul_sum]
  rw [e]
  have L1 := integral_finsetSum (μ := μ) (Finset.range N)
    (f := fun i w => ∑ k ∈ Finset.range N, Z i w * Z k w)
    (fun i _ => integrable_finsetSum _ fun k _ => (hZ i).integrable_mul (hZ k))
  rw [L1]
  refine Finset.sum_congr rfl fun i hi => ?_
  have L2 := integral_finsetSum (μ := μ) (Finset.range N)
    (f := fun k w => Z i w * Z k w) (fun k _ => (hZ i).integrable_mul (hZ k))
  rw [L2, Finset.sum_eq_single_of_mem i hi (fun k _ hk => h0 i k (Ne.symm hk))]
  congr 1; funext w; ring
/-- Markov/Chebyshev in the form used below. -/
lemma meas_le_of_sq {f : Ω → ℝ} (hf : MemLp f 2 μ) {a : ℝ} (ha : 0 < a) :
    μ {w | a ≤ |f w|} ≤ ENNReal.ofReal ((∫ w, f w ^ 2 ∂μ) / a ^ 2) := by
  have hint : Integrable (fun w => f w ^ 2) μ := hf.integrable_sq
  have h := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Eventually.of_forall fun w => sq_nonneg (f w)) hint (a ^ 2)
  have hsub : {w | a ≤ |f w|} ⊆ {w | a ^ 2 ≤ f w ^ 2} := fun w hw => by
    simp only [Set.mem_setOf_eq] at *
    have := pow_le_pow_left₀ ha.le hw 2
    rwa [sq_abs] at this
  calc μ {w | a ≤ |f w|} ≤ μ {w | a ^ 2 ≤ f w ^ 2} := measure_mono hsub
    _ = ENNReal.ofReal (μ.real {w | a ^ 2 ≤ f w ^ 2}) := (ofReal_measureReal).symm
    _ ≤ ENNReal.ofReal ((∫ w, f w ^ 2 ∂μ) / a ^ 2) := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ (by positivity)]; linarith
lemma meas_le_of_abs {f : Ω → ℝ} (hf : Integrable f μ) {b : ℝ} (hb : 0 < b) :
    μ {w | b ≤ |f w|} ≤ ENNReal.ofReal ((∫ w, |f w| ∂μ) / b) := by
  have h := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Eventually.of_forall fun w => abs_nonneg (f w)) hf.abs b
  calc μ {w | b ≤ |f w|} = ENNReal.ofReal (μ.real {w | b ≤ |f w|}) := (ofReal_measureReal).symm
    _ ≤ ENNReal.ofReal ((∫ w, |f w| ∂μ) / b) := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ hb]; linarith
end UnstructuredDemand.P2K
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.P2K
variable {Ω E : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
lemma grid_comp_eq {M : ℕ} (h : E → ℝ) (X : Ω → E) :
    (fun w => grid M (h (X w))) = fun w => ∑ j ∈ Finset.Ico (-((M : ℤ) * M)) ((M : ℤ) * M),
      ((j : ℝ) / M) * {ω | X ω ∈ h ⁻¹' Set.Ico ((j : ℝ) / M) (((j : ℝ) + 1) / M)}.indicator
        (fun _ => (1 : ℝ)) w := by
  funext w
  unfold grid
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Set.indicator_apply, Set.mem_setOf_eq, Set.mem_preimage]
lemma memLp_grid {M : ℕ} (hM : 0 < M) {h : E → ℝ} (hh : Measurable h) {X : Ω → E}
    (hX : Measurable X) : MemLp (fun w => grid M (h (X w))) 2 μ := by
  refine MemLp.of_bound ((measurable_grid M).comp (hh.comp hX)).aestronglyMeasurable M
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs]; exact abs_grid_le_M hM _
lemma PI_grid (hm : m ≤ mΩ) {M : ℕ} {X : ℕ → Ω → E} (hX : ∀ i, Measurable (X i))
    (hci : PairCI μ m X) {h : E → ℝ} (hh : Measurable h) {i k : ℕ} (hik : i ≠ k) :
    PI μ m (fun w => grid M (h (X i w))) (fun w => grid M (h (X k w))) := by
  rw [grid_comp_eq h (X i), grid_comp_eq h (X k)]
  exact PI_sum _ _ _ _ _ _ (fun j => memLp_ind (hX i) (hh measurableSet_Ico))
    (fun j => memLp_ind (hX k) (hh measurableSet_Ico))
    (fun a b => PI_ind hm hX hci hik (hh measurableSet_Ico) (hh measurableSet_Ico))
/-- The basic deviation bound for conditionally centred sums. -/
theorem decomp_bound (hm : m ≤ mΩ) {X : ℕ → Ω → E} (hX : ∀ i, Measurable (X i))
    (hci : PairCI μ m X) {h : E → ℝ} (hh : Measurable h)
    (hint : ∀ i, Integrable (fun w => h (X i w)) μ)
    (φ : Ω → ℝ) (hφ : ∀ i, φ =ᵐ[μ] μ[fun w => h (X i w) | m])
    {M : ℕ} (hM : 0 < M) (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    μ {w | a + b ≤ |∑ i ∈ Finset.range N, (h (X i w) - φ w)|} ≤
      ENNReal.ofReal ((∑ i ∈ Finset.range N, ∫ w, (grid M (h (X i w))) ^ 2 ∂μ) / a ^ 2) +
      ENNReal.ofReal ((∑ i ∈ Finset.range N,
        2 * ∫ w, |h (X i w) - grid M (h (X i w))| ∂μ) / b) := by
  set s : ℕ → Ω → ℝ := fun i w => grid M (h (X i w)) with hs
  set r : ℕ → Ω → ℝ := fun i w => h (X i w) - s i w with hr
  set Z : ℕ → Ω → ℝ := fun i w => s i w - (μ[s i | m]) w with hZ
  set R : ℕ → Ω → ℝ := fun i w => r i w - (μ[r i | m]) w with hR
  have hsL : ∀ i, MemLp (s i) 2 μ := fun i => memLp_grid hM hh (hX i)
  have hsI : ∀ i, Integrable (s i) μ := fun i => (hsL i).integrable one_le_two
  have hrI : ∀ i, Integrable (r i) μ := fun i => (hint i).sub (hsI i)
  have hZL : ∀ i, MemLp (Z i) 2 μ := fun i => (hsL i).sub ((hsL i).condExp one_le_two)
  have hRI : ∀ i, Integrable (R i) μ := fun i => (hrI i).sub integrable_condExp
  have hdec : ∀ i, ∀ᵐ w ∂μ, h (X i w) - φ w = Z i w + R i w := by
    intro i
    have h1 : μ[fun w => h (X i w) | m] =ᵐ[μ] μ[s i | m] + μ[r i | m] := by
      have e : (fun w => h (X i w)) = s i + r i := by funext w; simp [hr]
      rw [e]; exact condExp_add (hsI i) (hrI i) m
    filter_upwards [hφ i, h1] with w hw1 hw2
    rw [hw1, hw2]; simp only [Pi.add_apply, hZ, hR, hr]; ring
  have hdecN : ∀ᵐ w ∂μ, ∀ i ∈ Finset.range N, h (X i w) - φ w = Z i w + R i w := by
    rw [Filter.eventually_all_finset]; exact fun i _ => hdec i
  have h0 : ∀ i k, i ≠ k → ∫ w, Z i w * Z k w ∂μ = 0 := fun i k hik =>
    centered_zero hm (hsL i) (hsL k) (PI_grid hm hX hci hh hik)
  have hsumZ : MemLp (fun w => ∑ i ∈ Finset.range N, Z i w) 2 μ := by
    have := memLp_finsetSum' (Finset.range N) (fun i _ => hZL i)
    convert this using 1; funext w; simp [Finset.sum_apply]
  have hsumR : Integrable (fun w => ∑ i ∈ Finset.range N, R i w) μ :=
    integrable_finsetSum _ fun i _ => hRI i
  have b1 : μ {w | a ≤ |∑ i ∈ Finset.range N, Z i w|} ≤
      ENNReal.ofReal ((∑ i ∈ Finset.range N, ∫ w, (s i w) ^ 2 ∂μ) / a ^ 2) := by
    refine (meas_le_of_sq hsumZ ha).trans (ENNReal.ofReal_le_ofReal ?_)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [integral_sq_sum N Z hZL h0]
    exact Finset.sum_le_sum fun i _ => centered_sq_le hm (hsL i)
  have b2 : μ {w | b ≤ |∑ i ∈ Finset.range N, R i w|} ≤
      ENNReal.ofReal ((∑ i ∈ Finset.range N, 2 * ∫ w, |r i w| ∂μ) / b) := by
    refine (meas_le_of_abs hsumR hb).trans (ENNReal.ofReal_le_ofReal ?_)
    refine div_le_div_of_nonneg_right ?_ hb.le
    calc ∫ w, |∑ i ∈ Finset.range N, R i w| ∂μ
        ≤ ∫ w, ∑ i ∈ Finset.range N, |R i w| ∂μ :=
          integral_mono (hsumR.abs) (integrable_finsetSum _ fun i _ => (hRI i).abs)
            fun w => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.range N, ∫ w, |R i w| ∂μ :=
          integral_finsetSum _ fun i _ => (hRI i).abs
      _ ≤ ∑ i ∈ Finset.range N, 2 * ∫ w, |r i w| ∂μ := by
          refine Finset.sum_le_sum fun i _ => ?_
          have c1 : ∫ w, |R i w| ∂μ ≤ ∫ w, |r i w| + |(μ[r i | m]) w| ∂μ :=
            integral_mono (hRI i).abs ((hrI i).abs.add integrable_condExp.abs)
              fun w => abs_sub _ _
          rw [integral_add (hrI i).abs integrable_condExp.abs] at c1
          have c2 := integral_abs_condExp_le (μ := μ) (m := m) (r i)
          linarith
  have hsub : {w | a + b ≤ |∑ i ∈ Finset.range N, (h (X i w) - φ w)|} ⊆
      {w | a ≤ |∑ i ∈ Finset.range N, Z i w|} ∪ {w | b ≤ |∑ i ∈ Finset.range N, R i w|} ∪
        {w | ¬ ∀ i ∈ Finset.range N, h (X i w) - φ w = Z i w + R i w} := by
    intro w hw
    by_cases hg : ∀ i ∈ Finset.range N, h (X i w) - φ w = Z i w + R i w
    · left
      simp only [Set.mem_setOf_eq] at hw
      rw [Finset.sum_congr rfl hg, Finset.sum_add_distrib] at hw
      by_contra hc
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hc
      have := abs_add_le (∑ i ∈ Finset.range N, Z i w) (∑ i ∈ Finset.range N, R i w)
      linarith
    · right; exact hg
  have hnull : μ {w | ¬ ∀ i ∈ Finset.range N, h (X i w) - φ w = Z i w + R i w} = 0 :=
    ae_iff.1 hdecN
  calc μ {w | a + b ≤ |∑ i ∈ Finset.range N, (h (X i w) - φ w)|}
      ≤ μ ({w | a ≤ |∑ i ∈ Finset.range N, Z i w|} ∪ {w | b ≤ |∑ i ∈ Finset.range N, R i w|} ∪
        {w | ¬ ∀ i ∈ Finset.range N, h (X i w) - φ w = Z i w + R i w}) := measure_mono hsub
    _ ≤ μ {w | a ≤ |∑ i ∈ Finset.range N, Z i w|} + μ {w | b ≤ |∑ i ∈ Finset.range N, R i w|} +
        0 := by
          refine (measure_union_le _ _).trans ?_
          rw [hnull]
          exact add_le_add (measure_union_le _ _) le_rfl
    _ ≤ _ := by rw [add_zero]; exact add_le_add b1 b2
end UnstructuredDemand.P2K
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.P2K
lemma sq_le_one_add_rpow {q : ℝ} (hq : 2 ≤ q) (y : ℝ) : y ^ 2 ≤ 1 + |y| ^ q := by
  rcases le_or_gt |y| 1 with h | h
  · have : y ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg y]
    have : 0 ≤ |y| ^ q := by positivity
    linarith
  · have h2 : |y| ^ (2 : ℝ) ≤ |y| ^ q := Real.rpow_le_rpow_of_exponent_le h.le hq
    rw [Real.rpow_two, sq_abs] at h2
    linarith
variable {Ω E : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
lemma int_sq_grid_le {M : ℕ} (hM : 0 < M) {Y : Ω → ℝ} (hY : Measurable Y) {q C : ℝ} (hq : 2 ≤ q)
    (hint : Integrable (fun w => |Y w| ^ q) μ) (hC : ∫ w, |Y w| ^ q ∂μ ≤ C) :
    ∫ w, (grid M (Y w)) ^ 2 ∂μ ≤ 2 * C + 4 := by
  have hb : ∀ w, (grid M (Y w)) ^ 2 ≤ 2 * (1 + |Y w| ^ q) + 2 := fun w => by
    have h1 := abs_grid_le hM (Y w)
    have h2 := sq_le_one_add_rpow hq (Y w)
    have h3 : (grid M (Y w)) ^ 2 ≤ (|Y w| + 1) ^ 2 := by
      rw [← sq_abs (grid M (Y w))]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h4 : (|Y w| + 1) ^ 2 ≤ 2 * (Y w) ^ 2 + 2 := by
      nlinarith [sq_abs (Y w), sq_nonneg (|Y w| - 1)]
    linarith
  have hgI : Integrable (fun w => (grid M (Y w)) ^ 2) μ := by
    refine Integrable.of_bound ((((measurable_grid M).comp hY).pow_const 2).aestronglyMeasurable)
      ((M : ℝ) ^ 2) (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_grid_le_M hM _) 2
  calc ∫ w, (grid M (Y w)) ^ 2 ∂μ ≤ ∫ w, (2 * (1 + |Y w| ^ q) + 2) ∂μ :=
        integral_mono hgI (((integrable_const 1).add hint).const_mul 2 |>.add (integrable_const 2)) hb
    _ = 2 * (1 + ∫ w, |Y w| ^ q ∂μ) + 2 := by
        rw [integral_add (f := fun w => 2 * (1 + |Y w| ^ q)) (g := fun _ => (2 : ℝ))
          (((integrable_const 1).add hint).const_mul 2) (integrable_const 2),
          integral_const_mul, integral_add (f := fun _ => (1 : ℝ)) (g := fun w => |Y w| ^ q)
          (integrable_const 1) hint]
        simp
    _ ≤ 2 * C + 4 := by linarith
lemma int_sq_grid_le_M {M : ℕ} (hM : 0 < M) {Y : Ω → ℝ} (hY : Measurable Y) :
    ∫ w, (grid M (Y w)) ^ 2 ∂μ ≤ (M : ℝ) ^ 2 := by
  have : ∫ w, (grid M (Y w)) ^ 2 ∂μ ≤ ∫ _w, (M : ℝ) ^ 2 ∂μ := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun w => sq_nonneg _)
      (integrable_const _) (Eventually.of_forall fun w => ?_)
    show grid M (Y w) ^ 2 ≤ (M : ℝ) ^ 2
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_grid_le_M hM _) 2
  simpa using this
lemma int_abs_sub_grid_le {M : ℕ} (hM : 0 < M) {Y : Ω → ℝ} (hY : Measurable Y) {q C : ℝ}
    (hq : 1 ≤ q) (hYi : Integrable Y μ)
    (hint : Integrable (fun w => |Y w| ^ q) μ) (hC : ∫ w, |Y w| ^ q ∂μ ≤ C) :
    ∫ w, |Y w - grid M (Y w)| ∂μ ≤ 1 / M + C / (M : ℝ) ^ (q - 1) := by
  have hgI : Integrable (fun w => grid M (Y w)) μ :=
    (memLp_grid (μ := μ) hM measurable_id hY).integrable one_le_two
  calc ∫ w, |Y w - grid M (Y w)| ∂μ ≤ ∫ w, (1 / M + |Y w| ^ q / (M : ℝ) ^ (q - 1)) ∂μ :=
        integral_mono (hYi.sub hgI).abs ((integrable_const _).add (hint.div_const _))
          fun w => abs_sub_grid_le hM hq (Y w)
    _ = 1 / M + (∫ w, |Y w| ^ q ∂μ) / (M : ℝ) ^ (q - 1) := by
        rw [integral_add (integrable_const _) (hint.div_const _)]
        simp only [integral_const, smul_eq_mul]
        rw [integral_div, probReal_univ, one_mul]
    _ ≤ 1 / M + C / (M : ℝ) ^ (q - 1) := by
        gcongr
/-- Two-parameter form of the deviation bound. -/
theorem dev_bound (hm : m ≤ mΩ) {X : ℕ → Ω → E} (hX : ∀ i, Measurable (X i))
    (hci : PairCI μ m X) {h : E → ℝ} (hh : Measurable h)
    (hint : ∀ i, Integrable (fun w => h (X i w)) μ)
    (φ : Ω → ℝ) (hφ : ∀ i, φ =ᵐ[μ] μ[fun w => h (X i w) | m])
    {M : ℕ} (hM : 0 < M) {B ρ : ℝ} (hB : ∀ i, ∫ w, (grid M (h (X i w))) ^ 2 ∂μ ≤ B)
    (hρ : ∀ i, ∫ w, |h (X i w) - grid M (h (X i w))| ∂μ ≤ ρ) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    μ {w | t ≤ |∑ i ∈ Finset.range N, (h (X i w) - φ w)|} ≤
      ENNReal.ofReal (4 * (N * B) / t ^ 2) + ENNReal.ofReal (4 * (N * ρ) / t) := by
  have h1 := decomp_bound hm hX hci hh hint φ hφ hM N (a := t / 2) (b := t / 2)
    (by positivity) (by positivity)
  rw [show t / 2 + t / 2 = t by ring] at h1
  refine h1.trans (add_le_add (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_))
  · have : ∑ i ∈ Finset.range N, ∫ w, (grid M (h (X i w))) ^ 2 ∂μ ≤ N * B := by
      calc _ ≤ ∑ _i ∈ Finset.range N, B := Finset.sum_le_sum fun i _ => hB i
        _ = N * B := by simp
    rw [div_pow, div_div_eq_mul_div]
    have h4 : (0 : ℝ) < t ^ 2 := by positivity
    rw [div_le_div_iff_of_pos_right h4]
    norm_num; linarith
  · have : ∑ i ∈ Finset.range N, 2 * ∫ w, |h (X i w) - grid M (h (X i w))| ∂μ ≤ 2 * (N * ρ) := by
      calc _ ≤ ∑ _i ∈ Finset.range N, 2 * ρ := Finset.sum_le_sum fun i _ => by linarith [hρ i]
        _ = 2 * (N * ρ) := by simp; ring
    rw [div_div_eq_mul_div]
    rw [div_le_div_iff_of_pos_right ht]
    linarith
end UnstructuredDemand.P2K
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.P2K
/-- Moment hypotheses for a conditionally centred array `h(X_i) - φ`. -/
structure CondArray {Ω E : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace E] (μ : Measure Ω) (X : ℕ → Ω → E) (h : E → ℝ)
    (φ : Ω → ℝ) (q C : ℝ) : Prop where
  hm : m ≤ mΩ
  hX : ∀ i, Measurable[mΩ] (X i)
  hci : PairCI μ m X
  hh : Measurable h
  hint : ∀ i, Integrable (fun w => h (X i w)) μ
  hφ : ∀ i, φ =ᵐ[μ] μ[fun w => h (X i w) | m]
  hq : 1 ≤ q
  hmom : ∀ i, Integrable (fun w => |h (X i w)| ^ q) μ
  hC : ∀ i, ∫ w, |h (X i w)| ^ q ∂μ ≤ C
variable {Ω E : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
lemma CondArray.C_nonneg {X : ℕ → Ω → E} {h : E → ℝ} {φ : Ω → ℝ} {q C : ℝ}
    (A : CondArray (m := m) μ X h φ q C) : 0 ≤ C :=
  (integral_nonneg fun w => by positivity).trans (A.hC 0)
/-- `√N`-tightness of a conditionally centred sum with `q ≥ 2` moments. -/
theorem CondArray.tight {X : ℕ → Ω → E} {h : E → ℝ} {φ : Ω → ℝ} {q C : ℝ}
    (A : CondArray (m := m) μ X h φ q C) (hq2 : 2 ≤ q) {η : ℝ} (hη : 0 < η) :
    ∃ K > 0, ∀ N : ℕ, 0 < N →
      μ {w | K * Real.sqrt N ≤ |∑ i ∈ Finset.range N, (h (X i w) - φ w)|} ≤ ENNReal.ofReal η := by
  have hC0 := A.C_nonneg
  set B := 2 * C + 4
  have hB : 0 < B := by positivity
  refine ⟨Real.sqrt (8 * B / η) + 1, by positivity, fun N hN => ?_⟩
  set K := Real.sqrt (8 * B / η) + 1
  have hK : 0 < K := by positivity
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN'
  set M : ℕ := ⌈8 * Real.sqrt N * (1 + C) / (K * η)⌉₊ + 1
  have hM : 0 < M := Nat.succ_pos _
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMbig : 8 * Real.sqrt N * (1 + C) / (K * η) ≤ M := by
    have := Nat.le_ceil (8 * Real.sqrt N * (1 + C) / (K * η))
    simp only [M]; push_cast; linarith
  set ρ := 1 / (M : ℝ) + C / (M : ℝ) ^ (q - 1)
  have hρ : ρ ≤ (1 + C) / M := by
    have hMq : (M : ℝ) ≤ (M : ℝ) ^ (q - 1) := by
      calc (M : ℝ) = (M : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (M : ℝ) ^ (q - 1) := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
    have : C / (M : ℝ) ^ (q - 1) ≤ C / M := div_le_div_of_nonneg_left hC0 hM' hMq
    simp only [ρ]; rw [add_div]; linarith
  have hd := dev_bound A.hm A.hX A.hci A.hh A.hint φ A.hφ hM (B := B) (ρ := ρ)
    (fun i => int_sq_grid_le (Y := fun w => h (X i w)) hM (A.hh.comp (A.hX i)) hq2 (A.hmom i) (A.hC i))
    (fun i => int_abs_sub_grid_le (Y := fun w => h (X i w)) hM (A.hh.comp (A.hX i)) A.hq (A.hint i) (A.hmom i) (A.hC i))
    N (t := K * Real.sqrt N) (by positivity)
  refine hd.trans ?_
  have hη2 : ENNReal.ofReal η = ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  rw [hη2]
  refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
  · have hsq : (K * Real.sqrt N) ^ 2 = K ^ 2 * N := by
      rw [mul_pow, Real.sq_sqrt hN'.le]
    rw [hsq, div_le_iff₀ (by positivity)]
    have hK2 : 8 * B / η ≤ K ^ 2 := by
      have h0 : Real.sqrt (8 * B / η) ^ 2 = 8 * B / η := Real.sq_sqrt (by positivity)
      nlinarith [Real.sqrt_nonneg (8 * B / η)]
    have : 8 * B ≤ K ^ 2 * η := by rwa [div_le_iff₀ hη] at hK2
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    have hρ0 : 0 ≤ ρ := by positivity
    have e : (N : ℝ) = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt hN'.le).symm
    have h1 : 4 * Real.sqrt N * ((1 + C) / M) ≤ η / 2 * K := by
      rw [div_le_iff₀ (by positivity)] at hMbig
      rw [mul_div_assoc', div_le_iff₀ hM']
      nlinarith
    calc 4 * (N * ρ) = Real.sqrt N * (4 * Real.sqrt N * ρ) := by linear_combination 4 * ρ * e
      _ ≤ Real.sqrt N * (4 * Real.sqrt N * ((1 + C) / M)) := by gcongr
      _ ≤ Real.sqrt N * (η / 2 * K) := by gcongr
      _ = η / 2 * (K * Real.sqrt N) := by ring
/-- Weak law of large numbers for a conditionally centred array with `q > 1` moments. -/
theorem CondArray.wlln {X : ℕ → Ω → E} {h : E → ℝ} {φ : Ω → ℝ} {q C : ℝ}
    (A : CondArray (m := m) μ X h φ q C) (hq1 : 1 < q) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      μ {w | ε * N ≤ |∑ i ∈ Finset.range N, (h (X i w) - φ w)|} ≤ ENNReal.ofReal η := by
  have hC0 := A.C_nonneg
  have ht : Tendsto (fun M : ℕ => (M : ℝ) ^ (q - 1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have ev1 := ht.eventually_ge_atTop (16 * C / (ε * η) + 1)
  have ev2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (16 / (ε * η) + 1)
  obtain ⟨M, hM⟩ := (ev1.and (ev2.and (eventually_gt_atTop 0))).exists
  obtain ⟨hMq, hMn, hM⟩ := hM
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set ρ := 1 / (M : ℝ) + C / (M : ℝ) ^ (q - 1)
  have hρ : 4 * ρ ≤ ε * η / 2 := by
    have hMq' : 0 < (M : ℝ) ^ (q - 1) := by positivity
    have a1 : 1 / (M : ℝ) ≤ ε * η / 16 := by
      rw [div_le_iff₀ hM']
      have : 16 / (ε * η) ≤ M := by linarith
      rw [div_le_iff₀ (by positivity)] at this; nlinarith
    have a2 : C / (M : ℝ) ^ (q - 1) ≤ ε * η / 16 := by
      rw [div_le_iff₀ hMq']
      have : 16 * C / (ε * η) ≤ (M : ℝ) ^ (q - 1) := by linarith
      rw [div_le_iff₀ (by positivity)] at this; nlinarith
    simp only [ρ]; linarith
  set B : ℝ := (M : ℝ) ^ 2
  obtain ⟨N0, hN0⟩ := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (8 * B / (ε ^ 2 * η) + 1) |>.exists_forall_of_atTop
  refine ⟨N0 + 1, fun N hN => ?_⟩
  have hNb := hN0 N (by omega)
  have hN' : (0 : ℝ) < N := by
    have : (0 : ℝ) ≤ 8 * B / (ε ^ 2 * η) := by positivity
    linarith
  have hd := dev_bound A.hm A.hX A.hci A.hh A.hint φ A.hφ hM (B := B) (ρ := ρ)
    (fun i => int_sq_grid_le_M (Y := fun w => h (X i w)) hM (A.hh.comp (A.hX i)))
    (fun i => int_abs_sub_grid_le (Y := fun w => h (X i w)) hM (A.hh.comp (A.hX i)) A.hq (A.hint i) (A.hmom i) (A.hC i))
    N (t := ε * N) (by positivity)
  refine hd.trans ?_
  have hη2 : ENNReal.ofReal η = ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  rw [hη2]
  refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
  · rw [div_le_iff₀ (by positivity)]
    have : 8 * B / (ε ^ 2 * η) ≤ N := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
end UnstructuredDemand.P2K
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.P2K
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
lemma memLp_abs_of_rpow' {μ : Measure Ω} (D : Ω → ℝ) {p : ℝ} (hp : 0 < p)
    (h : Integrable (fun w => Real.rpow |D w| p) μ) :
    MemLp (fun w => |D w|) (ENNReal.ofReal p) μ := by
  have hm : AEStronglyMeasurable (fun w => |D w|) μ := by
    have h1 := h.aestronglyMeasurable
    have hc : Continuous (fun t : ℝ => Real.rpow t p⁻¹) := by
      exact Real.continuous_rpow_const (inv_nonneg.2 hp.le)
    have := hc.comp_aestronglyMeasurable h1
    refine this.congr (Eventually.of_forall fun w => ?_)
    simp only [Function.comp_apply]
    exact Real.rpow_rpow_inv (abs_nonneg _) hp.ne'
  rw [← integrable_norm_rpow_iff hm (by simpa using hp) ENNReal.ofReal_ne_top]
  refine h.congr (Eventually.of_forall fun w => ?_)
  simp [ENNReal.toReal_ofReal hp.le, abs_abs]
end UnstructuredDemand.P2K
open Matrix
namespace UnstructuredDemand.P2
variable {m k : ℕ}
lemma dot_mulVec_symm (A : Mat m m) (hA : A.transpose = A) (x y : Vec m) :
    dotProduct x (A.mulVec y) = dotProduct y (A.mulVec x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, dotProduct_comm]
lemma dot_mulVec_transpose (B : Mat m k) (x : Vec m) (y : Vec k) :
    dotProduct x (B.mulVec y) = dotProduct (B.transpose.mulVec x) y := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
lemma quad_sub (A : Mat m m) (hA : A.transpose = A) (x y : Vec m) :
    quadForm A (x - y) = quadForm A x - 2 * dotProduct x (A.mulVec y) + quadForm A y := by
  unfold quadForm
  rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    dot_mulVec_symm A hA y x]
  ring
lemma inv_symm (A : Mat m m) (hA : A.transpose = A) : (A⁻¹).transpose = A⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, hA]
/-- `quadForm A (A⁻¹ z) = quadForm A⁻¹ z` and `x ⬝ A (A⁻¹ z) = x ⬝ z`. -/
lemma quad_inv (A : Mat m m) (hA : A.transpose = A) (hu : IsUnit A.det) (z : Vec m) :
    quadForm A (A⁻¹.mulVec z) = quadForm A⁻¹ z := by
  unfold quadForm
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec, dotProduct_comm]
lemma dot_inv (A : Mat m m) (hu : IsUnit A.det) (x z : Vec m) :
    dotProduct x (A.mulVec (A⁻¹.mulVec z)) = dotProduct x z := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
/-- The constrained minimization behind Proposition 2. -/
theorem min_variance_alg {dz dm dγ τ : ℕ} (V : Mat dz dz) (G : Mat dz dγ) (K : Vec dz)
    (gk : Vec dγ) (M : Fin τ → Mat dm dγ) (W : Fin τ → Mat dm dm)
    (hVs : V.transpose = V) (hVu : IsUnit V.det) (hVp : ∀ x, 0 ≤ quadForm V x)
    (hWs : ∀ t, (W t).transpose = W t) (hWu : ∀ t, IsUnit (W t).det)
    (hWp : ∀ t x, 0 ≤ quadForm (W t) x)
    (hHu : IsUnit (G.transpose * V⁻¹ * G + ∑ t, (M t).transpose * (W t)⁻¹ * M t).det)
    (c : Vec dz) (d : Fin τ → Vec dm)
    (hcd : gk - G.transpose.mulVec c - ∑ t, (M t).transpose.mulVec (d t) = 0) :
    quadForm (G.transpose * V⁻¹ * G + ∑ t, (M t).transpose * (W t)⁻¹ * M t)⁻¹
        (gk - (G.transpose * V⁻¹).mulVec K) - quadForm V⁻¹ K ≤
      quadForm V c - 2 * dotProduct c K + ∑ t, quadForm (W t) (d t) := by
  set H := G.transpose * V⁻¹ * G + ∑ t, (M t).transpose * (W t)⁻¹ * M t with hH
  set h := gk - (G.transpose * V⁻¹).mulVec K with hh
  set lv := H⁻¹.mulVec h with hl
  have hHl : H.mulVec lv = h := by
    rw [hl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hHu, Matrix.one_mulVec]
  set ct := c - V⁻¹.mulVec K with hct
  have h1 := hVp (ct - V⁻¹.mulVec (G.mulVec lv))
  have h2 := fun t => hWp t (d t - (W t)⁻¹.mulVec ((M t).mulVec lv))
  rw [quad_sub V hVs, quad_inv V hVs hVu, dot_inv V hVu] at h1
  have h2' : ∀ t, 0 ≤ quadForm (W t) (d t) - 2 * dotProduct (d t) ((M t).mulVec lv) +
      quadForm (W t)⁻¹ ((M t).mulVec lv) := fun t => by
    have := h2 t
    rwa [quad_sub (W t) (hWs t), quad_inv (W t) (hWs t) (hWu t), dot_inv (W t) (hWu t)] at this
  have hsum := Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) => h2' t
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  have hcon : G.transpose.mulVec ct + ∑ t, (M t).transpose.mulVec (d t) = h := by
    rw [sub_eq_zero] at hcd
    rw [hct, hh, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec, ← hcd]; abel
  have hquadH : quadForm V⁻¹ (G.mulVec lv) + ∑ t, quadForm (W t)⁻¹ ((M t).mulVec lv) =
      dotProduct lv (H.mulVec lv) := by
    rw [hH, Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum]
    unfold quadForm
    congr 1
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dot_mulVec_transpose G.transpose lv, Matrix.transpose_transpose]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dot_mulVec_transpose (M t).transpose lv, Matrix.transpose_transpose]
  have hlin : dotProduct ct (G.mulVec lv) + ∑ t, dotProduct (d t) ((M t).mulVec lv) =
      dotProduct h lv := by
    rw [← hcon, add_dotProduct, sum_dotProduct]
    congr 1
    · rw [dot_mulVec_transpose]
    · exact Finset.sum_congr rfl fun t _ => by rw [dot_mulVec_transpose]
  have hct' : quadForm V ct = quadForm V c - 2 * dotProduct c K + quadForm V⁻¹ K := by
    rw [hct, quad_sub V hVs, quad_inv V hVs hVu, dot_inv V hVu]
  have hfinal : quadForm H⁻¹ h = dotProduct h lv := rfl
  have hlh : dotProduct lv (H.mulVec lv) = dotProduct h lv := by
    rw [hHl, dotProduct_comm]
  have hs2 : ∑ t, 2 * dotProduct (d t) ((M t).mulVec lv) =
      2 * ∑ t, dotProduct (d t) ((M t).mulVec lv) := by rw [Finset.mul_sum]
  rw [hfinal]
  rw [hs2] at hsum
  linarith [hquadH, hlin, hct', hlh]
end UnstructuredDemand.P2
open MeasureTheory Filter
namespace UnstructuredDemand.P2
lemma ae_eq_of_setIntegral_eq_meas {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ) (f g : Ω → ℝ)
    (hf : Measurable[m] f) (hg : Measurable[m] g)
    (h : ∀ A, MeasurableSet[m] A → ∫ w in A, f w ∂μ = ∫ w in A, g w ∂μ) : f =ᵐ[μ] g := by
  have key : ∀ M : ℕ, (f ⁻¹' Set.Icc (-(M : ℝ)) M ∩ g ⁻¹' Set.Icc (-(M : ℝ)) M).indicator f =ᵐ[μ]
      (f ⁻¹' Set.Icc (-(M : ℝ)) M ∩ g ⁻¹' Set.Icc (-(M : ℝ)) M).indicator g := by
    intro M
    set B := f ⁻¹' Set.Icc (-(M : ℝ)) M ∩ g ⁻¹' Set.Icc (-(M : ℝ)) M with hB
    have hBm : MeasurableSet[m] B := MeasurableSet.inter (hf measurableSet_Icc) (hg measurableSet_Icc)
    have hfi : Measurable[m] (B.indicator f) := hf.indicator hBm
    have hgi : Measurable[m] (B.indicator g) := hg.indicator hBm
    have hfb : ∀ w, ‖B.indicator f w‖ ≤ M := fun w => by
      by_cases hw : w ∈ B
      · rw [Set.indicator_of_mem hw, Real.norm_eq_abs]; exact abs_le.2 hw.1
      · rw [Set.indicator_of_notMem hw, norm_zero]; positivity
    have hgb : ∀ w, ‖B.indicator g w‖ ≤ M := fun w => by
      by_cases hw : w ∈ B
      · rw [Set.indicator_of_mem hw, Real.norm_eq_abs]; exact abs_le.2 hw.2
      · rw [Set.indicator_of_notMem hw, norm_zero]; positivity
    have hfI : Integrable (B.indicator f) μ :=
      Integrable.of_bound (hfi.mono hm le_rfl).aestronglyMeasurable M (Eventually.of_forall hfb)
    have hgI : Integrable (B.indicator g) μ :=
      Integrable.of_bound (hgi.mono hm le_rfl).aestronglyMeasurable M (Eventually.of_forall hgb)
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hm (fun s _ _ => hfI.integrableOn)
      (fun s _ _ => hgI.integrableOn) (fun s hs _ => ?_) hfi.aestronglyMeasurable
      hgi.aestronglyMeasurable
    rw [setIntegral_indicator (hm _ hBm), setIntegral_indicator (hm _ hBm)]
    exact h _ (hs.inter hBm)
  filter_upwards [ae_all_iff.2 key] with w hw
  obtain ⟨M, hM⟩ := exists_nat_ge (max |f w| |g w|)
  have hmem : w ∈ f ⁻¹' Set.Icc (-(M : ℝ)) M ∩ g ⁻¹' Set.Icc (-(M : ℝ)) M :=
    ⟨abs_le.1 ((le_max_left _ _).trans hM), abs_le.1 ((le_max_right _ _).trans hM)⟩
  have := hw M
  rwa [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem] at this
lemma quadForm_smul_vec {k : ℕ} (A : Mat k k) (c : ℝ) (x : Vec k) :
    quadForm A (c • x) = c ^ 2 * quadForm A x := by
  unfold quadForm
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
lemma quadForm_smul_mat {k : ℕ} (A : Mat k k) (c : ℝ) (x : Vec k) :
    quadForm (c • A) x = c * quadForm A x := by
  unfold quadForm
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
/-- A positive bottom Rayleigh quotient gives positive definiteness. -/
lemma quad_pos_of_minEigenvalue {k : ℕ} (A : Mat k k) (ε : ℝ) (hε : 0 < ε)
    (h : ε ≤ minEigenvalue A) (x : Vec k) (hx : x ≠ 0) : 0 < quadForm A x := by
  have hbdd : BddBelow {r : ℝ | ∃ x : Vec k, ‖x‖ = 1 ∧ r = quadForm A x} := by
    by_contra hb
    have := Real.sInf_of_not_bddBelow hb
    unfold minEigenvalue at h
    rw [this] at h; linarith
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hmem : quadForm A (‖x‖⁻¹ • x) ∈ {r : ℝ | ∃ x : Vec k, ‖x‖ = 1 ∧ r = quadForm A x} :=
    ⟨‖x‖⁻¹ • x, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne'], rfl⟩
  have h1 := csInf_le hbdd hmem
  unfold minEigenvalue at h
  rw [quadForm_smul_vec] at h1
  have h2 : 0 < (‖x‖⁻¹) ^ 2 * quadForm A x := lt_of_lt_of_le hε (h.trans h1)
  have h3 : 0 < (‖x‖⁻¹) ^ 2 := by positivity
  exact pos_of_mul_pos_right h2 h3.le
lemma quad_nonneg_of_pos {k : ℕ} (A : Mat k k) (hpos : ∀ x : Vec k, x ≠ 0 → 0 < quadForm A x)
    (x : Vec k) : 0 ≤ quadForm A x := by
  by_cases hx : x = 0
  · simp [hx, quadForm]
  · exact (hpos x hx).le
lemma isUnit_of_quad_pos {k : ℕ} (A : Mat k k) (hpos : ∀ x : Vec k, x ≠ 0 → 0 < quadForm A x) :
    IsUnit A.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  by_contra hne
  have hz : x - y ≠ 0 := sub_ne_zero.2 hne
  have := hpos _ hz
  unfold quadForm at this
  rw [Matrix.mulVec_sub, hxy, sub_self, dotProduct_zero] at this
  exact lt_irrefl _ this
end UnstructuredDemand.P2
namespace UnstructuredDemand.P2
variable {Ω : Type*} [MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
lemma conditioning_le (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    (hA1 : Case1Assumption1 E μ) : E.conditioning ≤ ‹MeasurableSpace Ω› := by
  obtain ⟨-, -, -, -, -, -, -, hmkt, -, ⟨dχ, χ, hχ, hcond⟩, -⟩ := hA1
  rw [hcond]
  exact iSup_le fun t => (hχ.comp (hmkt.1 t)).comap_le
lemma microCov_symm (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA1 : Case1Assumption1 E μ) :
    ∀ᵐ w ∂μ, ∀ t, (E.microCov t w).transpose = E.microCov t w := by
  have hm := conditioning_le E μ hA1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hSm, -, -, -, hcov, -⟩ := hA1
  have h : ∀ t j k, (fun w => E.microCov t w j k) =ᵐ[μ] (fun w => E.microCov t w k j) := by
    intro t j k
    refine ae_eq_of_setIntegral_eq_meas (m := E.conditioning) μ hm _ _ (hSm t j k) (hSm t k j)
      fun A hA => ?_
    rw [← hcov t 0 A hA j k, ← hcov t 0 A hA k j]
    congr 1; funext w; ring
  have hall : ∀ᵐ w ∂μ, ∀ t j k, E.microCov t w j k = E.microCov t w k j :=
    ae_all_iff.2 fun t => ae_all_iff.2 fun j => ae_all_iff.2 fun k => h t j k
  filter_upwards [hall] with w hw t
  ext j k
  rw [Matrix.transpose_apply, hw t k j]
/-- Proposition 2, second part: the weights (31) minimize the class variance. -/
theorem variance_lower_bound (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA1 : Case1Assumption1 E μ) (c : Ω → Vec dz)
    (d : Ω → Fin τ → Vec dm) (hcd : Case1OrthogonalWeights E μ c d) :
    ∀ᵐ w ∂μ, case1Variance E μ w ≤ case1ClassVariance E μ c d w := by
  have hsym := microCov_symm E μ hA1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hVpd, ε, hε, hae, hr⟩ := hA1
  have hVs : (case1V E μ).transpose = case1V E μ := by
    have h := hVpd.1
    unfold Matrix.IsHermitian at h
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  filter_upwards [hsym, hae, hcd.2.2] with w hs ⟨hSe, hHe⟩ hortho
  have hWpos : ∀ t, ∀ x : Vec dm, x ≠ 0 → 0 < quadForm ((E.r t) • E.microCov t w) x := by
    intro t x hx
    rw [quadForm_smul_mat]
    exact mul_pos (hr t).1 (quad_pos_of_minEigenvalue _ ε hε (hSe t) x hx)
  have hHpos : ∀ x : Vec dγ, x ≠ 0 → 0 < quadForm (case1H E μ w) x :=
    fun x hx => quad_pos_of_minEigenvalue _ ε hε hHe x hx
  have key := min_variance_alg (case1V E μ) (case1G E μ) (case1K E μ) (case1KGradientMean E μ)
    (fun t => case1M E t w) (fun t => (E.r t) • E.microCov t w) hVs
    (isUnit_of_quad_pos _ hVpd.2) (quad_nonneg_of_pos _ hVpd.2)
    (fun t => by rw [Matrix.transpose_smul, hs t]) (fun t => isUnit_of_quad_pos _ (hWpos t))
    (fun t => quad_nonneg_of_pos _ (hWpos t)) (isUnit_of_quad_pos _ hHpos) (c w) (fun t => d w t)
    hortho
  unfold case1Variance case1ClassVariance
  simp only [quadForm_smul_mat] at key
  have e1 : case1h E μ = case1KGradientMean E μ -
      ((case1G E μ).transpose * (case1V E μ)⁻¹).mulVec (case1K E μ) := rfl
  rw [e1]
  unfold case1H
  linarith
end UnstructuredDemand.P2
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.P2K
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
lemma pairCI_of (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    (hA1 : Case1Assumption1 E μ) (t : Fin τ) :
    PairCI μ E.conditioning (fun i => E.microObs t i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hci, -⟩ := hA1
  intro i k hik B B' hB hB'
  classical
  have hne : ((t, i) : Fin τ × ℕ) ≠ (t, k) := by simp [hik]
  have h := hci.2 {(t, i), (t, k)} (fun p => if p = (t, i) then B else B') (by
    intro p _; by_cases hp : p = (t, i) <;> simp [hp, hB, hB'])
  have e1 : {ω | ∀ p ∈ ({(t, i), (t, k)} : Finset (Fin τ × ℕ)),
      E.microObs p.1 p.2 ω ∈ (if p = (t, i) then B else B')} =
      {ω | E.microObs t i ω ∈ B} ∩ {ω | E.microObs t k ω ∈ B'} := by
    ext ω; simp [hne.symm]
  rw [e1] at h
  simp only [Finset.prod_pair hne, if_pos rfl, if_neg hne.symm] at h
  exact h
/-- Unpacked micro-level facts used below. -/
structure MicroFacts (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω) where
  δ : ℝ
  C : ℝ
  hδ : 0 < δ
  hC : 0 < C
  hm : E.conditioning ≤ mΩ
  hX : ∀ t i, Measurable (E.microObs t i)
  hmomI : ∀ t i, Integrable (fun w => ‖E.microObs t i w‖ ^ (2 + δ)) μ
  hmomC : ∀ t i, ∫ w, ‖E.microObs t i w‖ ^ (2 + δ) ∂μ ≤ C
  hmodel : ∀ t, Measurable[E.conditioning] (E.microModel t E.γ0)
  hcov : ∀ t, ∀ j k : Fin dm, Measurable[E.conditioning] (fun w => E.microCov t w j k)
  hmean : ∀ (t : Fin τ) (i : ℕ) (A : Set Ω), MeasurableSet[E.conditioning] A →
    ∀ j : Fin dm, (∫ w in A, E.microObs t i w j ∂μ) = ∫ w in A, E.microModel t E.γ0 w j ∂μ
  hcovI : ∀ (t : Fin τ) (i : ℕ) (A : Set Ω), MeasurableSet[E.conditioning] A →
    ∀ j k : Fin dm,
      (∫ w in A, (E.microObs t i w j - E.microModel t E.γ0 w j) *
        (E.microObs t i w k - E.microModel t E.γ0 w k) ∂μ) =
      ∫ w in A, E.microCov t w j k ∂μ
  hmodelL2 : ∀ t (j : Fin dm), MemLp (fun w => E.microModel t E.γ0 w j) 2 μ
lemma microFacts (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA1 : Case1Assumption1 E μ) : Nonempty (MicroFacts E μ) := by
  have hm := P2.conditioning_le E μ hA1
  obtain ⟨-, -, -, -, hγΓ, -, -, -, -, -, hX, -, -, hmod, hcovm, hmean, ⟨N, -, hγN, hNΓ, -, -,
    ⟨D, hD⟩⟩, ⟨δ, C, hδ, hC, hmb⟩, hcovI, -⟩ := hA1
  have hmodm : ∀ t, Measurable[E.conditioning] (E.microModel t E.γ0) := fun t => hmod t _ hγΓ
  refine ⟨⟨δ, C, hδ, hC, hm, hX, fun t i => ?_, fun t i => ?_, hmodm, hcovm, hmean, hcovI,
    fun t j => ?_⟩⟩
  · have := (hmb.2 (t, i) Set.univ MeasurableSet.univ).1
    rw [integrableOn_univ] at this
    exact this
  · have := (hmb.2 (t, i) Set.univ MeasurableSet.univ).2
    simp only [Measure.restrict_univ, probReal_univ, mul_one] at this
    exact this
  · have hDL : MemLp (fun w => |D t w|) 2 μ := by
      have := memLp_abs_of_rpow' (μ := μ) (D t) (by norm_num) (hD t).1
      refine this.mono_exponent ?_
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    refine hDL.of_le (((measurable_pi_apply j).comp ((hmodm t).mono hm le_rfl)).aestronglyMeasurable)
      ?_
    filter_upwards [(hD t).2] with w hw
    have h1 := (hw.2.2 E.γ0 hγN).1
    have h2 := norm_le_pi_norm (E.microModel t E.γ0 w) j
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    rw [Real.norm_eq_abs] at h2
    exact h2.trans (h1.trans (le_abs_self _))
end UnstructuredDemand.P2K
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.P2K
lemma phi_ae {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {φ Y : Ω → ℝ} (hφ : Measurable[m] φ)
    (hY : Integrable Y μ) (h : ∀ A, MeasurableSet[m] A → ∫ w in A, Y w ∂μ = ∫ w in A, φ w ∂μ) :
    φ =ᵐ[μ] μ[Y | m] := by
  refine P2.ae_eq_of_setIntegral_eq_meas μ hm φ _ hφ stronglyMeasurable_condExp.measurable
    fun A hA => ?_
  rw [setIntegral_condExp hm hY hA, h A hA]
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
section
variable {E : Case1Experiment Ω dγ dz dm dMarket τ} {μ : Measure Ω} [IsProbabilityMeasure μ]
lemma MicroFacts.normL (F : MicroFacts E μ) (t : Fin τ) (i : ℕ) :
    MemLp (fun w => ‖E.microObs t i w‖) 2 μ := by
  have h := memLp_abs_of_rpow' (μ := μ) (fun w => ‖E.microObs t i w‖) (p := 2 + F.δ)
    (by linarith [F.hδ]) (by simpa [abs_norm] using F.hmomI t i)
  have h2 : MemLp (fun w => |‖E.microObs t i w‖|) 2 μ := by
    refine h.mono_exponent ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal (by linarith [F.hδ])
  simpa [abs_norm] using h2
lemma MicroFacts.coordL (F : MicroFacts E μ) (t : Fin τ) (i : ℕ) (j : Fin dm) :
    MemLp (fun w => E.microObs t i w j) 2 μ := by
  refine (F.normL t i).of_le ((measurable_pi_apply j).comp (F.hX t i)).aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_norm, ← Real.norm_eq_abs]
  exact norm_le_pi_norm (E.microObs t i w) j
lemma MicroFacts.coord_rpow_le (F : MicroFacts E μ) {q : ℝ} (hq : 0 ≤ q) (x : Vec dm) (j : Fin dm) :
    |x j| ^ q ≤ ‖x‖ ^ q := by
  refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq
  rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x j
theorem meanArray (hA1 : Case1Assumption1 E μ) (F : MicroFacts E μ) (t : Fin τ) (j : Fin dm) :
    CondArray (m := E.conditioning) μ (fun i => E.microObs t i) (fun x : Vec dm => x j)
      (fun w => E.microModel t E.γ0 w j) (2 + F.δ) F.C := by
  have hq : (0 : ℝ) ≤ 2 + F.δ := by linarith [F.hδ]
  have hmomj : ∀ i, Integrable (fun w => |E.microObs t i w j| ^ (2 + F.δ)) μ := fun i => by
    refine (F.hmomI t i).mono' ?_ (Eventually.of_forall fun w => ?_)
    · exact ((((measurable_pi_apply j).comp (F.hX t i)).abs).pow_const _).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact F.coord_rpow_le hq _ j
  refine ⟨F.hm, F.hX t, pairCI_of E μ hA1 t, measurable_pi_apply j,
    fun i => (F.coordL t i j).integrable one_le_two, fun i => ?_, by linarith [F.hδ], hmomj,
    fun i => ?_⟩
  · exact phi_ae F.hm ((measurable_pi_apply j).comp (F.hmodel t))
      ((F.coordL t i j).integrable one_le_two) fun A hA => F.hmean t i A hA j
  · refine (integral_mono (hmomj i) (F.hmomI t i) fun w => F.coord_rpow_le hq _ j).trans
      (F.hmomC t i)
theorem sqArray (hA1 : Case1Assumption1 E μ) (F : MicroFacts E μ) (t : Fin τ) (j k : Fin dm) :
    CondArray (m := E.conditioning) μ (fun i => E.microObs t i) (fun x : Vec dm => x j * x k)
      (fun w => E.microCov t w j k + E.microModel t E.γ0 w j * E.microModel t E.γ0 w k)
      (1 + F.δ / 2) F.C := by
  have hq : (0 : ℝ) ≤ 1 + F.δ / 2 := by linarith [F.hδ]
  have hbound : ∀ x : Vec dm, |x j * x k| ^ (1 + F.δ / 2) ≤ ‖x‖ ^ (2 + F.δ) := fun x => by
    have h1 : |x j * x k| ≤ ‖x‖ ^ (2 : ℝ) := by
      rw [abs_mul, Real.rpow_two, sq]
      have a := norm_le_pi_norm x j; have b := norm_le_pi_norm x k
      rw [Real.norm_eq_abs] at a b
      exact mul_le_mul a b (abs_nonneg _) (norm_nonneg _)
    calc |x j * x k| ^ (1 + F.δ / 2) ≤ (‖x‖ ^ (2 : ℝ)) ^ (1 + F.δ / 2) :=
          Real.rpow_le_rpow (abs_nonneg _) h1 hq
      _ = ‖x‖ ^ (2 + F.δ) := by
          rw [← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
  have hmomjk : ∀ i, Integrable (fun w => |E.microObs t i w j * E.microObs t i w k| ^ (1 + F.δ / 2))
      μ := fun i => by
    refine (F.hmomI t i).mono' ?_ (Eventually.of_forall fun w => ?_)
    · exact (((((measurable_pi_apply j).comp (F.hX t i)).mul
        ((measurable_pi_apply k).comp (F.hX t i))).abs).pow_const _).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hbound _
  have hYI : ∀ i, Integrable (fun w => E.microObs t i w j * E.microObs t i w k) μ := fun i =>
    (F.coordL t i j).integrable_mul (F.coordL t i k)
  refine ⟨F.hm, F.hX t, pairCI_of E μ hA1 t,
    (measurable_pi_apply j).mul (measurable_pi_apply k), hYI, fun i => ?_,
    by linarith [F.hδ], hmomjk, fun i => ?_⟩
  ·
    set Xj := fun w => E.microObs t i w j
    set Xk := fun w => E.microObs t i w k
    set mj := fun w => E.microModel t E.γ0 w j
    set mk := fun w => E.microModel t E.γ0 w k
    have hmj : Measurable[E.conditioning] mj := (measurable_pi_apply j).comp (F.hmodel t)
    have hmk : Measurable[E.conditioning] mk := (measurable_pi_apply k).comp (F.hmodel t)
    have LXj := F.coordL t i j
    have LXk := F.coordL t i k
    have Lmj := F.hmodelL2 t j
    have Lmk := F.hmodelL2 t k
    have hcj : mj =ᵐ[μ] μ[Xj | E.conditioning] :=
      phi_ae F.hm hmj (LXj.integrable one_le_two) fun A hA => F.hmean t i A hA j
    have hck : mk =ᵐ[μ] μ[Xk | E.conditioning] :=
      phi_ae F.hm hmk (LXk.integrable one_le_two) fun A hA => F.hmean t i A hA k
    have iP : Integrable (fun w => (Xj w - mj w) * (Xk w - mk w)) μ :=
      (LXj.sub Lmj).integrable_mul (LXk.sub Lmk)
    have hcov : (fun w => E.microCov t w j k) =ᵐ[μ]
        μ[fun w => (Xj w - mj w) * (Xk w - mk w) | E.conditioning] :=
      phi_ae F.hm (F.hcov t j k) iP fun A hA => F.hcovI t i A hA j k
    have e : (fun w => (Xj w - mj w) * (Xk w - mk w)) =
        (fun w => Xj w * Xk w) - (mj * Xk) - (mk * Xj) + (mj * mk) := by
      funext w; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring
    have i1 : Integrable (fun w => Xj w * Xk w) μ := LXj.integrable_mul LXk
    have i2 : Integrable (mj * Xk) μ := Lmj.integrable_mul LXk
    have i3 : Integrable (mk * Xj) μ := Lmk.integrable_mul LXj
    have i4 : Integrable (mj * mk) μ := Lmj.integrable_mul Lmk
    have c2 : μ[mj * Xk | E.conditioning] =ᵐ[μ] mj * μ[Xk | E.conditioning] :=
      condExp_mul_of_stronglyMeasurable_left hmj.stronglyMeasurable i2
        (LXk.integrable one_le_two)
    have c3 : μ[mk * Xj | E.conditioning] =ᵐ[μ] mk * μ[Xj | E.conditioning] :=
      condExp_mul_of_stronglyMeasurable_left hmk.stronglyMeasurable i3
        (LXj.integrable one_le_two)
    have c4 : μ[mj * mk | E.conditioning] = mj * mk :=
      condExp_of_stronglyMeasurable F.hm (hmj.mul hmk).stronglyMeasurable i4
    have hsplit : μ[fun w => (Xj w - mj w) * (Xk w - mk w) | E.conditioning] =ᵐ[μ]
        μ[fun w => Xj w * Xk w | E.conditioning] - μ[mj * Xk | E.conditioning] -
          μ[mk * Xj | E.conditioning] + μ[mj * mk | E.conditioning] := by
      rw [e]
      refine (condExp_add ((i1.sub i2).sub i3) i4 _).trans ?_
      refine EventuallyEq.add ?_ EventuallyEq.rfl
      refine (condExp_sub (i1.sub i2) i3 _).trans ?_
      exact EventuallyEq.sub (condExp_sub i1 i2 _) EventuallyEq.rfl
    filter_upwards [hcov, hsplit, c2, c3, hcj, hck] with w h1 h2 h3 h4 h5 h6
    rw [h2] at h1
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at h1 h3 h4
    rw [h3, h4, c4, ← h5, ← h6] at h1
    simp only [Pi.mul_apply] at h1
    show E.microCov t w j k + mj w * mk w = _
    linarith
  · exact (integral_mono (hmomjk i) (F.hmomI t i) fun w => hbound _).trans (F.hmomC t i)
end
end UnstructuredDemand.P2K
open MeasureTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.P2K
lemma tendsto_zero_of_ofReal {f : ℕ → ℝ≥0∞}
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, f n ≤ ENNReal.ofReal η) : Tendsto f atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  by_cases ht : δ = ⊤
  · exact Eventually.of_forall fun n => by rw [ht]; exact le_top
  · have hp : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' ht
    filter_upwards [h _ hp] with n hn
    rwa [ENNReal.ofReal_toReal ht] at hn
lemma ev_le_of_tendsto {f : ℕ → ℝ≥0∞} (h : Tendsto f atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, f n ≤ ENNReal.ofReal η :=
  (ENNReal.tendsto_nhds_zero.1 h) _ (by simpa using hη)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
/-- Convergence to zero in (outer) probability. -/
def TP (μ : Measure Ω) (Y : ℕ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {w | ε ≤ |Y n w|}) atTop (𝓝 0)
/-- Boundedness in (outer) probability. -/
def BP (μ : Measure Ω) (Y : ℕ → Ω → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, μ {w | K ≤ |Y n w|} ≤ ENNReal.ofReal η
lemma TP.congr {Y Z : ℕ → Ω → ℝ} (h : TP μ Y) (he : ∀ᶠ n in atTop, ∀ w, Y n w = Z n w) :
    TP μ Z := by
  intro ε hε
  refine (h ε hε).congr' ?_
  filter_upwards [he] with n hn
  simp only [hn]
lemma TP.congr_ae {Y Z : ℕ → Ω → ℝ} (h : TP μ Y) (he : ∀ n, Y n =ᵐ[μ] Z n) : TP μ Z := by
  intro ε hε
  refine (h ε hε).congr fun n => measure_congr (Filter.eventuallyEq_set.2 ?_)
  filter_upwards [he n] with w hw
  simp only [Set.mem_setOf_eq, hw]
lemma BP.congr {Y Z : ℕ → Ω → ℝ} (h : BP μ Y) (he : ∀ᶠ n in atTop, ∀ w, Y n w = Z n w) :
    BP μ Z := by
  intro η hη
  obtain ⟨K, hK, hev⟩ := h η hη
  refine ⟨K, hK, ?_⟩
  filter_upwards [hev, he] with n h1 h2
  simpa only [h2] using h1
lemma TP.add {Y Z : ℕ → Ω → ℝ} (hY : TP μ Y) (hZ : TP μ Z) : TP μ (fun n w => Y n w + Z n w) := by
  intro ε hε
  refine tendsto_zero_of_ofReal fun η hη => ?_
  filter_upwards [ev_le_of_tendsto (hY (ε / 2) (by positivity)) (half_pos hη),
    ev_le_of_tendsto (hZ (ε / 2) (by positivity)) (half_pos hη)] with n h1 h2
  have hsub : {w | ε ≤ |Y n w + Z n w|} ⊆ {w | ε / 2 ≤ |Y n w|} ∪ {w | ε / 2 ≤ |Z n w|} := by
    intro w hw
    simp only [Set.mem_setOf_eq, Set.mem_union] at *
    by_contra hc; push Not at hc
    have := abs_add_le (Y n w) (Z n w); linarith
  calc μ {w | ε ≤ |Y n w + Z n w|} ≤ μ {w | ε / 2 ≤ |Y n w|} + μ {w | ε / 2 ≤ |Z n w|} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
lemma TP.neg {Y : ℕ → Ω → ℝ} (hY : TP μ Y) : TP μ (fun n w => -Y n w) := by
  intro ε hε; simpa only [abs_neg] using hY ε hε
lemma TP.sub {Y Z : ℕ → Ω → ℝ} (hY : TP μ Y) (hZ : TP μ Z) : TP μ (fun n w => Y n w - Z n w) := by
  simpa only [sub_eq_add_neg] using hY.add hZ.neg
lemma TP.zero : TP μ (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) := by
  intro ε hε
  simp only [abs_zero]
  have : {w : Ω | ε ≤ 0} = ∅ := by ext w; simp [not_le.2 hε]
  simp [this]
lemma TP.of_le {Y Z : ℕ → Ω → ℝ} (hY : TP μ Y) (h : ∀ᶠ n in atTop, ∀ w, |Z n w| ≤ |Y n w|) :
    TP μ Z := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hY ε hε)
    (Eventually.of_forall fun n => bot_le) ?_
  filter_upwards [h] with n hn
  exact measure_mono fun w hw => le_trans hw (hn w)
lemma TP.sum {ι : Type*} (s : Finset ι) {Y : ι → ℕ → Ω → ℝ} (h : ∀ i ∈ s, TP μ (Y i)) :
    TP μ (fun n w => ∑ i ∈ s, Y i n w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (TP.zero (μ := μ))
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have := h1.add h2
    refine this.congr (Eventually.of_forall fun n w => ?_)
    rw [Finset.sum_insert ha]
lemma TP.bp {Y : ℕ → Ω → ℝ} (hY : TP μ Y) : BP μ Y := fun η hη =>
  ⟨1, one_pos, ev_le_of_tendsto (hY 1 one_pos) hη⟩
lemma BP.mul_TP {Y Z : ℕ → Ω → ℝ} (hY : BP μ Y) (hZ : TP μ Z) :
    TP μ (fun n w => Y n w * Z n w) := by
  intro ε hε
  refine tendsto_zero_of_ofReal fun η hη => ?_
  obtain ⟨K, hK, hev⟩ := hY (η / 2) (half_pos hη)
  filter_upwards [hev, ev_le_of_tendsto (hZ (ε / K) (by positivity)) (half_pos hη)] with n h1 h2
  have hsub : {w | ε ≤ |Y n w * Z n w|} ⊆ {w | K ≤ |Y n w|} ∪ {w | ε / K ≤ |Z n w|} := by
    intro w hw
    simp only [Set.mem_setOf_eq, Set.mem_union] at *
    by_contra hc; push Not at hc
    rw [abs_mul] at hw
    have h3 : |Y n w| * |Z n w| ≤ K * (ε / K) :=
      mul_le_mul hc.1.le hc.2.le (abs_nonneg _) hK.le
    rw [mul_div_cancel₀ _ hK.ne'] at h3
    have h4 : |Y n w| * |Z n w| < K * (ε / K) :=
      mul_lt_mul' hc.1.le hc.2 (abs_nonneg _) hK
    rw [mul_div_cancel₀ _ hK.ne'] at h4
    linarith
  calc μ {w | ε ≤ |Y n w * Z n w|} ≤ μ {w | K ≤ |Y n w|} + μ {w | ε / K ≤ |Z n w|} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
lemma TP.mul_BP {Y Z : ℕ → Ω → ℝ} (hY : TP μ Y) (hZ : BP μ Z) :
    TP μ (fun n w => Y n w * Z n w) := by
  simpa only [mul_comm] using hZ.mul_TP hY
lemma BP.add {Y Z : ℕ → Ω → ℝ} (hY : BP μ Y) (hZ : BP μ Z) : BP μ (fun n w => Y n w + Z n w) := by
  intro η hη
  obtain ⟨K1, hK1, h1⟩ := hY (η / 2) (half_pos hη)
  obtain ⟨K2, hK2, h2⟩ := hZ (η / 2) (half_pos hη)
  refine ⟨K1 + K2, by positivity, ?_⟩
  filter_upwards [h1, h2] with n h1 h2
  have hsub : {w | K1 + K2 ≤ |Y n w + Z n w|} ⊆ {w | K1 ≤ |Y n w|} ∪ {w | K2 ≤ |Z n w|} := by
    intro w hw
    simp only [Set.mem_setOf_eq, Set.mem_union] at *
    by_contra hc; push Not at hc
    have := abs_add_le (Y n w) (Z n w); linarith
  calc μ {w | K1 + K2 ≤ |Y n w + Z n w|} ≤ μ {w | K1 ≤ |Y n w|} + μ {w | K2 ≤ |Z n w|} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
lemma BP.mul {Y Z : ℕ → Ω → ℝ} (hY : BP μ Y) (hZ : BP μ Z) : BP μ (fun n w => Y n w * Z n w) := by
  intro η hη
  obtain ⟨K1, hK1, h1⟩ := hY (η / 2) (half_pos hη)
  obtain ⟨K2, hK2, h2⟩ := hZ (η / 2) (half_pos hη)
  refine ⟨K1 * K2, by positivity, ?_⟩
  filter_upwards [h1, h2] with n h1 h2
  have hsub : {w | K1 * K2 ≤ |Y n w * Z n w|} ⊆ {w | K1 ≤ |Y n w|} ∪ {w | K2 ≤ |Z n w|} := by
    intro w hw
    simp only [Set.mem_setOf_eq, Set.mem_union] at *
    by_contra hc; push Not at hc
    rw [abs_mul] at hw
    have := mul_lt_mul' hc.1.le hc.2 (abs_nonneg _) hK1
    linarith
  calc μ {w | K1 * K2 ≤ |Y n w * Z n w|} ≤ μ {w | K1 ≤ |Y n w|} + μ {w | K2 ≤ |Z n w|} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
/-- A deterministic sequence tending to zero. -/
lemma TP.det {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) : TP μ (fun n _ => a n) := by
  intro ε hε
  have : ∀ᶠ n in atTop, |a n| < ε := by
    have h0 : Tendsto (fun n => |a n|) atTop (𝓝 0) := by simpa using ha.abs
    exact h0.eventually (Iio_mem_nhds hε)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [this] with n hn
  have : {w : Ω | ε ≤ |a n|} = ∅ := by ext w; simp [not_le.2 hn]
  simp [this]
/-- A bounded deterministic sequence. -/
lemma BP.det {a : ℕ → ℝ} {C : ℝ} (ha : ∀ᶠ n in atTop, |a n| ≤ C) : BP μ (fun n _ => a n) := by
  intro η hη
  refine ⟨|C| + 1, by positivity, ?_⟩
  filter_upwards [ha] with n hn
  have : {w : Ω | |C| + 1 ≤ |a n|} = ∅ := by
    ext w; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    linarith [le_abs_self C]
  simp [this]
/-- A single a.e.-measurable random variable is bounded in probability. -/
lemma BP.single [IsFiniteMeasure μ] {Z : Ω → ℝ} (hZ : AEMeasurable Z μ) :
    BP μ (fun _ w => Z w) := by
  intro η hη
  set Z' := hZ.mk Z
  have hZ' : Measurable Z' := hZ.measurable_mk
  have hS : Tendsto (fun K : ℕ => μ {w | (K : ℝ) ≤ |Z' w|}) atTop (𝓝 0) := by
    have hanti : Antitone (fun K : ℕ => {w | (K : ℝ) ≤ |Z' w|}) := by
      intro a b hab w hw
      simp only [Set.mem_setOf_eq] at *
      exact le_trans (by exact_mod_cast hab) hw
    have h1 := tendsto_measure_iInter_atTop (μ := μ)
      (fun K => (measurableSet_le measurable_const hZ'.abs).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    have h2 : (⋂ K : ℕ, {w | (K : ℝ) ≤ |Z' w|}) = ∅ := by
      ext w
      simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall,
        not_le]
      obtain ⟨K, hK⟩ := exists_nat_gt |Z' w|
      exact ⟨K, hK⟩
    rwa [h2, measure_empty] at h1
  obtain ⟨K, hK⟩ := (ev_le_of_tendsto hS hη).exists_forall_of_atTop
  refine ⟨K + 1, by positivity, Eventually.of_forall fun n => ?_⟩
  calc μ {w | (K : ℝ) + 1 ≤ |Z w|} = μ {w | (K : ℝ) + 1 ≤ |Z' w|} := by
        refine measure_congr (Filter.eventuallyEq_set.2 ?_)
        filter_upwards [hZ.ae_eq_mk] with w hw
        simp only [Set.mem_setOf_eq, hw, Z']
    _ ≤ μ {w | ((K + 1 : ℕ) : ℝ) ≤ |Z' w|} := by
        refine measure_mono fun w hw => ?_
        simp only [Set.mem_setOf_eq, Nat.cast_add, Nat.cast_one] at *; exact hw
    _ ≤ ENNReal.ofReal η := hK (K + 1) (by omega)
/-- `TP` of the difference gives convergence in measure. -/
lemma tim_of_TP {X : ℕ → Ω → ℝ} {x : Ω → ℝ} (h : TP μ (fun n w => X n w - x w)) :
    TendstoInMeasure μ X atTop x := by
  intro ε hε
  by_cases ht : ε = ⊤
  · have : ∀ n, {w | ε ≤ edist (X n w) (x w)} = ∅ := fun n => by
      ext w; simp [ht, edist_ne_top]
    simp [this]
  · have hp : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' ht
    refine (h _ hp).congr fun n => ?_
    congr 1; ext w
    simp only [Set.mem_setOf_eq]
    rw [edist_dist, Real.dist_eq, ENNReal.le_ofReal_iff_toReal_le ht (abs_nonneg _)]
end UnstructuredDemand.P2K
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.P2K
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
variable {E : Case1Experiment Ω dγ dz dm dMarket τ} {μ : Measure Ω} [IsProbabilityMeasure μ]
lemma ratio_facts (hA1 : Case1Assumption1 E μ) (t : Fin τ) :
    0 < E.r t ∧ Tendsto (fun n : ℕ => (n : ℝ) / (E.microN t n : ℝ)) atTop (𝓝 (E.r t)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ε, -, -, hr⟩ := hA1
  exact hr t
lemma ev_ratio (hA1 : Case1Assumption1 E μ) (t : Fin τ) :
    ∀ᶠ n : ℕ in atTop, 0 < E.microN t n ∧ (n : ℝ) / (E.microN t n : ℝ) ≤ 2 * E.r t ∧
      E.r t / 2 ≤ (n : ℝ) / (E.microN t n : ℝ) := by
  obtain ⟨hr, ht⟩ := ratio_facts hA1 t
  have h1 := ht.eventually (Iio_mem_nhds (show E.r t < 2 * E.r t by linarith))
  have h2 := ht.eventually (Ioi_mem_nhds (show E.r t / 2 < E.r t by linarith))
  filter_upwards [h1, h2] with n h1 h2
  refine ⟨?_, h1.le, h2.le⟩
  by_contra h0
  push Not at h0
  have : E.microN t n = 0 := by omega
  rw [this] at h2; simp at h2; linarith
lemma microN_tendsto (hA1 : Case1Assumption1 E μ) (t : Fin τ) :
    Tendsto (fun n => E.microN t n) atTop atTop := by
  obtain ⟨hr, -⟩ := ratio_facts hA1 t
  rw [tendsto_atTop]
  intro b
  filter_upwards [ev_ratio hA1 t, eventually_ge_atTop (⌈2 * E.r t * b⌉₊ + 1)] with n hn hnb
  obtain ⟨hN, h1, -⟩ := hn
  have hN' : (0 : ℝ) < E.microN t n := by exact_mod_cast hN
  rw [div_le_iff₀ hN'] at h1
  have : (2 * E.r t * b : ℝ) < n := by
    have := Nat.le_ceil (2 * E.r t * b)
    have h3 : (⌈2 * E.r t * b⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hnb
    linarith
  have : (b : ℝ) ≤ E.microN t n := by nlinarith
  exact_mod_cast this
lemma microBar_apply (n : ℕ) (t : Fin τ) (w : Ω) (j : Fin dm) :
    microBar E n t w j = (E.microN t n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range (E.microN t n), E.microObs t i w j := by
  unfold microBar vecMean
  rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    Fin.sum_univ_eq_sum_range (fun i => E.microObs t i w j)]
lemma microBar_sub (n : ℕ) (t : Fin τ) (w : Ω) (j : Fin dm) (hN : 0 < E.microN t n)
    (c : ℝ) : microBar E n t w j - c = (E.microN t n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range (E.microN t n), (E.microObs t i w j - c) := by
  rw [microBar_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_sub]
  have : (E.microN t n : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
/-- `√n (m̄_t - m_t(γ0))` is bounded in probability, coordinatewise. -/
theorem micro_tight (hA1 : Case1Assumption1 E μ) (F : MicroFacts E μ) (t : Fin τ) (j : Fin dm) :
    BP μ (fun n w => Real.sqrt n * (microBar E n t w j - E.microModel t E.γ0 w j)) := by
  intro η hη
  obtain ⟨hr, -⟩ := ratio_facts hA1 t
  obtain ⟨K0, hK0, hK⟩ := (meanArray hA1 F t j).tight (by linarith [F.hδ]) hη
  refine ⟨K0 * Real.sqrt (2 * E.r t), by positivity, ?_⟩
  filter_upwards [ev_ratio hA1 t] with n hn
  obtain ⟨hN, h1, -⟩ := hn
  refine le_trans (measure_mono fun w hw => ?_) (hK _ hN)
  simp only [Set.mem_setOf_eq] at hw ⊢
  rw [microBar_sub n t w j hN] at hw
  set N : ℝ := (E.microN t n : ℝ) with hNdef
  set S := ∑ i ∈ Finset.range (E.microN t n), (E.microObs t i w j - E.microModel t E.γ0 w j)
  have hN' : 0 < N := by rw [hNdef]; exact_mod_cast hN
  have hnN : (n : ℝ) ≤ 2 * E.r t * N := by rwa [div_le_iff₀ hN'] at h1
  have hs : Real.sqrt n ≤ Real.sqrt (2 * E.r t) * Real.sqrt N := by
    rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt hnN
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN'
  have hNN : N = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt hN'.le).symm
  have hr2 : 0 < Real.sqrt (2 * E.r t) := Real.sqrt_pos.2 (by positivity)
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (inv_pos.2 hN')] at hw
  have h2 : K0 * Real.sqrt (2 * E.r t) ≤ Real.sqrt (2 * E.r t) * Real.sqrt N * (N⁻¹ * |S|) :=
    hw.trans (mul_le_mul_of_nonneg_right hs (by positivity))
  have h3 : Real.sqrt (2 * E.r t) * Real.sqrt N * (N⁻¹ * |S|) =
      Real.sqrt (2 * E.r t) * (|S| / Real.sqrt N) := by
    have : N⁻¹ = (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ := by rw [← mul_inv, ← hNN]
    rw [this, div_eq_mul_inv]; field_simp
  rw [h3, mul_comm (Real.sqrt (2 * E.r t))] at h2
  have h4 : K0 ≤ |S| / Real.sqrt N := le_of_mul_le_mul_right h2 hr2
  rwa [le_div_iff₀ hsN] at h4
omit [IsProbabilityMeasure μ] in
lemma vhat_apply (n : ℕ) (t : Fin τ) (w : Ω) (j k : Fin dm) :
    case1VHatMicro E n t w j k = ((n : ℝ) / (E.microN t n : ℝ)) *
      ((E.microN t n : ℝ)⁻¹ * ∑ i ∈ Finset.range (E.microN t n),
        E.microObs t i w j * E.microObs t i w k - microBar E n t w j * microBar E n t w k) := by
  unfold case1VHatMicro
  rw [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  congr 2
  unfold matrixMean outer
  rw [Matrix.smul_apply, smul_eq_mul]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun i => E.microObs t i w j * E.microObs t i w k)]
  have := Matrix.sum_apply j k (Finset.univ : Finset (Fin (E.microN t n)))
    (fun i => (Matrix.of fun a b => E.microObs t i w a * E.microObs t i w b : Mat dm dm))
  exact this
theorem micro_mean_tp (hA1 : Case1Assumption1 E μ) (F : MicroFacts E μ) (t : Fin τ) (j : Fin dm) :
    TP μ (fun n w => microBar E n t w j - E.microModel t E.γ0 w j) := by
  have h1 : TP μ (fun n (_ : Ω) => (Real.sqrt n)⁻¹) := by
    refine TP.det ?_
    exact (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have := h1.mul_BP (micro_tight hA1 F t j)
  refine this.congr (Filter.eventually_gt_atTop 0 |>.mono fun n hn w => ?_)
  have : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  field_simp
theorem micro_sq_tp (hA1 : Case1Assumption1 E μ) (F : MicroFacts E μ) (t : Fin τ) (j k : Fin dm) :
    TP μ (fun n w => (E.microN t n : ℝ)⁻¹ * ∑ i ∈ Finset.range (E.microN t n),
      (E.microObs t i w j * E.microObs t i w k -
        (E.microCov t w j k + E.microModel t E.γ0 w j * E.microModel t E.γ0 w k))) := by
  intro ε hε
  refine tendsto_zero_of_ofReal fun η hη => ?_
  obtain ⟨N0, hN0⟩ := (sqArray hA1 F t j k).wlln (by linarith [F.hδ]) hε hη
  filter_upwards [(microN_tendsto hA1 t).eventually_ge_atTop (N0 + 1)] with n hn
  have hn' : N0 + 1 ≤ E.microN t n := hn
  refine le_trans (measure_mono fun w hw => ?_) (hN0 (E.microN t n) (by omega))
  simp only [Set.mem_setOf_eq] at hw ⊢
  have hN' : (0 : ℝ) < E.microN t n := by exact_mod_cast (show 0 < E.microN t n by omega)
  rw [abs_mul, abs_of_pos (inv_pos.2 hN'), ← div_eq_inv_mul, le_div_iff₀ hN'] at hw
  linarith
theorem micro_cov_tp (hA1 : Case1Assumption1 E μ) (F : MicroFacts E μ) (t : Fin τ) (j k : Fin dm) :
    TP μ (fun n w => case1VHatMicro E n t w j k - E.r t * E.microCov t w j k) := by
  obtain ⟨hr, hlim⟩ := ratio_facts hA1 t
  have hbj := micro_mean_tp hA1 F t j
  have hbk := micro_mean_tp hA1 F t k
  have hmj : BP μ (fun _ w => E.microModel t E.γ0 w j) :=
    BP.single (((measurable_pi_apply j).comp ((F.hmodel t).mono F.hm le_rfl)).aemeasurable)
  have hmk : BP μ (fun _ w => E.microModel t E.γ0 w k) :=
    BP.single (((measurable_pi_apply k).comp ((F.hmodel t).mono F.hm le_rfl)).aemeasurable)
  have hS : BP μ (fun _ w => E.microCov t w j k) :=
    BP.single (((F.hcov t j k).mono F.hm le_rfl).aemeasurable)
  have hq : BP μ (fun n (_ : Ω) => (n : ℝ) / (E.microN t n : ℝ)) := by
    refine BP.det (C := 2 * E.r t) ?_
    filter_upwards [ev_ratio hA1 t] with n hn
    rw [abs_of_nonneg (by positivity)]; exact hn.2.1
  have hq0 : TP μ (fun n (_ : Ω) => (n : ℝ) / (E.microN t n : ℝ) - E.r t) := by
    refine TP.det ?_
    simpa using hlim.sub_const (E.r t)
  have hA := micro_sq_tp hA1 F t j k
  have T1 := hq.mul_TP hA
  have T2 := hq.mul_TP (((hbj.mul_BP (hbk.bp)).add (hmj.mul_TP hbk)).add (hmk.mul_TP hbj))
  have T3 := hq0.mul_BP hS
  have T := (T1.sub T2).add T3
  refine T.congr ?_
  filter_upwards [ev_ratio hA1 t] with n hn w
  obtain ⟨hN, -, -⟩ := hn
  have hN' : (E.microN t n : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [vhat_apply]
  have hsum : (E.microN t n : ℝ)⁻¹ * ∑ i ∈ Finset.range (E.microN t n),
      (E.microObs t i w j * E.microObs t i w k -
        (E.microCov t w j k + E.microModel t E.γ0 w j * E.microModel t E.γ0 w k)) =
      (E.microN t n : ℝ)⁻¹ * ∑ i ∈ Finset.range (E.microN t n),
        E.microObs t i w j * E.microObs t i w k -
        (E.microCov t w j k + E.microModel t E.γ0 w j * E.microModel t E.γ0 w k) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
    field_simp
  rw [hsum]
  ring
end UnstructuredDemand.P2K
set_option linter.unusedSectionVars false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.C1X
variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]
lemma cE_ofReal (hm : m ≤ mΩ) {f : Ω → ℝ} (hf : Integrable f μ) :
    μ[(fun w => (f w : ℂ)) | m] =ᵐ[μ] fun w => ((μ[f | m] w : ℝ) : ℂ) := by
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hf.ofReal ?_ ?_ ?_
  · intro s _ _
    exact (integrable_condExp (m := m) (f := f)).ofReal.integrableOn
  · intro s hs _
    rw [integral_complex_ofReal, integral_complex_ofReal, setIntegral_condExp hm hf hs]
  · exact (Complex.continuous_ofReal.comp_stronglyMeasurable
      (stronglyMeasurable_condExp (m := m) (μ := μ) (f := f))).aestronglyMeasurable
lemma cE_norm_le {F : Ω → ℂ} {c : ℝ} (hb : ∀ᵐ w ∂μ, ‖F w‖ ≤ c) :
    ∀ᵐ w ∂μ, ‖μ[F | m] w‖ ≤ c :=
  ae_bdd_norm_condExp_of_ae_bdd_norm hb
/-- Pull-out of an `m`-measurable complex factor. -/
lemma cE_mul_left {Φ F : Ω → ℂ} (hΦ : AEStronglyMeasurable[m] Φ μ)
    (hΦF : Integrable (fun w => Φ w * F w) μ) (hF : Integrable F μ) :
    μ[(fun w => Φ w * F w) | m] =ᵐ[μ] fun w => Φ w * μ[F | m] w :=
  condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hΦ hΦF hF
lemma integral_mul_cE (hm : m ≤ mΩ) {Φ F : Ω → ℂ} (hΦ : AEStronglyMeasurable[m] Φ μ)
    (hΦF : Integrable (fun w => Φ w * F w) μ) (hF : Integrable F μ) :
    ∫ w, Φ w * F w ∂μ = ∫ w, Φ w * μ[F | m] w ∂μ := by
  rw [← integral_condExp hm]
  exact integral_congr_ae (cE_mul_left hΦ hΦF hF)
/-- `|∏ a - ∏ b| ≤ c^{|s|} Σ |a - b|` for factors bounded by `c ≥ 1`. -/
lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ) {c : ℝ} (hc : 1 ≤ c)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ c) (hb : ∀ i ∈ s, ‖b i‖ ≤ c) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ c ^ s.card * ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert q s hq ih =>
    rw [Finset.prod_insert hq, Finset.prod_insert hq, Finset.sum_insert hq, Finset.card_insert_of_notMem hq]
    have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    have haq := ha q (Finset.mem_insert_self q s)
    have hbprod : ‖∏ i ∈ s, b i‖ ≤ c ^ s.card := by
      rw [norm_prod]
      calc ∏ i ∈ s, ‖b i‖ ≤ ∏ _i ∈ s, c :=
            Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i hi => hb i (Finset.mem_insert_of_mem hi))
        _ = c ^ s.card := by simp
    have e : a q * ∏ i ∈ s, a i - b q * ∏ i ∈ s, b i =
        a q * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a q - b q) * ∏ i ∈ s, b i := by ring
    have hc0 : 0 ≤ c := by linarith
    have hcs : 1 ≤ c ^ s.card := one_le_pow₀ hc
    have hS : 0 ≤ ∑ i ∈ s, ‖a i - b i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    rw [e]
    calc ‖a q * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a q - b q) * ∏ i ∈ s, b i‖
        ≤ ‖a q‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ + ‖a q - b q‖ * ‖∏ i ∈ s, b i‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ c * (c ^ s.card * ∑ i ∈ s, ‖a i - b i‖) + ‖a q - b q‖ * c ^ s.card := by
          gcongr
      _ ≤ c ^ (s.card + 1) * (‖a q - b q‖ + ∑ i ∈ s, ‖a i - b i‖) := by
          rw [pow_succ]
          have : ‖a q - b q‖ * c ^ s.card ≤ ‖a q - b q‖ * (c ^ s.card * c) := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            nlinarith
          nlinarith [norm_nonneg (a q - b q)]
end UnstructuredDemand.C1X
set_option linter.unusedSectionVars false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.C1X
variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]
variable {ι E : Type*} [MeasurableSpace E] {X : ι → Ω → E}
/-- complex indicator -/
noncomputable def cind (B : Set E) (x : E) : ℂ := B.indicator (fun _ => (1 : ℂ)) x
lemma cind_eq (B : Set E) (x : E) : cind B x = ((B.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ) := by
  unfold cind; by_cases h : x ∈ B <;> simp [h]
lemma measurable_cind {B : Set E} (hB : MeasurableSet B) : Measurable (cind B) :=
  measurable_const.indicator hB
lemma norm_cind_le (B : Set E) (x : E) : ‖cind B x‖ ≤ 1 := by
  unfold cind; by_cases h : x ∈ B <;> simp [h]
lemma int_of_bdd {F : Ω → ℂ} (hF : Measurable F) {c : ℝ} (hb : ∀ w, ‖F w‖ ≤ c) :
    Integrable F μ :=
  Integrable.of_bound hF.aestronglyMeasurable c (Eventually.of_forall hb)
lemma prod_ind (hm : m ≤ mΩ) (hci : ConditionallyIndependentGiven μ m X)
    (hX : ∀ i, Measurable (X i)) (s : Finset ι) (B : ι → Set E)
    (hB : ∀ i ∈ s, MeasurableSet (B i)) :
    μ[(fun w => ∏ i ∈ s, cind (B i) (X i w)) | m] =ᵐ[μ]
      fun w => ∏ i ∈ s, μ[(fun w => cind (B i) (X i w)) | m] w := by
  have e1 : (fun w => ∏ i ∈ s, cind (B i) (X i w)) =
      fun w => (({ω | ∀ i ∈ s, X i ω ∈ B i}.indicator (fun _ => (1 : ℝ)) w : ℝ) : ℂ) := by
    funext w
    by_cases h : ∀ i ∈ s, X i w ∈ B i
    · rw [Set.indicator_of_mem (show w ∈ {ω | ∀ i ∈ s, X i ω ∈ B i} from h)]
      simp only [Complex.ofReal_one]
      exact Finset.prod_eq_one fun i hi => by simp [cind, h i hi]
    · rw [Set.indicator_of_notMem (show w ∉ {ω | ∀ i ∈ s, X i ω ∈ B i} from h)]
      push Not at h
      obtain ⟨i, hi, hiB⟩ := h
      simp only [Complex.ofReal_zero]
      exact Finset.prod_eq_zero hi (by simp [cind, hiB])
  have hmeasS : MeasurableSet {ω | ∀ i ∈ s, X i ω ∈ B i} := by
    have : {ω | ∀ i ∈ s, X i ω ∈ B i} = ⋂ i ∈ s, X i ⁻¹' B i := by ext; simp
    rw [this]; exact Finset.measurableSet_biInter s fun i hi => hX i (hB i hi)
  have hint : ∀ (A : Set Ω), MeasurableSet A →
      Integrable (A.indicator (fun _ => (1 : ℝ))) μ := fun A hA =>
    (integrable_const (1 : ℝ)).indicator hA
  have hfac : ∀ i ∈ s, μ[(fun w => cind (B i) (X i w)) | m] =ᵐ[μ]
      fun w => ((μ[{ω | X i ω ∈ B i}.indicator (fun _ => (1 : ℝ)) | m] w : ℝ) : ℂ) := by
    intro i hi
    have : (fun w => cind (B i) (X i w)) =
        fun w => (({ω | X i ω ∈ B i}.indicator (fun _ => (1 : ℝ)) w : ℝ) : ℂ) := by
      funext w; rw [cind_eq]; by_cases h : X i w ∈ B i <;> simp [h]
    rw [this]
    exact cE_ofReal hm (hint _ (hX i (hB i hi)))
  have h2 := hci.2 s B hB
  rw [e1]
  filter_upwards [cE_ofReal (m := m) hm (hint _ hmeasS), h2,
    (eventually_all_finset s).2 hfac] with w hw1 hw2 hw3
  rw [hw1]
  simp only [Finset.prod_congr rfl hw3]
  rw [← Complex.ofReal_prod]
  congr 1
lemma cE_lin {κ : Type*} (K : Finset κ) (a : κ → ℂ) (G : κ → Ω → ℂ)
    (hG : ∀ k ∈ K, Integrable (G k) μ) :
    μ[(fun w => ∑ k ∈ K, a k * G k w) | m] =ᵐ[μ] fun w => ∑ k ∈ K, a k * μ[G k | m] w := by
  have e : (fun w => ∑ k ∈ K, a k * G k w) = ∑ k ∈ K, (a k • G k) := by
    funext w; simp [Finset.sum_apply, smul_eq_mul]
  rw [e]
  refine (condExp_finsetSum (fun k hk => (hG k hk).smul (a k)) m).trans ?_
  have h2 : ∀ k ∈ K, μ[a k • G k | m] =ᵐ[μ] a k • μ[G k | m] := fun k _ =>
    condExp_smul (a k) (G k) m
  filter_upwards [(eventually_all_finset K).2 h2] with w hw
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hw k hk]; rfl
lemma prod_simple (hm : m ≤ mΩ) (hci : ConditionallyIndependentGiven μ m X)
    (hX : ∀ i, Measurable (X i)) (s : Finset ι) {κ : Type*} (K : Finset κ) (a : ι → κ → ℂ)
    (B : ι → κ → Set E) (hB : ∀ i k, MeasurableSet (B i k)) :
    μ[(fun w => ∏ i ∈ s, ∑ k ∈ K, a i k * cind (B i k) (X i w)) | m] =ᵐ[μ]
      fun w => ∏ i ∈ s, μ[(fun w => ∑ k ∈ K, a i k * cind (B i k) (X i w)) | m] w := by
  classical
  let B' : (∀ a ∈ s, κ) → ι → Set E := fun p j => if h : j ∈ s then B j (p j h) else Set.univ
  have hB' : ∀ p j, MeasurableSet (B' p j) := fun p j => by
    simp only [B']; split_ifs; exacts [hB _ _, MeasurableSet.univ]
  have hatt : ∀ (p : ∀ a ∈ s, κ) (g : ι → Set E → ℂ),
      ∏ x ∈ s.attach, g x.1 (B x.1 (p x.1 x.2)) = ∏ j ∈ s, g j (B' p j) := by
    intro p g
    rw [← Finset.prod_attach s (fun j => g j (B' p j))]
    refine Finset.prod_congr rfl fun x _ => ?_
    simp only [B', dif_pos x.2]
  have hexp : ∀ w, ∏ i ∈ s, ∑ k ∈ K, a i k * cind (B i k) (X i w) =
      ∑ p ∈ s.pi (fun _ => K), (∏ x ∈ s.attach, a x.1 (p x.1 x.2)) *
        ∏ j ∈ s, cind (B' p j) (X j w) := by
    intro w
    rw [Finset.prod_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.prod_mul_distrib, hatt p (fun j B => cind B (X j w))]
  have hcm : ∀ (B0 : Set E) j, MeasurableSet B0 → Integrable (fun w => cind B0 (X j w)) μ :=
    fun B0 j hB0 => int_of_bdd ((measurable_cind hB0).comp (hX j)) (c := 1)
      (fun w => norm_cind_le _ _)
  have hintI : ∀ p, Integrable (fun w => ∏ j ∈ s, cind (B' p j) (X j w)) μ := fun p =>
    int_of_bdd (Finset.measurable_prod _ fun j _ => (measurable_cind (hB' p j)).comp (hX j))
      (c := 1) (fun w => by
        rw [norm_prod]
        exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun j _ => norm_cind_le _ _)
  have hL1 := cE_lin (m := m) (μ := μ) (s.pi fun _ => K)
    (fun p => ∏ x ∈ s.attach, a x.1 (p x.1 x.2)) (fun p w => ∏ j ∈ s, cind (B' p j) (X j w))
    (fun p _ => hintI p)
  have hL2 : ∀ p ∈ s.pi (fun _ => K), μ[(fun w => ∏ j ∈ s, cind (B' p j) (X j w)) | m] =ᵐ[μ]
      fun w => ∏ j ∈ s, μ[(fun w => cind (B' p j) (X j w)) | m] w := fun p _ =>
    prod_ind hm hci hX s (B' p) (fun j _ => hB' p j)
  have hR : ∀ i ∈ s, μ[(fun w => ∑ k ∈ K, a i k * cind (B i k) (X i w)) | m] =ᵐ[μ]
      fun w => ∑ k ∈ K, a i k * μ[(fun w => cind (B i k) (X i w)) | m] w := fun i _ =>
    cE_lin K (a i) (fun k w => cind (B i k) (X i w)) (fun k _ => hcm _ _ (hB i k))
  have eL : (fun w => ∏ i ∈ s, ∑ k ∈ K, a i k * cind (B i k) (X i w)) =
      fun w => ∑ p ∈ s.pi (fun _ => K), (∏ x ∈ s.attach, a x.1 (p x.1 x.2)) *
        ∏ j ∈ s, cind (B' p j) (X j w) := funext hexp
  rw [eL]
  filter_upwards [hL1, (eventually_all_finset _).2 hL2, (eventually_all_finset s).2 hR] with
    w h1 h2 h3
  rw [h1, Finset.prod_congr rfl h3, Finset.prod_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [h2 p hp, Finset.prod_mul_distrib]
  congr 1
  exact (hatt p (fun j B => μ[(fun w => cind B (X j w)) | m] w)).symm
/-- Grid approximation of a complex function bounded by one. -/
noncomputable def apx (M : ℕ) (f : E → ℂ) (x : E) : ℂ :=
  (((⌊(M : ℝ) * (f x).re⌋ : ℝ) / M : ℝ) : ℂ) + (((⌊(M : ℝ) * (f x).im⌋ : ℝ) / M : ℝ) : ℂ) * Complex.I
noncomputable def apxK (M : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M
noncomputable def apxB (M : ℕ) (f : E → ℂ) (k : ℤ × ℤ) : Set E :=
  {y | ⌊(M : ℝ) * (f y).re⌋ = k.1 ∧ ⌊(M : ℝ) * (f y).im⌋ = k.2}
noncomputable def apxA (M : ℕ) (k : ℤ × ℤ) : ℂ :=
  (((k.1 : ℝ) / M : ℝ) : ℂ) + (((k.2 : ℝ) / M : ℝ) : ℂ) * Complex.I
lemma floor_mem {M : ℕ} {y : ℝ} (hy : |y| ≤ 1) : ⌊(M : ℝ) * y⌋ ∈ Finset.Icc (-(M : ℤ)) M := by
  rw [Finset.mem_Icc, abs_le] at *
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  constructor
  · rw [Int.le_floor]; push_cast; nlinarith [hy.1]
  · have := Int.floor_le ((M : ℝ) * y)
    have h2 : ((⌊(M : ℝ) * y⌋ : ℤ) : ℝ) ≤ (M : ℝ) := by nlinarith [hy.2]
    exact_mod_cast h2
lemma apx_eq (M : ℕ) (f : E → ℂ) (hb : ∀ x, ‖f x‖ ≤ 1) (x : E) :
    apx M f x = ∑ k ∈ apxK M, apxA M k * cind (apxB M f k) x := by
  classical
  have hre : |(f x).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (hb x)
  have him : |(f x).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (hb x)
  set k0 : ℤ × ℤ := (⌊(M : ℝ) * (f x).re⌋, ⌊(M : ℝ) * (f x).im⌋)
  rw [Finset.sum_eq_single k0]
  · have : x ∈ apxB M f k0 := ⟨rfl, rfl⟩
    simp [cind, this, apxA, apx, k0]
  · intro k _ hk
    have : x ∉ apxB M f k := by
      rintro ⟨h1, h2⟩; exact hk (Prod.ext h1.symm h2.symm)
    simp [cind, this]
  · intro h; exact absurd (Finset.mem_product.2 ⟨floor_mem hre, floor_mem him⟩) h
lemma measurableSet_apxB {M : ℕ} {f : E → ℂ} (hf : Measurable f) (k : ℤ × ℤ) :
    MeasurableSet (apxB M f k) := by
  have h1 : Measurable fun y => ⌊(M : ℝ) * (f y).re⌋ :=
    (measurable_const.mul (Complex.measurable_re.comp hf)).floor
  have h2 : Measurable fun y => ⌊(M : ℝ) * (f y).im⌋ :=
    (measurable_const.mul (Complex.measurable_im.comp hf)).floor
  exact (h1 (measurableSet_singleton k.1)).inter (h2 (measurableSet_singleton k.2))
lemma floor_div_err {M : ℕ} (hM : 0 < M) (y : ℝ) : |y - (⌊(M : ℝ) * y⌋ : ℝ) / M| ≤ 1 / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 := Int.floor_le ((M : ℝ) * y)
  have h2 := Int.lt_floor_add_one ((M : ℝ) * y)
  have e : y - (⌊(M : ℝ) * y⌋ : ℝ) / M = ((M : ℝ) * y - ⌊(M : ℝ) * y⌋) / M := by
    field_simp
  rw [e, abs_div, abs_of_pos hM', div_le_div_iff_of_pos_right hM', abs_le]
  constructor <;> linarith
lemma apx_err {M : ℕ} (hM : 0 < M) (f : E → ℂ) (x : E) : ‖f x - apx M f x‖ ≤ 2 / M := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : (f x - apx M f x).re = (f x).re - (⌊(M : ℝ) * (f x).re⌋ : ℝ) / M := by
    simp [apx]
  have e2 : (f x - apx M f x).im = (f x).im - (⌊(M : ℝ) * (f x).im⌋ : ℝ) / M := by
    simp [apx]
  rw [e1, e2]
  have := floor_div_err hM (f x).re
  have := floor_div_err hM (f x).im
  rw [show (2 : ℝ) / M = 1 / M + 1 / M by ring]
  linarith
lemma apx_norm {M : ℕ} (hM : 0 < M) (f : E → ℂ) (hb : ∀ x, ‖f x‖ ≤ 1) (x : E) :
    ‖apx M f x‖ ≤ 3 := by
  have h1 := apx_err hM f x
  have h2 : (2 : ℝ) / M ≤ 2 := by
    rw [div_le_iff₀ (by exact_mod_cast hM)]
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  calc ‖apx M f x‖ = ‖f x - (f x - apx M f x)‖ := by ring_nf
    _ ≤ ‖f x‖ + ‖f x - apx M f x‖ := norm_sub_le _ _
    _ ≤ 3 := by linarith [hb x]
lemma measurable_apx {M : ℕ} {f : E → ℂ} (hf : Measurable f) : Measurable (apx M f) := by
  unfold apx
  refine Measurable.add ?_ (Measurable.mul ?_ measurable_const)
  · exact Complex.measurable_ofReal.comp
      (((measurable_from_top (f := (Int.cast : ℤ → ℝ))).comp
        (measurable_const.mul (Complex.measurable_re.comp hf)).floor).div_const _)
  · exact Complex.measurable_ofReal.comp
      (((measurable_from_top (f := (Int.cast : ℤ → ℝ))).comp
        (measurable_const.mul (Complex.measurable_im.comp hf)).floor).div_const _)
/-- **Product formula** for bounded measurable test functions of conditionally independent
variables. -/
theorem prod_formula (hm : m ≤ mΩ) (hci : ConditionallyIndependentGiven μ m X)
    (hX : ∀ i, Measurable (X i)) (s : Finset ι) (f : ι → E → ℂ) (hf : ∀ i, Measurable (f i))
    (hb : ∀ i x, ‖f i x‖ ≤ 1) :
    μ[(fun w => ∏ i ∈ s, f i (X i w)) | m] =ᵐ[μ]
      fun w => ∏ i ∈ s, μ[(fun w => f i (X i w)) | m] w := by
  classical
  have key : ∀ M : ℕ, ∀ᵐ w ∂μ, 0 < M → ‖μ[(fun w => ∏ i ∈ s, f i (X i w)) | m] w -
      ∏ i ∈ s, μ[(fun w => f i (X i w)) | m] w‖ ≤ 2 * (3 ^ s.card * (s.card * (2 / M))) := by
    intro M
    rcases Nat.eq_zero_or_pos M with hM0 | hM
    · exact Eventually.of_forall fun w h => absurd h (by omega)
    let g : ι → E → ℂ := fun i => apx M (f i)
    have hg : ∀ i, Measurable (g i) := fun i => measurable_apx (hf i)
    have hgb : ∀ i x, ‖g i x‖ ≤ 3 := fun i x => apx_norm hM (f i) (hb i) x
    have hfg : ∀ i x, ‖f i x - g i x‖ ≤ 2 / M := fun i x => apx_err hM (f i) x
    have hfi : ∀ i, Integrable (fun w => f i (X i w)) μ := fun i =>
      int_of_bdd ((hf i).comp (hX i)) (fun w => hb i _)
    have hgi : ∀ i, Integrable (fun w => g i (X i w)) μ := fun i =>
      int_of_bdd ((hg i).comp (hX i)) (fun w => hgb i _)
    have hpf : Integrable (fun w => ∏ i ∈ s, f i (X i w)) μ :=
      int_of_bdd (Finset.measurable_prod _ fun i _ => (hf i).comp (hX i)) (c := 1) fun w => by
        rw [norm_prod]; exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => hb i _
    have hpg : Integrable (fun w => ∏ i ∈ s, g i (X i w)) μ :=
      int_of_bdd (Finset.measurable_prod _ fun i _ => (hg i).comp (hX i)) (c := 3 ^ s.card)
        fun w => by
          rw [norm_prod]
          calc ∏ i ∈ s, ‖g i (X i w)‖ ≤ ∏ _i ∈ s, (3 : ℝ) :=
                Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => hgb i _
            _ = 3 ^ s.card := by simp
    have hS : μ[(fun w => ∏ i ∈ s, g i (X i w)) | m] =ᵐ[μ]
        fun w => ∏ i ∈ s, μ[(fun w => g i (X i w)) | m] w := by
      have e1 : (fun w => ∏ i ∈ s, g i (X i w)) =
          fun w => ∏ i ∈ s, ∑ k ∈ apxK M, apxA M k * cind (apxB M (f i) k) (X i w) := by
        funext w; exact Finset.prod_congr rfl fun i _ => apx_eq M (f i) (hb i) _
      have e2 : ∀ i, (fun w => g i (X i w)) =
          fun w => ∑ k ∈ apxK M, apxA M k * cind (apxB M (f i) k) (X i w) := fun i => by
        funext w; exact apx_eq M (f i) (hb i) _
      rw [e1]
      simp only [e2]
      exact prod_simple hm hci hX s (apxK M) (fun _ k => apxA M k) (fun i k => apxB M (f i) k)
        (fun i k => measurableSet_apxB (hf i) k)
    have hA1 : ∀ᵐ w ∂μ, ‖μ[(fun w => ∏ i ∈ s, f i (X i w)) | m] w -
        μ[(fun w => ∏ i ∈ s, g i (X i w)) | m] w‖ ≤ 3 ^ s.card * (s.card * (2 / M)) := by
      have hsub := condExp_sub hpf hpg m
      have hbd : ∀ᵐ w ∂μ, ‖((fun w => ∏ i ∈ s, f i (X i w)) - fun w => ∏ i ∈ s, g i (X i w)) w‖
          ≤ 3 ^ s.card * (s.card * (2 / M)) := Eventually.of_forall fun w => by
        simp only [Pi.sub_apply]
        refine (norm_prod_sub_prod_le s _ _ (by norm_num) (fun i _ => (hb i _).trans (by norm_num))
          (fun i _ => hgb i _)).trans ?_
        gcongr
        calc ∑ i ∈ s, ‖f i (X i w) - g i (X i w)‖ ≤ ∑ _i ∈ s, (2 / M : ℝ) :=
              Finset.sum_le_sum fun i _ => hfg i _
          _ = s.card * (2 / M) := by simp
      filter_upwards [hsub, cE_norm_le (m := m) hbd] with w h1 h2
      rw [← Pi.sub_apply, ← h1]; exact h2
    have hA2 : ∀ i ∈ s, ∀ᵐ w ∂μ, ‖μ[(fun w => f i (X i w)) | m] w‖ ≤ 3 ∧
        ‖μ[(fun w => g i (X i w)) | m] w‖ ≤ 3 ∧
        ‖μ[(fun w => g i (X i w)) | m] w - μ[(fun w => f i (X i w)) | m] w‖ ≤ 2 / M := by
      intro i _
      have hsub := condExp_sub (hgi i) (hfi i) m
      filter_upwards [cE_norm_le (m := m) (μ := μ) (F := fun w => f i (X i w)) (c := 3)
          (Eventually.of_forall fun w => (hb i _).trans (by norm_num)),
        cE_norm_le (m := m) (μ := μ) (F := fun w => g i (X i w)) (c := 3)
          (Eventually.of_forall fun w => hgb i _),
        hsub, cE_norm_le (m := m) (μ := μ)
          (F := (fun w => g i (X i w)) - fun w => f i (X i w)) (c := 2 / M)
          (Eventually.of_forall fun w => by
            simp only [Pi.sub_apply]; rw [norm_sub_rev]; exact hfg i _)] with w h1 h2 h3 h4
      refine ⟨h1, h2, ?_⟩
      rw [← Pi.sub_apply, ← h3]; exact h4
    filter_upwards [hA1, hS, (eventually_all_finset s).2 hA2] with w h1 h2 h3 _
    have h4 : ‖∏ i ∈ s, μ[(fun w => g i (X i w)) | m] w - ∏ i ∈ s, μ[(fun w => f i (X i w)) | m] w‖
        ≤ 3 ^ s.card * (s.card * (2 / M)) := by
      refine (norm_prod_sub_prod_le s _ _ (by norm_num) (fun i hi => (h3 i hi).2.1)
        (fun i hi => (h3 i hi).1)).trans ?_
      gcongr
      calc ∑ i ∈ s, ‖μ[(fun w => g i (X i w)) | m] w - μ[(fun w => f i (X i w)) | m] w‖
          ≤ ∑ _i ∈ s, (2 / M : ℝ) := Finset.sum_le_sum fun i hi => (h3 i hi).2.2
        _ = s.card * (2 / M) := by simp
    rw [h2] at h1
    calc _ = ‖(μ[(fun w => ∏ i ∈ s, f i (X i w)) | m] w - ∏ i ∈ s, μ[(fun w => g i (X i w)) | m] w)
          + (∏ i ∈ s, μ[(fun w => g i (X i w)) | m] w - ∏ i ∈ s, μ[(fun w => f i (X i w)) | m] w)‖ := by
            ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  rw [← ae_all_iff] at key
  filter_upwards [key] with w hw
  rw [← sub_eq_zero, ← norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg _)
  by_contra hpos
  push Not at hpos
  set D := ‖μ[(fun w => ∏ i ∈ s, f i (X i w)) | m] w - ∏ i ∈ s, μ[(fun w => f i (X i w)) | m] w‖
  set C : ℝ := 2 * (3 ^ s.card * (s.card * 2))
  obtain ⟨M, hM⟩ := exists_nat_gt (C / D)
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h] at hM; simp at hM
      exact absurd hM (not_lt.2 (div_nonneg (by positivity) hpos.le))
    · exact h
  have h1 := hw M hMpos
  have hM' : (0 : ℝ) < M := by exact_mod_cast hMpos
  have e : 2 * (3 ^ s.card * (s.card * (2 / (M : ℝ)))) = C / M := by simp only [C]; ring
  rw [e, le_div_iff₀ hM'] at h1
  rw [div_lt_iff₀ hpos] at hM
  linarith
end UnstructuredDemand.C1X
open Complex
namespace UnstructuredDemand.C1X
lemma exp_z_taylor (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ ‖z‖ ^ 3 := by
  have h := Complex.exp_bound hz (n := 3) (by norm_num)
  have e : ∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ) = 1 + z + z ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [e] at h
  refine h.trans ?_
  have : ((Nat.succ 3 : ℝ) * ((Nat.factorial 3 : ℝ) * 3)⁻¹) ≤ 1 := by
    simp [Nat.factorial]; norm_num
  calc ‖z‖ ^ 3 * ((Nat.succ 3 : ℝ) * ((Nat.factorial 3 : ℝ) * 3)⁻¹) ≤ ‖z‖ ^ 3 * 1 :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = ‖z‖ ^ 3 := mul_one _
lemma exp_I_taylor (x p : ℝ) (hp2 : 2 ≤ p) (hp3 : p ≤ 3) :
    ‖Complex.exp ((x : ℂ) * I) - (1 + (x : ℂ) * I - ((x ^ 2 / 2 : ℝ) : ℂ))‖ ≤ 4 * |x| ^ p := by
  have hnz : ‖(x : ℂ) * I‖ = |x| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  rcases le_or_gt |x| 1 with hx | hx
  · have h := exp_z_taylor ((x : ℂ) * I) (by rw [hnz]; exact hx)
    have e : (1 + (x : ℂ) * I + ((x : ℂ) * I) ^ 2 / 2) = (1 + (x : ℂ) * I - ((x ^ 2 / 2 : ℝ) : ℂ)) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [e, hnz] at h
    refine h.trans ?_
    have h3 : |x| ^ (3 : ℕ) ≤ |x| ^ p := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg x) hx (by linarith) (by push_cast; linarith)
    have : 0 ≤ |x| ^ p := by positivity
    linarith
  · have h1 : ‖Complex.exp ((x : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I x
    have h2 : |x| ^ (2 : ℝ) ≤ |x| ^ p := Real.rpow_le_rpow_of_exponent_le hx.le hp2
    rw [Real.rpow_two] at h2
    have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    calc _ ≤ ‖Complex.exp ((x : ℂ) * I)‖ + ‖(1 : ℂ)‖ + ‖(x : ℂ) * I‖ + ‖((x ^ 2 / 2 : ℝ) : ℂ)‖ := by
          have := norm_sub_le (Complex.exp ((x : ℂ) * I)) (1 + (x : ℂ) * I - ((x ^ 2 / 2 : ℝ) : ℂ))
          have h4 := norm_sub_le (1 + (x : ℂ) * I) ((x ^ 2 / 2 : ℝ) : ℂ)
          have h5 := norm_add_le (1 : ℂ) ((x : ℂ) * I)
          linarith
      _ = 1 + 1 + |x| + x ^ 2 / 2 := by
          rw [h1, hnz, norm_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (show (0 : ℝ) ≤ x ^ 2 / 2 by positivity)]
      _ ≤ 4 * |x| ^ p := by rw [hsq] at *; nlinarith
lemma alg_bound (a q σ : ℝ) (h1 : |σ| ≤ 1) (h2 : |σ| * (|a| + |q|) ≤ 1) :
    ‖(1 + ((σ * a : ℝ) : ℂ) * I - ((σ ^ 2 * (q + a ^ 2) / 2 : ℝ) : ℂ)) -
      Complex.exp (((σ * a : ℝ) : ℂ) * I - ((σ ^ 2 * q / 2 : ℝ) : ℂ))‖ ≤
      |σ| ^ 3 * ((|a| + |q|) ^ 3 + |a| * |q| + q ^ 2) := by
  set z : ℂ := ((σ * a : ℝ) : ℂ) * I - ((σ ^ 2 * q / 2 : ℝ) : ℂ)
  have hσ2 : σ ^ 2 ≤ |σ| := by
    rw [← sq_abs]; nlinarith [abs_nonneg σ]
  have hz : ‖z‖ ≤ |σ| * (|a| + |q|) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_nonneg (sq_nonneg σ)]
    have : σ ^ 2 * |q| / |2| ≤ |σ| * |q| := by
      rw [abs_two]; nlinarith [abs_nonneg q]
    nlinarith
  have hT := exp_z_taylor z (hz.trans h2)
  have e : (1 + ((σ * a : ℝ) : ℂ) * I - ((σ ^ 2 * (q + a ^ 2) / 2 : ℝ) : ℂ)) - (1 + z + z ^ 2 / 2) =
      ((σ ^ 3 * a * q / 2 : ℝ) : ℂ) * I - ((σ ^ 4 * q ^ 2 / 8 : ℝ) : ℂ) := by
    simp only [z]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hE : ‖((σ ^ 3 * a * q / 2 : ℝ) : ℂ) * I - ((σ ^ 4 * q ^ 2 / 8 : ℝ) : ℂ)‖ ≤
      |σ| ^ 3 * (|a| * |q| + q ^ 2) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have e1 : |σ ^ 3 * a * q / 2| = |σ| ^ 3 * |a| * |q| / 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_pow]; norm_num
    have e2 : |σ ^ 4 * q ^ 2 / 8| = σ ^ 4 * q ^ 2 / 8 := abs_of_nonneg (by positivity)
    rw [e1, e2]
    have h4 : σ ^ 4 ≤ |σ| ^ 3 := by
      have : σ ^ 4 = |σ| ^ 3 * |σ| := by
        rw [show σ ^ 4 = |σ| ^ 4 by rw [pow_abs]; exact (abs_of_nonneg (by positivity)).symm]; ring
      rw [this]; nlinarith [pow_nonneg (abs_nonneg σ) 3]
    have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
    have : |σ| ^ 3 * |a| * |q| / 2 ≤ |σ| ^ 3 * |a| * |q| := by
      have : 0 ≤ |σ| ^ 3 * |a| * |q| := by positivity
      linarith
    nlinarith [pow_nonneg (abs_nonneg σ) 3]
  have hz3 : ‖z‖ ^ 3 ≤ |σ| ^ 3 * (|a| + |q|) ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hz 3
  calc _ = ‖((1 + ((σ * a : ℝ) : ℂ) * I - ((σ ^ 2 * (q + a ^ 2) / 2 : ℝ) : ℂ)) - (1 + z + z ^ 2 / 2))
        + ((1 + z + z ^ 2 / 2) - Complex.exp z)‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ ≤ |σ| ^ 3 * (|a| * |q| + q ^ 2) + ‖z‖ ^ 3 := by
        rw [e, norm_sub_rev (1 + z + z ^ 2 / 2)]; exact add_le_add hE hT
    _ ≤ _ := by nlinarith
end UnstructuredDemand.C1X
set_option linter.unusedSectionVars false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.C1X
open UnstructuredDemand.P2K
section General
variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]
lemma rlin {κ : Type*} (K : Finset κ) (a : κ → ℝ) (G : κ → Ω → ℝ)
    (hG : ∀ k ∈ K, Integrable (G k) μ) :
    μ[(fun w => ∑ k ∈ K, a k * G k w) | m] =ᵐ[μ] fun w => ∑ k ∈ K, a k * μ[G k | m] w := by
  have e : (fun w => ∑ k ∈ K, a k * G k w) = ∑ k ∈ K, (a k • G k) := by
    funext w; simp [Finset.sum_apply, smul_eq_mul]
  rw [e]
  refine (condExp_finsetSum (fun k hk => (hG k hk).smul (a k)) m).trans ?_
  have h2 : ∀ k ∈ K, μ[a k • G k | m] =ᵐ[μ] a k • μ[G k | m] := fun k _ =>
    condExp_smul (a k) (G k) m
  filter_upwards [(eventually_all_finset K).2 h2] with w hw
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hw k hk]; rfl
lemma condExp_le_of_setIntegral (hm : m ≤ mΩ) {f : Ω → ℝ} (hf : Integrable f μ) {C : ℝ}
    (h : ∀ A, MeasurableSet[m] A → ∫ w in A, f w ∂μ ≤ C * μ.real A) :
    ∀ᵐ w ∂μ, μ[f | m] w ≤ C := by
  have hsm : StronglyMeasurable[m] (μ[f | m]) := stronglyMeasurable_condExp
  have hi : Integrable (μ[f | m]) (μ.trim hm) := integrable_condExp.trim hm hsm
  have key : (μ[f | m]) ≤ᵐ[μ.trim hm] fun _ => C := by
    refine ae_le_of_forall_setIntegral_le hi (integrable_const C) fun s hs _ => ?_
    rw [← setIntegral_trim hm hsm hs, ← setIntegral_trim hm stronglyMeasurable_const hs,
      setIntegral_condExp hm hf hs, setIntegral_const, smul_eq_mul, mul_comm]
    exact h s hs
  exact ae_of_ae_trim hm key
lemma rpow_le_one_add {x p q : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hpq : p ≤ q) :
    x ^ p ≤ 1 + x ^ q := by
  rcases le_or_gt x 1 with h | h
  · have : x ^ p ≤ 1 := Real.rpow_le_one hx h hp
    have : 0 ≤ x ^ q := Real.rpow_nonneg hx q
    linarith
  · have : x ^ p ≤ x ^ q := Real.rpow_le_rpow_of_exponent_le h.le hpq
    linarith
end General
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
variable {E : Case1Experiment Ω dγ dz dm dMarket τ} {μ : Measure Ω} [IsProbabilityMeasure μ]
lemma dot_eq (u x : Vec dm) : u ⬝ᵥ x = ∑ j, u j * x j := rfl
lemma cond_mean (hA1 : Case1Assumption1 E μ) (F : MicroFacts E μ) (t0 : Fin τ) (i : ℕ)
    (u : Vec dm) :
    μ[(fun w => u ⬝ᵥ E.microObs t0 i w) | E.conditioning] =ᵐ[μ]
      fun w => u ⬝ᵥ E.microModel t0 E.γ0 w := by
  have h1 := rlin (m := E.conditioning) (μ := μ) Finset.univ u
    (fun j w => E.microObs t0 i w j) (fun j _ => (F.coordL t0 i j).integrable one_le_two)
  have h2 : ∀ j : Fin dm, (fun w => E.microModel t0 E.γ0 w j) =ᵐ[μ]
      μ[(fun w => E.microObs t0 i w j) | E.conditioning] := fun j =>
    (meanArray hA1 F t0 j).hφ i
  simp only [dot_eq]
  filter_upwards [h1, ae_all_iff.2 h2] with w hw1 hw2
  rw [hw1]
  exact Finset.sum_congr rfl fun j _ => by rw [hw2 j]
lemma quad_expand (A : Mat dm dm) (u x : Vec dm) :
    ∑ p ∈ (Finset.univ : Finset (Fin dm × Fin dm)), u p.1 * u p.2 * (A p.1 p.2 + x p.1 * x p.2) =
      quadForm A u + (u ⬝ᵥ x) ^ 2 := by
  rw [Finset.univ_product_univ.symm, Finset.sum_product]
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · simp only [quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  · rw [sq, dot_eq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
lemma cond_sq (hA1 : Case1Assumption1 E μ) (F : MicroFacts E μ) (t0 : Fin τ) (i : ℕ)
    (u : Vec dm) :
    μ[(fun w => (u ⬝ᵥ E.microObs t0 i w) ^ 2) | E.conditioning] =ᵐ[μ]
      fun w => quadForm (E.microCov t0 w) u + (u ⬝ᵥ E.microModel t0 E.γ0 w) ^ 2 := by
  have h1 := rlin (m := E.conditioning) (μ := μ) (Finset.univ : Finset (Fin dm × Fin dm))
    (fun p => u p.1 * u p.2) (fun p w => E.microObs t0 i w p.1 * E.microObs t0 i w p.2)
    (fun p _ => (F.coordL t0 i p.1).integrable_mul (F.coordL t0 i p.2))
  have h2 : ∀ p : Fin dm × Fin dm, (fun w => E.microCov t0 w p.1 p.2 +
      E.microModel t0 E.γ0 w p.1 * E.microModel t0 E.γ0 w p.2) =ᵐ[μ]
      μ[(fun w => E.microObs t0 i w p.1 * E.microObs t0 i w p.2) | E.conditioning] := fun p =>
    (sqArray hA1 F t0 p.1 p.2).hφ i
  have e : (fun w => (u ⬝ᵥ E.microObs t0 i w) ^ 2) = fun w =>
      ∑ p ∈ (Finset.univ : Finset (Fin dm × Fin dm)),
        u p.1 * u p.2 * (E.microObs t0 i w p.1 * E.microObs t0 i w p.2) := by
    funext w
    rw [Finset.univ_product_univ.symm, Finset.sum_product]
    simp only [dot_eq, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  filter_upwards [h1, ae_all_iff.2 h2] with w hw1 hw2
  rw [hw1, ← quad_expand]
  exact Finset.sum_congr rfl fun p _ => by rw [← hw2 p]
lemma cond_mom (hA1 : Case1Assumption1 E μ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (t0 : Fin τ) (i : ℕ),
      Integrable (fun w => ‖E.microObs t0 i w‖ ^ (2 + δ)) μ ∧
      ∀ p : ℝ, 0 ≤ p → p ≤ 2 + δ →
        Integrable (fun w => ‖E.microObs t0 i w‖ ^ p) μ ∧ ∀ᵐ w ∂μ, μ[(fun w => ‖E.microObs t0 i w‖ ^ p) | E.conditioning] w ≤ 1 + C := by
  have hm := P2.conditioning_le E μ hA1
  have hXm : ∀ t0 i, Measurable (E.microObs t0 i) := hA1.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨δ, C, hδ, hC, hmb⟩, -⟩ := hA1
  refine ⟨δ, C, hδ, hC.le, fun t0 i => ?_⟩
  have hI : Integrable (fun w => ‖E.microObs t0 i w‖ ^ (2 + δ)) μ := by
    have := (hmb.2 (t0, i) Set.univ MeasurableSet.univ).1
    rw [integrableOn_univ] at this; exact this
  refine ⟨hI, fun p hp0 hp => ?_⟩
  have hIp : Integrable (fun w => ‖E.microObs t0 i w‖ ^ p) μ := by
    refine ((integrable_const (1 : ℝ)).add hI).mono' ?_ (Eventually.of_forall fun w => ?_)
    · exact ((hXm t0 i).norm.pow_const p).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact rpow_le_one_add (norm_nonneg _) hp0 hp
  refine ⟨hIp, condExp_le_of_setIntegral hm hIp fun A hA => ?_⟩
  have hA' : MeasurableSet A := hm A hA
  have h2 := (hmb.2 (t0, i) A hA).2
  calc ∫ w in A, ‖E.microObs t0 i w‖ ^ p ∂μ ≤ ∫ w in A, (1 + ‖E.microObs t0 i w‖ ^ (2 + δ)) ∂μ :=
        setIntegral_mono hIp.integrableOn ((integrable_const (1 : ℝ)).add hI).integrableOn
          fun w => rpow_le_one_add (norm_nonneg _) hp0 hp
    _ = μ.real A + ∫ w in A, ‖E.microObs t0 i w‖ ^ (2 + δ) ∂μ := by
        rw [integral_add (integrable_const _).integrableOn hI.integrableOn, setIntegral_const,
          smul_eq_mul, mul_one]
    _ ≤ μ.real A + C * μ.real A := by
        have : ∫ w in A, ‖E.microObs t0 i w‖ ^ (2 + δ) ∂μ ≤ C * μ.real A := h2
        linarith
    _ = (1 + C) * μ.real A := by ring
end UnstructuredDemand.C1X
set_option linter.unusedSectionVars false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.C1X
open UnstructuredDemand.P2K
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
variable {E : Case1Experiment Ω dγ dz dm dMarket τ} {μ : Measure Ω} [IsProbabilityMeasure μ]
lemma abs_dot_le (u x : Vec dm) : |u ⬝ᵥ x| ≤ (∑ j, |u j|) * ‖x‖ := by
  rw [dot_eq, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs (x j)) ▸ norm_le_pi_norm x j) (abs_nonneg _)
lemma factor (hA1 : Case1Assumption1 E μ) (F : MicroFacts E μ) :
    ∃ p : ℝ, 2 < p ∧ p ≤ 3 ∧ ∀ u : Vec dm, ∃ K : ℝ, 0 ≤ K ∧
      ∀ (t0 : Fin τ) (i : ℕ) (σ : ℝ), ∀ᵐ w ∂μ,
      ‖μ[(fun w => Complex.exp (((σ * (u ⬝ᵥ E.microObs t0 i w) : ℝ) : ℂ) * Complex.I)) |
          E.conditioning] w -
        (1 + ((σ * (u ⬝ᵥ E.microModel t0 E.γ0 w) : ℝ) : ℂ) * Complex.I -
          ((σ ^ 2 * (quadForm (E.microCov t0 w) u + (u ⬝ᵥ E.microModel t0 E.γ0 w) ^ 2) / 2 :
            ℝ) : ℂ))‖ ≤ K * |σ| ^ p := by
  have hm := P2.conditioning_le E μ hA1
  have hXm : ∀ t0 i, Measurable (E.microObs t0 i) := hA1.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨δ, C, hδ, hC, hmom⟩ := cond_mom hA1
  have hmin := lt_min hδ one_pos
  refine ⟨2 + min δ 1, by linarith, by have := min_le_right δ 1; linarith, fun u => ?_⟩
  set p := 2 + min δ 1 with hp
  have hp0 : 0 ≤ p := by linarith
  have hp2 : p ≤ 2 + δ := by have := min_le_left δ 1; linarith
  have hp2' : 2 ≤ p := by linarith
  have hp3 : p ≤ 3 := by have := min_le_right δ 1; linarith
  set L := ∑ j, |u j| with hL
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨4 * L ^ p * (1 + C), by positivity, fun t0 i σ => ?_⟩
  obtain ⟨-, hmom'⟩ := hmom t0 i
  obtain ⟨hIp, hcm⟩ := hmom' p hp0 hp2
  set Y : Ω → ℝ := fun w => u ⬝ᵥ E.microObs t0 i w with hYdef
  have hYm : Measurable Y :=
    (continuous_const.dotProduct continuous_id).measurable.comp (hXm t0 i)
  have hYL : MemLp Y 2 μ := by
    refine ((F.normL t0 i).const_mul L).of_le hYm.aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hL0, abs_norm]
    exact abs_dot_le u _
  have hYi : Integrable Y μ := hYL.integrable one_le_two
  have hY2 : Integrable (fun w => Y w ^ 2) μ := hYL.integrable_sq
  set e : Ω → ℂ := fun w => Complex.exp (((σ * Y w : ℝ) : ℂ) * Complex.I) with he
  set g1 : Ω → ℝ := fun w => 1 - (σ ^ 2 / 2) * Y w ^ 2 with hg1
  set g2 : Ω → ℝ := fun w => σ * Y w with hg2
  set T : Ω → ℂ := fun w => ((g1 w : ℝ) : ℂ) + Complex.I * ((g2 w : ℝ) : ℂ) with hT
  have hem : Measurable e :=
    ((Complex.measurable_ofReal.comp (hYm.const_mul σ)).mul_const Complex.I).cexp
  have hei : Integrable e μ := int_of_bdd hem (c := 1) fun w => by
    rw [he]; simp only
    rw [Complex.norm_exp_ofReal_mul_I]
  have hg1i : Integrable g1 μ := (integrable_const 1).sub (hY2.const_mul _)
  have hg2i : Integrable g2 μ := hYi.const_mul σ
  have hTi : Integrable T μ := hg1i.ofReal.add (hg2i.ofReal.const_mul Complex.I)
  set R : Ω → ℂ := fun w => e w - T w with hR
  have hRi : Integrable R μ := hei.sub hTi
  have hRb : ∀ w, ‖R w‖ ≤ 4 * |σ| ^ p * L ^ p * ‖E.microObs t0 i w‖ ^ p := by
    intro w
    have h := exp_I_taylor (σ * Y w) p hp2' hp3
    have hTw : T w = 1 + (((σ * Y w : ℝ)) : ℂ) * Complex.I - ((((σ * Y w) ^ 2 / 2 : ℝ)) : ℂ) := by
      simp only [hT, hg1, hg2]; push_cast; ring
    simp only [hR]
    rw [hTw]
    refine h.trans ?_
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by norm_num)
    rw [← Real.mul_rpow hL0 (norm_nonneg _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_dot_le u _) hp0
  have hsplit : μ[e | E.conditioning] =ᵐ[μ] μ[T | E.conditioning] + μ[R | E.conditioning] := by
    have : e = T + R := by funext w; simp [hR]
    rw [this]; exact condExp_add hTi hRi _
  have hT1 : μ[T | E.conditioning] =ᵐ[μ] fun w =>
      ((μ[g1 | E.conditioning] w : ℝ) : ℂ) + Complex.I * ((μ[g2 | E.conditioning] w : ℝ) : ℂ) := by
    have i1 : Integrable (fun w => ((g1 w : ℝ) : ℂ)) μ := hg1i.ofReal
    have i2 : Integrable (Complex.I • (fun w => ((g2 w : ℝ) : ℂ))) μ :=
      Integrable.smul Complex.I (hg2i.ofReal (𝕜 := ℂ))
    have h1 := condExp_add (m := E.conditioning) i1 i2
    have h2 := condExp_smul (μ := μ) (m := E.conditioning) Complex.I (fun w => ((g2 w : ℝ) : ℂ))
    have h3 := cE_ofReal (μ := μ) hm hg1i
    have h4 := cE_ofReal (μ := μ) hm hg2i
    filter_upwards [h1, h2, h3, h4] with w hw1 hw2 hw3 hw4
    have e1 : T = (fun w => ((g1 w : ℝ) : ℂ)) + Complex.I • (fun w => ((g2 w : ℝ) : ℂ)) := by
      funext w; simp [hT, smul_eq_mul]
    rw [e1, hw1]
    simp only [Pi.add_apply]
    rw [hw2, hw3]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hw4]
  have hG1 : μ[g1 | E.conditioning] =ᵐ[μ] fun w =>
      1 - (σ ^ 2 / 2) * (quadForm (E.microCov t0 w) u + (u ⬝ᵥ E.microModel t0 E.γ0 w) ^ 2) := by
    have h1 := condExp_sub (m := E.conditioning) (integrable_const (1 : ℝ)) (hY2.smul (σ ^ 2 / 2))
    have h2 := condExp_smul (μ := μ) (m := E.conditioning) (σ ^ 2 / 2) (fun w => Y w ^ 2)
    have h3 := cond_sq hA1 F t0 i u
    filter_upwards [h1, h2, h3] with w hw1 hw2 hw3
    have e1 : g1 = (fun _ => (1 : ℝ)) - (σ ^ 2 / 2) • (fun w => Y w ^ 2) := by
      funext w; simp [hg1, smul_eq_mul]
    rw [e1, hw1, Pi.sub_apply, condExp_const hm, hw2, Pi.smul_apply, smul_eq_mul]
    simp only [hYdef] at hw3 ⊢
    rw [hw3]
  have hG2 : μ[g2 | E.conditioning] =ᵐ[μ] fun w => σ * (u ⬝ᵥ E.microModel t0 E.γ0 w) := by
    have h2 := condExp_smul (μ := μ) (m := E.conditioning) σ Y
    have h3 := cond_mean hA1 F t0 i u
    filter_upwards [h2, h3] with w hw2 hw3
    have e1 : g2 = σ • Y := by funext w; simp [hg2, smul_eq_mul]
    rw [e1, hw2, Pi.smul_apply, smul_eq_mul]
    simp only [hYdef] at hw3 ⊢
    rw [hw3]
  have hRc : ∀ᵐ w ∂μ, ‖μ[R | E.conditioning] w‖ ≤ 4 * L ^ p * (1 + C) * |σ| ^ p := by
    have hcst : Integrable (fun w => 4 * |σ| ^ p * L ^ p * ‖E.microObs t0 i w‖ ^ p) μ :=
      hIp.const_mul _
    have h1 := norm_condExp_le (μ := μ) (m := E.conditioning) R
    have h2 := condExp_mono (m := E.conditioning) hRi.norm hcst (Eventually.of_forall hRb)
    have h3 := condExp_smul (μ := μ) (m := E.conditioning) (4 * |σ| ^ p * L ^ p)
      (fun w => ‖E.microObs t0 i w‖ ^ p)
    filter_upwards [h1, h2, h3, hcm] with w hw1 hw2 hw3 hw4
    refine hw1.trans (hw2.trans ?_)
    have e1 : (fun w => 4 * |σ| ^ p * L ^ p * ‖E.microObs t0 i w‖ ^ p) =
        (4 * |σ| ^ p * L ^ p) • (fun w => ‖E.microObs t0 i w‖ ^ p) := by
      funext w; simp [smul_eq_mul]
    rw [e1, hw3, Pi.smul_apply, smul_eq_mul]
    calc 4 * |σ| ^ p * L ^ p * μ[(fun w => ‖E.microObs t0 i w‖ ^ p) | E.conditioning] w
        ≤ 4 * |σ| ^ p * L ^ p * (1 + C) := mul_le_mul_of_nonneg_left hw4 (by positivity)
      _ = 4 * L ^ p * (1 + C) * |σ| ^ p := by ring
  filter_upwards [hsplit, hT1, hG1, hG2, hRc] with w hw1 hw2 hw3 hw4 hw5
  have heq : μ[(fun w => Complex.exp (((σ * (u ⬝ᵥ E.microObs t0 i w) : ℝ) : ℂ) * Complex.I)) |
      E.conditioning] w = μ[e | E.conditioning] w := rfl
  rw [heq, hw1, Pi.add_apply, hw2, hw3, hw4]
  have : ((1 - σ ^ 2 / 2 * (quadForm (E.microCov t0 w) u + (u ⬝ᵥ E.microModel t0 E.γ0 w) ^ 2) :
      ℝ) : ℂ) + Complex.I * ((σ * (u ⬝ᵥ E.microModel t0 E.γ0 w) : ℝ) : ℂ) +
      μ[R | E.conditioning] w - (1 + ((σ * (u ⬝ᵥ E.microModel t0 E.γ0 w) : ℝ) : ℂ) * Complex.I -
        ((σ ^ 2 * (quadForm (E.microCov t0 w) u + (u ⬝ᵥ E.microModel t0 E.γ0 w) ^ 2) / 2 :
          ℝ) : ℂ)) = μ[R | E.conditioning] w := by
    push_cast; ring
  rw [this]; exact hw5
end UnstructuredDemand.C1X
set_option linter.unusedSectionVars false
open Filter Topology
namespace UnstructuredDemand.C1X
lemma small_aux {p : ℝ} (hp : 2 < p) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => (N n : ℝ)) atTop atTop) {r : ℝ}
    (hr : Tendsto (fun n : ℕ => (n : ℝ) / N n) atTop (𝓝 r)) (t : ℝ) :
    Tendsto (fun n : ℕ => (N n : ℝ) * |t * Real.sqrt n / N n| ^ p) atTop (𝓝 0) := by
  have key : ∀ n, 0 < N n → (N n : ℝ) * |t * Real.sqrt n / N n| ^ p =
      (t ^ 2 * ((n : ℝ) / N n)) ^ (p / 2) * (N n : ℝ) ^ (-(p / 2 - 1)) := by
    intro n hn
    have hNpos : (0 : ℝ) < N n := by exact_mod_cast hn
    have h1 : |t * Real.sqrt n / N n| ^ p = ((t * Real.sqrt n / N n) ^ 2) ^ (p / 2) := by
      rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num; ring_nf
    have h2 : t ^ 2 * ((n : ℝ) / N n) = (N n : ℝ) * (t * Real.sqrt n / N n) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; field_simp
    rw [h1, h2, Real.mul_rpow hNpos.le (sq_nonneg _)]
    rw [show (N n : ℝ) ^ (p / 2) * ((t * Real.sqrt n / N n) ^ 2) ^ (p / 2) *
        (N n : ℝ) ^ (-(p / 2 - 1)) = ((N n : ℝ) ^ (p / 2) * (N n : ℝ) ^ (-(p / 2 - 1))) *
        ((t * Real.sqrt n / N n) ^ 2) ^ (p / 2) by ring, ← Real.rpow_add hNpos,
      show p / 2 + -(p / 2 - 1) = 1 by ring, Real.rpow_one]
  have hpos : ∀ᶠ n in atTop, 0 < N n := by
    have := hN.eventually_gt_atTop 0
    filter_upwards [this] with n hn; exact_mod_cast hn
  have hlim : Tendsto (fun n : ℕ => (t ^ 2 * ((n : ℝ) / N n)) ^ (p / 2) * (N n : ℝ) ^ (-(p / 2 - 1)))
      atTop (𝓝 ((t ^ 2 * r) ^ (p / 2) * 0)) := by
    refine Tendsto.mul ?_ ((tendsto_rpow_neg_atTop (by linarith)).comp hN)
    exact ((tendsto_const_nhds.mul hr).rpow_const (Or.inr (by linarith)))
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hpos] with n hn
  exact (key n hn).symm
lemma conv1 {r q t K p : ℝ} (hp : 2 < p) (N : ℕ → ℕ)
    (hN : Tendsto (fun n => (N n : ℝ)) atTop atTop)
    (hr : Tendsto (fun n : ℕ => (n : ℝ) / N n) atTop (𝓝 r)) (g : ℕ → ℕ → ℂ)
    (hg1 : ∀ n i, ‖g n i‖ ≤ 1)
    (hg : ∀ᶠ n in atTop, ∀ i, ‖g n i - ((Real.exp (-((t * Real.sqrt n / N n) ^ 2 * q / 2)) : ℝ) : ℂ)‖
      ≤ K * (|t * Real.sqrt n / N n| ^ p + |t * Real.sqrt n / N n| ^ (3 : ℝ))) :
    Tendsto (fun n => ∏ i ∈ Finset.range (N n), g n i) atTop
      (𝓝 ((Real.exp (-(t ^ 2 * r * q) / 2) : ℝ) : ℂ)) := by
  set σ : ℕ → ℝ := fun n => t * Real.sqrt n / N n with hσ
  have hpos : ∀ᶠ n in atTop, 0 < N n := by
    have := hN.eventually_gt_atTop 0
    filter_upwards [this] with n hn; exact_mod_cast hn
  have hNs : ∀ n, 0 < N n → (N n : ℝ) * σ n ^ 2 = t ^ 2 * ((n : ℝ) / N n) := by
    intro n hn
    have hNpos : (0 : ℝ) < N n := by exact_mod_cast hn
    simp only [hσ]
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; field_simp
  have hb : Tendsto (fun n : ℕ => ∏ i ∈ Finset.range (N n),
      ((Real.exp (-(σ n ^ 2 * q / 2)) : ℝ) : ℂ)) atTop
      (𝓝 ((Real.exp (-(t ^ 2 * r * q) / 2) : ℝ) : ℂ)) := by
    have h1 : Tendsto (fun n : ℕ => ((Real.exp (-(t ^ 2 * ((n : ℝ) / N n) * q) / 2) : ℝ) : ℂ)) atTop
        (𝓝 ((Real.exp (-(t ^ 2 * r * q) / 2) : ℝ) : ℂ)) := by
      refine (Complex.continuous_ofReal.tendsto _).comp ?_
      refine (Real.continuous_exp.tendsto _).comp ?_
      exact ((((tendsto_const_nhds.mul hr).mul tendsto_const_nhds).neg).div_const _)
    refine h1.congr' ?_
    filter_upwards [hpos] with n hn
    rw [Finset.prod_const, Finset.card_range, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 2
    rw [show (N n : ℝ) * -(σ n ^ 2 * q / 2) = -((N n : ℝ) * σ n ^ 2 * q) / 2 by ring, hNs n hn]
  have herr : Tendsto (fun n : ℕ => ∏ i ∈ Finset.range (N n), g n i -
      ∏ i ∈ Finset.range (N n), ((Real.exp (-(σ n ^ 2 * q / 2)) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have hbound : Tendsto (fun n : ℕ => Real.exp (t ^ 2 * ((n : ℝ) / N n) * |q| / 2) *
        (K * ((N n : ℝ) * |σ n| ^ p + (N n : ℝ) * |σ n| ^ (3 : ℝ)))) atTop
        (𝓝 (Real.exp (t ^ 2 * r * |q| / 2) * (K * (0 + 0)))) := by
      refine Tendsto.mul ?_ (tendsto_const_nhds.mul ((small_aux hp hN hr t).add
        (small_aux (by norm_num) hN hr t)))
      exact (Real.continuous_exp.tendsto _).comp
        ((((tendsto_const_nhds.mul hr).mul tendsto_const_nhds).div_const _))
    rw [add_zero, mul_zero, mul_zero] at hbound
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [hpos, hg] with n hn hgn
    have hc : 1 ≤ Real.exp (σ n ^ 2 * |q| / 2) := Real.one_le_exp (by positivity)
    have hle := norm_prod_sub_prod_le (Finset.range (N n)) (g n)
      (fun _ => ((Real.exp (-(σ n ^ 2 * q / 2)) : ℝ) : ℂ)) hc
      (fun i _ => (hg1 n i).trans hc) (fun i _ => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.2 ?_
        have : -(σ n ^ 2 * q) ≤ σ n ^ 2 * |q| := by
          have := neg_abs_le q
          nlinarith [sq_nonneg (σ n)]
        linarith)
    have hsum : ∑ i ∈ Finset.range (N n), ‖g n i - ((Real.exp (-(σ n ^ 2 * q / 2)) : ℝ) : ℂ)‖
        ≤ (N n : ℝ) * (K * (|σ n| ^ p + |σ n| ^ (3 : ℝ))) := by
      have := Finset.sum_le_card_nsmul (Finset.range (N n))
        (fun i => ‖g n i - ((Real.exp (-(σ n ^ 2 * q / 2)) : ℝ) : ℂ)‖) _ (fun i _ => hgn i)
      rwa [Finset.card_range, nsmul_eq_mul] at this
    rw [Finset.card_range, ← Real.exp_nat_mul] at hle
    refine hle.trans ((mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le).trans (le_of_eq ?_))
    rw [show (N n : ℝ) * (σ n ^ 2 * |q| / 2) = (N n : ℝ) * σ n ^ 2 * |q| / 2 by ring, hNs n hn]
    ring
  have := hb.add herr
  simp only [add_sub_cancel, add_zero] at this
  exact this
end UnstructuredDemand.C1X
set_option linter.unusedSectionVars false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.C1X
open UnstructuredDemand.P2K
lemma prod_S {τ : ℕ} (N : Fin τ → ℕ) (B : ℕ) (hB : ∀ t, N t ≤ B) (F : Fin τ × ℕ → ℂ) :
    ∏ p ∈ (Finset.univ ×ˢ Finset.range B).filter (fun p => p.2 < N p.1), F p =
      ∏ t, ∏ i ∈ Finset.range (N t), F (t, i) := by
  rw [Finset.prod_filter, Finset.prod_product]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← Finset.prod_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  have := hB t
  omega
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
variable {E : Case1Experiment Ω dγ dz dm dMarket τ} {μ : Measure Ω} [IsProbabilityMeasure μ]
/-- micro linear statistic with a deterministic direction. -/
noncomputable def microLinC (E : Case1Experiment Ω dγ dz dm dMarket τ)
    (u : Fin τ → Vec dm) (n : ℕ) (w : Ω) : ℝ :=
  Real.sqrt n * ∑ t : Fin τ, dotProduct (u t) (microBar E n t w - E.microModel t E.γ0 w)
noncomputable def microVarC (E : Case1Experiment Ω dγ dz dm dMarket τ)
    (u : Fin τ → Vec dm) (w : Ω) : ℝ :=
  ∑ t : Fin τ, E.r t * quadForm (E.microCov t w) (u t)
lemma dot_microBar (n : ℕ) (t : Fin τ) (w : Ω) (v : Vec dm) :
    v ⬝ᵥ microBar E n t w = (E.microN t n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range (E.microN t n), v ⬝ᵥ E.microObs t i w := by
  simp only [dot_eq, microBar_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
noncomputable def sig (E : Case1Experiment Ω dγ dz dm dMarket τ) (t : Fin τ) (n : ℕ) : ℝ :=
  Real.sqrt n / E.microN t n
noncomputable def ffac (E : Case1Experiment Ω dγ dz dm dMarket τ) (u : Fin τ → Vec dm) (n : ℕ)
    (p : Fin τ × ℕ) (x : Vec dm) : ℂ :=
  Complex.exp (((sig E p.1 n * (u p.1 ⬝ᵥ x)) : ℝ) * Complex.I)
noncomputable def cfac (E : Case1Experiment Ω dγ dz dm dMarket τ) (u : Fin τ → Vec dm) (n : ℕ)
    (t : Fin τ) (w : Ω) : ℂ :=
  Complex.exp (((-(sig E t n * (u t ⬝ᵥ E.microModel t E.γ0 w))) : ℝ) * Complex.I)
/-- Pointwise factorization of the micro characteristic function. -/
lemma exp_lin_eq (u : Fin τ → Vec dm) (n : ℕ) (hN : ∀ t, 0 < E.microN t n) (w : Ω) :
    Complex.exp (((microLinC E u n w : ℝ) : ℂ) * Complex.I) =
      ∏ t, ∏ i ∈ Finset.range (E.microN t n),
        (cfac E u n t w * ffac E u n (t, i) (E.microObs t i w)) := by
  have hlin : microLinC E u n w = ∑ t, ∑ i ∈ Finset.range (E.microN t n),
      ((-(sig E t n * (u t ⬝ᵥ E.microModel t E.γ0 w))) +
        sig E t n * (u t ⬝ᵥ E.microObs t i w)) := by
    unfold microLinC sig
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hNt : (E.microN t n : ℝ) ≠ 0 := by exact_mod_cast (hN t).ne'
    rw [dotProduct_sub, dot_microBar, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum]
    field_simp
    ring
  rw [hlin]
  push_cast
  rw [Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold cfac ffac
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
lemma sig_tendsto (hA1 : Case1Assumption1 E μ) (t : Fin τ) :
    Tendsto (fun n => sig E t n) atTop (𝓝 0) := by
  obtain ⟨-, hr⟩ := ratio_facts hA1 t
  have hN : Tendsto (fun n => (E.microN t n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (microN_tendsto hA1 t)
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) / E.microN t n) * (E.microN t n : ℝ)⁻¹) atTop
      (𝓝 (E.r t * 0)) := hr.mul (tendsto_inv_atTop_zero.comp hN)
  rw [mul_zero] at h2
  have h3 := h2.sqrt
  rw [Real.sqrt_zero] at h3
  have h4 : ∀ᶠ n in atTop, |sig E t n| = Real.sqrt (((n : ℝ) / E.microN t n) *
      (E.microN t n : ℝ)⁻¹) := by
    filter_upwards [ev_ratio hA1 t] with n hn
    have hNp : (0 : ℝ) < E.microN t n := by exact_mod_cast hn.1
    unfold sig
    rw [abs_of_nonneg (by positivity), show (n : ℝ) / E.microN t n * (E.microN t n : ℝ)⁻¹ =
      n / ((E.microN t n : ℝ) * E.microN t n) by ring,
      Real.sqrt_div' _ (by positivity), Real.sqrt_mul_self hNp.le]
  have h5 : Tendsto (fun n => |sig E t n|) atTop (𝓝 0) := h3.congr' (h4.mono fun n hn => hn.symm)
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 h5
lemma ffac_meas (u : Fin τ → Vec dm) (n : ℕ) (p : Fin τ × ℕ) : Measurable (ffac E u n p) :=
  ((Complex.measurable_ofReal.comp (((continuous_const.dotProduct
    continuous_id).measurable).const_mul _)).mul_const _).cexp
lemma norm_ffac (u : Fin τ → Vec dm) (n : ℕ) (p : Fin τ × ℕ) (x : Vec dm) :
    ‖ffac E u n p x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma norm_cfac (u : Fin τ → Vec dm) (n : ℕ) (t : Fin τ) (w : Ω) :
    ‖cfac E u n t w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma cfac_meas (hA1 : Case1Assumption1 E μ) (u : Fin τ → Vec dm) (n : ℕ) (t : Fin τ) :
    Measurable[E.conditioning] (cfac E u n t) := by
  have hmod : ∀ t, ∀ g ∈ E.Γ, Measurable[E.conditioning] (E.microModel t g) :=
    hA1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ((Complex.measurable_ofReal.comp (((continuous_const.dotProduct
    continuous_id).measurable.comp (hmod t E.γ0 hA1.2.2.2.2.1)).const_mul _).neg).mul_const _).cexp
/-- The key one-factor estimate, combining the conditional Taylor expansion with the
algebraic comparison. -/
lemma one_factor {a q σ K p : ℝ} (c h : ℂ)
    (hc : c = Complex.exp (((-(σ * a)) : ℝ) * Complex.I))
    (hh : ‖h - (1 + ((σ * a : ℝ) : ℂ) * Complex.I - ((σ ^ 2 * (q + a ^ 2) / 2 : ℝ) : ℂ))‖ ≤
      K * |σ| ^ p)
    (h1 : |σ| ≤ 1) (h2 : |σ| * (|a| + |q|) ≤ 1) :
    ‖c * h - ((Real.exp (-(σ ^ 2 * q / 2)) : ℝ) : ℂ)‖ ≤
      max K ((|a| + |q|) ^ 3 + |a| * |q| + q ^ 2) * (|σ| ^ p + |σ| ^ (3 : ℝ)) := by
  have hb := alg_bound a q σ h1 h2
  have hcn : ‖c‖ = 1 := by rw [hc]; exact Complex.norm_exp_ofReal_mul_I _
  have e1 : c * h - ((Real.exp (-(σ ^ 2 * q / 2)) : ℝ) : ℂ) =
      c * (h - Complex.exp (((σ * a : ℝ) : ℂ) * Complex.I - ((σ ^ 2 * q / 2 : ℝ) : ℂ))) := by
    rw [mul_sub, hc, ← Complex.exp_add, Complex.ofReal_exp]
    congr 2
    push_cast; ring
  rw [e1, norm_mul, hcn, one_mul]
  set T0 : ℂ := 1 + ((σ * a : ℝ) : ℂ) * Complex.I - ((σ ^ 2 * (q + a ^ 2) / 2 : ℝ) : ℂ)
  have hB0 : 0 ≤ (|a| + |q|) ^ 3 + |a| * |q| + q ^ 2 := by positivity
  calc ‖h - Complex.exp (((σ * a : ℝ) : ℂ) * Complex.I - ((σ ^ 2 * q / 2 : ℝ) : ℂ))‖
      ≤ ‖h - T0‖ + ‖T0 - Complex.exp (((σ * a : ℝ) : ℂ) * Complex.I -
          ((σ ^ 2 * q / 2 : ℝ) : ℂ))‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ K * |σ| ^ p + |σ| ^ 3 * ((|a| + |q|) ^ 3 + |a| * |q| + q ^ 2) := add_le_add hh hb
    _ ≤ max K ((|a| + |q|) ^ 3 + |a| * |q| + q ^ 2) * |σ| ^ p +
          max K ((|a| + |q|) ^ 3 + |a| * |q| + q ^ 2) * |σ| ^ (3 : ℝ) := by
        rw [show |σ| ^ (3 : ℝ) = |σ| ^ (3 : ℕ) by rw [← Real.rpow_natCast]; norm_num]
        have h3 : 0 ≤ |σ| ^ p := Real.rpow_nonneg (abs_nonneg _) _
        have h4 : 0 ≤ |σ| ^ (3 : ℕ) := by positivity
        nlinarith [le_max_left K ((|a| + |q|) ^ 3 + |a| * |q| + q ^ 2),
          le_max_right K ((|a| + |q|) ^ 3 + |a| * |q| + q ^ 2)]
    _ = _ := by ring
end UnstructuredDemand.C1X
set_option linter.unusedSectionVars false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.C1X
open UnstructuredDemand.P2K
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
variable {E : Case1Experiment Ω dγ dz dm dMarket τ} {μ : Measure Ω} [IsProbabilityMeasure μ]
/-- Conditional CLT for a deterministic direction, tested against a bounded
`ℳ`-measurable weight. -/
theorem limF (hA1 : Case1Assumption1 E μ) (u : Fin τ → Vec dm) (Φ : Ω → ℂ)
    (hΦ : Measurable[E.conditioning] Φ) (hΦb : ∀ w, ‖Φ w‖ ≤ 1) :
    Tendsto (fun n => ∫ w, Φ w * Complex.exp (((microLinC E u n w : ℝ) : ℂ) * Complex.I) ∂μ)
      atTop (𝓝 (∫ w, Φ w * ((Real.exp (-(microVarC E u w) / 2) : ℝ) : ℂ) ∂μ)) := by
  classical
  obtain ⟨F⟩ := microFacts E μ hA1
  have hm := P2.conditioning_le E μ hA1
  have hXm : ∀ t0 i, Measurable (E.microObs t0 i) := hA1.2.2.2.2.2.2.2.2.2.2.1
  have hci : ConditionallyIndependentGiven μ E.conditioning
      (fun p : Fin τ × ℕ => E.microObs p.1 p.2) := hA1.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨p, hp2, -, hfac⟩ := factor hA1 F
  choose K hK0 hK using fun t => hfac (u t)
  let h : ℕ → Fin τ × ℕ → Ω → ℂ := fun n q =>
    μ[(fun w => ffac E u n q (E.microObs q.1 q.2 w)) | E.conditioning]
  let G : ℕ → Ω → ℂ := fun n w =>
    Φ w * ∏ t, ∏ i ∈ Finset.range (E.microN t n), (cfac E u n t w * h n (t, i) w)
  have hΦm : Measurable Φ := hΦ.mono hm le_rfl
  have hhm : ∀ n q, Measurable (h n q) := fun n q =>
    (stronglyMeasurable_condExp.mono hm).measurable
  have hGm : ∀ n, Measurable (G n) := fun n =>
    hΦm.mul (Finset.measurable_prod _ fun t _ => Finset.measurable_prod _ fun i _ =>
      ((cfac_meas hA1 u n t).mono hm le_rfl).mul (hhm n (t, i)))
  have hhb : ∀ᵐ w ∂μ, ∀ n q, ‖h n q w‖ ≤ 1 :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun q =>
      cE_norm_le (Eventually.of_forall fun w => (norm_ffac u n q _).le)
  have hGb : ∀ n, ∀ᵐ w ∂μ, ‖G n w‖ ≤ 1 := fun n => hhb.mono fun w hw => by
    rw [norm_mul, norm_prod]
    refine mul_le_one₀ (hΦb w) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun t _ => ?_)
    rw [norm_prod]
    refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [norm_mul, norm_cfac, one_mul]; exact hw n (t, i)
  have step1 : ∀ n, (∀ t, 0 < E.microN t n) →
      ∫ w, Φ w * Complex.exp (((microLinC E u n w : ℝ) : ℂ) * Complex.I) ∂μ =
        ∫ w, G n w ∂μ := by
    intro n hN
    set B := ∑ t, E.microN t n with hBdef
    have hB : ∀ t, E.microN t n ≤ B := fun t =>
      Finset.single_le_sum (f := fun t => E.microN t n) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ t)
    set S := (Finset.univ ×ˢ Finset.range B).filter (fun q : Fin τ × ℕ => q.2 < E.microN q.1 n)
      with hS
    let Ψ : Ω → ℂ := fun w => Φ w * ∏ t, cfac E u n t w ^ (E.microN t n)
    let P : Ω → ℂ := fun w => ∏ q ∈ S, ffac E u n q (E.microObs q.1 q.2 w)
    have e1 : ∀ w, Φ w * Complex.exp (((microLinC E u n w : ℝ) : ℂ) * Complex.I) =
        Ψ w * P w := by
      intro w
      rw [exp_lin_eq u n hN w]
      simp only [Ψ, P]
      rw [prod_S (fun t => E.microN t n) B hB]
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, mul_assoc]
    have e4 : ∀ w, Ψ w * ∏ q ∈ S, h n q w = G n w := by
      intro w
      simp only [Ψ, G]
      rw [prod_S (fun t => E.microN t n) B hB]
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, mul_assoc]
    have hΨm : Measurable[E.conditioning] Ψ :=
      hΦ.mul (Finset.measurable_prod _ fun t _ => (cfac_meas hA1 u n t).pow_const _)
    have hPm : Measurable P :=
      Finset.measurable_prod _ fun q _ => (ffac_meas u n q).comp (hXm q.1 q.2)
    have hPb : ∀ w, ‖P w‖ ≤ 1 := fun w => by
      simp only [P]; rw [norm_prod]
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun q _ => (norm_ffac u n q _).le
    have hΨb : ∀ w, ‖Ψ w‖ ≤ 1 := fun w => by
      simp only [Ψ]; rw [norm_mul, norm_prod]
      refine mul_le_one₀ (hΦb w) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun t _ => ?_)
      rw [norm_pow, norm_cfac, one_pow]
    have hPi : Integrable P μ := int_of_bdd hPm hPb
    have hΨPi : Integrable (fun w => Ψ w * P w) μ :=
      int_of_bdd ((hΨm.mono hm le_rfl).mul hPm) (c := 1) fun w => by
        rw [norm_mul]; exact mul_le_one₀ (hΨb w) (norm_nonneg _) (hPb w)
    have e3 := prod_formula (μ := μ) hm hci (fun q => hXm q.1 q.2) S (ffac E u n)
      (ffac_meas u n) (fun q x => (norm_ffac u n q x).le)
    calc ∫ w, Φ w * Complex.exp (((microLinC E u n w : ℝ) : ℂ) * Complex.I) ∂μ
        = ∫ w, Ψ w * P w ∂μ := by congr 1; funext w; exact e1 w
      _ = ∫ w, Ψ w * μ[P | E.conditioning] w ∂μ :=
          integral_mul_cE hm hΨm.aestronglyMeasurable hΨPi hPi
      _ = ∫ w, Ψ w * ∏ q ∈ S, h n q w ∂μ :=
          integral_congr_ae (e3.mono fun w hw => congrArg (fun z => Ψ w * z) hw)
      _ = ∫ w, G n w ∂μ := by congr 1; funext w; exact e4 w
  have hfacae : ∀ᵐ w ∂μ, ∀ t n i,
      ‖h n (t, i) w - (1 + ((sig E t n * (u t ⬝ᵥ E.microModel t E.γ0 w) : ℝ) : ℂ) * Complex.I -
        ((sig E t n ^ 2 * (quadForm (E.microCov t w) (u t) +
          (u t ⬝ᵥ E.microModel t E.γ0 w) ^ 2) / 2 : ℝ) : ℂ))‖ ≤ K t * |sig E t n| ^ p :=
    ae_all_iff.2 fun t => ae_all_iff.2 fun n => ae_all_iff.2 fun i => hK t t i (sig E t n)
  have hlim : ∀ᵐ w ∂μ, Tendsto (fun n => G n w) atTop
      (𝓝 (Φ w * ((Real.exp (-(microVarC E u w) / 2) : ℝ) : ℂ))) := by
    filter_upwards [hhb, hfacae] with w hw1 hw2
    have ht : ∀ t, Tendsto (fun n => ∏ i ∈ Finset.range (E.microN t n),
        (cfac E u n t w * h n (t, i) w)) atTop
        (𝓝 ((Real.exp (-(1 ^ 2 * E.r t * quadForm (E.microCov t w) (u t)) / 2) : ℝ) : ℂ)) := by
      intro t
      obtain ⟨-, hr⟩ := ratio_facts hA1 t
      set a := u t ⬝ᵥ E.microModel t E.γ0 w with ha
      set qq := quadForm (E.microCov t w) (u t) with hqq
      have hs := (tendsto_zero_iff_abs_tendsto_zero _).1 (sig_tendsto hA1 t)
      have ev1 : ∀ᶠ n in atTop, |sig E t n| ≤ 1 := hs.eventually (Iic_mem_nhds one_pos)
      have hs2 : Tendsto (fun n => |sig E t n| * (|a| + |qq|)) atTop (𝓝 (0 * (|a| + |qq|))) :=
        hs.mul_const _
      rw [zero_mul] at hs2
      have ev2 : ∀ᶠ n in atTop, |sig E t n| * (|a| + |qq|) ≤ 1 :=
        hs2.eventually (Iic_mem_nhds one_pos)
      refine conv1 (K := max (K t) ((|a| + |qq|) ^ 3 + |a| * |qq| + qq ^ 2)) hp2
        (fun n => E.microN t n) (tendsto_natCast_atTop_atTop.comp (microN_tendsto hA1 t)) hr _
        (fun n i => ?_) ?_
      · rw [norm_mul, norm_cfac, one_mul]; exact hw1 n (t, i)
      · filter_upwards [ev1, ev2] with n hn1 hn2 i
        have := one_factor (cfac E u n t w) (h n (t, i) w) rfl (hw2 t n i) hn1 hn2
        simpa only [one_mul, sig] using this
    have hprod := tendsto_finset_prod Finset.univ (fun t _ => ht t)
    have e : Φ w * ((Real.exp (-(microVarC E u w) / 2) : ℝ) : ℂ) = Φ w * ∏ t : Fin τ,
        ((Real.exp (-(1 ^ 2 * E.r t * quadForm (E.microCov t w) (u t)) / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_prod, ← Real.exp_sum]
      simp only [microVarC, one_pow, one_mul, neg_div, Finset.sum_neg_distrib, Finset.sum_div]
    rw [e]
    exact tendsto_const_nhds.mul hprod
  have hDCT := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (hGm n).aestronglyMeasurable) (integrable_const 1) hGb hlim
  refine hDCT.congr' ?_
  filter_upwards [eventually_all.2 fun t => (ev_ratio hA1 t).mono fun n hn => hn.1] with n hn
  exact (step1 n hn).symm
end UnstructuredDemand.C1X
set_option linter.unusedSectionVars false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.C1X
open UnstructuredDemand.P2K
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
variable {E : Case1Experiment Ω dγ dz dm dMarket τ} {μ : Measure Ω} [IsProbabilityMeasure μ]
lemma Z_meas (hA1 : Case1Assumption1 E μ) (n : ℕ) (t : Fin τ) (j : Fin dm) :
    Measurable (fun w => Real.sqrt n * (microBar E n t w j - E.microModel t E.γ0 w j)) := by
  have hm := P2.conditioning_le E μ hA1
  have hXm : ∀ t0 i, Measurable (E.microObs t0 i) := hA1.2.2.2.2.2.2.2.2.2.2.1
  have hmod : ∀ t, ∀ g ∈ E.Γ, Measurable[E.conditioning] (E.microModel t g) :=
    hA1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have e : (fun w => microBar E n t w j) = fun w => (E.microN t n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range (E.microN t n), E.microObs t i w j := funext fun w => microBar_apply n t w j
  refine Measurable.const_mul (Measurable.sub ?_ ?_) _
  · rw [e]
    exact (Finset.measurable_sum _ fun i _ => (measurable_pi_apply j).comp (hXm t i)).const_mul _
  · exact (measurable_pi_apply j).comp ((hmod t E.γ0 hA1.2.2.2.2.1).mono hm le_rfl)
lemma lin_eq (u : Fin τ → Vec dm) (n : ℕ) (w : Ω) :
    microLinC E u n w = ∑ t, ∑ j, u t j *
      (Real.sqrt n * (microBar E n t w j - E.microModel t E.γ0 w j)) := by
  unfold microLinC
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [dot_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply]
  ring
lemma linC_meas (hA1 : Case1Assumption1 E μ) (u : Fin τ → Vec dm) (n : ℕ) :
    Measurable (microLinC E u n) := by
  rw [show microLinC E u n = fun w => ∑ t, ∑ j, u t j *
      (Real.sqrt n * (microBar E n t w j - E.microModel t E.γ0 w j)) from funext (lin_eq u n)]
  exact Finset.measurable_sum _ fun t _ => Finset.measurable_sum _ fun j _ =>
    (Z_meas hA1 n t j).const_mul _
lemma quad_eq (A : Mat dm dm) (x : Vec dm) :
    quadForm A x = ∑ j, ∑ k, x j * (A j k * x k) := by
  simp only [quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
lemma varC_meas (hA1 : Case1Assumption1 E μ) {D : Ω → Fin τ → Vec dm} (hD : Measurable D) :
    Measurable (fun w => microVarC E (D w) w) := by
  have hm := P2.conditioning_le E μ hA1
  have hcovm : ∀ t j k, Measurable[E.conditioning] (fun w => E.microCov t w j k) :=
    hA1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDc : ∀ t j, Measurable (fun w => D w t j) := fun t j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply t).comp hD)
  unfold microVarC
  simp only [quad_eq]
  exact Finset.measurable_sum _ fun t _ => (Finset.measurable_sum _ fun j _ =>
    Finset.measurable_sum _ fun k _ => (hDc t j).mul
      (((hcovm t j k).mono hm le_rfl).mul (hDc t k))).const_mul _
lemma linC_smul (c : ℝ) (v : Fin τ → Vec dm) (n : ℕ) (w : Ω) :
    microLinC E (c • v) n w = c * microLinC E v n w := by
  simp only [lin_eq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => by ring
lemma varC_smul (c : ℝ) (v : Fin τ → Vec dm) (w : Ω) :
    microVarC E (c • v) w = c ^ 2 * microVarC E v w := by
  simp only [microVarC, quad_eq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by ring
lemma V_nonneg (hA1 : Case1Assumption1 E μ) : ∀ᵐ w ∂μ, ∀ u, 0 ≤ microVarC E u w := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ε, hε, hae, hr⟩ := hA1
  filter_upwards [hae] with w hw
  intro u
  unfold microVarC
  refine Finset.sum_nonneg fun t _ => mul_nonneg (hr t).1.le ?_
  by_cases hx : u t = 0
  · simp [hx, quadForm]
  · exact (P2.quad_pos_of_minEigenvalue _ ε hε (hw.1 t) _ hx).le
/-- Finitely-valued `ℳ`-measurable directions. -/
theorem limFin (hA1 : Case1Assumption1 E μ) (D : Ω → Fin τ → Vec dm)
    (hD : Measurable[E.conditioning] D) (S : Finset (Fin τ → Vec dm)) (hS : ∀ w, D w ∈ S)
    (Φ : Ω → ℂ) (hΦ : Measurable[E.conditioning] Φ) (hΦb : ∀ w, ‖Φ w‖ ≤ 1) (t : ℝ) :
    Tendsto (fun n => ∫ w, Φ w * Complex.exp (((t * microLinC E (D w) n w : ℝ) : ℂ) *
      Complex.I) ∂μ) atTop
      (𝓝 (∫ w, Φ w * ((Real.exp (-(t ^ 2 * microVarC E (D w) w) / 2) : ℝ) : ℂ) ∂μ)) := by
  classical
  have hm := P2.conditioning_le E μ hA1
  let Φv : (Fin τ → Vec dm) → Ω → ℂ := fun v w => if D w = v then Φ w else 0
  have hΦv : ∀ v, Measurable[E.conditioning] (Φv v) := fun v =>
    Measurable.ite (hD (measurableSet_singleton v)) hΦ measurable_const
  have hΦvb : ∀ v w, ‖Φv v w‖ ≤ 1 := by
    intro v w; simp only [Φv]; split_ifs
    · exact hΦb w
    · simp
  have hlim : ∀ v ∈ S, Tendsto (fun n => ∫ w, Φv v w *
      Complex.exp (((microLinC E (t • v) n w : ℝ) : ℂ) * Complex.I) ∂μ) atTop
      (𝓝 (∫ w, Φv v w * ((Real.exp (-(microVarC E (t • v) w) / 2) : ℝ) : ℂ) ∂μ)) :=
    fun v _ => limF hA1 (t • v) (Φv v) (hΦv v) (hΦvb v)
  have hsum := tendsto_finset_sum S hlim
  have eL : ∀ n, ∫ w, Φ w * Complex.exp (((t * microLinC E (D w) n w : ℝ) : ℂ) *
      Complex.I) ∂μ = ∑ v ∈ S, ∫ w, Φv v w *
        Complex.exp (((microLinC E (t • v) n w : ℝ) : ℂ) * Complex.I) ∂μ := by
    intro n
    rw [← integral_finset_sum]
    · congr 1; funext w
      rw [Finset.sum_eq_single_of_mem (D w) (hS w) (fun v _ hv => by
        simp only [Φv, if_neg (fun h : D w = v => hv h.symm), zero_mul])]
      simp only [Φv, if_pos rfl, linC_smul]
    · intro v _
      refine int_of_bdd (((hΦv v).mono hm le_rfl).mul ((Complex.measurable_ofReal.comp
        (linC_meas hA1 _ n)).mul_const _).cexp) (c := 1) fun w => ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hΦvb v w
  have eV : ∫ w, Φ w * ((Real.exp (-(t ^ 2 * microVarC E (D w) w) / 2) : ℝ) : ℂ) ∂μ =
      ∑ v ∈ S, ∫ w, Φv v w * ((Real.exp (-(microVarC E (t • v) w) / 2) : ℝ) : ℂ) ∂μ := by
    rw [← integral_finset_sum]
    · congr 1; funext w
      rw [Finset.sum_eq_single_of_mem (D w) (hS w) (fun v _ hv => by
        simp only [Φv, if_neg (fun h : D w = v => hv h.symm), zero_mul])]
      simp only [Φv, if_pos rfl, varC_smul]
    · intro v _
      have hVm := varC_meas (μ := μ) hA1 (D := fun _ => t • v) measurable_const
      refine Integrable.of_bound (((hΦv v).mono hm le_rfl).mul (Complex.measurable_ofReal.comp
          (Real.measurable_exp.comp (hVm.neg.div_const 2)))).aestronglyMeasurable 1 ?_
      filter_upwards [V_nonneg hA1] with w hw
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine mul_le_one₀ (hΦvb v w) (Real.exp_pos _).le (Real.exp_le_one_iff.2 ?_)
      have := hw (t • v)
      linarith
  rw [eV]
  exact hsum.congr fun n => (eL n).symm
end UnstructuredDemand.C1X
set_option linter.unusedSectionVars false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.C1X
open UnstructuredDemand.P2K
lemma approx_tendsto {a : ℕ → ℂ} {A : ℂ} (b : ℕ → ℕ → ℂ) (B : ℕ → ℂ)
    (hb : ∀ M, Tendsto (b M) atTop (𝓝 (B M))) (hB : Tendsto B atTop (𝓝 A))
    (hab : ∀ ε : ℝ, 0 < ε → ∀ᶠ M in atTop, ∀ᶠ n in atTop, ‖a n - b M n‖ ≤ ε) :
    Tendsto a atTop (𝓝 A) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := (Metric.tendsto_nhds.1 hB) (ε / 3) (by linarith)
  obtain ⟨M, hM1, hM2⟩ := (h1.and (hab (ε / 3) (by linarith))).exists
  filter_upwards [hM2, (Metric.tendsto_nhds.1 (hb M)) (ε / 3) (by linarith)] with n hn1 hn2
  rw [dist_eq_norm] at hM1 hn2 ⊢
  calc ‖a n - A‖ = ‖(a n - b M n) + (b M n - B M) + (B M - A)‖ := by congr 1; ring
    _ ≤ ‖a n - b M n‖ + ‖b M n - B M‖ + ‖B M - A‖ := norm_add₃_le
    _ < ε := by linarith
lemma exp_diff_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ |x - y| := by
  have e : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp ((y : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq (Real.norm_eq_abs _))
lemma exp_diff_le_two (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num
noncomputable def gridSet (M : ℕ) : Finset ℝ :=
  insert 0 ((Finset.Ico (-((M : ℤ) * M)) ((M : ℤ) * M)).image (fun j : ℤ => (j : ℝ) / M))
lemma grid_mem (M : ℕ) (y : ℝ) : grid M y ∈ gridSet M := by
  rcases Nat.eq_zero_or_pos M with h0 | hM
  · subst h0; simp [grid, gridSet]
  rw [grid_eq hM]
  split_ifs with h
  · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨⌊(M : ℝ) * y⌋, ?_, rfl⟩)
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    rw [Finset.mem_Ico]
    constructor
    · rw [Int.le_floor]; push_cast; nlinarith [h.1]
    · rw [Int.floor_lt]; push_cast; nlinarith [h.2]
  · exact Finset.mem_insert_self _ _
lemma grid_err {M : ℕ} (hM : 0 < M) {y : ℝ} (h1 : -(M : ℝ) ≤ y) (h2 : y < M) :
    |y - grid M y| ≤ 1 / M := by
  rw [grid_eq hM, if_pos ⟨h1, h2⟩]
  exact floor_div_err hM y
lemma grid_tendsto (y : ℝ) : Tendsto (fun M : ℕ => grid M y) atTop (𝓝 y) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop ⌈|y|⌉₊] with M hM
  have hM0 : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hM
  have hy : |y| < M := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hM)
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact grid_err hM0 (by linarith [neg_abs_le y]) (by linarith [le_abs_self y])
lemma measureReal_ge_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Ω → ℝ} (hS : Measurable S) :
    Tendsto (fun M : ℕ => μ.real {w | (M : ℝ) ≤ S w}) atTop (𝓝 0) := by
  have hmeas : ∀ M : ℕ, MeasurableSet {w | (M : ℝ) ≤ S w} := fun M =>
    measurableSet_le measurable_const hS
  have e : ∀ M : ℕ, μ.real {w | (M : ℝ) ≤ S w} =
      ∫ w, ({w | (M : ℝ) ≤ S w} : Set Ω).indicator (1 : Ω → ℝ) w ∂μ := fun M =>
    (integral_indicator_one (hmeas M)).symm
  simp_rw [e]
  have h0 : (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂μ := by simp
  rw [h0]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun M => (measurable_const.indicator (hmeas M)).aestronglyMeasurable) (integrable_const 1)
    (fun M => Eventually.of_forall fun w => ?_) (Eventually.of_forall fun w => ?_)
  · by_cases hw : w ∈ {w | (M : ℝ) ≤ S w} <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hw]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ⌈S w⌉₊] with M hM
    have : S w < M := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hM)
    rw [Set.indicator_of_notMem (by simp; linarith)]
end UnstructuredDemand.C1X
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.C1X
open UnstructuredDemand.P2K
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
variable {E : Case1Experiment Ω dγ dz dm dMarket τ} {μ : Measure Ω} [IsProbabilityMeasure μ]
lemma linD_meas (hA1 : Case1Assumption1 E μ) {D : Ω → Fin τ → Vec dm} (hD : Measurable D)
    (n : ℕ) : Measurable (fun w => microLinC E (D w) n w) := by
  have hDc : ∀ t j, Measurable (fun w => D w t j) := fun t j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply t).comp hD)
  rw [show (fun w => microLinC E (D w) n w) = fun w => ∑ t, ∑ j, D w t j *
      (Real.sqrt n * (microBar E n t w j - E.microModel t E.γ0 w j)) from
    funext fun w => lin_eq (D w) n w]
  exact Finset.measurable_sum _ fun t _ => Finset.measurable_sum _ fun j _ =>
    (hDc t j).mul (Z_meas hA1 n t j)
end UnstructuredDemand.C1X
namespace UnstructuredDemand.C1
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
/-- (C2a) Conditional CLT for the micro part, tested against bounded `ℳ`-measurable
weights. -/
theorem micro_charFun (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA1 : Case1Assumption1 E μ)
    (d : Ω → Fin τ → Vec dm) (hd : ∀ t, Measurable[E.conditioning] (fun w ↦ d w t))
    (Φ : Ω → ℂ) (hΦ : Measurable[E.conditioning] Φ) (hΦb : ∀ w, ‖Φ w‖ ≤ 1) (t : ℝ) :
    Tendsto (fun n => ∫ w, Φ w * Complex.exp (((t * microLin E d n w : ℝ) : ℂ) * Complex.I) ∂μ)
      atTop (𝓝 (∫ w, Φ w * ((Real.exp (-(t ^ 2 * microVar E d w) / 2) : ℝ) : ℂ) ∂μ)) := by
  classical
  have hm := P2.conditioning_le E μ hA1
  obtain ⟨F⟩ := P2K.microFacts E μ hA1
  have hdm : Measurable[E.conditioning] d := by
    let := E.conditioning; exact measurable_pi_lambda _ hd
  have hdm' : Measurable d := hdm.mono hm le_rfl
  let Dg : ℕ → Ω → Fin τ → Vec dm := fun M w s j => P2K.grid M (d w s j)
  have hDg : ∀ M, Measurable[E.conditioning] (Dg M) := fun M => by
    let := E.conditioning
    exact measurable_pi_lambda _ fun s => measurable_pi_lambda _ fun j =>
      (P2K.measurable_grid M).comp ((measurable_pi_apply j).comp (hd s))
  let SM : ℕ → Finset (Fin τ → Vec dm) := fun M =>
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => C1X.gridSet M
  have hSM : ∀ M w, Dg M w ∈ SM M := fun M w =>
    Fintype.mem_piFinset.2 fun s => Fintype.mem_piFinset.2 fun j => C1X.grid_mem M _
  change Tendsto (fun n => ∫ w, Φ w * Complex.exp (((t * C1X.microLinC E (d w) n w : ℝ) : ℂ) *
      Complex.I) ∂μ) atTop
    (𝓝 (∫ w, Φ w * ((Real.exp (-(t ^ 2 * C1X.microVarC E (d w) w) / 2) : ℝ) : ℂ) ∂μ))
  refine C1X.approx_tendsto (fun M n => ∫ w, Φ w * Complex.exp
      (((t * C1X.microLinC E (Dg M w) n w : ℝ) : ℂ) * Complex.I) ∂μ)
    (fun M => ∫ w, Φ w * ((Real.exp (-(t ^ 2 * C1X.microVarC E (Dg M w) w) / 2) : ℝ) : ℂ) ∂μ)
    (fun M => C1X.limFin hA1 (Dg M) (hDg M) (SM M) (hSM M) Φ hΦ hΦb t) ?_ ?_
  ·
    have hV := C1X.V_nonneg hA1 (μ := μ)
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun M => ?_)
      (integrable_const 1) (fun M => ?_) ?_
    · exact ((hΦ.mono hm le_rfl).mul (Complex.measurable_ofReal.comp (Real.measurable_exp.comp
        (((C1X.varC_meas hA1 ((hDg M).mono hm le_rfl)).const_mul _).neg.div_const 2)))
        ).aestronglyMeasurable
    · filter_upwards [hV] with w hw
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine mul_le_one₀ (hΦb w) (Real.exp_pos _).le (Real.exp_le_one_iff.2 ?_)
      have h1 := hw (Dg M w)
      have h2 := sq_nonneg t
      have : 0 ≤ t ^ 2 * C1X.microVarC E (Dg M w) w := mul_nonneg h2 h1
      linarith
    · refine Eventually.of_forall fun w => ?_
      have hconv : Tendsto (fun M => Dg M w) atTop (𝓝 (d w)) :=
        tendsto_pi_nhds.2 fun s => tendsto_pi_nhds.2 fun j => C1X.grid_tendsto _
      have hcont : Continuous (fun u : Fin τ → Vec dm => C1X.microVarC E u w) := by
        unfold C1X.microVarC; simp only [C1X.quad_eq]; fun_prop
      exact tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp
        ((Real.continuous_exp.tendsto _).comp
          ((((hcont.tendsto _).comp hconv).const_mul _).neg.div_const 2)))
  ·
    intro ε hε
    set c0 : ℝ := (τ : ℝ) * dm + 1 with hc0
    have hc0pos : 0 < c0 := by positivity
    set η : ℝ := ε / (6 * c0) with hηdef
    have hη : 0 < η := by positivity
    have hτη : (τ : ℝ) * dm * η ≤ ε / 6 := by
      rw [hηdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hc0]
    choose Kf hKf hKev using fun tj : Fin τ × Fin dm => P2K.micro_tight hA1 F tj.1 tj.2 η hη
    set K : ℝ := ∑ tj, Kf tj + 1 with hKdef
    have hKs : 0 ≤ ∑ tj, Kf tj := Finset.sum_nonneg fun i _ => (hKf i).le
    have hK : 0 < K := by linarith
    have hKge : ∀ tj, Kf tj ≤ K := fun tj => by
      have := Finset.single_le_sum (fun i _ => (hKf i).le) (Finset.mem_univ tj); linarith
    let Ssum : Ω → ℝ := fun w => ∑ tj : Fin τ × Fin dm, |d w tj.1 tj.2|
    have hSsum : Measurable Ssum := Finset.measurable_sum _ fun tj _ =>
      ((measurable_pi_apply tj.2).comp ((hd tj.1).mono hm le_rfl)).abs
    have ev1 : ∀ᶠ M : ℕ in atTop, μ.real {w | (M : ℝ) ≤ Ssum w} ≤ ε / 6 :=
      (C1X.measureReal_ge_tendsto (μ := μ) hSsum).eventually (Iic_mem_nhds (by positivity))
    have ev2 : ∀ᶠ M : ℕ in atTop, |t| * ((τ : ℝ) * dm * (K / M)) ≤ ε / 3 := by
      have : Tendsto (fun M : ℕ => |t| * ((τ : ℝ) * dm * (K / M))) atTop
          (𝓝 (|t| * ((τ : ℝ) * dm * 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.mul
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
      rw [mul_zero, mul_zero] at this
      exact this.eventually (Iic_mem_nhds (by positivity))
    filter_upwards [ev1, ev2, eventually_gt_atTop 0] with M hM1 hM2 hM0
    filter_upwards [eventually_all.2 hKev] with n hn
    set c : ℝ := |t| * ((τ : ℝ) * dm * (K / M)) with hcdef
    have hc : 0 ≤ c := by positivity
    let Z : Fin τ × Fin dm → Ω → ℝ := fun tj w =>
      Real.sqrt n * (microBar E n tj.1 w tj.2 - E.microModel tj.1 E.γ0 w tj.2)
    set Bx : Set Ω := {w | (M : ℝ) ≤ Ssum w} with hBx
    set Bz : Fin τ × Fin dm → Set Ω := fun tj => {w | K ≤ |Z tj w|} with hBz
    have hBxm : MeasurableSet Bx := measurableSet_le measurable_const hSsum
    have hBzm : ∀ tj, MeasurableSet (Bz tj) := fun tj =>
      measurableSet_le measurable_const (C1X.Z_meas hA1 n tj.1 tj.2).abs
    let bd : Ω → ℝ := fun w =>
      2 * (Bx.indicator 1 w + ∑ tj, (Bz tj).indicator 1 w) + c
    have hpt : ∀ w, ‖Φ w * Complex.exp (((t * C1X.microLinC E (d w) n w : ℝ) : ℂ) * Complex.I) -
        Φ w * Complex.exp (((t * C1X.microLinC E (Dg M w) n w : ℝ) : ℂ) * Complex.I)‖ ≤ bd w := by
      intro w
      rw [← mul_sub, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hΦb w)).trans ?_
      have hind : 0 ≤ ∑ tj, (Bz tj).indicator (1 : Ω → ℝ) w :=
        Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have hBx0 : 0 ≤ Bx.indicator (1 : Ω → ℝ) w := Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have h2 := C1X.exp_diff_le_two (t * C1X.microLinC E (d w) n w)
        (t * C1X.microLinC E (Dg M w) n w)
      by_cases hw1 : w ∈ Bx
      · have : Bx.indicator (1 : Ω → ℝ) w = 1 := Set.indicator_of_mem hw1 _
        simp only [bd]; linarith
      by_cases hw2 : ∃ tj, w ∈ Bz tj
      · obtain ⟨tj, htj⟩ := hw2
        have : (1 : ℝ) ≤ ∑ tj, (Bz tj).indicator (1 : Ω → ℝ) w := by
          calc (1 : ℝ) = (Bz tj).indicator (1 : Ω → ℝ) w := by
                rw [Set.indicator_of_mem htj]; rfl
            _ ≤ _ := Finset.single_le_sum (f := fun i => (Bz i).indicator (1 : Ω → ℝ) w)
                (fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Finset.mem_univ tj)
        simp only [bd]; linarith
      push Not at hw2
      refine (C1X.exp_diff_le _ _).trans ?_
      have hSw : Ssum w < M := by simpa [hBx] using hw1
      have hsmall : |t * C1X.microLinC E (d w) n w - t * C1X.microLinC E (Dg M w) n w| ≤ c := by
        rw [← mul_sub, abs_mul, hcdef]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [C1X.lin_eq, C1X.lin_eq, ← Finset.sum_sub_distrib]
        have hterm : ∀ s j, |d w s j * Z (s, j) w - Dg M w s j * Z (s, j) w| ≤ K / M := by
          intro s j
          have hdj : |d w s j| ≤ Ssum w :=
            Finset.single_le_sum (f := fun tj : Fin τ × Fin dm => |d w tj.1 tj.2|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ (s, j))
          have hlt : |d w s j| < M := lt_of_le_of_lt hdj hSw
          have herr := C1X.grid_err hM0 (y := d w s j) (by linarith [neg_abs_le (d w s j)])
            (by linarith [le_abs_self (d w s j)])
          have hZ : |Z (s, j) w| < K := by
            have := hw2 (s, j); simpa [hBz] using this
          rw [← sub_mul, abs_mul]
          calc |d w s j - Dg M w s j| * |Z (s, j) w| ≤ (1 / M) * K :=
                mul_le_mul herr hZ.le (abs_nonneg _) (by positivity)
            _ = K / M := by ring
        calc |∑ s, (∑ j, d w s j * Z (s, j) w - ∑ j, Dg M w s j * Z (s, j) w)|
            ≤ ∑ s, |∑ j, d w s j * Z (s, j) w - ∑ j, Dg M w s j * Z (s, j) w| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s : Fin τ, ∑ j : Fin dm, K / M := by
              refine Finset.sum_le_sum fun s _ => ?_
              rw [← Finset.sum_sub_distrib]
              exact (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun j _ => hterm s j)
          _ = (τ : ℝ) * dm * (K / M) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      simp only [bd, Set.indicator_of_notMem hw1]
      linarith
    have i1 : Integrable (Bx.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator hBxm
    have i2 : ∀ tj, Integrable ((Bz tj).indicator (1 : Ω → ℝ)) μ := fun tj =>
      (integrable_const 1).indicator (hBzm tj)
    have i3 : Integrable (fun w => ∑ tj, (Bz tj).indicator (1 : Ω → ℝ) w) μ :=
      integrable_finsetSum _ fun tj _ => i2 tj
    have ibd : Integrable bd μ :=
      (((i1.add i3).const_mul 2)).add (integrable_const c)
    have hint : ∫ w, bd w ∂μ = 2 * (μ.real Bx + ∑ tj, μ.real (Bz tj)) + c := by
      have i4 : Integrable (fun w => 2 * (Bx.indicator (1 : Ω → ℝ) w +
          ∑ tj, (Bz tj).indicator (1 : Ω → ℝ) w)) μ := (i1.add i3).const_mul 2
      simp only [bd]
      rw [integral_add i4 (integrable_const c), integral_const_mul,
        integral_add i1 i3, integral_finset_sum _ fun tj _ => i2 tj, integral_indicator_one hBxm]
      simp only [integral_indicator_one (hBzm _), integral_const, probReal_univ,
        one_smul]
    have hBzle : ∀ tj, μ.real (Bz tj) ≤ η := fun tj => by
      refine ENNReal.toReal_le_of_le_ofReal hη.le ((measure_mono fun w hw => ?_).trans (hn tj))
      have : K ≤ |Z tj w| := hw
      exact (hKge tj).trans this
    have hsumle : ∑ tj, μ.real (Bz tj) ≤ (τ : ℝ) * dm * η := by
      calc ∑ tj, μ.real (Bz tj) ≤ ∑ _tj : Fin τ × Fin dm, η := Finset.sum_le_sum fun tj _ => hBzle tj
        _ = (τ : ℝ) * dm * η := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast; ring
    have hi1 : Integrable (fun w => Φ w * Complex.exp
        (((t * C1X.microLinC E (d w) n w : ℝ) : ℂ) * Complex.I)) μ :=
      C1X.int_of_bdd ((hΦ.mono hm le_rfl).mul ((Complex.measurable_ofReal.comp
        ((C1X.linD_meas hA1 hdm' n).const_mul t)).mul_const _).cexp) (c := 1) fun w => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hΦb w
    have hi2 : Integrable (fun w => Φ w * Complex.exp
        (((t * C1X.microLinC E (Dg M w) n w : ℝ) : ℂ) * Complex.I)) μ :=
      C1X.int_of_bdd ((hΦ.mono hm le_rfl).mul ((Complex.measurable_ofReal.comp
        ((C1X.linD_meas hA1 ((hDg M).mono hm le_rfl) n).const_mul t)).mul_const _).cexp)
        (c := 1) fun w => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hΦb w
    rw [← integral_sub hi1 hi2]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (Eventually.of_forall fun w => norm_nonneg _) ibd
      (Eventually.of_forall hpt)).trans ?_
    rw [hint]
    have : μ.real Bx ≤ ε / 6 := hM1
    linarith
end UnstructuredDemand.C1

open UnstructuredDemand UnstructuredDemand.C1


open MeasureTheory ProbabilityTheory Filter Topology


theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
    (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA1 : Case1Assumption1 E μ)
    (d : Ω → Fin τ → Vec dm) (hd : ∀ t, Measurable[E.conditioning] (fun w ↦ d w t))
    (Φ : Ω → ℂ) (hΦ : Measurable[E.conditioning] Φ) (hΦb : ∀ w, ‖Φ w‖ ≤ 1) (t : ℝ) :
    Tendsto (fun n => ∫ w, Φ w * Complex.exp (((t * microLin E d n w : ℝ) : ℂ) * Complex.I) ∂μ)
      atTop (𝓝 (∫ w, Φ w * ((Real.exp (-(t ^ 2 * microVar E d w) / 2) : ℝ) : ℂ) ∂μ)) := by
  exact UnstructuredDemand.C1.micro_charFun (mΩ := mΩ) E μ hA1 d hd Φ hΦ hΦb t


