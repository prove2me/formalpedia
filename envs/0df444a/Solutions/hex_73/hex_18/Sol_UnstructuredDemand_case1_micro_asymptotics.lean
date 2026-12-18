-- Prove2me | solution 1 for UnstructuredDemand.case1_micro_asymptotics
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:37:47.729515+00:00
-- url     : https://prove2.me/submissions/50fbee91-0532-430d-b5f2-8a2f2c1629ea

import Definitions.hex_81.hex_8e.Def_UnstructuredDemand_Case1

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

-- ===== Solutions/P2K/K1.lean =====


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

-- ===== Solutions/P2K/K2.lean =====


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

-- ===== Solutions/P2K/K3.lean =====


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

-- ===== Solutions/P2K/K4.lean =====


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
  -- a.e. decomposition
  have hdec : ∀ i, ∀ᵐ w ∂μ, h (X i w) - φ w = Z i w + R i w := by
    intro i
    have h1 : μ[fun w => h (X i w) | m] =ᵐ[μ] μ[s i | m] + μ[r i | m] := by
      have e : (fun w => h (X i w)) = s i + r i := by funext w; simp [hr]
      rw [e]; exact condExp_add (hsI i) (hrI i) m
    filter_upwards [hφ i, h1] with w hw1 hw2
    rw [hw1, hw2]; simp only [Pi.add_apply, hZ, hR, hr]; ring
  have hdecN : ∀ᵐ w ∂μ, ∀ i ∈ Finset.range N, h (X i w) - φ w = Z i w + R i w := by
    rw [Filter.eventually_all_finset]; exact fun i _ => hdec i
  -- orthogonality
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
  -- combine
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

-- ===== Solutions/P2K/K5.lean =====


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

-- ===== Solutions/P2K/K6.lean =====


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

-- ===== Solutions/P2/Alg.lean =====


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
  -- two nonnegative quadratic forms
  have h1 := hVp (ct - V⁻¹.mulVec (G.mulVec lv))
  have h2 := fun t => hWp t (d t - (W t)⁻¹.mulVec ((M t).mulVec lv))
  rw [quad_sub V hVs, quad_inv V hVs hVu, dot_inv V hVu] at h1
  have h2' : ∀ t, 0 ≤ quadForm (W t) (d t) - 2 * dotProduct (d t) ((M t).mulVec lv) +
      quadForm (W t)⁻¹ ((M t).mulVec lv) := fun t => by
    have := h2 t
    rwa [quad_sub (W t) (hWs t), quad_inv (W t) (hWs t) (hWu t), dot_inv (W t) (hWu t)] at this
  have hsum := Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) => h2' t
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  -- the constraint in terms of `ct`
  have hcon : G.transpose.mulVec ct + ∑ t, (M t).transpose.mulVec (d t) = h := by
    rw [sub_eq_zero] at hcd
    rw [hct, hh, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec, ← hcd]; abel
  -- `λ ⬝ H λ`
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
  -- `ct` expansion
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

-- ===== Solutions/P2/Var.lean =====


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

-- ===== Solutions/P2K/K7.lean =====


open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace UnstructuredDemand.P2K

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}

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

-- ===== Solutions/P2K/K8.lean =====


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
  · -- conditional second moment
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
    -- expand the centred product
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

-- ===== Solutions/P2K/K9.lean =====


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

-- ===== Solutions/P2K/K10.lean =====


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
  -- assemble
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

-- ===== Solutions/P2K/MicroSol.lean =====

open MeasureTheory Filter UnstructuredDemand

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (dγ dz dm dMarket τ : ℕ)
    (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (hA1 : Case1Assumption1 E μ) (t : Fin τ) :
    (∀ j : Fin dm, ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      μ {w | K ≤ |Real.sqrt (n : ℝ) * (microBar E n t w j - E.microModel t E.γ0 w j)|} ≤
        ENNReal.ofReal η) ∧
    (∀ j k : Fin dm, InProbability μ (fun n w ↦ case1VHatMicro E n t w j k)
      (fun w ↦ E.r t * E.microCov t w j k)) := by
  obtain ⟨F⟩ := P2K.microFacts E μ hA1
  refine ⟨fun j η hη => P2K.micro_tight hA1 F t j η hη, fun j k => ?_⟩
  exact P2K.tim_of_TP (P2K.micro_cov_tp hA1 F t j k)

