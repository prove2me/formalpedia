-- Prove2me | solution 1 for MFIrrev.Equilibrium.M_shift_functional
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T19:24:11.18752+00:00
-- url     : https://prove2.me/submissions/bb321c67-3d7b-479a-b74e-1c24f8ec991a

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
import Theorems.hex_36.hex_35.Thm_MFIrrev_Equilibrium_ito_riemann_dyadic

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrevMS
open MFIrrev.Equilibrium

section General
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma tim_sub2 {μ : Measure Ω} {f f' : ℕ → Ω → ℝ} {g g' : Ω → ℝ}
    (hf : TendstoInMeasure μ f atTop g) (hf' : TendstoInMeasure μ f' atTop g') :
    TendstoInMeasure μ (fun n ω => f n ω - f' n ω) atTop (fun ω => g ω - g' ω) := by
  rw [tendstoInMeasure_iff_dist] at hf hf' ⊢
  intro ε hε
  have h2 := (hf (ε / 2) (half_pos hε)).add (hf' (ε / 2) (half_pos hε))
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    (fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _))
  simp only [Set.mem_setOf_eq, mem_union, Real.dist_eq] at hω ⊢
  by_contra hc
  push_neg at hc
  have : |f n ω - f' n ω - (g ω - g' ω)| ≤ |f n ω - g ω| + |f' n ω - g' ω| := by
    rw [show f n ω - f' n ω - (g ω - g' ω) = (f n ω - g ω) - (f' n ω - g' ω) by ring]
    exact abs_sub _ _
  linarith [hc.1, hc.2]

/-- From countably many convergences in measure, one common subsequence converging a.e. -/
lemma diag_ae {ι : Type} [Countable ι] {μ : Measure Ω} {f : ι → ℕ → Ω → ℝ} {g : ι → Ω → ℝ}
    (h : ∀ q, TendstoInMeasure μ (f q) atTop (g q)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ q, ∀ᵐ ω ∂μ, Tendsto (fun l => f q (φ l) ω) atTop (𝓝 (g q ω)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨id, strictMono_id, fun q => isEmptyElim q⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  have hpos : ∀ l : ℕ, (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ l := fun l =>
    ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) l
  have hN : ∀ l : ℕ, ∃ N : ℕ, ∀ n, N ≤ n → ∀ i ∈ Finset.range (l + 1),
      μ {ω | ((1 : ℝ) / 2) ^ l ≤ dist (f (e i) n ω) (g (e i) ω)} < (2⁻¹ : ℝ≥0∞) ^ l := by
    intro l
    have : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (l + 1),
        μ {ω | ((1 : ℝ) / 2) ^ l ≤ dist (f (e i) n ω) (g (e i) ω)} < (2⁻¹ : ℝ≥0∞) ^ l := by
      rw [eventually_all_finset]
      intro i _
      have hi := (tendstoInMeasure_iff_dist.1 (h (e i))) (((1 : ℝ) / 2) ^ l) (by positivity)
      exact (tendsto_order.1 hi).2 _ (hpos l)
    exact eventually_atTop.1 this
  choose N hN using hN
  set φ : ℕ → ℕ := fun l => l + ∑ i ∈ Finset.range (l + 1), N i with hφ
  have hφN : ∀ l, N l ≤ φ l := fun l =>
    (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ l)).trans
      (Nat.le_add_left _ _)
  have hmono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun l => ?_
    simp only [hφ]
    rw [Finset.sum_range_succ _ (l + 1)]
    omega
  refine ⟨φ, hmono, fun q => ?_⟩
  obtain ⟨i0, rfl⟩ := he q
  set s : ℕ → Set Ω := fun l => if i0 ≤ l then
    {ω | ((1 : ℝ) / 2) ^ l ≤ dist (f (e i0) (φ l) ω) (g (e i0) ω)} else ∅ with hs
  have hsle : ∀ l, μ (s l) ≤ (2⁻¹ : ℝ≥0∞) ^ l := by
    intro l
    simp only [hs]
    split_ifs with hl
    · exact (hN l (φ l) (hφN l) i0 (Finset.mem_range.2 (Nat.lt_succ_of_le hl))).le
    · simp
  have hsum : ∑' l, μ (s l) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hsle)
    rw [ENNReal.tsum_geometric]
    refine ENNReal.inv_ne_top.2 ?_
    rw [ne_eq, tsub_eq_zero_iff_le, not_le]
    exact ENNReal.inv_lt_one.2 (by norm_num)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  filter_upwards [hω, eventually_ge_atTop i0] with l hl hil
  simp only [hs, if_pos hil, Set.mem_setOf_eq, not_le] at hl
  exact hl.le

end General

section Setting
variable {m : Params} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {S : Setting Ω}

/-- absolute dyadic Riemann sum of the Itô integral up to `j / 2^p` at level `n + p` -/
noncomputable def AS (m : Params) (S : Setting Ω) (n p j : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (2 ^ n * j), m.σ (S.ε ((i : ℝ≥0) / 2 ^ (n + p)) ω) *
    (S.B (((i : ℝ≥0) + 1) / 2 ^ (n + p)) ω - S.B ((i : ℝ≥0) / 2 ^ (n + p)) ω)

lemma grid_eq (n p L : ℕ) (x : ℝ≥0) :
    x * (2 : ℝ≥0) ^ L / (2 : ℝ≥0) ^ (n + (p + L)) = x / 2 ^ (n + p) := by
  rw [show n + (p + L) = (n + p) + L by ring, pow_add]
  exact mul_div_mul_right _ _ (pow_ne_zero _ two_ne_zero)

lemma AS_tendsto (hS : IsSetting m P S) (p j : ℕ) :
    TendstoInMeasure P (fun n => AS m S n p j) atTop (S.M ((j : ℝ≥0) / 2 ^ p)) := by
  have hj : j ≤ 2 ^ (p + j) :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))
  have h := ito_riemann_dyadic m P S hS ((2 : ℝ≥0) ^ j) (p + j) j hj
  have e1 : (j : ℝ≥0) * (2 : ℝ≥0) ^ j / (2 : ℝ≥0) ^ (p + j) = (j : ℝ≥0) / 2 ^ p := by
    rw [pow_add]; exact mul_div_mul_right _ _ (pow_ne_zero _ two_ne_zero)
  simp only [grid_eq, e1] at h
  exact h

/-- the shifted paths after time `s` -/
noncomputable def shiftP (S : Setting Ω) (s : ℝ≥0) (ω : Ω) : (ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2) :=
  (fun u => S.B (s + u) ω - S.B s ω, fun u => S.ε (s + u) ω)

/-- Riemann functional on path space -/
noncomputable def RF (m : Params) (n b p : ℕ) (q : (ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2)) : ℝ :=
  ∑ i ∈ Finset.range (2 ^ n * b), m.σ (q.2 ((i : ℝ≥0) / 2 ^ (n + p))) *
    (q.1 (((i : ℝ≥0) + 1) / 2 ^ (n + p)) - q.1 ((i : ℝ≥0) / 2 ^ (n + p)))

lemma RF_meas (m : Params) (n b p : ℕ) : Measurable (RF m n b p) := by
  unfold RF
  refine Finset.measurable_sum _ fun i _ => ?_
  refine Measurable.mul ?_ (((measurable_pi_apply _).comp measurable_fst).sub
    ((measurable_pi_apply _).comp measurable_fst))
  exact (measurable_of_countable (fun e : Fin 2 => m.σ e)).comp
    ((measurable_pi_apply _).comp measurable_snd)

lemma idx_eq (n p a k : ℕ) :
    ((2 ^ n * a + k : ℕ) : ℝ≥0) / 2 ^ (n + p) = (a : ℝ≥0) / 2 ^ p + (k : ℝ≥0) / 2 ^ (n + p) := by
  apply NNReal.eq
  push_cast
  rw [pow_add]
  field_simp

lemma idx_eq' (n p a k : ℕ) :
    (((2 ^ n * a + k : ℕ) : ℝ≥0) + 1) / 2 ^ (n + p) =
      (a : ℝ≥0) / 2 ^ p + ((k : ℝ≥0) + 1) / 2 ^ (n + p) := by
  apply NNReal.eq
  push_cast
  rw [pow_add]
  field_simp
  ring

lemma RF_shift (m : Params) (S : Setting Ω) (n a b p : ℕ) (ω : Ω) :
    RF m n b p (shiftP S ((a : ℝ≥0) / 2 ^ p) ω) = AS m S n p (a + b) ω - AS m S n p a ω := by
  unfold RF AS shiftP
  rw [show 2 ^ n * (a + b) = 2 ^ n * a + 2 ^ n * b by ring, Finset.sum_range_add, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only
  rw [idx_eq, idx_eq']
  ring

lemma RF_tendsto (hS : IsSetting m P S) (a b p : ℕ) :
    TendstoInMeasure P (fun n ω => RF m n b p (shiftP S ((a : ℝ≥0) / 2 ^ p) ω)) atTop
      (fun ω => S.M (((a + b : ℕ) : ℝ≥0) / 2 ^ p) ω - S.M ((a : ℝ≥0) / 2 ^ p) ω) := by
  have h := tim_sub2 (AS_tendsto hS p (a + b)) (AS_tendsto hS p a)
  simp only [← RF_shift] at h
  exact h

lemma dy_eq (a p l : ℕ) (hl : p ≤ l) :
    ((a * 2 ^ (l - p) : ℕ) : ℝ≥0) / 2 ^ l = (a : ℝ≥0) / 2 ^ p := by
  apply NNReal.eq
  push_cast
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Nat.add_sub_cancel_left, pow_add]
  field_simp

lemma dy_add (a c l : ℕ) :
    ((a + c : ℕ) : ℝ≥0) / 2 ^ l = (a : ℝ≥0) / 2 ^ l + (c : ℝ≥0) / 2 ^ l := by
  push_cast; exact add_div _ _ _

/-- The Itô integral is a measurable functional of the driving paths, compatible with shifts
at dyadic times. -/
theorem M_shift_main (hS : IsSetting m P S) :
    ∃ Mf : (ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2) → ℝ≥0 → ℝ, Measurable Mf ∧
      ∀ a p : ℕ, ∀ᵐ ω ∂P, ∀ r : ℝ≥0,
        S.M ((a : ℝ≥0) / 2 ^ p + r) ω - S.M ((a : ℝ≥0) / 2 ^ p) ω =
          Mf (shiftP S ((a : ℝ≥0) / 2 ^ p) ω) r := by
  obtain ⟨φ, -, hφ⟩ := diag_ae (ι := ℕ × ℕ × ℕ) (μ := P)
    (f := fun q n ω => RF m n q.2.1 q.2.2 (shiftP S ((q.1 : ℝ≥0) / 2 ^ q.2.2) ω))
    (g := fun q ω => S.M (((q.1 + q.2.1 : ℕ) : ℝ≥0) / 2 ^ q.2.2) ω - S.M ((q.1 : ℝ≥0) / 2 ^ q.2.2) ω)
    (fun q => RF_tendsto hS q.1 q.2.1 q.2.2)
  set MD : (ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2) → ℕ → ℕ → ℝ :=
    fun y c l => limUnder atTop (fun k => RF m (φ k) c l y) with hMD
  have hMDm : ∀ c l, Measurable (fun y => MD y c l) := fun c l =>
    (StronglyMeasurable.limUnder (fun k => (RF_meas m (φ k) c l).stronglyMeasurable)).measurable
  set Mf : (ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2) → ℝ≥0 → ℝ :=
    fun y r => limUnder atTop (fun l : ℕ => MD y ⌈(r : ℝ) * 2 ^ l⌉₊ l) with hMf
  refine ⟨Mf, measurable_pi_lambda _ fun r =>
    (StronglyMeasurable.limUnder (fun l => (hMDm _ l).stronglyMeasurable)).measurable, ?_⟩
  intro a p
  have hall : ∀ᵐ ω ∂P, ∀ l c : ℕ, p ≤ l →
      MD (shiftP S ((a : ℝ≥0) / 2 ^ p) ω) c l =
        S.M ((a : ℝ≥0) / 2 ^ p + (c : ℝ≥0) / 2 ^ l) ω - S.M ((a : ℝ≥0) / 2 ^ p) ω := by
    rw [ae_all_iff]; intro l
    rw [ae_all_iff]; intro c
    by_cases hl : p ≤ l
    · filter_upwards [hφ (a * 2 ^ (l - p), c, l)] with ω hω
      intro _
      rw [dy_eq a p l hl, dy_add, dy_eq a p l hl] at hω
      exact hω.limUnder_eq
    · exact Eventually.of_forall fun ω h => absurd h hl
  filter_upwards [hall] with ω hω r
  have hcont : Continuous fun u : ℝ≥0 => S.M u ω := hS.2.2.2.2.2.2.2.2.1 ω
  -- dyadic approximations from above
  have hd : Tendsto (fun l : ℕ => ((⌈(r : ℝ) * 2 ^ l⌉₊ : ℕ) : ℝ≥0) / 2 ^ l) atTop (𝓝 r) := by
    rw [← NNReal.tendsto_coe]
    have hup : ∀ l : ℕ, (r : ℝ) ≤ (((⌈(r : ℝ) * 2 ^ l⌉₊ : ℕ) : ℝ≥0) / 2 ^ l : ℝ≥0) := by
      intro l
      push_cast
      rw [le_div_iff₀ (by positivity)]
      exact Nat.le_ceil _
    have hlo : ∀ l : ℕ, ((((⌈(r : ℝ) * 2 ^ l⌉₊ : ℕ) : ℝ≥0) / 2 ^ l : ℝ≥0) : ℝ) ≤
        (r : ℝ) + 1 / 2 ^ l := by
      intro l
      push_cast
      rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have hT : Tendsto (fun l : ℕ => (r : ℝ) + 1 / 2 ^ l) atTop (𝓝 (r : ℝ)) := by
      have := (tendsto_const_nhds (x := (r : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT hup hlo
  have hlim : Tendsto (fun l : ℕ => MD (shiftP S ((a : ℝ≥0) / 2 ^ p) ω) ⌈(r : ℝ) * 2 ^ l⌉₊ l)
      atTop (𝓝 (S.M ((a : ℝ≥0) / 2 ^ p + r) ω - S.M ((a : ℝ≥0) / 2 ^ p) ω)) := by
    have h1 : Tendsto (fun l : ℕ => S.M ((a : ℝ≥0) / 2 ^ p +
        ((⌈(r : ℝ) * 2 ^ l⌉₊ : ℕ) : ℝ≥0) / 2 ^ l) ω - S.M ((a : ℝ≥0) / 2 ^ p) ω) atTop
        (𝓝 (S.M ((a : ℝ≥0) / 2 ^ p + r) ω - S.M ((a : ℝ≥0) / 2 ^ p) ω)) :=
      ((hcont.tendsto _).comp (tendsto_const_nhds.add hd)).sub tendsto_const_nhds
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop p] with l hl
    exact (hω l _ hl).symm
  exact hlim.limUnder_eq.symm

end Setting

end MFIrrevMS

open MeasureTheory ProbabilityTheory Filter Set MFIrrev.Equilibrium in
theorem solution (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hS : IsSetting m P S) :
    ∃ Mf : (ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2) → ℝ≥0 → ℝ, Measurable Mf ∧
      ∀ a p : ℕ, ∀ᵐ ω ∂P, ∀ r : ℝ≥0,
        S.M ((a : ℝ≥0) / 2 ^ p + r) ω - S.M ((a : ℝ≥0) / 2 ^ p) ω =
          Mf (fun u => S.B ((a : ℝ≥0) / 2 ^ p + u) ω - S.B ((a : ℝ≥0) / 2 ^ p) ω,
            fun u => S.ε ((a : ℝ≥0) / 2 ^ p + u) ω) r :=
  MFIrrevMS.M_shift_main hS
