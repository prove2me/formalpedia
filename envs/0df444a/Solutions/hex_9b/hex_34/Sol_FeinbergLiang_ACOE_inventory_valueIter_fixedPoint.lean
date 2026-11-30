-- Prove2me | solution 1 for FeinbergLiang.ACOE.inventory_valueIter_fixedPoint
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:26:04.102806+00:00
-- url     : https://prove2.me/submissions/22103d3d-7f2c-4da0-af59-c9b0b95b9c76

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
import Theorems.hex_d1.hex_20.Thm_FeinbergLiang_ACOE_inventory_basic
import Theorems.hex_a6.hex_25.Thm_FeinbergLiang_ACOE_KConvex_of_min_attained
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace FLA_FP
open FeinbergLiang.ACOE


lemma lsc_lintegral_shift (μ : Measure ℝ) (f : ℝ → ℝ≥0∞) (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun y => ∫⁻ d, f (y - d) ∂μ) := by
  have hfm : Measurable f := hf.measurable
  rw [lowerSemicontinuous_iff_le_liminf]
  intro y
  calc ∫⁻ d, f (y - d) ∂μ ≤ ∫⁻ d, liminf (fun y' => f (y' - d)) (𝓝 y) ∂μ := by
        apply lintegral_mono
        intro d
        have h1 := hf.le_liminf (y - d)
        have h2 : Tendsto (fun y' : ℝ => y' - d) (𝓝 y) (𝓝 (y - d)) :=
          (continuous_id.sub continuous_const).tendsto y
        exact h1.trans (h2.liminf_le_liminf_comp)
    _ ≤ liminf (fun y' => ∫⁻ d, f (y' - d) ∂μ) (𝓝 y) :=
        lintegral_liminf_le (fun y' => hfm.comp (measurable_const.sub measurable_id))


lemma nnreal_subseq (a : ℕ → ℝ≥0) (R : ℝ≥0) (ha : ∀ n, a n ≤ R) :
    ∃ a₀ : ℝ≥0, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 a₀) := by
  obtain ⟨a₀, -, φ, hφ, h⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := R)).tendsto_subseq
    (x := a) (fun n => ⟨bot_le, ha n⟩)
  exact ⟨a₀, φ, hφ, h⟩


lemma attain_lsc (F : ℝ → ℝ≥0 → ℝ≥0∞) (hF : LowerSemicontinuous (fun p : ℝ × ℝ≥0 => F p.1 p.2))
    (c : ℝ) (hc : 0 < c) (hco : ∀ x (a : ℝ≥0), ENNReal.ofReal (c * a) ≤ F x a) :
    (∀ x, ∃ a, F x a = ⨅ a', F x a') ∧ LowerSemicontinuous (fun x => ⨅ a, F x a) := by
  have key : ∀ (t : ℝ≥0∞), t ≠ ⊤ → ∀ (x : ℕ → ℝ) (a : ℕ → ℝ≥0) (x₀ : ℝ),
      Tendsto x atTop (𝓝 x₀) → (∀ n, F (x n) (a n) ≤ t) → ∃ a₀, F x₀ a₀ ≤ t := by
    intro t ht x a x₀ hx hFa
    have hb : ∀ n, a n ≤ (t.toReal / c).toNNReal := by
      intro n
      have h1 := (hco (x n) (a n)).trans (hFa n)
      have h2 : c * a n ≤ t.toReal := by
        have := ENNReal.toReal_mono ht h1
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (div_nonneg ENNReal.toReal_nonneg hc.le)]
      rw [le_div_iff₀ hc]; linarith
    obtain ⟨a₀, φ, hφ, hlim⟩ := nnreal_subseq a _ hb
    refine ⟨a₀, ?_⟩
    have hcl := hF.isClosed_preimage t
    have hT : Tendsto (fun n => (x (φ n), a (φ n))) atTop (𝓝 (x₀, a₀)) :=
      (hx.comp hφ.tendsto_atTop).prodMk_nhds hlim
    exact hcl.mem_of_tendsto hT (Eventually.of_forall fun n => hFa (φ n))
  constructor
  · intro x
    by_cases hm : (⨅ a', F x a') = ⊤
    · exact ⟨0, le_antisymm (by rw [hm]; exact le_top) (iInf_le _ _)⟩
    · set m := ⨅ a', F x a'
      have hlt : ∀ n : ℕ, ∃ a, F x a < m + ((n : ℝ≥0∞) + 1)⁻¹ := by
        intro n
        have : m < m + ((n : ℝ≥0∞) + 1)⁻¹ := ENNReal.lt_add_right hm (by simp)
        exact iInf_lt_iff.mp this
      choose a ha using hlt
      have hall : ∀ k : ℕ, ∃ a₀, F x a₀ ≤ m + ((k : ℝ≥0∞) + 1)⁻¹ := by
        intro k
        refine key (m + ((k : ℝ≥0∞) + 1)⁻¹) (by simp [hm]) (fun _ => x) (fun n => a (n + k)) x
          tendsto_const_nhds (fun n => (ha (n + k)).le.trans ?_)
        gcongr
        exact_mod_cast Nat.le_add_left k n
      choose b hb using hall
      have hb1 : ∀ k, F x (b k) ≤ m + 1 := fun k => (hb k).trans (by gcongr; simp)
      obtain ⟨a₀, -⟩ := key (m + 1) (by simp [hm]) (fun _ => x) b x tendsto_const_nhds hb1
      have hbd : ∀ k, b k ≤ ((m + 1).toReal / c).toNNReal := by
        intro k
        have h1 := (hco x (b k)).trans (hb1 k)
        have h2 : c * b k ≤ (m + 1).toReal := by
          have := ENNReal.toReal_mono (by simp [hm]) h1
          rwa [ENNReal.toReal_ofReal (by positivity)] at this
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (div_nonneg ENNReal.toReal_nonneg hc.le)]
        rw [le_div_iff₀ hc]; linarith
      obtain ⟨a₁, φ, hφ, hlim⟩ := nnreal_subseq b _ hbd
      refine ⟨a₁, le_antisymm ?_ (iInf_le _ _)⟩
      refine le_of_forall_pos_le_add ?_
      intro ε hε
      obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (ne_of_gt hε)
      have hcl := hF.isClosed_preimage (m + ((k : ℝ≥0∞) + 1)⁻¹)
      have hT : Tendsto (fun n => (x, b (φ n))) atTop (𝓝 (x, a₁)) :=
        tendsto_const_nhds.prodMk_nhds hlim
      have hmem : F x a₁ ≤ m + ((k : ℝ≥0∞) + 1)⁻¹ := by
        refine hcl.mem_of_tendsto hT (eventually_atTop.2 ⟨k, fun n hn => ?_⟩)
        show F x (b (φ n)) ≤ _
        refine (hb (φ n)).trans ?_
        gcongr
        exact_mod_cast (hn.trans (hφ.id_le n))
      refine hmem.trans ?_
      gcongr
      refine le_trans ?_ hk.le
      gcongr
      exact le_self_add
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro t
    by_cases ht : t = ⊤
    · simp [ht]
    apply IsSeqClosed.isClosed
    intro x x₀ hxs hx
    simp only [Set.mem_preimage, Set.mem_Iic] at hxs ⊢
    have hlt : ∀ n : ℕ, ∃ a, F (x n) a ≤ t + ((n : ℝ≥0∞) + 1)⁻¹ := by
      intro n
      by_cases htop : (⨅ a, F (x n) a) = ⊤
      · exact absurd (htop ▸ hxs n) (by simpa using ht)
      have : (⨅ a, F (x n) a) < t + ((n : ℝ≥0∞) + 1)⁻¹ :=
        lt_of_le_of_lt (hxs n) (ENNReal.lt_add_right ht (by simp))
      obtain ⟨a, ha⟩ := iInf_lt_iff.mp this
      exact ⟨a, ha.le⟩
    choose a ha using hlt
    refine le_of_forall_pos_le_add ?_
    intro ε hε
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (ne_of_gt hε)
    obtain ⟨a₀, h₀⟩ := key (t + ((k : ℝ≥0∞) + 1)⁻¹) (by simp [ht]) (fun n => x (n + k))
      (fun n => a (n + k)) x₀ (hx.comp (tendsto_add_atTop_nat k)) (fun n => (ha (n + k)).trans (by
        gcongr; exact_mod_cast Nat.le_add_left k n))
    refine (iInf_le _ a₀).trans (h₀.trans ?_)
    gcongr
    refine le_trans ?_ hk.le
    gcongr
    exact le_self_add


section Inv
variable (D : InventoryData)

noncomputable def Lf (y : ℝ) : ℝ := ∫ d, D.h (y - d) ∂D.μ

lemma cost_eq (x : ℝ) (a : ℝ≥0) : (inventoryMDP D).cost x a =
    ENNReal.ofReal (D.K * (if 0 < a then 1 else 0) + D.cbar * (a : ℝ) + Lf D (x + a)) := rfl

lemma Lf_nonneg (y : ℝ) : 0 ≤ Lf D y := (inventory_basic D).2.2.2.2.1 y
lemma Lf_cont : Continuous (Lf D) := (inventory_basic D).2.2.1
lemma Lf_conv : ConvexOn ℝ Set.univ (Lf D) := (inventory_basic D).2.2.2.1
lemma int_id : Integrable (fun d : ℝ => d) D.μ := (inventory_basic D).2.2.2.2.2.2.1

lemma ae_nonneg : ∀ᵐ d ∂D.μ, 0 ≤ d := by
  rw [ae_iff]
  have : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by ext a; simp
  rw [this]; exact D.demand_nonneg

noncomputable def ED : ℝ := ∫ d, d ∂D.μ

lemma ED_nonneg : 0 ≤ ED D := integral_nonneg_of_ae (ae_nonneg D)

lemma exists_delta : ∃ δ : ℝ, 0 < δ ∧ 0 < D.μ (Set.Ici δ) := by
  by_contra h
  push Not at h
  have h0 : ∀ n : ℕ, D.μ (Set.Ici (1 / ((n : ℝ) + 1))) = 0 := fun n =>
    le_antisymm (h _ (by positivity)) bot_le
  have hsub : Set.Ioi (0 : ℝ) ⊆ ⋃ n : ℕ, Set.Ici (1 / ((n : ℝ) + 1)) := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (Set.mem_Ioi.mp hx)
    exact Set.mem_iUnion.2 ⟨n, Set.mem_Ici.2 hn.le⟩
  have := measure_mono_null hsub (measure_iUnion_null h0)
  exact (ne_of_gt D.demand_pos) this

noncomputable def δ0 : ℝ := (exists_delta D).choose
lemma δ0_pos : 0 < δ0 D := (exists_delta D).choose_spec.1
noncomputable def p0 : ℝ := (D.μ (Set.Ici (δ0 D))).toReal
lemma p0_pos : 0 < p0 D :=
  ENNReal.toReal_pos (ne_of_gt (exists_delta D).choose_spec.2) (measure_ne_top _ _)
lemma p0_le_one : p0 D ≤ 1 := by
  unfold p0
  have := prob_le_one (μ := D.μ) (s := Set.Ici (δ0 D))
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)

noncomputable def Rf (t : ℝ) : ℝ := t / (δ0 D * p0 D) + 1 / p0 D + 1
noncomputable def AL (z : ℝ) : ℝ := max (Lf D 0) (Lf D z) + D.cbar * ED D
noncomputable def Acon (β : ℝ) : ℝ := (D.K + Lf D 0 + D.cbar * ED D) / (1 - β)
noncomputable def Breal (β z : ℝ) : ℝ :=
  if z ≤ 0 then Acon D β - D.cbar * z else Acon D β + Rf D z * AL D z
noncomputable def Bf (β : ℝ) (z : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Breal D β z)

lemma AL_nonneg (z : ℝ) : 0 ≤ AL D z := by
  unfold AL
  have := Lf_nonneg D 0
  have := mul_nonneg D.cbar_pos.le (ED_nonneg D)
  have := le_max_left (Lf D 0) (Lf D z)
  linarith

lemma AL_mono {z y : ℝ} (hz : 0 ≤ z) (hzy : z ≤ y) : AL D z ≤ AL D y := by
  unfold AL
  have : Lf D z ≤ max (Lf D 0) (Lf D y) :=
    (Lf_conv D).le_max_of_mem_Icc (Set.mem_univ _) (Set.mem_univ _) ⟨hz, hzy⟩
  have : max (Lf D 0) (Lf D z) ≤ max (Lf D 0) (Lf D y) := max_le (le_max_left _ _) this
  linarith

lemma Rf_ge (t : ℝ) (ht : 0 ≤ t) : 1 / p0 D + 1 ≤ Rf D t := by
  unfold Rf
  have : 0 ≤ t / (δ0 D * p0 D) := div_nonneg ht (mul_pos (δ0_pos D) (p0_pos D)).le
  linarith

lemma Rf_mono {s t : ℝ} (h : s ≤ t) : Rf D s ≤ Rf D t := by
  unfold Rf
  have : s / (δ0 D * p0 D) ≤ t / (δ0 D * p0 D) :=
    div_le_div_of_nonneg_right h (mul_pos (δ0_pos D) (p0_pos D)).le
  linarith

lemma Acon_nonneg {β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) : 0 ≤ Acon D β := by
  unfold Acon
  apply div_nonneg _ (by linarith [hβ.2])
  have := Lf_nonneg D 0
  have := mul_nonneg D.cbar_pos.le (ED_nonneg D)
  linarith [D.K_nonneg]

lemma Breal_nonneg {β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) (z : ℝ) : 0 ≤ Breal D β z := by
  unfold Breal
  have hA := Acon_nonneg D hβ
  split_ifs with h
  · nlinarith [D.cbar_pos]
  · have := Rf_ge D z (by linarith)
    have := AL_nonneg D z
    have : 0 ≤ Rf D z := by linarith [one_div_pos.2 (p0_pos D)]
    positivity

lemma Breal_shift_bound {β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) (y d : ℝ) (hd : 0 ≤ d) :
    Breal D β (y - d) ≤ Acon D β + D.cbar * d + (D.cbar * |y| + Rf D |y| * AL D |y|) := by
  have hc := D.cbar_pos
  have hRy : 0 ≤ Rf D |y| := by linarith [Rf_ge D |y| (abs_nonneg y), one_div_pos.2 (p0_pos D)]
  have hRA : 0 ≤ Rf D |y| * AL D |y| := mul_nonneg hRy (AL_nonneg D _)
  unfold Breal
  split_ifs with h
  · have : -y ≤ |y| := neg_le_abs y
    nlinarith
  · push Not at h
    have hy : y = |y| := (abs_of_pos (by linarith)).symm
    have h1 : AL D (y - d) ≤ AL D |y| := AL_mono D h.le (by rw [← hy]; linarith)
    have h2 : Rf D (y - d) ≤ Rf D |y| := Rf_mono D (by rw [← hy]; linarith)
    have h3 : 0 ≤ Rf D (y - d) := by
      linarith [Rf_ge D (y - d) h.le, one_div_pos.2 (p0_pos D)]
    have : Rf D (y - d) * AL D (y - d) ≤ Rf D |y| * AL D |y| :=
      mul_le_mul h2 h1 (AL_nonneg D _) hRy
    nlinarith [abs_nonneg y]

lemma integrable_affine (a b : ℝ) : Integrable (fun d : ℝ => a + b * d) D.μ :=
  (integrable_const a).add ((int_id D).const_mul b)

lemma integral_affine (a b : ℝ) : ∫ d, (a + b * d) ∂D.μ = a + b * ED D := by
  rw [integral_add (integrable_const a) ((int_id D).const_mul b), integral_const_mul]
  simp [ED]

lemma Bf_lint_lt_top {β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) (y : ℝ) :
    ∫⁻ d, Bf D β (y - d) ∂D.μ < ⊤ := by
  have hint := integrable_affine D (Acon D β + (D.cbar * |y| + Rf D |y| * AL D |y|)) D.cbar
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hint.lintegral_lt_top
  filter_upwards [ae_nonneg D] with d hd
  apply ENNReal.ofReal_le_ofReal
  have := Breal_shift_bound D hβ y d hd
  linarith


noncomputable def Phi (β : ℝ) (f : ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal β * ∫⁻ d, f (y - d) ∂D.μ
noncomputable def Fop (β : ℝ) (f : ℝ → ℝ≥0∞) (x : ℝ) (a : ℝ≥0) : ℝ≥0∞ :=
  (inventoryMDP D).cost x a + Phi D β f (x + a)
noncomputable def Tb (β : ℝ) (f : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ := ⨅ a : ℝ≥0, Fop D β f x a

lemma Tb_mono (β : ℝ) {f g : ℝ → ℝ≥0∞} (h : ∀ x, f x ≤ g x) (x : ℝ) :
    Tb D β f x ≤ Tb D β g x := by
  unfold Tb Fop Phi
  gcongr with a
  exact h _

lemma Fop_coer (β : ℝ) (f : ℝ → ℝ≥0∞) (x : ℝ) (a : ℝ≥0) :
    ENNReal.ofReal (D.cbar * a) ≤ Fop D β f x a := by
  unfold Fop
  refine le_trans ?_ le_self_add
  rw [cost_eq]
  apply ENNReal.ofReal_le_ofReal
  have := Lf_nonneg D (x + a)
  have : 0 ≤ D.K * (if 0 < a then 1 else 0) := by
    split_ifs <;> simp [D.K_nonneg]
  linarith

lemma Fop_lsc (β : ℝ) (hβ : 0 ≤ β) (f : ℝ → ℝ≥0∞) (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun p : ℝ × ℝ≥0 => Fop D β f p.1 p.2) := by
  have h1 : (fun p : ℝ × ℝ≥0 => Fop D β f p.1 p.2) = fun p =>
      ({q : ℝ × ℝ≥0 | 0 < q.2}.indicator (fun _ => ENNReal.ofReal D.K) p +
        ENNReal.ofReal (D.cbar * (p.2 : ℝ) + Lf D (p.1 + p.2))) +
      ENNReal.ofReal β * ∫⁻ d, f (p.1 + p.2 - d) ∂D.μ := by
    funext p
    unfold Fop Phi
    rw [cost_eq]
    congr 1
    have hc : 0 ≤ D.cbar * (p.2 : ℝ) + Lf D (p.1 + p.2) :=
      add_nonneg (mul_nonneg D.cbar_pos.le p.2.2) (Lf_nonneg D _)
    by_cases hp : 0 < p.2
    · rw [Set.indicator_of_mem (by exact hp), if_pos hp, mul_one, add_assoc,
        ENNReal.ofReal_add D.K_nonneg hc]
    · rw [Set.indicator_of_notMem (by exact hp), if_neg hp, mul_zero, zero_add, zero_add]
  rw [h1]
  refine LowerSemicontinuous.add (LowerSemicontinuous.add ?_ ?_) ?_
  · exact (isOpen_lt continuous_const continuous_snd).lowerSemicontinuous_indicator bot_le
  · exact (ENNReal.continuous_ofReal.comp ((continuous_const.mul
      (NNReal.continuous_coe.comp continuous_snd)).add ((Lf_cont D).comp
        (continuous_fst.add (NNReal.continuous_coe.comp continuous_snd))))).lowerSemicontinuous
  · have hl := (lsc_lintegral_shift D.μ f hf).comp
      (continuous_fst.add (NNReal.continuous_coe.comp continuous_snd) : Continuous
        (fun p : ℝ × ℝ≥0 => p.1 + (p.2 : ℝ)))
    exact (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_lowerSemicontinuous hl
      (fun _ _ h => mul_le_mul_of_nonneg_left h bot_le)

lemma Bf_integral_zero {β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    ∫⁻ d, Bf D β (0 - d) ∂D.μ = ENNReal.ofReal (Acon D β + D.cbar * ED D) := by
  rw [← integral_affine, ofReal_integral_eq_lintegral_ofReal (integrable_affine D _ _)]
  · apply lintegral_congr_ae
    filter_upwards [ae_nonneg D] with d hd
    unfold Bf Breal
    rw [if_pos (by linarith)]
    congr 1; ring
  · filter_upwards [ae_nonneg D] with d hd
    have := Acon_nonneg D hβ
    have := D.cbar_pos
    simp only [Pi.zero_apply]; positivity

lemma TB_le {β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) (x : ℝ) : Tb D β (Bf D β) x ≤ Bf D β x := by
  have hβ0 := hβ.1
  have hA := Acon_nonneg D hβ
  have hED := ED_nonneg D
  have hc := D.cbar_pos
  have hAeq : (1 - β) * Acon D β = D.K + Lf D 0 + D.cbar * ED D := by
    unfold Acon; field_simp [show (1 - β) ≠ 0 by linarith [hβ.2]]
  have hβED : 0 ≤ (1 - β) * (D.cbar * ED D) := mul_nonneg (by linarith [hβ.2]) (by positivity)
  by_cases hx : x ≤ 0
  · set a : ℝ≥0 := (-x).toNNReal
    have ha : (a : ℝ) = -x := Real.coe_toNNReal _ (by linarith)
    refine (iInf_le _ a).trans ?_
    unfold Fop Phi
    rw [cost_eq, ha, show x + -x = 0 by ring, Bf_integral_zero D hβ]
    have hite : D.K * (if 0 < a then 1 else 0) ≤ D.K := by
      split_ifs <;> simp [D.K_nonneg]
    have hite0 : 0 ≤ D.K * (if 0 < a then 1 else 0) := by
      split_ifs <;> simp [D.K_nonneg]
    have hL0 := Lf_nonneg D 0
    rw [← ENNReal.ofReal_mul hβ0, ← ENNReal.ofReal_add (by nlinarith) (by positivity)]
    unfold Bf Breal
    rw [if_pos hx]
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  · push Not at hx
    refine (iInf_le _ (0 : ℝ≥0)).trans ?_
    unfold Fop Phi
    rw [cost_eq]
    simp only [NNReal.coe_zero, add_zero, lt_self_iff_false, if_false, mul_zero, zero_add]
    set g : ℝ → ℝ := fun d => Acon D β + D.cbar * d + (AL D x * Rf D x -
      AL D x / p0 D * (Set.Ici (δ0 D)).indicator 1 d)
    have hind_int : Integrable ((Set.Ici (δ0 D)).indicator (1 : ℝ → ℝ)) D.μ :=
      (integrable_const (1:ℝ)).indicator measurableSet_Ici
    have hgi : Integrable g D.μ :=
      (integrable_affine D _ _).add ((integrable_const _).sub (hind_int.const_mul _))
    have hRx := Rf_ge D x hx.le
    have hALx := AL_nonneg D x
    have hp := p0_pos D
    have hgint : ∫ d, g d ∂D.μ = Acon D β + D.cbar * ED D + AL D x * (Rf D x - 1) := by
      have e1 : ∫ d, g d ∂D.μ = ∫ d, (Acon D β + D.cbar * d) ∂D.μ + (AL D x * Rf D x -
          AL D x / p0 D * ∫ d, (Set.Ici (δ0 D)).indicator 1 d ∂D.μ) := by
        have hi2 : Integrable (fun d => AL D x * Rf D x -
            AL D x / p0 D * (Set.Ici (δ0 D)).indicator 1 d) D.μ :=
          (integrable_const _).sub (hind_int.const_mul _)
        have e2 : ∫ d, (AL D x * Rf D x - AL D x / p0 D * (Set.Ici (δ0 D)).indicator 1 d) ∂D.μ
            = AL D x * Rf D x - AL D x / p0 D * ∫ d, (Set.Ici (δ0 D)).indicator 1 d ∂D.μ := by
          rw [integral_sub (integrable_const _) (hind_int.const_mul _), integral_const,
            integral_const_mul (AL D x / p0 D)]
          simp
        simp only [g]
        rw [integral_add (integrable_affine D _ _) hi2, e2]
      rw [e1, integral_affine, integral_indicator_one measurableSet_Ici]
      have : D.μ.real (Set.Ici (δ0 D)) = p0 D := rfl
      rw [this]
      field_simp
    have hle : ∫⁻ d, Bf D β (x - d) ∂D.μ ≤ ENNReal.ofReal (∫ d, g d ∂D.μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hgi]
      · apply lintegral_mono_ae
        filter_upwards [ae_nonneg D] with d hd
        apply ENNReal.ofReal_le_ofReal
        show Breal D β (x - d) ≤ g d
        have hind : (Set.Ici (δ0 D)).indicator (1 : ℝ → ℝ) d ≤ 1 := by
          simp only [Set.indicator]; split_ifs <;> simp
        have hind0 : 0 ≤ (Set.Ici (δ0 D)).indicator (1 : ℝ → ℝ) d := by
          simp only [Set.indicator]; split_ifs <;> simp
        have hk : 0 ≤ Rf D x - 1 / p0 D * (Set.Ici (δ0 D)).indicator 1 d := by
          have : 1 / p0 D * (Set.Ici (δ0 D)).indicator 1 d ≤ 1 / p0 D := by
            have := one_div_pos.2 hp
            nlinarith
          linarith
        have hgform : g d = Acon D β + D.cbar * d + AL D x * (Rf D x - 1 / p0 D *
            (Set.Ici (δ0 D)).indicator 1 d) := by
          simp only [g]; field_simp
        rw [hgform]
        unfold Breal
        split_ifs with h
        · have : 0 ≤ AL D x * (Rf D x - 1 / p0 D * (Set.Ici (δ0 D)).indicator 1 d) :=
            mul_nonneg hALx hk
          nlinarith
        · push Not at h
          have h1 : AL D (x - d) ≤ AL D x := AL_mono D h.le (by linarith)
          have hR0 : 0 ≤ Rf D (x - d) := by
            linarith [Rf_ge D (x - d) h.le, one_div_pos.2 hp]
          have h2 : Rf D (x - d) ≤ Rf D x - 1 / p0 D * (Set.Ici (δ0 D)).indicator 1 d := by
            by_cases hdδ : δ0 D ≤ d
            · rw [Set.indicator_of_mem (Set.mem_Ici.2 hdδ)]
              simp only [Pi.one_apply, mul_one]
              unfold Rf
              have hδp := mul_pos (δ0_pos D) hp
              have : (x - d) / (δ0 D * p0 D) ≤ (x - δ0 D) / (δ0 D * p0 D) :=
                div_le_div_of_nonneg_right (by linarith) hδp.le
              have e : (x - δ0 D) / (δ0 D * p0 D) = x / (δ0 D * p0 D) - 1 / p0 D := by
                rw [sub_div, div_mul_cancel_left₀ (δ0_pos D).ne', one_div]
              linarith
            · push Not at hdδ
              rw [Set.indicator_of_notMem (by simpa using hdδ)]
              simp only [mul_zero, sub_zero]
              exact Rf_mono D (by linarith)
          have : Rf D (x - d) * AL D (x - d) ≤
              (Rf D x - 1 / p0 D * (Set.Ici (δ0 D)).indicator 1 d) * AL D x :=
            mul_le_mul h2 h1 (AL_nonneg D _) (by linarith)
          nlinarith [mul_nonneg D.cbar_pos.le hd]
      · filter_upwards [ae_nonneg D] with d hd
        show 0 ≤ g d
        have hind : (Set.Ici (δ0 D)).indicator (1 : ℝ → ℝ) d ≤ 1 := by
          simp only [Set.indicator]; split_ifs <;> simp
        have : AL D x / p0 D * (Set.Ici (δ0 D)).indicator 1 d ≤ AL D x / p0 D := by
          have : 0 ≤ AL D x / p0 D := div_nonneg hALx hp.le
          nlinarith
        have : AL D x / p0 D ≤ AL D x * Rf D x := by
          rw [div_le_iff₀ hp]
          have : 1 ≤ Rf D x * p0 D := by
            have := (div_le_iff₀ hp).1 (show 1 / p0 D ≤ Rf D x by linarith)
            linarith
          nlinarith
        simp only [g]
        nlinarith [mul_nonneg D.cbar_pos.le hd]
    rw [hgint] at hle
    have hLx := Lf_nonneg D x
    have hS : 0 ≤ Acon D β + D.cbar * ED D + AL D x * (Rf D x - 1) := by
      have : 0 ≤ Rf D x - 1 := by linarith [one_div_pos.2 hp]
      positivity
    calc ENNReal.ofReal (Lf D x) + ENNReal.ofReal β * ∫⁻ d, Bf D β (x - d) ∂D.μ
        ≤ ENNReal.ofReal (Lf D x) + ENNReal.ofReal β *
            ENNReal.ofReal (Acon D β + D.cbar * ED D + AL D x * (Rf D x - 1)) := by
          gcongr
      _ = ENNReal.ofReal (Lf D x + β * (Acon D β + D.cbar * ED D + AL D x * (Rf D x - 1))) := by
          rw [← ENNReal.ofReal_mul hβ0, ← ENNReal.ofReal_add hLx (by positivity)]
      _ ≤ Bf D β x := by
          unfold Bf Breal
          rw [if_neg (by linarith)]
          apply ENNReal.ofReal_le_ofReal
          have : β * (Acon D β + D.cbar * ED D + AL D x * (Rf D x - 1)) ≤
              Acon D β + D.cbar * ED D + AL D x * (Rf D x - 1) := by nlinarith [hβ.2]
          have : Lf D x + D.cbar * ED D ≤ AL D x := by
            unfold AL; linarith [le_max_right (Lf D 0) (Lf D x)]
          nlinarith


lemma ite_nonneg' (a : ℝ≥0) : 0 ≤ D.K * (if 0 < a then 1 else 0) := by
  split_ifs <;> simp [D.K_nonneg]

lemma cost_arg_nonneg (x : ℝ) (a : ℝ≥0) :
    0 ≤ D.K * (if 0 < a then 1 else 0) + D.cbar * (a : ℝ) + Lf D (x + a) := by
  exact add_nonneg (add_nonneg (ite_nonneg' D a) (mul_nonneg D.cbar_pos.le a.2)) (Lf_nonneg D (x + a))

def Good (β : ℝ) (f : ℝ → ℝ≥0∞) : Prop :=
  LowerSemicontinuous f ∧ (∀ x, f x ≤ Bf D β x) ∧ KConvex D.K (fun x => (f x).toReal)

noncomputable def Ig (f : ℝ → ℝ≥0∞) (y : ℝ) : ℝ := ∫ d, (f (y - d)).toReal ∂D.μ

section Good
variable {D} {β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) {f : ℝ → ℝ≥0∞} (hg : Good D β f)
include hβ hg

lemma good_fin (x : ℝ) : f x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hg.2.1 x)

lemma good_lint (y : ℝ) : ∫⁻ d, f (y - d) ∂D.μ ≠ ⊤ :=
  (lt_of_le_of_lt (lintegral_mono fun d => hg.2.1 _) (Bf_lint_lt_top D hβ y)).ne

lemma good_meas_shift (y : ℝ) : Measurable (fun d => f (y - d)) :=
  hg.1.measurable.comp (measurable_const.sub measurable_id)

lemma good_int (y : ℝ) : Integrable (fun d => (f (y - d)).toReal) D.μ :=
  integrable_toReal_of_lintegral_ne_top (good_meas_shift hβ hg y).aemeasurable (good_lint hβ hg y)

lemma good_Phi (y : ℝ) : Phi D β f y = ENNReal.ofReal (β * Ig D f y) := by
  unfold Phi Ig
  rw [integral_toReal (good_meas_shift hβ hg y).aemeasurable
    (ae_of_all _ fun d => lt_top_iff_ne_top.2 (good_fin hβ hg _)), ENNReal.ofReal_mul hβ.1,
    ENNReal.ofReal_toReal (good_lint hβ hg y)]

omit hβ hg in
lemma Ig_nonneg (f : ℝ → ℝ≥0∞) (y : ℝ) : 0 ≤ Ig D f y :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg

lemma good_Fop (x : ℝ) (a : ℝ≥0) : Fop D β f x a = ENNReal.ofReal (D.K * (if 0 < a then 1 else 0)
    + D.cbar * (a : ℝ) + Lf D (x + a) + β * Ig D f (x + a)) := by
  unfold Fop
  rw [cost_eq, good_Phi hβ hg, ← ENNReal.ofReal_add (cost_arg_nonneg D x a)
    (mul_nonneg hβ.1 (Ig_nonneg _ _))]

lemma Ig_KConvex : KConvex D.K (Ig D f) := by
  intro x y hxy l hl0 hl1
  unfold Ig
  have hi := good_int hβ hg
  have hA : Integrable (fun d => (1 - l) * (f (x - d)).toReal + l * (f (y - d)).toReal) D.μ :=
    ((hi x).const_mul _).add ((hi y).const_mul _)
  have hB : Integrable (fun d => (1 - l) * (f (x - d)).toReal + l * (f (y - d)).toReal
      + l * D.K) D.μ := hA.add (integrable_const _)
  calc ∫ d, (f ((1 - l) * x + l * y - d)).toReal ∂D.μ
      ≤ ∫ d, ((1 - l) * (f (x - d)).toReal + l * (f (y - d)).toReal + l * D.K) ∂D.μ := by
        refine integral_mono (hi _) hB ?_
        intro d
        have e : (1 - l) * x + l * y - d = (1 - l) * (x - d) + l * (y - d) := by ring
        show (f ((1 - l) * x + l * y - d)).toReal ≤ _
        rw [e]
        exact hg.2.2 (x - d) (y - d) (by linarith) l hl0 hl1
    _ = (1 - l) * ∫ d, (f (x - d)).toReal ∂D.μ + l * ∫ d, (f (y - d)).toReal ∂D.μ
          + l * D.K := by
        rw [integral_add hA (integrable_const _),
          integral_add ((hi x).const_mul _) ((hi y).const_mul _), integral_const_mul,
          integral_const_mul, integral_const]
        simp

lemma G_KConvex : KConvex D.K (fun y => D.cbar * y + Lf D y + β * Ig D f y) := by
  intro x y hxy l hl0 hl1
  have hL := (Lf_conv D).2 (Set.mem_univ x) (Set.mem_univ y)
    (show (0:ℝ) ≤ 1 - l by linarith) hl0.le (by ring)
  simp only [smul_eq_mul] at hL
  have hI := Ig_KConvex hβ hg x y hxy l hl0 hl1
  have h3 := mul_le_mul_of_nonneg_left hI hβ.1
  have h4 : β * (l * D.K) ≤ l * D.K := by
    have := mul_nonneg hl0.le D.K_nonneg
    nlinarith [hβ.2]
  simp only
  nlinarith

end Good

lemma Fop_mono (β : ℝ) {f g : ℝ → ℝ≥0∞} (h : ∀ x, f x ≤ g x) (x : ℝ) (a : ℝ≥0) :
    Fop D β f x a ≤ Fop D β g x a := by
  unfold Fop Phi
  gcongr with d
  exact h _

lemma step {β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) {f : ℝ → ℝ≥0∞} (hg : Good D β f) :
    Good D β (Tb D β f) ∧ ∀ x, ∃ a, Tb D β f x = Fop D β f x a := by
  obtain ⟨hatt, hlsc⟩ := attain_lsc (Fop D β f) (Fop_lsc D β hβ.1 f hg.1) D.cbar D.cbar_pos
    (Fop_coer D β f)
  refine ⟨⟨hlsc, fun x => (Tb_mono D β hg.2.1 x).trans (TB_le D hβ x), ?_⟩,
    fun x => (hatt x).imp fun a h => h.symm⟩
  set G := fun y => D.cbar * y + Lf D y + β * Ig D f y with hG
  have hGK : KConvex D.K G := G_KConvex hβ hg
  set f' := fun x => (Tb D β f x).toReal + D.cbar * x with hf'
  have key : ∀ x (a : ℝ≥0), f' x ≤ D.K * (if 0 < a then 1 else 0) + G (x + a) := by
    intro x a
    have h1 : Tb D β f x ≤ Fop D β f x a := iInf_le _ a
    rw [good_Fop hβ hg] at h1
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal (add_nonneg (cost_arg_nonneg D x a)
      (mul_nonneg hβ.1 (Ig_nonneg _ _)))] at h2
    simp only [f', G]
    linarith
  have keq : ∀ x, ∃ a : ℝ≥0, f' x = D.K * (if 0 < a then 1 else 0) + G (x + a) := by
    intro x
    obtain ⟨a, ha⟩ := hatt x
    refine ⟨a, ?_⟩
    have h1 : Tb D β f x = Fop D β f x a := ha.symm
    rw [good_Fop hβ hg] at h1
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_ofReal (add_nonneg (cost_arg_nonneg D x a)
      (mul_nonneg hβ.1 (Ig_nonneg _ _)))] at h2
    simp only [f', G]
    rw [h2]; push_cast; ring
  have hf'K : KConvex D.K f' := by
    refine KConvex_of_min_attained D.K D.K_nonneg G f' hGK ?_ ?_ ?_
    · intro x
      have := key x 0
      simpa using this
    · intro x y hxy
      have := key x (y - x).toNNReal
      rw [Real.coe_toNNReal _ (by linarith), show x + (y - x) = y by ring] at this
      have := ite_nonneg' D (y - x).toNNReal
      have : D.K * (if 0 < (y - x).toNNReal then 1 else 0) ≤ D.K := by
        split_ifs <;> simp [D.K_nonneg]
      linarith
    · intro x
      obtain ⟨a, ha⟩ := keq x
      by_cases h0 : 0 < a
      · right; exact ⟨x + a, by linarith [a.2], by rw [ha, if_pos h0, mul_one]⟩
      · left
        have : a = 0 := le_antisymm (not_lt.mp h0) bot_le
        rw [ha, if_neg h0, this]; simp
  intro x y hxy l hl0 hl1
  have := hf'K x y hxy l hl0 hl1
  simp only [f'] at this
  linarith

lemma good_zero {β : ℝ} : Good D β (fun _ => 0) := by
  refine ⟨lowerSemicontinuous_const, fun x => bot_le, ?_⟩
  intro x y _ l hl0 _
  simp only [ENNReal.toReal_zero, mul_zero, add_zero, zero_add]
  exact mul_nonneg hl0.le D.K_nonneg

noncomputable def Wseq (β : ℝ) : ℕ → ℝ → ℝ≥0∞
  | 0 => fun _ => 0
  | n + 1 => Tb D β (Wseq β n)

lemma W_good {β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) : ∀ n, Good D β (Wseq D β n)
  | 0 => good_zero D
  | n + 1 => (step D hβ (W_good hβ n)).1

lemma W_mono {β : ℝ} : ∀ n x, Wseq D β n x ≤ Wseq D β (n + 1) x
  | 0 => fun _ => bot_le
  | n + 1 => fun x => Tb_mono D β (W_mono n) x

lemma W_monotone {β : ℝ} : Monotone (Wseq D β) := by
  apply monotone_nat_of_le_succ
  intro n x
  exact W_mono D n x

noncomputable def Vf (β : ℝ) (x : ℝ) : ℝ≥0∞ := ⨆ n, Wseq D β n x

lemma V_good {β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) : Good D β (Vf D β) := by
  refine ⟨lowerSemicontinuous_iSup (fun n => (W_good D hβ n).1),
    fun x => iSup_le fun n => (W_good D hβ n).2.1 x, ?_⟩
  have hfin : ∀ z, Vf D β z ≠ ⊤ := fun z =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le fun n => (W_good D hβ n).2.1 z)
  have ht : ∀ z, Tendsto (fun n => (Wseq D β n z).toReal) atTop (𝓝 (Vf D β z).toReal) := by
    intro z
    have hm : Monotone (fun n => Wseq D β n z) := fun n m h => W_monotone D h z
    exact (ENNReal.tendsto_toReal (hfin z)).comp (tendsto_atTop_iSup hm)
  intro x y hxy l hl0 hl1
  exact le_of_tendsto_of_tendsto' (ht _) ((((ht x).const_mul (1 - l)).add
    ((ht y).const_mul l)).add_const (l * D.K))
    (fun n => (W_good D hβ n).2.2 x y hxy l hl0 hl1)

lemma V_le_Fop {β : ℝ} (x : ℝ) (a : ℝ≥0) : Vf D β x ≤ Fop D β (Vf D β) x a := by
  apply iSup_le
  intro n
  cases n with
  | zero => exact bot_le
  | succ n =>
    exact (iInf_le _ a).trans (Fop_mono D β (fun z => le_iSup (fun n => Wseq D β n z) n) x a)

lemma V_attain {β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) (x : ℝ) :
    ∃ a : ℝ≥0, Fop D β (Vf D β) x a ≤ Vf D β x := by
  have hatt := fun N => (step D hβ (W_good D hβ N)).2 x
  choose a ha using hatt
  have hVB : Vf D β x ≤ Bf D β x := (V_good D hβ).2.1 x
  have hb : ∀ N, a N ≤ (Breal D β x / D.cbar).toNNReal := by
    intro N
    have h1 : ENNReal.ofReal (D.cbar * a N) ≤ Bf D β x :=
      (Fop_coer D β _ x (a N)).trans ((ha N).symm.le.trans
        ((le_iSup (fun n => Wseq D β n x) (N + 1)).trans hVB))
    have h2 := (ENNReal.ofReal_le_ofReal_iff (Breal_nonneg D hβ x)).1 h1
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (div_nonneg (Breal_nonneg D hβ x)
      D.cbar_pos.le), le_div_iff₀ D.cbar_pos]
    linarith
  obtain ⟨a₀, φ, hφ, hlim⟩ := nnreal_subseq a _ hb
  refine ⟨a₀, ?_⟩
  have hjb : ∀ M j, M ≤ j → Fop D β (Wseq D β M) x (a (φ j)) ≤ Vf D β x := by
    intro M j hj
    calc Fop D β (Wseq D β M) x (a (φ j)) ≤ Fop D β (Wseq D β (φ j)) x (a (φ j)) :=
          Fop_mono D β (fun z => W_monotone D (hj.trans (hφ.id_le j)) z) x _
      _ = Wseq D β (φ j + 1) x := (ha (φ j)).symm
      _ ≤ Vf D β x := le_iSup (fun n => Wseq D β n x) _
  have hM : ∀ M, Fop D β (Wseq D β M) x a₀ ≤ Vf D β x := by
    intro M
    have hl := LowerSemicontinuous.comp (g := fun b : ℝ≥0 => (x, b))
      (Fop_lsc D β hβ.1 _ (W_good D hβ M).1) (continuous_const.prodMk continuous_id)
    have hc := hl.isClosed_preimage (Vf D β x)
    have hmem : a₀ ∈ ((fun p : ℝ × ℝ≥0 => Fop D β (Wseq D β M) p.1 p.2) ∘
        (fun b : ℝ≥0 => (x, b))) ⁻¹' Set.Iic (Vf D β x) := by
      refine hc.mem_of_tendsto hlim (eventually_atTop.2 ⟨M, fun j hj => ?_⟩)
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_Iic]
      exact hjb M j hj
    simpa only [Set.mem_preimage, Function.comp_apply, Set.mem_Iic] using hmem
  have hmeas : ∀ M, Measurable (fun d => Wseq D β M (x + a₀ - d)) := fun M =>
    (W_good D hβ M).1.measurable.comp (measurable_const.sub measurable_id)
  have heq : Fop D β (Vf D β) x a₀ = ⨆ M, Fop D β (Wseq D β M) x a₀ := by
    unfold Fop Phi Vf
    rw [lintegral_iSup hmeas (fun n m h d => W_monotone D h _), ENNReal.mul_iSup,
      ENNReal.add_iSup]
  rw [heq]
  exact iSup_le hM

lemma Fop_q (β : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) (x : ℝ) (a : ℝ≥0) :
    (inventoryMDP D).cost x a + ENNReal.ofReal β * ∫⁻ y, f y ∂((inventoryMDP D).q (x, a))
      = Fop D β f x a := by
  rw [(inventory_basic D).2.1 x a f hf]
  rfl

end Inv

end FLA_FP

open FLA_FP FeinbergLiang.ACOE

theorem solution (D : InventoryData) (β : ℝ) (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    ∃ (W : ℕ → ℝ → ℝ≥0∞) (V : ℝ → ℝ≥0∞),
      (∀ N, Measurable (W N)) ∧ (∀ x, W 0 x = 0) ∧
      (∀ N x (a : ℝ≥0), W (N + 1) x ≤ (inventoryMDP D).cost x a +
          ENNReal.ofReal β * ∫⁻ y, W N y ∂((inventoryMDP D).q (x, a))) ∧
      (∀ x, V x ≤ ⨆ N, W N x) ∧
      Measurable V ∧ LowerSemicontinuous V ∧ (∀ x, V x ≠ ⊤) ∧
      KConvex D.K (fun x => (V x).toReal) ∧
      (∀ x (a : ℝ≥0), V x ≤ (inventoryMDP D).cost x a +
          ENNReal.ofReal β * ∫⁻ y, V y ∂((inventoryMDP D).q (x, a))) ∧
      (∀ x, ∃ a : ℝ≥0, V x = (inventoryMDP D).cost x a +
          ENNReal.ofReal β * ∫⁻ y, V y ∂((inventoryMDP D).q (x, a))) := by
  have hWg := W_good D hβ
  have hVg := V_good D hβ
  refine ⟨Wseq D β, Vf D β, fun N => (hWg N).1.measurable, fun x => rfl, ?_, fun x => le_rfl,
    hVg.1.measurable, hVg.1, fun x => good_fin hβ hVg x, hVg.2.2, ?_, ?_⟩
  · intro N x a
    rw [Fop_q D β (hWg N).1.measurable]
    exact iInf_le _ a
  · intro x a
    rw [Fop_q D β hVg.1.measurable]
    exact V_le_Fop D x a
  · intro x
    obtain ⟨a, ha⟩ := V_attain D hβ x
    exact ⟨a, by rw [Fop_q D β hVg.1.measurable]; exact le_antisymm (V_le_Fop D x a) ha⟩

