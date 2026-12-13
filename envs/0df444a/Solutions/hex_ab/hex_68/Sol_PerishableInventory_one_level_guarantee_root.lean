-- Prove2me | solution 1 for PerishableInventory.one_level_guarantee_root
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-13T18:51:39.704126+00:00
-- url     : https://prove2.me/submissions/cc806151-bd30-495e-8dc3-d01f55889eb8

import Mathlib
import Definitions.hex_72.hex_da.Def_perishable_inventory_calibration
import Theorems.hex_ae.hex_ea.Thm_PerishableInventory_fixed_block_guarantee_root
import Theorems.hex_59.hex_00.Thm_PerishableInventory_fixed_root_facts
import Theorems.hex_eb.hex_25.Thm_PerishableInventory_packing_recursion
import Theorems.hex_86.hex_b8.Thm_PerishableInventory_demandEnv_nonempty
import Theorems.hex_1c.hex_b0.Thm_PerishableInventory_newsvendor_lower_bound

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open PerishableInventory

/-! Sketch for `one_level_guarantee_root` (Theorem 1). It reduces the theorem to the OPEN items
`fixed_block_guarantee_root` (eq. (8)) and `fixed_root_facts`, plus the PROVED items
`packing_recursion`, `demandEnv_nonempty` and `newsvendor_lower_bound`.
Below, `ψ(z) = e (1 - z) z^(z/(1-z))` is always written out in full. -/

/-! ## The root function `ψ` -/

lemma olg_psi_contOn (a b : ℝ) (ha : 0 < a) (hb : b < 1) :
    ContinuousOn (fun z : ℝ => Real.exp 1 * (1 - z) * z ^ (z / (1 - z))) (Set.Icc a b) := by
  intro z hz
  have hz0 : 0 < z := ha.trans_le hz.1
  have hz1 : z < 1 := hz.2.trans_lt hb
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.mul
  · exact continuousAt_const.mul (continuousAt_const.sub continuousAt_id)
  · apply ContinuousAt.rpow continuousAt_id
    · exact continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by simp; linarith)
    · left; exact hz0.ne'

/-- `ψ < 1` close to `1`, since `ψ(z) ≤ e (1 - z)`. -/
lemma olg_psi_near_one (y : ℝ) (hy1 : y < 1) :
    ∃ y' : ℝ, y ≤ y' ∧ y' < 1 ∧
      Real.exp 1 * (1 - y') * y' ^ (y' / (1 - y')) < 1 := by
  obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ (1 - y) / 2 ∧ δ ≤ 1 / 4 :=
    ⟨min ((1 - y) / 2) (1 / 4), lt_min (by linarith) (by norm_num), min_le_left _ _,
      min_le_right _ _⟩
  refine ⟨1 - δ, by linarith, by linarith, ?_⟩
  have hpos : 0 ≤ 1 - δ := by linarith
  have h1 : 1 - (1 - δ) = δ := by ring
  have hrp : (1 - δ) ^ ((1 - δ) / δ) ≤ 1 :=
    Real.rpow_le_one hpos (by linarith) (div_nonneg hpos hδ0.le)
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  rw [h1]
  calc Real.exp 1 * δ * (1 - δ) ^ ((1 - δ) / δ) ≤ Real.exp 1 * δ * 1 := by
        apply mul_le_mul_of_nonneg_left hrp; positivity
    _ < 1 := by nlinarith

/-- If `x` is the only root of `ψ = 1` in `(0, 1)`, then `ψ < 1` on `(x, 1)` (by the IVT). -/
lemma olg_psi_lt_one (x : ℝ) (hx0 : 0 < x)
    (huniq : ∀ z : ℝ, (0 < z ∧ z < 1) ∧ Real.exp 1 * (1 - z) * z ^ (z / (1 - z)) = 1 →
      z = x)
    (y : ℝ) (hxy : x < y) (hy1 : y < 1) : Real.exp 1 * (1 - y) * y ^ (y / (1 - y)) < 1 := by
  by_contra H
  push Not at H
  obtain ⟨y', hyy', hy'1, hψy'⟩ := olg_psi_near_one y hy1
  have hivt := intermediate_value_Icc' hyy' (olg_psi_contOn y y' (hx0.trans hxy) hy'1)
  obtain ⟨z, hz, hψz⟩ := hivt ⟨hψy'.le, H⟩
  have := huniq z ⟨⟨(hx0.trans hxy).trans_le hz.1, hz.2.trans_lt hy'1⟩, hψz⟩
  linarith [hz.1]

/-- For `a < 1` some `L ≥ m` has `a ≤ (L - m + 1) / L`, and this ratio lies in `(0, 1]`. -/
lemma olg_exists_L (m : ℕ) (hm : 1 ≤ m) (a : ℝ) (ha : a < 1) :
    ∃ L : ℕ, m ≤ L ∧ 0 < ((L - m + 1 : ℕ) : ℝ) / L ∧
      ((L - m + 1 : ℕ) : ℝ) / L ≤ 1 ∧ a ≤ ((L - m + 1 : ℕ) : ℝ) / L := by
  obtain ⟨N, hN⟩ := exists_nat_gt (((m : ℝ) - 1) / (1 - a))
  have hL : m ≤ max N m := le_max_right _ _
  have hNL : (N : ℝ) ≤ ((max N m : ℕ) : ℝ) := by exact_mod_cast le_max_left N m
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmL : (m : ℝ) ≤ ((max N m : ℕ) : ℝ) := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < ((max N m : ℕ) : ℝ) := by linarith
  have hcast : ((max N m - m + 1 : ℕ) : ℝ) = ((max N m : ℕ) : ℝ) - m + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hL, Nat.cast_one]
  refine ⟨max N m, hL, ?_, ?_, ?_⟩
  · rw [hcast]; apply div_pos _ hLpos; linarith
  · rw [hcast, div_le_one hLpos]; linarith
  · rw [hcast, le_div_iff₀ hLpos]
    have h1 : 0 < 1 - a := by linarith
    have h2 : ((m : ℝ) - 1) / (1 - a) < ((max N m : ℕ) : ℝ) := lt_of_lt_of_le hN hNL
    rw [div_lt_iff₀ h1] at h2
    nlinarith

/-- If `ψ x = 1` and `x < y < 1`, some `L ≥ m` has its root `x_L` of
`ψ = (L - m + 1) / L` at most `y`. -/
lemma olg_root_le (m : ℕ) (hm : 1 ≤ m) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hψ : Real.exp 1 * (1 - x) * x ^ (x / (1 - x)) = 1)
    (hroot : ∀ c : ℝ, 0 < c → c ≤ 1 →
      ∃! z : ℝ, (0 < z ∧ z < 1) ∧ Real.exp 1 * (1 - z) * z ^ (z / (1 - z)) = c)
    (y : ℝ) (hxy : x < y) (hy1 : y < 1) :
    ∃ L : ℕ, m ≤ L ∧ ∃ xL : ℝ, (0 < xL ∧ xL < 1) ∧
      Real.exp 1 * (1 - xL) * xL ^ (xL / (1 - xL)) = ((L - m + 1 : ℕ) : ℝ) / L ∧
        xL ≤ y := by
  have huniq : ∀ z : ℝ, (0 < z ∧ z < 1) ∧ Real.exp 1 * (1 - z) * z ^ (z / (1 - z)) = 1 →
      z = x := by
    intro z hz
    obtain ⟨x0, -, hu⟩ := hroot 1 one_pos le_rfl
    rw [hu z hz, hu x ⟨⟨hx0, hx1⟩, hψ⟩]
  obtain ⟨L, hL, hc0, hc1, hcy⟩ :=
    olg_exists_L m hm _ (olg_psi_lt_one x hx0 huniq y hxy hy1)
  obtain ⟨xL, hxL, hxLu⟩ := hroot _ hc0 hc1
  refine ⟨L, hL, xL, hxL.1, hxL.2, ?_⟩
  by_contra H
  push Not at H
  have hivt := intermediate_value_Icc' hxy.le (olg_psi_contOn x y hx0 hy1)
  obtain ⟨z, hz, hψz⟩ := hivt ⟨hcy, by rw [hψ]; exact hc1⟩
  have := hxLu z ⟨⟨hx0.trans_le hz.1, hz.2.trans_lt hy1⟩, hψz⟩
  linarith [hz.2]

/-! ## Order facts in `ℝ≥0∞` -/

/-- Passing to the limit `y ↓ x` in `ofReal (1 - y) * A ≤ Bv`. -/
lemma olg_limit (A Bv : ℝ≥0∞) (x : ℝ) (hx1 : x < 1)
    (H : ∀ y, x < y → y < 1 → ENNReal.ofReal (1 - y) * A ≤ Bv) :
    ENNReal.ofReal (1 - x) * A ≤ Bv := by
  by_cases hA : A = ⊤
  · have h1 := H ((x + 1) / 2) (by linarith) (by linarith)
    have h2 : ENNReal.ofReal (1 - (x + 1) / 2) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (by linarith)).ne'
    rw [hA, ENNReal.mul_top h2, top_le_iff] at h1
    rw [h1]; exact le_top
  · have ht : Tendsto (fun y => ENNReal.ofReal (1 - y) * A) (𝓝[>] x)
        (𝓝 (ENNReal.ofReal (1 - x) * A)) := by
      apply ENNReal.Tendsto.mul_const _ (Or.inr hA)
      exact ((ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id)).tendsto
        x).mono_left nhdsWithin_le_nhds
    apply le_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsGT hx1] with y hy
    exact H y hy.1 hy.2

/-- The two conclusions from `ofReal (1 - x) * (C₁ - B) ≤ C* - B`. -/
lemma olg_final (A Cs Bb : ℝ≥0∞) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hBC : Bb ≤ Cs)
    (hCA : Cs ≤ A) (hB : Bb ≠ ⊤) (hstar : ENNReal.ofReal (1 - x) * (A - Bb) ≤ Cs - Bb) :
    A - Cs ≤ ENNReal.ofReal x * (A - Bb) ∧
      A - Bb ≤ ENNReal.ofReal (1 / (1 - x)) * (Cs - Bb) := by
  constructor
  · by_cases hA : A = ⊤
    · rw [hA, ENNReal.top_sub hB, ENNReal.mul_top (ENNReal.ofReal_pos.2 hx0).ne']
      exact le_top
    · have hCs : Cs ≠ ⊤ := ne_top_of_le_ne_top hA hCA
      have hAB : A - Bb ≠ ⊤ := ENNReal.sub_ne_top hA
      rw [← ENNReal.toReal_le_toReal (ENNReal.sub_ne_top hA)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAB)]
      rw [ENNReal.toReal_sub_of_le hCA hA, ENNReal.toReal_mul, ENNReal.toReal_ofReal hx0.le,
        ENNReal.toReal_sub_of_le (hBC.trans hCA) hA]
      have := ENNReal.toReal_mono (ENNReal.sub_ne_top hCs) hstar
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
        ENNReal.toReal_sub_of_le (hBC.trans hCA) hA, ENNReal.toReal_sub_of_le hBC hCs] at this
      nlinarith
  · have e : ENNReal.ofReal (1 / (1 - x)) * ENNReal.ofReal (1 - x) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_cancel₀ (by linarith),
        ENNReal.ofReal_one]
    calc A - Bb = ENNReal.ofReal (1 / (1 - x)) * ENNReal.ofReal (1 - x) * (A - Bb) := by
          rw [e, one_mul]
      _ = ENNReal.ofReal (1 / (1 - x)) * (ENNReal.ofReal (1 - x) * (A - Bb)) :=
          mul_assoc _ _ _
      _ ≤ ENNReal.ofReal (1 / (1 - x)) * (Cs - Bb) := mul_le_mul_right hstar _

/-! ## `C* ≤ C₁ ≤` the cost of any constant base stock -/

lemma olg_menu_le_avg (μ : Measure ℝ) (m : ℕ) (h p w : ℝ) (S : DemandEnv μ) (s : ℝ) :
    menuCost μ m h p w 1 ≤ avgCost S m h p w (fun _ _ => s) := by
  unfold menuCost
  exact iInf_le_of_le S (iInf_le_of_le {s} (iInf_le_of_le (Finset.card_singleton s).le
    (iInf_le_of_le ⟨fun _ _ => s, fun _ => measurable_const⟩
      (iInf_le_of_le (fun _ _ => Finset.mem_singleton_self s) le_rfl))))

lemma olg_opt_le_menu (μ : Measure ℝ) (m : ℕ) (h p w : ℝ) (K : ℕ) :
    optCost μ m h p w ≤ menuCost μ m h p w K := by
  unfold optCost menuCost
  exact le_iInf fun S => le_iInf fun T => le_iInf fun _ => le_iInf fun π => le_iInf fun _ =>
    iInf₂_le S π

/-! ## Continuity of the block objective `J_L` -/

lemma olg_cont_of_lip (f : ℝ → ℝ) (K : ℝ) (hf : ∀ s t, |f s - f t| ≤ K * |s - t|) :
    Continuous f :=
  (LipschitzWith.of_dist_le' (K := K) (fun s t => by
    simpa only [Real.dist_eq] using hf s t)).continuous

lemma olg_max0_lip (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rw [max_comm 0 a, max_comm 0 b]; exact abs_max_sub_max_le_abs a b 0

lemma olg_norm_int_le {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    (f : α → ℝ) (C : ℝ) (hf : ∀ a, |f a| ≤ C) : |∫ a, f a ∂P| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := P) (f := f) (C := C)
    (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact hf a)
  rw [Real.norm_eq_abs] at this
  simpa using this

/-- The one-period cost `g` is Lipschitz with constant `h + p`. -/
lemma olg_mismatch_lip (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (s t : ℝ) :
    |mismatch μ h p s - mismatch μ h p t| ≤ (h + p) * |s - t| := by
  have hint' : ∀ s : ℝ,
      Integrable (fun x : ℝ => h * max 0 (s - x) + p * max 0 (x - s)) μ := by
    intro s
    refine Integrable.mono'
      ((integrable_const ((h + p) * |s|)).add (hint.abs.const_mul (h + p)))
      (by fun_prop :
        Continuous fun x : ℝ => h * max 0 (s - x) + p * max 0 (x - s)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    have e1 : 0 ≤ max 0 (s - x) := le_max_left _ _
    have e2 : 0 ≤ max 0 (x - s) := le_max_left _ _
    have e3 : max 0 (s - x) ≤ |s| + |x| :=
      max_le (by positivity) (by linarith [le_abs_self s, neg_abs_le x])
    have e4 : max 0 (x - s) ≤ |s| + |x| :=
      max_le (by positivity) (by linarith [neg_abs_le s, le_abs_self x])
    rw [abs_of_nonneg (by positivity)]
    show _ ≤ (h + p) * |s| + (h + p) * |id x|
    simp only [id]
    nlinarith
  unfold mismatch
  rw [← integral_sub (hint' s) (hint' t)]
  apply olg_norm_int_le
  intro x
  have k1 := olg_max0_lip (s - x) (t - x)
  have k2 := olg_max0_lip (x - s) (x - t)
  have e1 : (s - x) - (t - x) = s - t := by ring
  have e2 : (x - s) - (x - t) = -(s - t) := by ring
  rw [e1] at k1
  rw [e2, abs_neg] at k2
  have e3 : h * max 0 (s - x) + p * max 0 (x - s) - (h * max 0 (t - x) + p * max 0 (x - t)) =
      h * (max 0 (s - x) - max 0 (t - x)) + p * (max 0 (x - s) - max 0 (x - t)) := by ring
  rw [e3]
  calc _ ≤ |h * (max 0 (s - x) - max 0 (t - x))| + |p * (max 0 (x - s) - max 0 (x - t))| :=
        abs_add_le _ _
    _ = h * |max 0 (s - x) - max 0 (t - x)| + p * |max 0 (x - s) - max 0 (x - t)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hh, abs_of_nonneg hp]
    _ ≤ h * |s - t| + p * |s - t| := by gcongr
    _ = (h + p) * |s - t| := by ring

/-- Pathwise, `|P_n(s) - P_n(t)| ≤ n |s - t|` (induction on `packing_recursion`). -/
lemma olg_packing_lip (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s t : ℝ) (n : ℕ) :
    |packing m n d (fun _ => s) - packing m n d (fun _ => t)| ≤ n * |s - t| := by
  obtain ⟨h0, h1, -⟩ := packing_recursion m hm d
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n m with hn | hn
    · rw [h0 _ n hn, h0 _ n hn, sub_self, abs_zero]; positivity
    · rw [h1 _ n hn, h1 _ n hn]
      have ha := ih (n - 1) (by omega)
      have hb := ih (n - m) (by omega)
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hc1 : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
      have hc2 : ((n - m : ℕ) : ℝ) + 1 ≤ n := by rw [Nat.cast_sub hn]; linarith
      have habs := abs_nonneg (s - t)
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
      · nlinarith
      · simp only [windowSurplus]
        rw [abs_le] at hb ⊢
        have h3 := neg_abs_le (s - t)
        have h4 := le_abs_self (s - t)
        have h5 : ((n - m : ℕ) : ℝ) * |s - t| + |s - t| ≤ n * |s - t| := by nlinarith
        constructor <;> linarith [hb.1, hb.2]

/-- `ω ↦ P_n(s)` is measurable (induction on `packing_recursion`). -/
lemma olg_packing_meas {Ω : Type*} [MeasurableSpace Ω] (m : ℕ) (hm : 1 ≤ m)
    (D : ℕ → Ω → ℝ) (hD : ∀ k, Measurable (D k)) (s : ℝ) (n : ℕ) :
    Measurable (fun ω => packing m n (fun k => D k ω) (fun _ => s)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n m with hn | hn
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => s)) = fun _ => 0 := by
        funext ω; exact (packing_recursion m hm _).1 _ n hn
      rw [e]; exact measurable_const
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => s)) = fun ω =>
          max (packing m (n - 1) (fun k => D k ω) (fun _ => s))
            (packing m (n - m) (fun k => D k ω) (fun _ => s) +
              (s - ∑ j ∈ Finset.range m, D (n - m + j) ω)) := by
        funext ω; rw [(packing_recursion m hm _).2.1 _ n hn]; rfl
      rw [e]
      exact (ih _ (by omega)).max ((ih _ (by omega)).add
        (measurable_const.sub (Finset.measurable_sum _ (fun j _ => hD _))))

/-- A pathwise Lipschitz family of measurable functions has a Lipschitz integral. If one member
is not integrable, none is, and all integrals vanish. -/
lemma olg_integral_lip {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : ℝ → Ω → ℝ) (K : ℝ) (hK : 0 ≤ K) (hmeas : ∀ s, Measurable (f s))
    (hlip : ∀ s t ω, |f s ω - f t ω| ≤ K * |s - t|) (s t : ℝ) :
    |∫ ω, f s ω ∂P - ∫ ω, f t ω ∂P| ≤ K * |s - t| := by
  have htr : ∀ s t, Integrable (f s) P → Integrable (f t) P := by
    intro s t hs
    refine Integrable.mono' (hs.abs.add (integrable_const (K * |s - t|)))
      (hmeas t).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    have h1 := hlip t s ω
    have h2 := abs_sub_abs_le_abs_sub (f t ω) (f s ω)
    rw [abs_sub_comm t s] at h1
    show |f t ω| ≤ |f s ω| + K * |s - t|
    linarith
  by_cases hs : Integrable (f s) P
  · have ht := htr s t hs
    rw [← integral_sub hs ht]
    exact olg_norm_int_le P _ _ (fun ω => hlip s t ω)
  · have ht : ¬ Integrable (f t) P := fun ht => hs (htr t s ht)
    rw [integral_undef hs, integral_undef ht, sub_self, abs_zero]
    positivity

lemma olg_J_cont {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (S : DemandEnv μ) (m L : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) :
    Continuous (fun s => blockObjective S m L h p w s) := by
  have hD : ∀ k, Measurable (S.D k) := fun k => (S.meas k).mono (S.𝓕.le (k + 1)) le_rfl
  have c1 : Continuous (fun s => mismatch μ h p s) :=
    olg_cont_of_lip _ (h + p) (olg_mismatch_lip μ hint h p hh hp)
  have c2 : Continuous (fun s => ∫ ω, packing m L (fun k => S.D k ω) (fun _ => s) ∂S.P) :=
    olg_cont_of_lip _ L (olg_integral_lip S.P
      (fun s ω => packing m L (fun k => S.D k ω) (fun _ => s)) L (Nat.cast_nonneg L)
      (fun s => olg_packing_meas m hm S.D hD s L) (fun s t ω => olg_packing_lip m hm _ s t L))
  unfold blockObjective
  exact c1.add (continuous_const.mul c2)

/-! ## The bound for a fixed block length `L` and the main theorem -/

/-- For `L ≥ m` and the root `x_L` of `ψ = (L - m + 1) / L`:
`ofReal (1 - x_L) * (C₁ - B) ≤ C* - B`. -/
lemma olg_star_L (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (L : ℕ) (hL : m ≤ L) (xL : ℝ) (hx0 : 0 < xL)
    (hx1 : xL < 1)
    (hψ : Real.exp 1 * (1 - xL) * xL ^ (xL / (1 - xL)) = ((L - m + 1 : ℕ) : ℝ) / L) :
    ENNReal.ofReal (1 - xL) * (menuCost μ m h p w 1 - ENNReal.ofReal (nvCost μ h p))
      ≤ optCost μ m h p w - ENNReal.ofReal (nvCost μ h p) := by
  have hz : 0 ≤ nvTarget μ h p := Real.sInf_nonneg (fun y hy => hy.1)
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hz)
    (olg_J_cont hint S m L hm h p w hh.le hp.le).continuousOn
  have hmin' : ∀ s ∈ Set.Icc 0 (nvTarget μ h p),
      blockObjective S m L h p w s₀ ≤ blockObjective S m L h p w s := isMinOn_iff.mp hmin
  obtain ⟨h1, h2⟩ := fixed_block_guarantee_root μ hμ hint m hm h p w hh hp hw S L hL xL
    hx0 hx1 hψ s₀ hs₀ hmin'
  calc ENNReal.ofReal (1 - xL) * (menuCost μ m h p w 1 - ENNReal.ofReal (nvCost μ h p))
      ≤ ENNReal.ofReal (1 - xL) *
          ENNReal.ofReal (blockObjective S m L h p w s₀ - nvCost μ h p) :=
        mul_le_mul_right ((tsub_le_tsub_right (olg_menu_le_avg μ m h p w S s₀) _).trans h1) _
    _ ≤ _ := h2

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hψ : Real.exp 1 * (1 - x) * x ^ (x / (1 - x)) = 1) :
    menuCost μ m h p w 1 - optCost μ m h p w
        ≤ ENNReal.ofReal x * (menuCost μ m h p w 1 - ENNReal.ofReal (nvCost μ h p)) ∧
      menuCost μ m h p w 1 - ENNReal.ofReal (nvCost μ h p)
        ≤ ENNReal.ofReal (1 / (1 - x)) *
            (optCost μ m h p w - ENNReal.ofReal (nvCost μ h p)) := by
  obtain ⟨S⟩ := demandEnv_nonempty μ
  have hroot : ∀ c : ℝ, 0 < c → c ≤ 1 →
      ∃! z : ℝ, (0 < z ∧ z < 1) ∧ Real.exp 1 * (1 - z) * z ^ (z / (1 - z)) = c :=
    fixed_root_facts.1
  have hBC := newsvendor_lower_bound μ hμ hint m hm h p w hh hp hw
  have hCA := olg_opt_le_menu μ m h p w 1
  have hY : ∀ y, x < y → y < 1 →
      ENNReal.ofReal (1 - y) * (menuCost μ m h p w 1 - ENNReal.ofReal (nvCost μ h p))
        ≤ optCost μ m h p w - ENNReal.ofReal (nvCost μ h p) := by
    intro y hxy hy1
    obtain ⟨L, hL, xL, ⟨hxL0, hxL1⟩, hψL, hxLy⟩ :=
      olg_root_le m hm x hx0 hx1 hψ hroot y hxy hy1
    refine le_trans ?_ (olg_star_L μ hμ hint m hm h p w hh hp hw S L hL xL hxL0 hxL1 hψL)
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _
  have hstar := olg_limit _ _ x hx1 hY
  exact olg_final _ _ _ x hx0 hx1 hBC hCA ENNReal.ofReal_ne_top hstar
