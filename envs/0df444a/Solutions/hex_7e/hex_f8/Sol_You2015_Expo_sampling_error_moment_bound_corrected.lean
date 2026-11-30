-- Prove2me | solution 1 for You2015.Expo.sampling_error_moment_bound_corrected
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:29:02.80013+00:00
-- url     : https://prove2.me/submissions/fce7f5d8-e306-4fba-9108-f3d3ae58a39f

import Mathlib
import Definitions.hex_8c.hex_a8.Def_You2015_Shared_Basis
import Definitions.hex_05.hex_ad.Def_You2015_Shared_Ito
import Definitions.hex_3a.hex_4f.Def_You2015_Shared_Solution
import Definitions.hex_f8.hex_a6.Def_You2015_Expo_Assumptions
import Definitions.hex_2d.hex_e1.Def_You2015_Asymp_Lib_Samp

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace You2015.Expo.SMB

open You2015.Shared You2015.Asymp.Lib

theorem smb_delta_eq {τ : ℝ≥0} (hτ : 0 < τ) {t z : ℝ≥0} (h1 : delta τ t ≤ z) (h2 : z ≤ t) :
    delta τ z = delta τ t := by
  unfold delta at *
  congr 2
  apply le_antisymm
  · exact Nat.floor_le_floor (by gcongr)
  · apply Nat.le_floor
    rw [le_div_iff₀ hτ]
    exact h1

theorem smb_sq3 (a b c : ℝ≥0∞) : (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  rcases eq_or_ne c ⊤ with rfl | hc
  · simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  lift c to ℝ≥0 using hc
  norm_cast
  rw [← NNReal.coe_le_coe]; push_cast
  nlinarith [sq_nonneg ((a : ℝ) - b), sq_nonneg ((a : ℝ) - c), sq_nonneg ((b : ℝ) - c)]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem smb_path {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : HybridSetup P m N Γ r₀}
    {f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n)}
    {K₁ K₂ K₃ : ℝ} (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃)
    {τ : ℝ≥0} (hτ : 0 < τ) {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {ω : Ω} (hω : ω ∈ goodSet S f u τ x) (hxm : Measurable (fun q : ℝ≥0 × Ω => x q.1 q.2))
    (s : ℝ≥0) :
    ‖x s ω - x (delta τ s) ω‖ₑ ^ 2 ≤
      3 * (ENNReal.ofReal τ * ∫⁻ z in Set.Icc ((delta τ s : ℝ≥0) : ℝ) s,
          ENNReal.ofReal (K₁ ^ 2) * ‖x z.toNNReal ω‖ₑ ^ 2)
      + 3 * (ENNReal.ofReal (τ ^ 2 * K₃ ^ 2) * ‖x (delta τ s) ω‖ₑ ^ 2)
      + 3 * ‖martC S f u τ x₀ x s ω - martC S f u τ x₀ x (delta τ s) ω‖ₑ ^ 2 := by
  set d := delta τ s with hddef
  have hd : d ≤ s := samp_delta_le s
  have hint := hω.2 s
  have hsplit : ∫ z in Set.Icc (0 : ℝ) s, drift S f u τ x z.toNNReal ω =
      (∫ z in Set.Icc (0 : ℝ) d, drift S f u τ x z.toNNReal ω) +
        ∫ z in Set.Ioc (d : ℝ) s, drift S f u τ x z.toNNReal ω := by
    rw [← setIntegral_union (Set.disjoint_left.2 fun z h1 h2 => not_lt.2 h1.2 h2.1)
      measurableSet_Ioc (hint.mono_set (Set.Icc_subset_Icc le_rfl (by exact_mod_cast hd)))
      (hint.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc (NNReal.coe_nonneg d)
        le_rfl))), Set.Icc_union_Ioc_eq_Icc (NNReal.coe_nonneg d) (by exact_mod_cast hd)]
  have he : x s ω - x d ω = (∫ z in Set.Ioc (d : ℝ) s, drift S f u τ x z.toNNReal ω) +
      (martC S f u τ x₀ x s ω - martC S f u τ x₀ x d ω) := by
    have h1 := x_eq_martC (x₀ := x₀) hω s
    have h2 := x_eq_martC (x₀ := x₀) hω d
    rw [h1, h2, hsplit]; abel
  have hxs : Measurable (fun z : ℝ => x z.toNNReal ω) :=
    hxm.comp (measurable_real_toNNReal.prodMk measurable_const)
  have hK1 : 0 < K₁ := h21.1
  have hK3 : 0 < K₃ := h22.1
  set b : ℝ → ℝ := fun z => K₁ * ‖x z.toNNReal ω‖ with hbdef
  have hbm : Measurable b := hxs.norm.const_mul K₁
  set c : ℝ := K₃ * ‖x d ω‖ with hcdef
  have hFb : ∀ z ∈ Set.Ioc (d : ℝ) s, ‖drift S f u τ x z.toNNReal ω‖ ≤ b z + c := by
    intro z hz
    have hz0 : (0 : ℝ) ≤ z := (NNReal.coe_nonneg d).trans hz.1.le
    have hdz : delta τ z.toNNReal = d := by
      apply smb_delta_eq hτ
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hz0]; exact hz.1.le
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hz0]; exact hz.2
    have := drift_bound (S := S) (τ := τ) (x := x) h21 h22 z.toNNReal ω
    rw [hdz] at this
    exact this
  set vol := volume (Set.Ioc (d : ℝ) s) with hvoldef
  have hI : ‖∫ z in Set.Ioc (d : ℝ) s, drift S f u τ x z.toNNReal ω‖ₑ ≤
      (∫⁻ z in Set.Ioc (d : ℝ) s, ENNReal.ofReal (b z)) + ENNReal.ofReal c * vol := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    calc ∫⁻ z in Set.Ioc (d : ℝ) s, ‖drift S f u τ x z.toNNReal ω‖ₑ
        ≤ ∫⁻ z in Set.Ioc (d : ℝ) s, (ENNReal.ofReal (b z) + ENNReal.ofReal c) := by
          apply setLIntegral_mono' measurableSet_Ioc
          intro z hz
          rw [← ofReal_norm, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hFb z hz)
      _ = _ := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
  have hcs := samp_cs (A := Set.Ioc (d : ℝ) s) (h := fun z => ENNReal.ofReal (b z))
    (ENNReal.measurable_ofReal.comp hbm).aemeasurable
  have hvol : vol ≤ ENNReal.ofReal τ := by
    rw [hvoldef, Real.volume_Ioc]
    exact ENNReal.ofReal_le_ofReal (by have := samp_delta_gt hτ s; rw [← hddef] at this; linarith)
  have hpt : ∀ z : ℝ, ENNReal.ofReal (b z) ^ 2 = ENNReal.ofReal (K₁ ^ 2) * ‖x z.toNNReal ω‖ₑ ^ 2 := by
    intro z
    rw [← samp_ofReal_mul_sq (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    congr 1; simp only [hbdef]; ring
  have hQ : (ENNReal.ofReal c * vol) ^ 2 ≤ ENNReal.ofReal (τ ^ 2 * K₃ ^ 2) * ‖x d ω‖ₑ ^ 2 := by
    calc (ENNReal.ofReal c * vol) ^ 2 ≤ (ENNReal.ofReal c * ENNReal.ofReal τ) ^ 2 := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
          ← samp_ofReal_mul_sq (by positivity)]
        congr 1; simp only [hcdef]; ring
  calc ‖x s ω - x d ω‖ₑ ^ 2
      ≤ ((∫⁻ z in Set.Ioc (d : ℝ) s, ENNReal.ofReal (b z)) + ENNReal.ofReal c * vol +
          ‖martC S f u τ x₀ x s ω - martC S f u τ x₀ x d ω‖ₑ) ^ 2 := by
        rw [he]; gcongr; exact (enorm_add_le _ _).trans (by gcongr)
    _ ≤ 3 * (∫⁻ z in Set.Ioc (d : ℝ) s, ENNReal.ofReal (b z)) ^ 2 + 3 * (ENNReal.ofReal c * vol) ^ 2
          + 3 * ‖martC S f u τ x₀ x s ω - martC S f u τ x₀ x d ω‖ₑ ^ 2 := smb_sq3 _ _ _
    _ ≤ _ := by
        gcongr
        calc (∫⁻ z in Set.Ioc (d : ℝ) s, ENNReal.ofReal (b z)) ^ 2
            ≤ vol * ∫⁻ z in Set.Ioc (d : ℝ) s, ENNReal.ofReal (b z) ^ 2 := hcs
          _ ≤ _ := by
            refine mul_le_mul' hvol ((lintegral_mono_set Set.Ioc_subset_Icc_self).trans (le_of_eq ?_))
            simp_rw [hpt]

end You2015.Expo.SMB

open You2015.Expo You2015.Asymp.Lib

theorem You2015.Expo.SMB.smb_main
    {n m N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : You2015.Shared.IsGenerator Γ)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
    (K₁ K₂ K₃ : ℝ) (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃)
    (τ : ℝ≥0) (hτ : 0 < τ)
    (hτK₃ : (τ : ℝ) ≤ 1 / (4 * K₃))
    (x₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Fin N)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : You2015.Shared.HybridSetup P m N Γ r₀) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hx : You2015.Shared.SolvesSampledHybridSDE S f u g τ x₀ x) :
    ∀ s : ℝ≥0, ∫⁻ ω, ‖x s ω - x (You2015.Shared.delta τ s) ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (3 * (τ * K₁ ^ 2 + K₂ ^ 2) / (1 - 6 * τ ^ 2 * K₃ ^ 2))
          * (∫⁻ z in Set.Icc (You2015.Shared.delta τ s : ℝ) s, ∫⁻ ω, ‖x z.toNNReal ω‖ₑ ^ 2 ∂P)
        + ENNReal.ofReal (6 * τ ^ 2 * K₃ ^ 2 / (1 - 6 * τ ^ 2 * K₃ ^ 2))
          * ∫⁻ ω, ‖x s ω‖ₑ ^ 2 ∂P := by
  intro s
  obtain ⟨J, hJ⟩ := isSol_of_solves hx
  have hxm : Measurable (fun q : ℝ≥0 × Ω => x q.1 q.2) := samp_prog_meas hJ.prog
  have hτr : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hK1 : 0 < K₁ := h21.1
  have hK2 : 0 < K₂ := h21.2.1
  have hK3 : 0 < K₃ := h22.1
  set d := You2015.Shared.delta τ s with hddef
  have hd : d ≤ s := samp_delta_le s
  have hG : Measurable (fun p : Ω × ℝ => ‖x p.2.toNNReal p.1‖ₑ ^ 2) :=
    ((hxm.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)).enorm).pow_const 2
  set I := ∫⁻ z in Set.Icc (d : ℝ) s, ∫⁻ ω, ‖x z.toNNReal ω‖ₑ ^ 2 ∂P with hIdef
  set e := ∫⁻ ω, ‖x s ω - x d ω‖ₑ ^ 2 ∂P with hedef
  set ad := ∫⁻ ω, ‖x d ω‖ₑ ^ 2 ∂P with haddef
  set as := ∫⁻ ω, ‖x s ω‖ₑ ^ 2 ∂P with hasdef
  have hswap : ∀ c : ℝ≥0∞, c ≠ ⊤ → ∫⁻ ω, ∫⁻ z in Set.Icc (d : ℝ) s, c * ‖x z.toNNReal ω‖ₑ ^ 2 ∂volume ∂P
      = c * I := by
    intro c hc
    rw [lintegral_lintegral_swap ((hG.const_mul c).aemeasurable), hIdef,
      ← lintegral_const_mul' _ _ hc]
    refine lintegral_congr fun z => ?_
    rw [lintegral_const_mul' _ _ hc]
  have hmeas_s : ∀ t : ℝ≥0, Measurable (fun ω => x t ω) := fun t =>
    hxm.comp (measurable_const.prodMk measurable_id)
  have hMm : Measurable (fun ω =>
      ‖martC S f u τ x₀ x s ω - martC S f u τ x₀ x d ω‖ₑ ^ 2) := by
    have h1 := (martC_adapted hJ s).measurable.mono (S.𝓕.le s) le_rfl
    have h2 := (martC_adapted hJ d).measurable.mono (S.𝓕.le d) le_rfl
    exact ((h1.sub h2).enorm).pow_const 2
  have hBm : Measurable (fun ω => 3 * (ENNReal.ofReal ((τ : ℝ) ^ 2 * K₃ ^ 2) * ‖x d ω‖ₑ ^ 2)) :=
    ((hmeas_s d).enorm.pow_const 2).const_mul _ |>.const_mul _
  have hM : ∫⁻ ω, ‖martC S f u τ x₀ x s ω - martC S f u τ x₀ x d ω‖ₑ ^ 2 ∂P
      ≤ ENNReal.ofReal (K₂ ^ 2) * I := by
    rw [martC_isometry hJ hd, ← hswap _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω => ?_
    refine (lintegral_mono_set Set.Ioc_subset_Icc_self).trans (lintegral_mono fun z => ?_)
    rw [samp_sum_enorm_sq, ← samp_ofReal_mul_sq (by positivity)]
    exact ENNReal.ofReal_le_ofReal (diff_bound (S := S) (x := x) h21 _ _)
  have step1 : e ≤ 3 * (ENNReal.ofReal τ * (ENNReal.ofReal (K₁ ^ 2) * I))
      + 3 * (ENNReal.ofReal ((τ : ℝ) ^ 2 * K₃ ^ 2) * ad) + 3 * (ENNReal.ofReal (K₂ ^ 2) * I) := by
    calc e ≤ ∫⁻ ω, (3 * (ENNReal.ofReal τ * ∫⁻ z in Set.Icc (d : ℝ) s,
          ENNReal.ofReal (K₁ ^ 2) * ‖x z.toNNReal ω‖ₑ ^ 2)
          + 3 * (ENNReal.ofReal ((τ : ℝ) ^ 2 * K₃ ^ 2) * ‖x d ω‖ₑ ^ 2)
          + 3 * ‖martC S f u τ x₀ x s ω - martC S f u τ x₀ x d ω‖ₑ ^ 2) ∂P := by
          apply lintegral_mono_ae
          filter_upwards [goodSet_ae hJ] with ω hω
          exact You2015.Expo.SMB.smb_path h21 h22 hτ (x₀ := x₀) hω hxm s
      _ ≤ _ := by
          rw [lintegral_add_right _ (hMm.const_mul 3), lintegral_add_right _ hBm,
            lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            hswap _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ (by norm_num),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ (by norm_num)]
          gcongr
  have step2 : ad ≤ 2 * as + 2 * e := by
    have hYm : Measurable (fun ω => 2 * ‖x s ω - x d ω‖ₑ ^ 2) :=
      (((hmeas_s s).sub (hmeas_s d)).enorm.pow_const 2).const_mul 2
    calc ad ≤ ∫⁻ ω, (2 * ‖x s ω‖ₑ ^ 2 + 2 * ‖x s ω - x d ω‖ₑ ^ 2) ∂P := by
          refine lintegral_mono fun ω => ?_
          calc ‖x d ω‖ₑ ^ 2 ≤ (‖x s ω‖ₑ + ‖x s ω - x d ω‖ₑ) ^ 2 := by
                gcongr
                have := enorm_sub_le (E := EuclideanSpace ℝ (Fin n)) (a := x s ω) (b := x s ω - x d ω)
                simpa using this
            _ ≤ _ := samp_sq_add _ _
      _ = 2 * as + 2 * e := by
          rw [lintegral_add_right _ hYm, lintegral_const_mul' _ _ (by norm_num),
            lintegral_const_mul' _ _ (by norm_num)]
  set β : ℝ := 6 * (τ : ℝ) ^ 2 * K₃ ^ 2 with hβdef
  set α : ℝ := 3 * ((τ : ℝ) * K₁ ^ 2 + K₂ ^ 2) with hαdef
  have hτK : (τ : ℝ) * K₃ ≤ 1 / 4 := by
    have h := hτK₃
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β < 1 := by
    have h0 : 0 ≤ (τ : ℝ) * K₃ := by positivity
    have : ((τ : ℝ) * K₃) ^ 2 ≤ 1 / 16 := by nlinarith
    nlinarith
  have hα0 : 0 < α := by positivity
  have hcα : ENNReal.ofReal α = 3 * (ENNReal.ofReal τ * ENNReal.ofReal (K₁ ^ 2))
      + 3 * ENNReal.ofReal (K₂ ^ 2) := by
    rw [hαdef, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hτr.le]
    simp only [ENNReal.ofReal_ofNat]; ring
  have hcβ : ENNReal.ofReal β = 3 * ENNReal.ofReal ((τ : ℝ) ^ 2 * K₃ ^ 2) * 2 := by
    rw [hβdef, show (6 : ℝ) * τ ^ 2 * K₃ ^ 2 = 3 * (τ ^ 2 * K₃ ^ 2) * 2 by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
    simp only [ENNReal.ofReal_ofNat]
  set X := ENNReal.ofReal α * I + ENNReal.ofReal β * as with hXdef
  have step3 : e ≤ ENNReal.ofReal 1 * X + ENNReal.ofReal β * e := by
    calc e ≤ _ := step1
      _ ≤ 3 * (ENNReal.ofReal τ * (ENNReal.ofReal (K₁ ^ 2) * I))
          + 3 * (ENNReal.ofReal ((τ : ℝ) ^ 2 * K₃ ^ 2) * (2 * as + 2 * e))
          + 3 * (ENNReal.ofReal (K₂ ^ 2) * I) := by gcongr
      _ = _ := by rw [hXdef, hcα, hcβ, ENNReal.ofReal_one]; ring
  have heT : e < ⊤ := by
    have hYm : Measurable (fun ω => 2 * ‖x d ω‖ₑ ^ 2) :=
      ((hmeas_s d).enorm.pow_const 2).const_mul 2
    calc e ≤ ∫⁻ ω, (2 * ‖x s ω‖ₑ ^ 2 + 2 * ‖x d ω‖ₑ ^ 2) ∂P := by
          refine lintegral_mono fun ω => ?_
          calc ‖x s ω - x d ω‖ₑ ^ 2 ≤ (‖x s ω‖ₑ + ‖x d ω‖ₑ) ^ 2 := by
                gcongr; exact enorm_sub_le
            _ ≤ _ := samp_sq_add _ _
      _ = 2 * as + 2 * ad := by
          rw [lintegral_add_right _ hYm, lintegral_const_mul' _ _ (by norm_num),
            lintegral_const_mul' _ _ (by norm_num)]
      _ < ⊤ := by
          have h1 := hJ.sq s
          have h2 := hJ.sq d
          exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num) h1,
            ENNReal.mul_lt_top (by norm_num) h2⟩
  have hfinal : ENNReal.ofReal (1 / (1 - β)) * X =
      ENNReal.ofReal (α / (1 - β)) * I + ENNReal.ofReal (β / (1 - β)) * as := by
    have h1β : 0 < 1 - β := by linarith
    rw [hXdef, mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 3 <;> field_simp
  have key : e ≤ ENNReal.ofReal (1 / (1 - β)) * X := by
    rcases eq_or_ne X ⊤ with hX | hX
    · rw [hX, ENNReal.mul_top (ENNReal.ofReal_pos.2 (div_pos one_pos (by linarith))).ne']
      exact le_top
    · exact samp_absorb zero_le_one hβ0 hβ1 heT (lt_top_iff_ne_top.2 hX) step3
  rw [hfinal] at key
  exact key

theorem solution
    {n m N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : You2015.Shared.IsGenerator Γ)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
    (K₁ K₂ K₃ : ℝ) (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃)
    (τ : ℝ≥0) (hτ : 0 < τ)
    (hτK₃ : (τ : ℝ) ≤ 1 / (4 * K₃))
    (x₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Fin N)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : You2015.Shared.HybridSetup P m N Γ r₀) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hx : You2015.Shared.SolvesSampledHybridSDE S f u g τ x₀ x) :
    ∀ s : ℝ≥0, ∫⁻ ω, ‖x s ω - x (You2015.Shared.delta τ s) ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (3 * (τ * K₁ ^ 2 + K₂ ^ 2) / (1 - 6 * τ ^ 2 * K₃ ^ 2))
          * (∫⁻ z in Set.Icc (You2015.Shared.delta τ s : ℝ) s, ∫⁻ ω, ‖x z.toNNReal ω‖ₑ ^ 2 ∂P)
        + ENNReal.ofReal (6 * τ ^ 2 * K₃ ^ 2 / (1 - 6 * τ ^ 2 * K₃ ^ 2))
          * ∫⁻ ω, ‖x s ω‖ₑ ^ 2 ∂P :=
  You2015.Expo.SMB.smb_main Γ hΓ f u g K₁ K₂ K₃ h21 h22 τ hτ hτK₃ x₀ r₀ P S x hx
