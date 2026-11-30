-- Prove2me | solution 1 for PeskirShiryaev.AmericanPut.optimal_entry
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:19:35.403902+00:00
-- url     : https://prove2.me/submissions/f057ba9e-0bd2-4e57-9e8c-ec454ae21f2a

import Theorems.hex_a7.hex_e0.Thm_PeskirShiryaev_AmericanPut_value_basic
import Theorems.hex_35.hex_8f.Thm_PeskirShiryaev_AmericanPut_value_dpp
import Theorems.hex_00.hex_47.Thm_PeskirShiryaev_AmericanPut_excessive_majorant
import Theorems.hex_19.hex_de.Thm_PeskirShiryaev_AmericanPut_optional_sampling_super
import Theorems.hex_5a.hex_e3.Thm_PeskirShiryaev_AmericanPut_markov_shift
open MeasureTheory ProbabilityTheory PeskirShiryaev.AmericanPut
open scoped NNReal ENNReal

namespace SnellOE

variable {Ω : Type*} [MeasurableSpace Ω]

theorem B_joint (M : Model Ω) : Measurable (fun p : ℝ≥0 × Ω => M.B p.1 p.2) :=
  (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := M.B) (fun ω => M.continuous ω) M.measurable).measurable

theorem stock_rand (M : Model Ω) (x : ℝ) {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    Measurable (fun ω => M.stock x (τ ω) ω) := by
  unfold Model.stock
  have h1 : Measurable (fun ω => M.B (τ ω) ω) :=
    (B_joint M).comp (hτ.prodMk measurable_id)
  fun_prop

theorem B_adapt (M : Model Ω) (s : ℝ≥0) : Measurable[M.filtration s] (M.B s) :=
  (Filtration.stronglyAdapted_natural (u := M.B) M.measurable s).measurable

theorem stock_adapt (M : Model Ω) (x : ℝ) (s : ℝ≥0) :
    Measurable[M.filtration s] (M.stock x s) := by
  have := B_adapt M s
  unfold Model.stock
  fun_prop

theorem stock_meas (M : Model Ω) (x : ℝ) (s : ℝ≥0) : Measurable (M.stock x s) :=
  (stock_adapt M x s).mono ((M.filtration).le s) le_rfl

theorem stock_zero_ae (M : Model Ω) (x : ℝ) : ∀ᵐ ω ∂M.P, M.stock x 0 ω = x := by
  filter_upwards [M.brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
  simp [Model.stock, hω]

theorem stock_pos (M : Model Ω) {x : ℝ} (hx : 0 < x) (s : ℝ≥0) (ω : Ω) : 0 < M.stock x s ω := by
  unfold Model.stock; positivity

theorem stock_add (M : Model Ω) (x : ℝ) (s δ : ℝ≥0) (ω : Ω) :
    M.stock x (s + δ) ω = M.stock x s ω *
      Real.exp (M.sigma * (M.B (s + δ) ω - M.B s ω) + (M.r - M.sigma ^ 2 / 2) * (δ : ℝ)) := by
  unfold Model.stock
  rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf

theorem tau_meas (M : Model Ω) {t : ℝ} {τ : Ω → ℝ≥0} (hτ : M.Admissible t τ) : Measurable τ := by
  apply measurable_of_Iic
  intro i
  have h := (M.filtration).le i _ (hτ.1 i)
  convert h using 1
  ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
  exact WithTop.coe_le_coe.symm

theorem payoff_le (M : Model Ω) {y : ℝ} (hy : 0 ≤ y) : M.payoff y ≤ M.K := by
  unfold Model.payoff; have := M.K_pos; exact max_le (by linarith) this.le

theorem payoff_nonneg (M : Model Ω) (y : ℝ) : 0 ≤ M.payoff y := le_max_right _ _


theorem step (M : Model Ω) (F : ℝ → ℝ → ℝ) (hFm : ∀ t, Measurable (F t)) (C : ℝ)
    (hFC : ∀ t x, |F t x| ≤ C)
    (hexc : ∀ t ∈ Set.Icc 0 M.T, ∀ x : ℝ, 0 < x → ∀ h : ℝ≥0, (h : ℝ) ≤ M.T - t →
      ∫ ω, Real.exp (-M.r * h) * F (t + h) (M.stock x h ω) ∂M.P ≤ F t x)
    (t x : ℝ) (ht : 0 ≤ t) (hx : 0 < x) (s δ : ℝ≥0) (hT : t + s + δ ≤ M.T)
    (A : Set Ω) (hA : MeasurableSet[M.filtration s] A) :
    ∫ ω in A, Real.exp (-M.r * ((s + δ : ℝ≥0) : ℝ)) * F (t + ((s + δ : ℝ≥0) : ℝ))
        (M.stock x (s + δ) ω) ∂M.P ≤
      ∫ ω in A, Real.exp (-M.r * (s : ℝ)) * F (t + s) (M.stock x s ω) ∂M.P := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hFC 0 0)
  set Φ : ℝ × (ℝ≥0 → ℝ) → ℝ := fun p => Real.exp (-M.r * ((s + δ : ℝ≥0) : ℝ)) *
    F (t + ((s + δ : ℝ≥0) : ℝ)) (p.1 * Real.exp (M.sigma * p.2 δ + (M.r - M.sigma ^ 2 / 2) * (δ : ℝ)))
    with hΦdef
  have hΦm : Measurable Φ := by
    have : Measurable (fun p : ℝ × (ℝ≥0 → ℝ) =>
        p.1 * Real.exp (M.sigma * p.2 δ + (M.r - M.sigma ^ 2 / 2) * (δ : ℝ))) := by
      have : Measurable (fun p : ℝ × (ℝ≥0 → ℝ) => p.2 δ) := (measurable_pi_apply δ).comp measurable_snd
      fun_prop
    exact measurable_const.mul ((hFm _).comp this)
  have hΦC : ∀ p, |Φ p| ≤ C := by
    intro p
    rw [hΦdef, abs_mul, Real.abs_exp]
    have h1 : Real.exp (-M.r * ((s + δ : ℝ≥0) : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := M.r_pos; have : (0:ℝ) ≤ ((s + δ : ℝ≥0) : ℝ) := by positivity
      nlinarith
    calc _ ≤ 1 * |F (t + ((s + δ : ℝ≥0) : ℝ)) _| := by gcongr
      _ ≤ C := by rw [one_mul]; exact hFC _ _
  have hL : ∀ ω, Real.exp (-M.r * ((s + δ : ℝ≥0) : ℝ)) * F (t + ((s + δ : ℝ≥0) : ℝ))
        (M.stock x (s + δ) ω) = Φ (M.stock x s ω, fun u => M.B (s + u) ω - M.B s ω) := by
    intro ω; rw [hΦdef, stock_add]
  simp_rw [hL]
  rw [markov_shift M s Φ hΦm C hΦC (M.stock x s) (stock_adapt M x s) A hA]
  have hin : ∀ y, 0 < y → ∫ ω', Φ (y, fun u => M.B u ω') ∂M.P ≤
      Real.exp (-M.r * (s : ℝ)) * F (t + s) y := by
    intro y hy
    have hts : t + (s : ℝ) ∈ Set.Icc 0 M.T := ⟨by positivity, by
      have : (0:ℝ) ≤ δ := δ.2; linarith⟩
    have := hexc (t + s) hts y hy δ (by linarith)
    have heq : ∀ ω', Φ (y, fun u => M.B u ω') = Real.exp (-M.r * (s : ℝ)) *
        (Real.exp (-M.r * (δ : ℝ)) * F (t + s + δ) (M.stock y δ ω')) := by
      intro ω'
      rw [hΦdef]; simp only [Model.stock]
      rw [← mul_assoc, ← Real.exp_add]; push_cast; ring_nf
    simp_rw [heq]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
  have hPf : IsProbabilityMeasure M.P := M.probability
  apply setIntegral_mono_on
  · apply Integrable.integrableOn
    refine Integrable.of_bound (C := C) ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · have : StronglyMeasurable (fun p : Ω × Ω => Φ (M.stock x s p.1, fun u => M.B u p.2)) := by
        apply Measurable.stronglyMeasurable
        apply hΦm.comp
        refine Measurable.prodMk ((stock_meas M x s).comp measurable_fst) ?_
        exact measurable_pi_lambda _ (fun u => (M.measurable u).measurable.comp measurable_snd)
      exact (this.integral_prod_right' (ν := M.P)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      calc _ ≤ ∫ ω', |Φ (M.stock x s ω, fun u => M.B u ω')| ∂M.P := abs_integral_le_integral_abs
        _ ≤ ∫ ω', C ∂M.P := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (integrable_const C) (Filter.Eventually.of_forall fun _ => hΦC _)
        _ = C := by simp
  · apply Integrable.integrableOn
    refine Integrable.of_bound (C := 1 * C) ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact (measurable_const.mul ((hFm _).comp (stock_meas M x s))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
      have h1 : Real.exp (-M.r * (s : ℝ)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; have := M.r_pos; have : (0:ℝ) ≤ (s : ℝ) := s.2; nlinarith
      gcongr; exact hFC _ _
  · exact (M.filtration).le s _ hA
  · intro ω _; exact hin _ (stock_pos M hx s ω)

theorem Zint (M : Model Ω) (F : ℝ → ℝ → ℝ) (hFm : ∀ t, Measurable (F t)) (C : ℝ)
    (hFC : ∀ t x, |F t x| ≤ C) (t x : ℝ) (s : ℝ≥0) :
    Integrable (fun ω => Real.exp (-M.r * (s : ℝ)) * F (t + s) (M.stock x s ω)) M.P := by
  have hPf : IsProbabilityMeasure M.P := M.probability
  refine Integrable.of_bound (C := 1 * C) ?_ (Filter.Eventually.of_forall fun ω => ?_)
  · exact (measurable_const.mul ((hFm _).comp (stock_meas M x s))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    have h1 : Real.exp (-M.r * (s : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := M.r_pos; have : (0:ℝ) ≤ (s : ℝ) := s.2; nlinarith
    gcongr; exact hFC _ _

theorem integrand_ok (M : Model Ω) (x : ℝ) (hx : 0 < x) {σ : Ω → ℝ≥0} (hσ : Measurable σ) :
    AEStronglyMeasurable (fun ω => Real.exp (-M.r * (σ ω : ℝ)) * M.payoff (M.stock x (σ ω) ω)) M.P ∧
    ∀ ω, ‖Real.exp (-M.r * (σ ω : ℝ)) * M.payoff (M.stock x (σ ω) ω)‖ ≤ M.K := by
  constructor
  · have : Measurable (fun ω => M.payoff (M.stock x (σ ω) ω)) := by
      unfold Model.payoff
      have := stock_rand M x hσ; fun_prop
    exact (((measurable_const.mul (measurable_coe_nnreal_real.comp hσ)).exp).mul
      this).aestronglyMeasurable
  · intro ω
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, abs_of_nonneg (payoff_nonneg M _)]
    have h1 : Real.exp (-M.r * (σ ω : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := M.r_pos; have : (0:ℝ) ≤ (σ ω : ℝ) := (σ ω).2; nlinarith
    calc _ ≤ 1 * M.K := mul_le_mul h1 (payoff_le M (stock_pos M hx _ _).le)
          (payoff_nonneg M _) zero_le_one
      _ = M.K := one_mul _


attribute [local instance] Classical.propDecidable

noncomputable def hit (f : ℝ≥0 → ℝ) (ε : ℝ) (a H : ℝ≥0) : ℝ≥0 :=
  sInf {u | a ≤ u ∧ u ≤ H ∧ f u < ε}

section hitlemmas
variable {f : ℝ≥0 → ℝ} {ε : ℝ} {a H : ℝ≥0}

theorem hit_ne (haH : a ≤ H) (hH : f H < ε) : {u | a ≤ u ∧ u ≤ H ∧ f u < ε}.Nonempty :=
  ⟨H, haH, le_rfl, hH⟩

theorem hit_le_of {u : ℝ≥0} (hu : a ≤ u) (huH : u ≤ H) (hfu : f u < ε) : hit f ε a H ≤ u :=
  csInf_le (OrderBot.bddBelow _) ⟨hu, huH, hfu⟩

theorem hit_le (haH : a ≤ H) (hH : f H < ε) : hit f ε a H ≤ H := hit_le_of haH le_rfl hH

theorem le_hit (haH : a ≤ H) (hH : f H < ε) : a ≤ hit f ε a H :=
  le_csInf (hit_ne haH hH) (fun _ hu => hu.1)

theorem hit_mono_a {b : ℝ≥0} (hab : a ≤ b) (hbH : b ≤ H) (hH : f H < ε) :
    hit f ε a H ≤ hit f ε b H :=
  csInf_le_csInf (OrderBot.bddBelow _) (hit_ne hbH hH) (fun _ hu => ⟨hab.trans hu.1, hu.2.1, hu.2.2⟩)

theorem hit_mono_eps {ε' : ℝ} (hε : ε' ≤ ε) (haH : a ≤ H) (hH : f H < ε') :
    hit f ε a H ≤ hit f ε' a H :=
  csInf_le_csInf (OrderBot.bddBelow _) (hit_ne haH hH)
    (fun _ hu => ⟨hu.1, hu.2.1, lt_of_lt_of_le hu.2.2 hε⟩)

theorem f_hit_le (hf : ContinuousOn f (Set.Iic H)) (haH : a ≤ H) (hH : f H < ε) :
    f (hit f ε a H) ≤ ε := by
  have hcl : IsClosed (Set.Iic H ∩ f ⁻¹' Set.Iic ε) :=
    hf.preimage_isClosed_of_isClosed isClosed_Iic isClosed_Iic
  have hsub : {u | a ≤ u ∧ u ≤ H ∧ f u < ε} ⊆ Set.Iic H ∩ f ⁻¹' Set.Iic ε :=
    fun u hu => ⟨hu.2.1, le_of_lt hu.2.2⟩
  have := (closure_minimal hsub hcl) (csInf_mem_closure (hit_ne haH hH) (OrderBot.bddBelow _))
  exact this.2

/-- relative openness at a point of the sublevel set -/
theorem open_near (hf : ContinuousOn f (Set.Iic H)) {u : ℝ≥0} (huH : u ≤ H) (hfu : f u < ε) :
    ∃ u' : ℝ≥0, u < u' ∧ ∀ v, u ≤ v → v < u' → v ≤ H → f v < ε := by
  have h1 : ∀ᶠ v in nhdsWithin u (Set.Iic H), f v < ε :=
    (hf u huH).eventually (gt_mem_nhds hfu)
  rw [eventually_nhdsWithin_iff] at h1
  obtain ⟨u', hu', hsub⟩ := exists_Ico_subset_of_mem_nhds h1 ⟨u + 1, by simp⟩
  exact ⟨u', hu', fun v hv1 hv2 hv3 => hsub ⟨hv1, hv2⟩ hv3⟩

theorem hit_lt_iff (hf : ContinuousOn f (Set.Iic H)) (haH : a ≤ H) (hH : f H < ε)
    {D : Set ℝ≥0} (hD : Dense D) {s : ℝ≥0} (hs : s ≤ H) :
    hit f ε a H < s ↔ ∃ q ∈ D, a ≤ q ∧ q < s ∧ f q < ε := by
  constructor
  · intro h
    obtain ⟨u, hu, hus⟩ := exists_lt_of_csInf_lt (hit_ne haH hH) h
    obtain ⟨u', huu', hu'⟩ := open_near hf hu.2.1 hu.2.2
    obtain ⟨q, hqD, hq1, hq2⟩ := hD.exists_between (lt_min huu' hus)
    refine ⟨q, hqD, hu.1.trans hq1.le, lt_of_lt_of_le hq2 (min_le_right _ _), ?_⟩
    exact hu' q hq1.le (lt_of_lt_of_le hq2 (min_le_left _ _))
      ((lt_of_lt_of_le hq2 (min_le_right _ _)).le.trans hs)
  · rintro ⟨q, -, hq1, hq2, hq3⟩
    exact lt_of_le_of_lt (hit_le_of hq1 (hq2.le.trans hs) hq3) hq2

end hitlemmas

/-- grid hitting index -/
theorem grid_ex (f : ℝ≥0 → ℝ) (ε : ℝ) (H : ℝ≥0) (m : ℕ) :
    ∃ k : ℕ, m + 1 ≤ k ∨ f ((k : ℝ≥0) * (H / ((m : ℝ≥0) + 1))) < ε := ⟨m + 1, Or.inl le_rfl⟩

noncomputable def gridρ (f : ℝ≥0 → ℝ) (ε : ℝ) (H : ℝ≥0) (m : ℕ) : ℝ≥0 :=
  (Nat.find (grid_ex f ε H m) : ℝ≥0) * (H / ((m : ℝ≥0) + 1))

theorem gridρ_tendsto {f : ℝ≥0 → ℝ} {ε : ℝ} {H : ℝ≥0} (hf : ContinuousOn f (Set.Iic H))
    (hH : f H < ε) :
    Filter.Tendsto (fun m => gridρ f ε H m) Filter.atTop (nhds (hit f ε 0 H)) := by
  have hdel : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ≥0) * (H / ((m : ℝ≥0) + 1)) = H := by
    intro m; push_cast; rw [mul_div_cancel₀]; positivity
  have hk_le : ∀ m, Nat.find (grid_ex f ε H m) ≤ m + 1 := fun m => Nat.find_min' _ (Or.inl le_rfl)
  have hmem : ∀ m, gridρ f ε H m ≤ H ∧ f (gridρ f ε H m) < ε := by
    intro m
    have hspec := Nat.find_spec (grid_ex f ε H m)
    have hle : gridρ f ε H m ≤ H := by
      unfold gridρ
      calc (Nat.find (grid_ex f ε H m) : ℝ≥0) * (H / ((m : ℝ≥0) + 1))
          ≤ ((m + 1 : ℕ) : ℝ≥0) * (H / ((m : ℝ≥0) + 1)) := by gcongr; exact_mod_cast hk_le m
        _ = H := hdel m
    refine ⟨hle, ?_⟩
    rcases hspec with h | h
    · have : Nat.find (grid_ex f ε H m) = m + 1 := le_antisymm (hk_le m) h
      unfold gridρ; rw [this, hdel]; exact hH
    · exact h
  have hlow : ∀ m, hit f ε 0 H ≤ gridρ f ε H m :=
    fun m => hit_le_of bot_le (hmem m).1 (hmem m).2
  by_cases hH0 : H = 0
  · have : ∀ m, gridρ f ε H m = hit f ε 0 H := by
      intro m; apply le_antisymm _ (hlow m)
      calc gridρ f ε H m ≤ H := (hmem m).1
        _ = 0 := hH0
        _ ≤ _ := bot_le
    simp only [this]; exact tendsto_const_nhds
  have hHpos : 0 < H := pos_iff_ne_zero.mpr hH0
  have hδ0 : Filter.Tendsto (fun m : ℕ => H / ((m : ℝ≥0) + 1)) Filter.atTop (nhds 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ≥0) H).comp (Filter.tendsto_add_atTop_nat 1)
    refine this.congr (fun m => ?_)
    simp [Function.comp]
  rw [tendsto_order]
  refine ⟨fun b hb => Filter.Eventually.of_forall fun m => lt_of_lt_of_le hb (hlow m), fun b hb => ?_⟩
  obtain ⟨u, hu, hub⟩ := exists_lt_of_csInf_lt (hit_ne bot_le hH) hb
  obtain ⟨u', huu', hu'⟩ := open_near hf hu.2.1 hu.2.2
  have hgap : 0 < min u' b - u := tsub_pos_of_lt (lt_min huu' hub)
  filter_upwards [hδ0.eventually (gt_mem_nhds hgap)] with m hm
  set δ := H / ((m : ℝ≥0) + 1) with hδ
  have hδpos : 0 < δ := div_pos hHpos (by positivity)
  set k := ⌈u / δ⌉₊ with hk
  have hk1 : u ≤ (k : ℝ≥0) * δ := by rw [← div_le_iff₀ hδpos]; exact Nat.le_ceil _
  have hk2 : (k : ℝ≥0) * δ ≤ u + δ := by
    have := Nat.ceil_lt_add_one (show (0:ℝ≥0) ≤ u / δ from bot_le)
    have h2 := mul_le_mul_of_nonneg_right this.le (show (0:ℝ≥0) ≤ δ from bot_le)
    rwa [add_mul, div_mul_cancel₀ _ hδpos.ne', one_mul] at h2
  have hkm : k ≤ m + 1 := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ hδpos]
    calc u ≤ H := hu.2.1
      _ = ((m + 1 : ℕ) : ℝ≥0) * δ := (hdel m).symm
  have hkH : (k : ℝ≥0) * δ ≤ H := by
    calc (k : ℝ≥0) * δ ≤ ((m + 1 : ℕ) : ℝ≥0) * δ := by gcongr
      _ = H := hdel m
  have hlt : (k : ℝ≥0) * δ < min u' b := by
    calc (k : ℝ≥0) * δ ≤ u + δ := hk2
      _ < u + (min u' b - u) := by gcongr
      _ = min u' b := add_tsub_cancel_of_le (le_min huu'.le hub.le)
  have hfk : f ((k : ℝ≥0) * δ) < ε := hu' _ hk1 (lt_of_lt_of_le hlt (min_le_left _ _)) hkH
  have hfind : Nat.find (grid_ex f ε H m) ≤ k := Nat.find_min' _ (Or.inr hfk)
  calc gridρ f ε H m = (Nat.find (grid_ex f ε H m) : ℝ≥0) * δ := rfl
    _ ≤ (k : ℝ≥0) * δ := by gcongr
    _ < b := lt_of_lt_of_le hlt (min_le_right _ _)



noncomputable def Vt (M : Model Ω) (s y : ℝ) : ℝ := if 0 < y then M.value s y else 0

noncomputable def Xp (M : Model Ω) (y : ℝ) (p : ℝ≥0 → ℝ) (u : ℝ≥0) : ℝ :=
  y * Real.exp (M.sigma * p u + (M.r - M.sigma ^ 2 / 2) * (u : ℝ))

noncomputable def phi (M : Model Ω) (s y : ℝ) (p : ℝ≥0 → ℝ) (u : ℝ≥0) : ℝ :=
  Vt M (s + u) (Xp M y p u) - M.payoff (Xp M y p u)

noncomputable def Hs (M : Model Ω) (s : ℝ) : ℝ≥0 := (M.T - s).toNNReal

noncomputable def disc (M : Model Ω) (s y : ℝ) (p : ℝ≥0 → ℝ) (u : ℝ≥0) : ℝ :=
  Real.exp (-M.r * (u : ℝ)) * Vt M (s + u) (Xp M y p u)

noncomputable def PsiM (M : Model Ω) (ε s : ℝ) (m : ℕ) (z : ℝ × (ℝ≥0 → ℝ)) : ℝ :=
  disc M s z.1 z.2 (gridρ (phi M s z.1 z.2) ε (Hs M s) m)

noncomputable def Psi (M : Model Ω) (ε s : ℝ) (z : ℝ × (ℝ≥0 → ℝ)) : ℝ :=
  max 0 (min M.K (Filter.limsup (fun m => PsiM M ε s m z) Filter.atTop))

noncomputable def Veps (M : Model Ω) (ε s y : ℝ) : ℝ :=
  ∫ ω, Psi M ε s (y, fun u => M.B u ω) ∂M.P

theorem Xp_pos (M : Model Ω) {y : ℝ} (hy : 0 < y) (p : ℝ≥0 → ℝ) (u : ℝ≥0) : 0 < Xp M y p u := by
  unfold Xp; positivity

theorem Xp_B (M : Model Ω) (y : ℝ) (ω : Ω) (u : ℝ≥0) :
    Xp M y (fun v => M.B v ω) u = M.stock y u ω := rfl

theorem Vt_pos_eq (M : Model Ω) (s : ℝ) {y : ℝ} (hy : 0 < y) : Vt M s y = M.value s y := by
  simp [Vt, hy]

theorem Vt_bounds (M : Model Ω) (s y : ℝ) : 0 ≤ Vt M s y ∧ Vt M s y ≤ M.K := by
  obtain ⟨hGV, hVK, -⟩ := value_basic M
  unfold Vt
  split_ifs with hy
  · exact ⟨(payoff_nonneg M y).trans (hGV s y hy), hVK s y hy⟩
  · exact ⟨le_rfl, M.K_pos.le⟩

theorem G_le_Vt (M : Model Ω) (s : ℝ) {y : ℝ} (hy : 0 < y) : M.payoff y ≤ Vt M s y := by
  rw [Vt_pos_eq M s hy]; exact (value_basic M).1 s y hy

theorem Vt_meas (M : Model Ω) (s : ℝ) : Measurable (Vt M s) := by
  obtain ⟨-, -, -, -, -, hLip, -⟩ := value_basic M
  have hc : ContinuousOn (M.value s) (Set.Ioi 0) := by
    have : LipschitzOnWith 1 (M.value s) (Set.Ioi 0) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro a ha b hb
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      exact hLip s a b ha hb
    exact this.continuousOn
  have heq : Vt M s = (Set.Ioi (0:ℝ)).piecewise (M.value s) (fun _ => 0) := by
    funext y; simp [Vt, Set.piecewise, Set.mem_Ioi]
  rw [heq]
  exact hc.measurable_piecewise continuousOn_const measurableSet_Ioi

theorem Xp_meas (M : Model Ω) (u : ℝ≥0) :
    Measurable (fun z : ℝ × (ℝ≥0 → ℝ) => Xp M z.1 z.2 u) := by
  unfold Xp
  have : Measurable (fun z : ℝ × (ℝ≥0 → ℝ) => z.2 u) := (measurable_pi_apply u).comp measurable_snd
  fun_prop

theorem phi_meas (M : Model Ω) (s : ℝ) (u : ℝ≥0) :
    Measurable (fun z : ℝ × (ℝ≥0 → ℝ) => phi M s z.1 z.2 u) := by
  unfold phi
  have h1 := (Vt_meas M (s + u)).comp (Xp_meas M u)
  have h2 : Measurable (fun z : ℝ × (ℝ≥0 → ℝ) => M.payoff (Xp M z.1 z.2 u)) := by
    unfold Model.payoff; have := Xp_meas M u; fun_prop
  exact h1.sub h2

theorem disc_meas (M : Model Ω) (s : ℝ) (u : ℝ≥0) :
    Measurable (fun z : ℝ × (ℝ≥0 → ℝ) => disc M s z.1 z.2 u) := by
  unfold disc
  exact measurable_const.mul ((Vt_meas M (s + u)).comp (Xp_meas M u))

theorem disc_bounds (M : Model Ω) (s y : ℝ) (p : ℝ≥0 → ℝ) (u : ℝ≥0) :
    0 ≤ disc M s y p u ∧ disc M s y p u ≤ M.K := by
  unfold disc
  obtain ⟨h0, hK⟩ := Vt_bounds M (s + u) (Xp M y p u)
  have h1 : Real.exp (-M.r * (u : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := M.r_pos; have : (0:ℝ) ≤ (u : ℝ) := u.2; nlinarith
  refine ⟨mul_nonneg (Real.exp_pos _).le h0, ?_⟩
  calc _ ≤ 1 * M.K := mul_le_mul h1 hK h0 zero_le_one
    _ = M.K := one_mul _

theorem PsiM_meas (M : Model Ω) (ε s : ℝ) (m : ℕ) : Measurable (PsiM M ε s m) := by
  have := Measurable.find (f := fun k (z : ℝ × (ℝ≥0 → ℝ)) =>
      disc M s z.1 z.2 ((k : ℝ≥0) * (Hs M s / ((m : ℝ≥0) + 1))))
    (p := fun k (z : ℝ × (ℝ≥0 → ℝ)) =>
      m + 1 ≤ k ∨ phi M s z.1 z.2 ((k : ℝ≥0) * (Hs M s / ((m : ℝ≥0) + 1))) < ε)
    (fun k => disc_meas M s _)
    (fun k => (MeasurableSet.const _).union (measurableSet_lt (phi_meas M s _) measurable_const))
    (fun z => grid_ex (phi M s z.1 z.2) ε (Hs M s) m)
  exact this

theorem Psi_meas (M : Model Ω) (ε s : ℝ) : Measurable (Psi M ε s) := by
  unfold Psi
  have := Measurable.limsup (fun m => PsiM_meas M ε s m)
  exact measurable_const.max (measurable_const.min this)

theorem Psi_bounds (M : Model Ω) (ε s : ℝ) (z : ℝ × (ℝ≥0 → ℝ)) :
    0 ≤ Psi M ε s z ∧ Psi M ε s z ≤ M.K := by
  unfold Psi
  exact ⟨le_max_left _ _, max_le M.K_pos.le (min_le_left _ _)⟩

theorem path_cont (M : Model Ω) {s y : ℝ} (hs : s ∈ Set.Icc 0 M.T) (hy : 0 < y)
    {p : ℝ≥0 → ℝ} (hp : Continuous p) :
    ContinuousOn (fun u : ℝ≥0 => Vt M (s + u) (Xp M y p u)) (Set.Iic (Hs M s)) := by
  obtain ⟨-, -, -, -, -, -, hcont, -⟩ := value_basic M
  have hX : Continuous (fun u : ℝ≥0 => Xp M y p u) := by unfold Xp; fun_prop
  have hmap : Set.MapsTo (fun u : ℝ≥0 => ((s + (u : ℝ)), Xp M y p u)) (Set.Iic (Hs M s))
      (Set.Icc 0 M.T ×ˢ Set.Ioi 0) := by
    intro u hu
    refine ⟨⟨by have := hs.1; positivity, ?_⟩, Xp_pos M hy p u⟩
    have h1 : (u : ℝ) ≤ (Hs M s : ℝ) := by exact_mod_cast hu
    have h2 : (Hs M s : ℝ) = M.T - s := Real.coe_toNNReal _ (by linarith [hs.2])
    linarith
  have := hcont.comp (Continuous.continuousOn (by fun_prop)) hmap
  refine this.congr (fun u _ => ?_)
  simp only [Function.comp]
  exact Vt_pos_eq M _ (Xp_pos M hy p u)

theorem phi_cont (M : Model Ω) {s y : ℝ} (hs : s ∈ Set.Icc 0 M.T) (hy : 0 < y)
    {p : ℝ≥0 → ℝ} (hp : Continuous p) :
    ContinuousOn (phi M s y p) (Set.Iic (Hs M s)) := by
  have hX : Continuous (fun u : ℝ≥0 => Xp M y p u) := by unfold Xp; fun_prop
  have : Continuous (fun u => M.payoff (Xp M y p u)) := by unfold Model.payoff; fun_prop
  exact (path_cont M hs hy hp).sub this.continuousOn

theorem disc_cont (M : Model Ω) {s y : ℝ} (hs : s ∈ Set.Icc 0 M.T) (hy : 0 < y)
    {p : ℝ≥0 → ℝ} (hp : Continuous p) :
    ContinuousOn (disc M s y p) (Set.Iic (Hs M s)) := by
  have : Continuous (fun u : ℝ≥0 => Real.exp (-M.r * (u : ℝ))) := by fun_prop
  exact this.continuousOn.mul (path_cont M hs hy hp)

theorem phi_H (M : Model Ω) {s y : ℝ} (hs : s ∈ Set.Icc 0 M.T) (hy : 0 < y) (p : ℝ≥0 → ℝ) :
    phi M s y p (Hs M s) = 0 := by
  obtain ⟨-, -, hVT, -⟩ := value_basic M
  unfold phi
  have h2 : ((Hs M s : ℝ≥0) : ℝ) = M.T - s := Real.coe_toNNReal _ (by linarith [hs.2])
  rw [Vt_pos_eq M _ (Xp_pos M hy p _), h2, hVT _ _ (by linarith) (Xp_pos M hy p _)]
  ring

theorem phi_nonneg (M : Model Ω) (s : ℝ) {y : ℝ} (hy : 0 < y) (p : ℝ≥0 → ℝ) (u : ℝ≥0) :
    0 ≤ phi M s y p u := by
  unfold phi; linarith [G_le_Vt M (s + u) (Xp_pos M hy p u)]

theorem Psi_eq (M : Model Ω) {ε s y : ℝ} (hε : 0 < ε) (hs : s ∈ Set.Icc 0 M.T) (hy : 0 < y)
    {p : ℝ≥0 → ℝ} (hp : Continuous p) :
    Psi M ε s (y, p) = disc M s y p (hit (phi M s y p) ε 0 (Hs M s)) := by
  have hH : phi M s y p (Hs M s) < ε := by rw [phi_H M hs hy]; exact hε
  have hconv := gridρ_tendsto (phi_cont M hs hy hp) hH
  have hle := hit_le (bot_le) hH
  have hlim : Filter.Tendsto (fun m => PsiM M ε s m (y, p)) Filter.atTop
      (nhds (disc M s y p (hit (phi M s y p) ε 0 (Hs M s)))) := by
    have h1 := (disc_cont M hs hy hp) _ hle
    have h2 : Filter.Tendsto (fun m => gridρ (phi M s y p) ε (Hs M s) m) Filter.atTop
        (nhdsWithin (hit (phi M s y p) ε 0 (Hs M s)) (Set.Iic (Hs M s))) := by
      apply tendsto_nhdsWithin_iff.mpr ⟨hconv, Filter.Eventually.of_forall fun m => ?_⟩
      unfold gridρ
      calc (Nat.find (grid_ex (phi M s y p) ε (Hs M s) m) : ℝ≥0) * (Hs M s / ((m : ℝ≥0) + 1))
          ≤ ((m + 1 : ℕ) : ℝ≥0) * (Hs M s / ((m : ℝ≥0) + 1)) := by
            gcongr; exact Nat.find_min' _ (Or.inl le_rfl)
        _ = Hs M s := by push_cast; rw [mul_div_cancel₀]; positivity
    exact h1.tendsto.comp h2
  unfold Psi
  rw [hlim.limsup_eq]
  obtain ⟨h0, hK⟩ := disc_bounds M s y p (hit (phi M s y p) ε 0 (Hs M s))
  rw [min_eq_right hK, max_eq_right h0]

theorem Veps_meas (M : Model Ω) (ε s : ℝ) : Measurable (Veps M ε s) := by
  have hPf : IsProbabilityMeasure M.P := M.probability
  have hm : Measurable (fun q : ℝ × Ω => Psi M ε s (q.1, fun u => M.B u q.2)) := by
    apply (Psi_meas M ε s).comp
    refine measurable_fst.prodMk ?_
    exact measurable_pi_lambda _ (fun u => (M.measurable u).measurable.comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := M.P)).measurable

theorem Veps_bounds (M : Model Ω) (ε s y : ℝ) : 0 ≤ Veps M ε s y ∧ Veps M ε s y ≤ M.K := by
  have hPf : IsProbabilityMeasure M.P := M.probability
  unfold Veps
  constructor
  · exact integral_nonneg fun ω => (Psi_bounds M ε s _).1
  · calc _ ≤ ∫ _ω, M.K ∂M.P := integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun ω => (Psi_bounds M ε s _).1) (integrable_const _)
          (Filter.Eventually.of_forall fun ω => (Psi_bounds M ε s _).2)
      _ = M.K := by simp


theorem hit_shift {f : ℝ≥0 → ℝ} {ε : ℝ} {h H' : ℝ≥0} (hH : f (h + H') < ε) :
    h + hit (fun u => f (h + u)) ε 0 H' = hit f ε h (h + H') := by
  unfold hit
  have hne : {u : ℝ≥0 | 0 ≤ u ∧ u ≤ H' ∧ f (h + u) < ε}.Nonempty := ⟨H', bot_le, le_rfl, hH⟩
  rw [Monotone.map_csInf_of_continuousAt (f := fun u : ℝ≥0 => h + u)
    (continuous_const.add continuous_id).continuousAt (fun a b hab => add_le_add le_rfl hab) hne
    (OrderBot.bddBelow _)]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, ⟨-, hu1, hu2⟩, rfl⟩
    exact ⟨le_self_add, add_le_add le_rfl hu1, hu2⟩
  · rintro ⟨hv1, hv2, hv3⟩
    refine ⟨v - h, ⟨bot_le, tsub_le_iff_left.mpr hv2, ?_⟩, add_tsub_cancel_of_le hv1⟩
    rwa [add_tsub_cancel_of_le hv1]

theorem Hs_coe (M : Model Ω) {t : ℝ} (ht : t ≤ M.T) : ((Hs M t : ℝ≥0) : ℝ) = M.T - t :=
  Real.coe_toNNReal _ (by linarith)

theorem Hs_shift (M : Model Ω) {t : ℝ} {h : ℝ≥0} (hh : (h : ℝ) ≤ M.T - t) :
    h + Hs M (t + h) = Hs M t := by
  apply NNReal.eq
  push_cast
  rw [Hs_coe M (by linarith), Hs_coe M (by linarith [h.2])]
  ring

theorem Xp_shift (M : Model Ω) (x : ℝ) (h u : ℝ≥0) (ω : Ω) :
    Xp M (M.stock x h ω) (fun u => M.B (h + u) ω - M.B h ω) u = M.stock x (h + u) ω :=
  (stock_add M x h u ω).symm

theorem phi_shift (M : Model Ω) (t x : ℝ) (h u : ℝ≥0) (ω : Ω) :
    phi M (t + h) (M.stock x h ω) (fun u => M.B (h + u) ω - M.B h ω) u =
      phi M t x (fun v => M.B v ω) (h + u) := by
  unfold phi
  rw [Xp_shift, Xp_B, show t + (h : ℝ) + (u : ℝ) = t + ((h + u : ℝ≥0) : ℝ) by push_cast; ring]

theorem disc_shift (M : Model Ω) (t x : ℝ) (h u : ℝ≥0) (ω : Ω) :
    Real.exp (-M.r * (h : ℝ)) * disc M (t + h) (M.stock x h ω) (fun u => M.B (h + u) ω - M.B h ω) u =
      disc M t x (fun v => M.B v ω) (h + u) := by
  unfold disc
  rw [Xp_shift, Xp_B, show t + (h : ℝ) + (u : ℝ) = t + ((h + u : ℝ≥0) : ℝ) by push_cast; ring,
    ← mul_assoc, ← Real.exp_add]
  congr 2; push_cast; ring

theorem Y_super (M : Model Ω) {t x : ℝ} (ht : t ∈ Set.Icc 0 M.T) (hx : 0 < x)
    (s s' : ℝ≥0) (hss : s ≤ s') (hs' : s' ≤ Hs M t)
    (A : Set Ω) (hA : MeasurableSet[M.filtration s] A) :
    ∫ ω in A, disc M t x (fun v => M.B v ω) s' ∂M.P ≤
      ∫ ω in A, disc M t x (fun v => M.B v ω) s ∂M.P := by
  have hexc : ∀ t' ∈ Set.Icc 0 M.T, ∀ y : ℝ, 0 < y → ∀ h : ℝ≥0, (h : ℝ) ≤ M.T - t' →
      ∫ ω, Real.exp (-M.r * h) * Vt M (t' + h) (M.stock y h ω) ∂M.P ≤ Vt M t' y := by
    intro t' ht' y hy h hh
    have := value_dpp M t' y ht' hy h hh
    rw [Vt_pos_eq M _ hy]
    refine le_of_eq_of_le (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)) this
    simp only
    rw [Vt_pos_eq M _ (stock_pos M hy h ω)]
  have hT : t + s + (s' - s : ℝ≥0) ≤ M.T := by
    have h1 : ((s' : ℝ≥0) : ℝ) ≤ (Hs M t : ℝ) := by exact_mod_cast hs'
    rw [Hs_coe M ht.2] at h1
    have h2 : (((s' - s : ℝ≥0)) : ℝ) = (s' : ℝ) - s := NNReal.coe_sub hss
    rw [h2]; linarith
  have h := step M (Vt M) (Vt_meas M) M.K (fun a b => by
      rw [abs_of_nonneg (Vt_bounds M a b).1]; exact (Vt_bounds M a b).2)
    hexc t x ht.1 hx s (s' - s) hT A hA
  rw [add_tsub_cancel_of_le hss] at h
  exact h

theorem Y_os (M : Model Ω) {t x : ℝ} (ht : t ∈ Set.Icc 0 M.T) (hx : 0 < x)
    (σ τ : Ω → ℝ≥0) (hστ : ∀ ω, σ ω ≤ τ ω) (hτ : ∀ ω, τ ω ≤ Hs M t)
    (hσo : ∀ s : ℝ≥0, MeasurableSet[M.filtration s] {ω | σ ω < s})
    (hτo : ∀ s : ℝ≥0, MeasurableSet[M.filtration s] {ω | τ ω < s}) :
    ∫ ω, disc M t x (fun v => M.B v ω) (τ ω) ∂M.P ≤
      ∫ ω, disc M t x (fun v => M.B v ω) (σ ω) ∂M.P := by
  refine optional_sampling_super M (fun u ω => disc M t x (fun v => M.B v ω) u) (Hs M t) M.K
    (fun ω => disc_cont M ht hx (M.continuous ω)) (fun s _ => ?_) (fun s ω => ?_)
    (fun s s' hss hs' A hA => Y_super M ht hx s s' hss hs' A hA) σ τ hστ hτ hσo hτo
  · unfold disc
    exact measurable_const.mul ((Vt_meas M _).comp (stock_adapt M x s))
  · rw [abs_of_nonneg (disc_bounds M _ _ _ _).1]; exact (disc_bounds M _ _ _ _).2

theorem phi_adapt (M : Model Ω) (t x : ℝ) (q : ℝ≥0) :
    Measurable[M.filtration q] (fun ω => phi M t x (fun v => M.B v ω) q) := by
  unfold phi
  have h := stock_adapt M x q
  have h1 : Measurable[M.filtration q] (fun ω => Vt M (t + q) (M.stock x q ω)) :=
    (Vt_meas M _).comp h
  have h2 : Measurable[M.filtration q] (fun ω => M.payoff (M.stock x q ω)) := by
    unfold Model.payoff; fun_prop
  exact h1.sub h2

theorem hit_opt (M : Model Ω) {t x : ℝ} (ht : t ∈ Set.Icc 0 M.T) (hx : 0 < x) {ε : ℝ}
    (hε : 0 < ε) {a : ℝ≥0} (ha : a ≤ Hs M t) :
    ∀ s : ℝ≥0, MeasurableSet[M.filtration s]
      {ω | hit (phi M t x (fun v => M.B v ω)) ε a (Hs M t) < s} := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  intro s
  have hH : ∀ ω, phi M t x (fun v => M.B v ω) (Hs M t) < ε := fun ω => by
    rw [phi_H M ht hx]; exact hε
  by_cases hs : s ≤ Hs M t
  · have : {ω | hit (phi M t x (fun v => M.B v ω)) ε a (Hs M t) < s} =
        ⋃ q ∈ {q ∈ D | a ≤ q ∧ q < s}, {ω | phi M t x (fun v => M.B v ω) q < ε} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      rw [hit_lt_iff (phi_cont M ht hx (M.continuous ω)) ha (hH ω) hD hs]
      constructor
      · rintro ⟨q, h1, h2, h3, h4⟩; exact ⟨q, ⟨h1, h2, h3⟩, h4⟩
      · rintro ⟨q, ⟨h1, h2, h3⟩, h4⟩; exact ⟨q, h1, h2, h3, h4⟩
    rw [this]
    refine MeasurableSet.biUnion (hDc.mono (fun q hq => hq.1)) (fun q hq => ?_)
    exact (M.filtration).mono hq.2.2.le _
      (measurableSet_lt (phi_adapt M t x q) measurable_const)
  · have : {ω | hit (phi M t x (fun v => M.B v ω)) ε a (Hs M t) < s} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact lt_of_le_of_lt (hit_le ha (hH ω)) (not_le.mp hs)
    rw [this]; exact MeasurableSet.univ

theorem Veps_exc (M : Model Ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ t ∈ Set.Icc 0 M.T, ∀ x : ℝ, 0 < x → ∀ h : ℝ≥0, (h : ℝ) ≤ M.T - t →
      ∫ ω, Real.exp (-M.r * h) * Veps M ε (t + h) (M.stock x h ω) ∂M.P ≤ Veps M ε t x := by
  intro t ht x hx h hh
  have hPf : IsProbabilityMeasure M.P := M.probability
  have hhH : h ≤ Hs M t := by
    have : (h : ℝ) ≤ (Hs M t : ℝ) := by rw [Hs_coe M ht.2]; exact hh
    exact_mod_cast this
  have hth : t + (h : ℝ) ∈ Set.Icc 0 M.T := ⟨by have := ht.1; positivity, by linarith⟩
  have hH : ∀ ω, phi M t x (fun v => M.B v ω) (Hs M t) < ε := fun ω => by
    rw [phi_H M ht hx]; exact hε
  set Φ : ℝ × (ℝ≥0 → ℝ) → ℝ := fun z => Real.exp (-M.r * (h : ℝ)) * Psi M ε (t + h) z with hΦ
  have hΦm : Measurable Φ := measurable_const.mul (Psi_meas M ε (t + h))
  have hΦC : ∀ z, |Φ z| ≤ M.K := by
    intro z
    rw [hΦ]; simp only
    rw [abs_mul, Real.abs_exp, abs_of_nonneg (Psi_bounds M ε _ z).1]
    have h1 : Real.exp (-M.r * (h : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := M.r_pos; have : (0:ℝ) ≤ (h : ℝ) := h.2; nlinarith
    calc _ ≤ 1 * M.K := mul_le_mul h1 (Psi_bounds M ε _ z).2 (Psi_bounds M ε _ z).1 zero_le_one
      _ = M.K := one_mul _
  have hms := markov_shift M h Φ hΦm M.K hΦC (M.stock x h) (stock_adapt M x h) Set.univ
    MeasurableSet.univ
  simp only [Measure.restrict_univ] at hms
  have hL : ∫ ω, Real.exp (-M.r * h) * Veps M ε (t + h) (M.stock x h ω) ∂M.P =
      ∫ ω, Φ (M.stock x h ω, fun u => M.B (h + u) ω - M.B h ω) ∂M.P := by
    rw [hms]
    apply integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [hΦ, Veps]
    rw [integral_const_mul]
  set σ1 : Ω → ℝ≥0 := fun ω => hit (phi M t x (fun v => M.B v ω)) ε 0 (Hs M t) with hσ1
  set σ2 : Ω → ℝ≥0 := fun ω => hit (phi M t x (fun v => M.B v ω)) ε h (Hs M t) with hσ2
  have hΦeq : ∀ ω, Φ (M.stock x h ω, fun u => M.B (h + u) ω - M.B h ω) =
      disc M t x (fun v => M.B v ω) (σ2 ω) := by
    intro ω
    have hpc : Continuous (fun u => M.B (h + u) ω - M.B h ω) :=
      ((M.continuous ω).comp (continuous_const.add continuous_id)).sub continuous_const
    simp only [hΦ]
    rw [Psi_eq M hε hth (stock_pos M hx h ω) hpc]
    have hfun : phi M (t + h) (M.stock x h ω) (fun u => M.B (h + u) ω - M.B h ω) =
        fun u => phi M t x (fun v => M.B v ω) (h + u) := funext fun u => phi_shift M t x h u ω
    rw [hfun, disc_shift]
    congr 1
    have hH' : phi M t x (fun v => M.B v ω) (h + Hs M (t + h)) < ε := by
      rw [Hs_shift M hh]; exact hH ω
    rw [hit_shift hH', Hs_shift M hh]
  have hR : Veps M ε t x = ∫ ω, disc M t x (fun v => M.B v ω) (σ1 ω) ∂M.P := by
    unfold Veps
    apply integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    exact Psi_eq M hε ht hx (M.continuous ω)
  rw [hL, hR]
  simp_rw [hΦeq]
  exact Y_os M ht hx σ1 σ2 (fun ω => hit_mono_a bot_le hhH (hH ω)) (fun ω => hit_le hhH (hH ω))
    (hit_opt M ht hx hε bot_le) (hit_opt M ht hx hε hhH)


theorem Veps_at_stop (M : Model Ω) {ε : ℝ} (hε : 0 < ε) {t0 x0 : ℝ} (ht0 : t0 ∈ Set.Icc 0 M.T)
    (hx0 : 0 < x0) (hlt : M.value t0 x0 - M.payoff x0 < ε) :
    Veps M ε t0 x0 = M.value t0 x0 := by
  have hPf : IsProbabilityMeasure M.P := M.probability
  unfold Veps
  have : (fun ω => Psi M ε t0 (x0, fun u => M.B u ω)) =ᵐ[M.P] fun _ => M.value t0 x0 := by
    filter_upwards [stock_zero_ae M x0] with ω hω
    rw [Psi_eq M hε ht0 hx0 (M.continuous ω)]
    have hX0 : Xp M x0 (fun v => M.B v ω) 0 = x0 := by rw [Xp_B]; exact hω
    have hphi0 : phi M t0 x0 (fun v => M.B v ω) 0 < ε := by
      unfold phi; rw [hX0, NNReal.coe_zero, add_zero, Vt_pos_eq M _ hx0]; exact hlt
    have h0 : hit (phi M t0 x0 (fun v => M.B v ω)) ε 0 (Hs M t0) = 0 :=
      le_antisymm (hit_le_of le_rfl bot_le hphi0) bot_le
    rw [h0]; unfold disc; rw [hX0]; simp [Vt_pos_eq M _ hx0]
  rw [integral_congr_ae this]; simp

theorem G_le_Veps (M : Model Ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ t ∈ Set.Icc 0 M.T, ∀ x : ℝ, 0 < x → M.payoff x ≤ Veps M ε t x := by
  have hPf : IsProbabilityMeasure M.P := M.probability
  by_contra hcon
  push Not at hcon
  obtain ⟨t1, ht1, x1, hx1, hlt1⟩ := hcon
  set S : Set ℝ := {v | ∃ t ∈ Set.Icc 0 M.T, ∃ x : ℝ, 0 < x ∧ v = M.payoff x - Veps M ε t x}
    with hSdef
  have hSbdd : BddAbove S := by
    refine ⟨M.K, ?_⟩
    rintro v ⟨t, -, x, hx, rfl⟩
    linarith [payoff_le M hx.le, (Veps_bounds M ε t x).1]
  have hSne : S.Nonempty := ⟨_, t1, ht1, x1, hx1, rfl⟩
  set c := sSup S with hc
  have hcS : ∀ t ∈ Set.Icc 0 M.T, ∀ x : ℝ, 0 < x → M.payoff x - Veps M ε t x ≤ c :=
    fun t ht x hx => le_csSup hSbdd ⟨t, ht, x, hx, rfl⟩
  have hcpos : 0 < c := lt_of_lt_of_le (by linarith) (hcS t1 ht1 x1 hx1)
  have hmaj := excessive_majorant M (fun t x => Veps M ε t x + c)
    (fun t => (Veps_meas M ε t).add_const c) (M.K + c)
    (fun t x => by
      rw [abs_of_nonneg (by linarith [(Veps_bounds M ε t x).1])]
      linarith [(Veps_bounds M ε t x).2])
    (fun t ht x hx => by linarith [hcS t ht x hx])
    (fun t ht x hx h hh => by
      have hexc := Veps_exc M hε t ht x hx h hh
      have hint : Integrable (fun ω => Real.exp (-M.r * h) * Veps M ε (t + h) (M.stock x h ω)) M.P := by
        refine Integrable.of_bound (C := 1 * M.K) ?_ (Filter.Eventually.of_forall fun ω => ?_)
        · exact (measurable_const.mul ((Veps_meas M ε _).comp (stock_meas M x h))).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, abs_of_nonneg (Veps_bounds M ε _ _).1]
          have h1 : Real.exp (-M.r * (h : ℝ)) ≤ 1 := by
            rw [Real.exp_le_one_iff]; have := M.r_pos; have : (0:ℝ) ≤ (h : ℝ) := h.2; nlinarith
          exact mul_le_mul h1 (Veps_bounds M ε _ _).2 (Veps_bounds M ε _ _).1 zero_le_one
      have h1 : Real.exp (-M.r * (h : ℝ)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; have := M.r_pos; have : (0:ℝ) ≤ (h : ℝ) := h.2; nlinarith
      simp only [mul_add]
      rw [integral_add hint (integrable_const _)]
      simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]
      nlinarith)
  set δ := min c ε / 2 with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨v, ⟨t0, ht0, x0, hx0, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hSne (show c - δ < c by linarith)
  have hV := hmaj t0 ht0 x0 hx0
  try simp only at hV
  have hδc : δ ≤ c / 2 := by rw [hδ]; linarith [min_le_left c ε]
  have hδε : δ ≤ ε / 2 := by rw [hδ]; linarith [min_le_right c ε]
  have hlt : M.value t0 x0 - M.payoff x0 < ε := by linarith
  have := Veps_at_stop M hε ht0 hx0 hlt
  linarith [G_le_Vt M t0 hx0, Vt_pos_eq M t0 hx0]


end SnellOE
-- MAIN
open SnellOE in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (t x : ℝ)
    (ht : t ∈ Set.Icc 0 M.T) (hx : 0 < x) :
    ∃ τ : Ω → ℝ≥0, M.Admissible t τ ∧ M.reward x τ = M.value t x ∧
      ∀ ω, M.value (t + τ ω) (M.stock x (τ ω) ω) = M.payoff (M.stock x (τ ω) ω) ∧
        ∀ u : ℝ≥0, u < τ ω →
          M.payoff (M.stock x u ω) < M.value (t + u) (M.stock x u ω) := by
  have hPf : IsProbabilityMeasure M.P := M.probability
  set H := Hs M t with hHdef
  set f : Ω → ℝ≥0 → ℝ := fun ω => phi M t x (fun v => M.B v ω) with hfdef
  have hfc : ∀ ω, ContinuousOn (f ω) (Set.Iic H) := fun ω => phi_cont M ht hx (M.continuous ω)
  have hfH : ∀ ω, f ω H = 0 := fun ω => phi_H M ht hx _
  have hf0 : ∀ ω u, 0 ≤ f ω u := fun ω u => phi_nonneg M t hx _ u
  set εn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hεn
  have hεpos : ∀ n, 0 < εn n := fun n => by positivity
  have hfHε : ∀ n ω, f ω H < εn n := fun n ω => by rw [hfH]; exact hεpos n
  set τn : ℕ → Ω → ℝ≥0 := fun n ω => hit (f ω) (εn n) 0 H with hτn
  set Z : Ω → Set ℝ≥0 := fun ω => {u | u ≤ H ∧ f ω u ≤ 0} with hZ
  set τD : Ω → ℝ≥0 := fun ω => sInf (Z ω) with hτD
  have hZne : ∀ ω, (Z ω).Nonempty := fun ω => ⟨H, le_rfl, (hfH ω).le⟩
  have hZcl : ∀ ω, IsClosed (Z ω) := fun ω =>
    (hfc ω).preimage_isClosed_of_isClosed isClosed_Iic isClosed_Iic
  have hτDmem : ∀ ω, τD ω ∈ Z ω := fun ω => (hZcl ω).csInf_mem (hZne ω) (OrderBot.bddBelow _)
  have hτDH : ∀ ω, τD ω ≤ H := fun ω => (hτDmem ω).1
  have hfτD : ∀ ω, f ω (τD ω) = 0 := fun ω => le_antisymm (hτDmem ω).2 (hf0 ω _)
  have hbefore : ∀ ω u, u < τD ω → 0 < f ω u := by
    intro ω u hu
    by_contra hcon; push Not at hcon
    exact absurd (csInf_le (OrderBot.bddBelow _) ⟨hu.le.trans (hτDH ω), hcon⟩ : τD ω ≤ u) (not_le.mpr hu)
  have hτnD : ∀ n ω, τn n ω ≤ τD ω := fun n ω =>
    hit_le_of bot_le (hτDH ω) (by rw [hfτD]; exact hεpos n)
  have hτnH : ∀ n ω, τn n ω ≤ H := fun n ω => hit_le bot_le (hfHε n ω)
  have hmono : ∀ ω, Monotone (fun n => τn n ω) := by
    intro ω
    apply monotone_nat_of_le_succ
    intro n
    apply hit_mono_eps _ bot_le (hfHε (n + 1) ω)
    simp only [hεn]
    gcongr; linarith
  have hfτn : ∀ n ω, f ω (τn n ω) ≤ εn n := fun n ω => f_hit_le (hfc ω) bot_le (hfHε n ω)
  have hεlim : Filter.Tendsto εn Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hconv : ∀ ω, Filter.Tendsto (fun n => τn n ω) Filter.atTop (nhds (τD ω)) := by
    intro ω
    have hbdd : BddAbove (Set.range (fun n => τn n ω)) := ⟨H, by rintro _ ⟨n, rfl⟩; exact hτnH n ω⟩
    have hL := tendsto_atTop_ciSup (hmono ω) hbdd
    have hLH : (⨆ n, τn n ω) ≤ H := ciSup_le fun n => hτnH n ω
    have hLD : (⨆ n, τn n ω) ≤ τD ω := ciSup_le fun n => hτnD n ω
    have hfL : f ω (⨆ n, τn n ω) ≤ 0 := by
      have h1 : Filter.Tendsto (fun n => f ω (τn n ω)) Filter.atTop (nhds (f ω (⨆ n, τn n ω))) := by
        have h2 : Filter.Tendsto (fun n => τn n ω) Filter.atTop
            (nhdsWithin (⨆ n, τn n ω) (Set.Iic H)) :=
          tendsto_nhdsWithin_iff.mpr ⟨hL, Filter.Eventually.of_forall fun n => hτnH n ω⟩
        exact ((hfc ω) _ hLH).tendsto.comp h2
      exact le_of_tendsto_of_tendsto' h1 hεlim (fun n => hfτn n ω)
    have : τD ω ≤ ⨆ n, τn n ω := csInf_le (OrderBot.bddBelow _) ⟨hLH, hfL⟩
    rwa [le_antisymm hLD this] at hL
  have hopt : ∀ n (s : ℝ≥0), MeasurableSet[M.filtration s] {ω | τn n ω < s} :=
    fun n => hit_opt M ht hx (hεpos n) bot_le
  have hτnm : ∀ n, Measurable (τn n) := by
    intro n
    apply measurable_of_Iio
    intro s
    exact (M.filtration).le s _ (hopt n s)
  -- admissibility
  have hadm : M.Admissible t τD := by
    refine ⟨fun i => ?_, hτDH⟩
    have heq : {ω | ((τD ω : ℝ≥0) : WithTop ℝ≥0) ≤ (i : WithTop ℝ≥0)} =
        ({ω | i ≤ H} ∩ {ω | f ω i ≤ 0}) ∪ ⋂ n, {ω | τn n ω < i} := by
      ext ω
      simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe, Set.mem_union, Set.mem_inter_iff,
        Set.mem_iInter]
      constructor
      · intro hle
        rcases hle.lt_or_eq with hlt | heq
        · exact Or.inr fun n => lt_of_le_of_lt (hτnD n ω) hlt
        · left; rw [← heq]; exact ⟨hτDH ω, (hfτD ω).le⟩
      · rintro (⟨h1, h2⟩ | h)
        · exact csInf_le (OrderBot.bddBelow _) ⟨h1, h2⟩
        · exact le_of_tendsto' (hconv ω) (fun n => (h n).le)
    rw [heq]
    refine MeasurableSet.union ((MeasurableSet.const _).inter ?_) (MeasurableSet.iInter fun n => hopt n i)
    exact measurableSet_le (phi_adapt M t x i) measurable_const
  -- reward bounds
  have hrew_le : ∀ τ : Ω → ℝ≥0, M.reward x τ ≤ M.K := by
    intro τ
    unfold Model.reward
    have := norm_integral_le_of_norm_le_const (μ := M.P)
      (f := fun ω => Real.exp (-M.r * (τ ω : ℝ)) * M.payoff (M.stock x (τ ω) ω)) (C := M.K)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, abs_of_nonneg (payoff_nonneg M _)]
        have h1 : Real.exp (-M.r * (τ ω : ℝ)) ≤ 1 := by
          rw [Real.exp_le_one_iff]; have := M.r_pos; have : (0:ℝ) ≤ (τ ω : ℝ) := (τ ω).2; nlinarith
        calc _ ≤ 1 * M.K := mul_le_mul h1 (payoff_le M (stock_pos M hx _ _).le)
              (payoff_nonneg M _) zero_le_one
          _ = M.K := one_mul _)
    simp only [probReal_univ, mul_one] at this
    exact le_trans (le_abs_self _) (by rwa [Real.norm_eq_abs] at this)
  have hbdd : BddAbove {v | ∃ τ : Ω → ℝ≥0, M.Admissible t τ ∧ v = M.reward x τ} :=
    ⟨M.K, by rintro v ⟨τ, -, rfl⟩; exact hrew_le τ⟩
  have hup : M.reward x τD ≤ M.value t x := le_csSup hbdd ⟨τD, hadm, rfl⟩
  -- lower bound
  have hstep : ∀ n, M.value t x ≤ M.reward x (τn n) + εn n := by
    intro n
    have h1 := excessive_majorant M (Veps M (εn n)) (Veps_meas M (εn n)) M.K
      (fun a b => by rw [abs_of_nonneg (Veps_bounds M _ a b).1]; exact (Veps_bounds M _ a b).2)
      (G_le_Veps M (hεpos n)) (Veps_exc M (hεpos n)) t ht x hx
    have h2 : Veps M (εn n) t x = ∫ ω, disc M t x (fun v => M.B v ω) (τn n ω) ∂M.P := by
      unfold Veps
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω =>
        Psi_eq M (hεpos n) ht hx (M.continuous ω))
    have hio := integrand_ok M x hx (hτnm n)
    have hint : Integrable (fun ω => Real.exp (-M.r * (τn n ω : ℝ)) *
        M.payoff (M.stock x (τn n ω) ω)) M.P :=
      Integrable.of_bound hio.1 M.K (Filter.Eventually.of_forall hio.2)
    have h3 : ∫ ω, disc M t x (fun v => M.B v ω) (τn n ω) ∂M.P ≤
        ∫ ω, (Real.exp (-M.r * (τn n ω : ℝ)) * M.payoff (M.stock x (τn n ω) ω) + εn n) ∂M.P := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun ω => (disc_bounds M _ _ _ _).1
      · exact hint.add (integrable_const _)
      · refine Filter.Eventually.of_forall fun ω => ?_
        have hf := hfτn n ω
        simp only [hfdef, phi] at hf
        simp only [disc]
        rw [Xp_B] at hf ⊢
        have he1 : Real.exp (-M.r * (τn n ω : ℝ)) ≤ 1 := by
          rw [Real.exp_le_one_iff]; have := M.r_pos; have : (0:ℝ) ≤ (τn n ω : ℝ) := (τn n ω).2
          nlinarith
        have he0 := Real.exp_pos (-M.r * (τn n ω : ℝ))
        have hεn := hεpos n
        nlinarith
    rw [integral_add hint (integrable_const _)] at h3
    simp only [integral_const, smul_eq_mul, probReal_univ, one_mul] at h3
    unfold Model.reward
    linarith
  have hlim : Filter.Tendsto (fun n => M.reward x (τn n) + εn n) Filter.atTop
      (nhds (M.reward x τD + 0)) := by
    refine Filter.Tendsto.add ?_ hεlim
    unfold Model.reward
    refine tendsto_integral_of_dominated_convergence (fun _ => M.K)
      (fun n => (integrand_ok M x hx (hτnm n)).1) (integrable_const _)
      (fun n => Filter.Eventually.of_forall (integrand_ok M x hx (hτnm n)).2)
      (Filter.Eventually.of_forall fun ω => ?_)
    have hc : Continuous (fun s : ℝ≥0 => Real.exp (-M.r * (s : ℝ)) * M.payoff (M.stock x s ω)) := by
      unfold Model.payoff Model.stock
      have := M.continuous ω
      fun_prop
    exact (hc.tendsto _).comp (hconv ω)
  rw [add_zero] at hlim
  have hlow : M.value t x ≤ M.reward x τD := ge_of_tendsto' hlim hstep
  refine ⟨τD, hadm, le_antisymm hup hlow, fun ω => ⟨?_, fun u hu => ?_⟩⟩
  · have h := hfτD ω
    simp only [hfdef, phi] at h
    rw [Xp_B, Vt_pos_eq M _ (stock_pos M hx _ ω)] at h
    linarith
  · have h := hbefore ω u hu
    simp only [hfdef, phi] at h
    rw [Xp_B, Vt_pos_eq M _ (stock_pos M hx _ ω)] at h
    linarith
