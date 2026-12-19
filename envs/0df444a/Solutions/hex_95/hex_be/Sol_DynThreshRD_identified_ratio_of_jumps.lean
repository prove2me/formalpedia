-- Prove2me | solution 1 for DynThreshRD.identified_ratio_of_jumps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:19:48.948693+00:00
-- url     : https://prove2.me/submissions/e683ff40-0758-4caa-a650-2ed60e708147

import Definitions.hex_11.hex_ac.Def_DynThreshRD_Conditions
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Finset Preorder
open scoped ENNReal Topology
noncomputable section
namespace DynThreshRD
namespace G2
namespace LOC
lemma measurable_liftHist (t : ℕ) : Measurable (liftHist t) := by
  refine measurable_pi_lambda _ fun i => ?_
  by_cases h : (i : ℕ) = 0
  · simp only [liftHist, h, dif_pos]; exact measurable_const
  · simp only [liftHist, h, dif_neg, not_false_eq_true]; exact measurable_pi_apply _
lemma measurable_St (t : ℕ) : Measurable (fun ω : ℕ → Obs => St ω t) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _
lemma measurable_snoc (t : ℕ) :
    Measurable (fun p : PHist t × Obs => (Fin.snoc p.1 p.2 : PHist (t + 1))) := by
  refine measurable_pi_lambda _ fun j => ?_
  rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply k).comp measurable_fst
  · simp only [Fin.snoc_last]; exact measurable_snd
variable (M : Model) (c : ℝ)
def contK (t : ℕ) : Kernel (PHist t) (ℕ → Obs) :=
  (Kernel.traj (X := fun _ => Obs) (trajKernel M c) t).comap (liftHist t) (measurable_liftHist t)
instance (t : ℕ) : IsMarkovKernel (contK M c t) := by unfold contK; infer_instance
lemma contK_apply (t : ℕ) (s : PHist t) : contK M c t s = contLaw M c t s := rfl
lemma measurable_snocMap (t : ℕ) :
    Measurable (fun p : (PHist t × EReal × Bool) × ℝ =>
      (Fin.snoc p.1.1 ((p.1.2.1, p.1.2.2, p.2) : Obs) : PHist (t + 1))) :=
  (measurable_snoc t).comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))
def FK (t : ℕ) : Kernel (PHist t × EReal × Bool) (ℕ → Obs) :=
  ((M.kY t) ⊗ₖ ((contK M c (t + 1)).comap _ (measurable_snocMap t))).map Prod.snd
instance (t : ℕ) : IsMarkovKernel (FK M c t) := by
  unfold FK; exact Kernel.IsMarkovKernel.map _ measurable_snd
lemma measurable_forcedFun (t : ℕ) (s : PHist t) (z : EReal) (a : Bool) :
    Measurable (fun y : ℝ => contLaw M c (t + 1) (Fin.snoc s ((z, a, y) : Obs))) :=
  (contK M c (t + 1)).measurable.comp ((measurable_snoc t).comp
    (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
lemma FK_apply (t : ℕ) (s : PHist t) (z : EReal) (a : Bool) :
    FK M c t (s, z, a) = forcedLaw M c t s z a := by
  ext S hS
  rw [FK, Kernel.map_apply' _ measurable_snd _ hS,
    Kernel.compProd_apply (hS.preimage measurable_snd), forcedLaw,
    Measure.bind_apply hS (measurable_forcedFun M c t s z a).aemeasurable]
  rfl
instance (t : ℕ) (s : PHist t) (z : EReal) (a : Bool) :
    IsProbabilityMeasure (forcedLaw M c t s z a) := by
  rw [← FK_apply]; infer_instance
instance (t : ℕ) (s : PHist t) : IsProbabilityMeasure (contLaw M c t s) := by
  rw [← contK_apply]; infer_instance
def CK (t : ℕ) : Kernel (ℕ → Obs) (ℕ → Obs) :=
  (contK M c t).comap (fun ω => St ω t) (measurable_St t)
instance (t : ℕ) : IsMarkovKernel (CK M c t) := by unfold CK; infer_instance
def ZK (t : ℕ) (s : PHist t) : Kernel EReal (ℕ → Obs) :=
  (FK M c t).comap (fun z => (s, z, thr c z))
    (measurable_const.prodMk (measurable_id.prodMk (measurable_thr c)))
instance (t : ℕ) (s : PHist t) : IsMarkovKernel (ZK M c t s) := by unfold ZK; infer_instance
lemma measurable_At (t : ℕ) : Measurable (fun ω : ℕ → Obs => At ω t) := by
  unfold At
  exact Measurable.ite ((measurable_fst.comp (measurable_snd.comp (measurable_pi_apply _)))
    (measurableSet_singleton true)) measurable_const measurable_const
lemma measurable_Yt (t : ℕ) : Measurable (fun ω : ℕ → Obs => Yt ω t) :=
  measurable_snd.comp (measurable_snd.comp (measurable_pi_apply _))
lemma measurable_Rat (R : Resp) (t : ℕ) : Measurable (fun ω : ℕ → Obs => R.at ω t) := by
  cases R
  · exact measurable_Yt t
  · exact measurable_At t
lemma measurable_retFrom (T : ℕ∞) (γ : ℝ) (R : Resp) (t : ℕ) :
    Measurable (retFrom T γ R t) := by
  unfold retFrom
  refine Measurable.tsum fun j => ?_
  split_ifs
  · exact measurable_const.mul (measurable_Rat R _)
  · exact measurable_const
lemma measurable_Q (T : ℕ∞) (γ : ℝ) (R : Resp) (t : ℕ) :
    Measurable (fun p : PHist t × EReal × Bool => Q M T γ c R t p.1 p.2.1 p.2.2) := by
  have := ((measurable_retFrom T γ R t).stronglyMeasurable.integral_kernel (κ := FK M c t)).measurable
  convert this using 2 with p
  rw [Q, ← FK_apply]
end LOC
end G2
end DynThreshRD
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace DynThreshRD
namespace G2
def pt (M : Model) (c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ) (t : ℕ) : ℝ :=
  ∫ ω, f t (St ω t) c ∂(law M c)
def qt (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ) (R : Resp) (t : ℕ)
    (a : Bool) : ℝ :=
  ∫ ω, Q M T γ c R t (St ω t) (c : EReal) a * f t (St ω t) c ∂(law M c)
namespace LOC
variable (c : ℝ)
lemma isFiniteMeasure_comap (μ : Measure EReal) [IsFiniteMeasure μ] :
    IsFiniteMeasure (μ.comap Real.toEReal) :=
  ⟨by rw [EReal.measurableEmbedding_coe.comap_apply]; exact measure_lt_top _ _⟩
lemma sand_of_density (μ : Measure EReal) (f : ℝ → ℝ)
    (hdens : ∀ B : Set ℝ, MeasurableSet B →
      μ ((fun x : ℝ => (x : EReal)) '' B) = ∫⁻ z in B, ENNReal.ofReal (f z))
    (hc : ContinuousAt f c) :
    ∀ ε > 0, ∃ δ > 0, ∀ S, MeasurableSet S → S ⊆ Set.Icc (c - δ) (c + δ) →
      μ.comap Real.toEReal S ≤ ENNReal.ofReal (f c + ε) * volume S ∧
        ENNReal.ofReal (f c - ε) * volume S ≤ μ.comap Real.toEReal S := by
  intro ε hε
  obtain ⟨δ0, hδ0, hf⟩ := Metric.continuousAt_iff.1 hc ε hε
  refine ⟨δ0 / 2, by positivity, fun S hS hSI => ?_⟩
  have hx : ∀ x ∈ S, |f x - f c| < ε := by
    intro x hxS
    have := hSI hxS
    rw [← Real.dist_eq]; refine hf ?_
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [this.1, this.2]
  rw [EReal.measurableEmbedding_coe.comap_apply]
  change μ ((fun x : ℝ => (x : EReal)) '' S) ≤ _ ∧ _ ≤ μ ((fun x : ℝ => (x : EReal)) '' S)
  rw [hdens S hS]
  constructor
  · rw [← setLIntegral_const]
    refine setLIntegral_mono' hS fun x hxS => ENNReal.ofReal_le_ofReal ?_
    linarith [(abs_lt.1 (hx x hxS)).2]
  · rw [← setLIntegral_const]
    refine setLIntegral_mono' hS fun x hxS => ENNReal.ofReal_le_ofReal ?_
    linarith [(abs_lt.1 (hx x hxS)).1]
lemma density_limit (ν : Measure ℝ) [IsFiniteMeasure ν] {L : ℝ} (hL : 0 ≤ L)
    (hsand : ∀ ε > 0, ∃ δ > 0, ∀ S, MeasurableSet S → S ⊆ Set.Icc (c - δ) (c + δ) →
      ν S ≤ ENNReal.ofReal (L + ε) * volume S ∧ ENNReal.ofReal (L - ε) * volume S ≤ ν S) :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1) * (ν (Set.Ioc c (c + 1 / ((k : ℝ) + 1)))).toReal)
      atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hS⟩ := hsand (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun k hk => ?_⟩
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsmall : 1 / ((k : ℝ) + 1) ≤ δ := by
    rw [div_le_iff₀ hk1]
    have : 1 / δ < (k : ℝ) + 1 := by
      have : (N : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    rw [div_lt_iff₀ hδ] at this; linarith
  have hsub : Set.Ioc c (c + 1 / ((k : ℝ) + 1)) ⊆ Set.Icc (c - δ) (c + δ) := by
    intro x hx; constructor <;> linarith [hx.1, hx.2]
  obtain ⟨hup, hlo⟩ := hS _ measurableSet_Ioc hsub
  rw [Real.volume_Ioc, show c + 1 / ((k : ℝ) + 1) - c = 1 / ((k : ℝ) + 1) by ring] at hup hlo
  have hfin : ν (Set.Ioc c (c + 1 / ((k : ℝ) + 1))) ≠ ⊤ := measure_ne_top _ _
  have hup' := ENNReal.toReal_mono (by rw [← ENNReal.ofReal_mul (by linarith)]; exact ENNReal.ofReal_ne_top) hup
  rw [← ENNReal.ofReal_mul (by linarith), ENNReal.toReal_ofReal (by positivity)] at hup'
  set v := (ν (Set.Ioc c (c + 1 / ((k : ℝ) + 1)))).toReal with hv
  have hlo'' : (L - ε / 2) * (1 / ((k : ℝ) + 1)) ≤ v := by
    rcases le_or_gt (L - ε / 2) 0 with h0 | h0
    · exact (mul_nonpos_of_nonpos_of_nonneg h0 (by positivity)).trans ENNReal.toReal_nonneg
    · have := ENNReal.toReal_mono hfin hlo
      rwa [← ENNReal.ofReal_mul h0.le, ENNReal.toReal_ofReal (by positivity)] at this
  have e1 : ((k : ℝ) + 1) * ((L + ε / 2) * (1 / ((k : ℝ) + 1))) = L + ε / 2 := by field_simp
  have e2 : ((k : ℝ) + 1) * ((L - ε / 2) * (1 / ((k : ℝ) + 1))) = L - ε / 2 := by field_simp
  rw [Real.dist_eq, abs_lt]
  constructor
  · have := mul_le_mul_of_nonneg_left hlo'' hk1.le
    rw [e2] at this; linarith
  · have := mul_le_mul_of_nonneg_left hup' hk1.le
    rw [e1] at this; linarith
end LOC
end G2
end DynThreshRD
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
noncomputable section
namespace DynThreshRD
namespace G2
namespace LOC
section Helpers
variable {M : Model} {T : ℕ∞} {γ c : ℝ}
lemma BA_bound (hdisc : DiscountOK T γ) : ∃ BA : ℝ, 0 ≤ BA ∧ ∀ t : ℕ,
    ∑' j : ℕ, (if ((t + j : ℕ) : ℕ∞) ≤ T then ENNReal.ofReal (γ ^ j) else 0) ≤ ENNReal.ofReal BA := by
  obtain ⟨hγ0, hγ1, hγT⟩ := hdisc
  rcases eq_top_or_lt_top T with hT | hT
  · refine ⟨(1 - γ)⁻¹, by have := hγT hT; exact inv_nonneg.2 (by linarith), fun t => ?_⟩
    have hγ := hγT hT
    calc ∑' j : ℕ, (if ((t + j : ℕ) : ℕ∞) ≤ T then ENNReal.ofReal (γ ^ j) else 0)
        ≤ ∑' j : ℕ, ENNReal.ofReal (γ ^ j) := ENNReal.tsum_le_tsum fun j => by split_ifs <;> simp
      _ = ENNReal.ofReal (∑' j : ℕ, γ ^ j) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j => pow_nonneg hγ0.le j)
            (summable_geometric_of_lt_one hγ0.le hγ)).symm
      _ = ENNReal.ofReal (1 - γ)⁻¹ := by rw [tsum_geometric_of_lt_one hγ0.le hγ]
  · obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.1 hT.ne
    refine ⟨(k : ℝ) + 1, by positivity, fun t => ?_⟩
    have hsupp : ∀ j ∉ Finset.range (k + 1),
        (if ((t + j : ℕ) : ℕ∞) ≤ (k : ℕ∞) then ENNReal.ofReal (γ ^ j) else 0) = 0 := by
      intro j hj
      rw [Finset.mem_range, not_lt] at hj
      rw [if_neg]
      intro h
      have : t + j ≤ k := by exact_mod_cast h
      omega
    rw [tsum_eq_sum hsupp]
    calc ∑ j ∈ Finset.range (k + 1),
          (if ((t + j : ℕ) : ℕ∞) ≤ (k : ℕ∞) then ENNReal.ofReal (γ ^ j) else 0)
        ≤ ∑ j ∈ Finset.range (k + 1), (1 : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs
          · rw [ENNReal.ofReal_le_one]; exact pow_le_one₀ hγ0.le hγ1
          · exact zero_le
      _ = ENNReal.ofReal ((k : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
          push_cast; ring
lemma enorm_retFrom_le (hγ : 0 ≤ γ) (R : Resp) (t : ℕ) (ω : ℕ → Obs) :
    ‖retFrom T γ R t ω‖ₑ ≤ absRetFrom T γ R t ω := by
  unfold retFrom absRetFrom
  refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun j => ?_)
  split_ifs
  · rw [enorm_mul, Real.enorm_eq_ofReal_abs (γ ^ j), abs_of_nonneg (pow_nonneg hγ j)]
  · simp
lemma enorm_At_le (ω : ℕ → Obs) (t : ℕ) : ‖At ω t‖ₑ ≤ 1 := by
  unfold At; split_ifs <;> simp
lemma absRetFrom_A_le {BA : ℝ}
    (hBA : ∀ t : ℕ, ∑' j : ℕ, (if ((t + j : ℕ) : ℕ∞) ≤ T then ENNReal.ofReal (γ ^ j) else 0) ≤
      ENNReal.ofReal BA) (t : ℕ) (ω : ℕ → Obs) :
    absRetFrom T γ .A t ω ≤ ENNReal.ofReal BA := by
  refine le_trans (ENNReal.tsum_le_tsum fun j => ?_) (hBA t)
  split_ifs
  · calc ENNReal.ofReal (γ ^ j) * ‖Resp.at .A ω (t + j)‖ₑ ≤ ENNReal.ofReal (γ ^ j) * 1 :=
          by gcongr; exact enorm_At_le ω _
      _ = _ := mul_one _
  · exact le_rfl
lemma enorm_le_one_add_sq (x : ℝ) : ‖x‖ₑ ≤ 1 + ‖x‖ₑ ^ 2 := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one, ← ENNReal.ofReal_pow (abs_nonneg x),
    ← ENNReal.ofReal_add zero_le_one (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [abs_nonneg x, sq_abs x]
end Helpers
section Env
variable {M : Model} {T : ℕ∞} {γ c : ℝ} {f : (t : ℕ) → PHist t → ℝ → ℝ} {K : ℝ → ℝ} {η : ℝ}
  {Bf Bm2 : (t : ℕ) → PHist t → ℝ}
end Env
section Integ
variable {M : Model} {T : ℕ∞} {γ c : ℝ}
lemma enorm_Q_le (t : ℕ) (T' : ℕ∞) (R : Resp) (s : PHist t) (z : EReal) (a : Bool) :
    ‖Q M T' γ c R t s z a‖ₑ ≤ 1 + m2 M T' γ c R t s z a := by
  unfold Q m2
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc ∫⁻ ω, ‖retFrom T' γ R t ω‖ₑ ∂(forcedLaw M c t s z a)
      ≤ ∫⁻ ω, (1 + ENNReal.ofReal (retFrom T' γ R t ω ^ 2)) ∂(forcedLaw M c t s z a) := by
        refine lintegral_mono fun ω => (enorm_le_one_add_sq _).trans ?_
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    _ = 1 + ∫⁻ ω, ENNReal.ofReal (retFrom T' γ R t ω ^ 2) ∂(forcedLaw M c t s z a) := by
        rw [lintegral_add_left measurable_const]; simp
lemma abs_Q_le_of_m2 (t : ℕ) (T' : ℕ∞) (R : Resp) (s : PHist t) (z : EReal) (a : Bool) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : m2 M T' γ c R t s z a ≤ ENNReal.ofReal B) :
    |Q M T' γ c R t s z a| ≤ 1 + B := by
  have h := (enorm_Q_le (M := M) (γ := γ) (c := c) t T' R s z a).trans (add_le_add_right hB 1)
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hB0,
    ENNReal.ofReal_le_ofReal_iff (by linarith)] at h
  exact h
lemma abs_Q_A_le (hγ : 0 ≤ γ) {BA : ℝ} (hBA0 : 0 ≤ BA)
    (hBA : ∀ t : ℕ, ∑' j : ℕ, (if ((t + j : ℕ) : ℕ∞) ≤ T then ENNReal.ofReal (γ ^ j) else 0) ≤
      ENNReal.ofReal BA) (t : ℕ) (s : PHist t) (z : EReal) (a : Bool) :
    |Q M T γ c .A t s z a| ≤ BA := by
  have h : ‖Q M T γ c .A t s z a‖ₑ ≤ ENNReal.ofReal BA := by
    unfold Q
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    calc ∫⁻ ω, ‖retFrom T γ .A t ω‖ₑ ∂(forcedLaw M c t s z a)
        ≤ ∫⁻ _ω, ENNReal.ofReal BA ∂(forcedLaw M c t s z a) :=
          lintegral_mono fun ω => (enorm_retFrom_le hγ _ t ω).trans (absRetFrom_A_le hBA t ω)
      _ = ENNReal.ofReal BA := by simp
  rwa [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hBA0] at h
end Integ
section Env2
variable {M : Model} {T : ℕ∞} {γ c : ℝ} {f : (t : ℕ) → PHist t → ℝ → ℝ} {K : ℝ → ℝ} {η : ℝ}
  {Bf Bm2 : (t : ℕ) → PHist t → ℝ}
lemma env_tsum_lt_top (henv : Assumption5Env M T γ c f K η Bf Bm2) (hγ : 0 ≤ γ) :
    ∑' t : ℕ, (if (t : ℕ∞) ≤ T then ENNReal.ofReal (γ ^ t) *
      ∫⁻ ω, ENNReal.ofReal (Bm2 t (St ω t) * Bf t (St ω t)) ∂(law M c) else 0) < ⊤ := by
  have h := henv.2.2.2.2.1
  have hm : ∀ t : ℕ, AEMeasurable (fun ω => if (t : ℕ∞) ≤ T then
      ENNReal.ofReal (γ ^ t * Bm2 t (St ω t) * Bf t (St ω t)) else 0) (law M c) := by
    intro t
    split_ifs with ht
    · obtain ⟨hBf, hBm2, -⟩ := henv.2.2.2.1 t ht
      exact (ENNReal.measurable_ofReal.comp ((measurable_const.mul (hBm2.comp (measurable_St t))).mul
        (hBf.comp (measurable_St t)))).aemeasurable
    · exact aemeasurable_const
  rw [lintegral_tsum hm] at h
  refine lt_of_le_of_lt (le_of_eq ?_) h
  congr 1; funext t
  split_ifs with ht
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; funext ω
    rw [← ENNReal.ofReal_mul (pow_nonneg hγ t), mul_assoc]
  · simp
lemma lintegral_env_lt_top (henv : Assumption5Env M T γ c f K η Bf Bm2) (hγ : 0 < γ) (t : ℕ)
    (ht : (t : ℕ∞) ≤ T) :
    ∫⁻ ω, ENNReal.ofReal (Bm2 t (St ω t) * Bf t (St ω t)) ∂(law M c) < ⊤ := by
  have h := lt_of_le_of_lt (ENNReal.le_tsum t) (env_tsum_lt_top henv hγ.le)
  rw [if_pos ht] at h
  rcases ENNReal.mul_lt_top_iff.1 h with h' | h' | h'
  · exact h'.2
  · exact absurd h' (by simp [pow_pos hγ t])
  · rw [h']; exact ENNReal.zero_lt_top
lemma env_ae (henv : Assumption5Env M T γ c f K η Bf Bm2) (t : ℕ) (ht : (t : ℕ∞) ≤ T) :
    ∀ᵐ ω ∂(law M c), 1 ≤ Bm2 t (St ω t) ∧ 1 ≤ Bf t (St ω t) ∧
      ∀ z : ℝ, |z - c| ≤ η → f t (St ω t) z ≤ Bf t (St ω t) ∧
        ∀ a : Bool, m2 M T γ c .Y t (St ω t) (z : EReal) a ≤ ENNReal.ofReal (Bm2 t (St ω t)) := by
  have hη := henv.2.2.1
  filter_upwards [(henv.2.2.2.1 t ht).2.2] with ω hω
  refine ⟨hω.1, ?_, fun z hz => ⟨(le_max_left _ _).trans (hω.2 z hz).1, (hω.2 z hz).2⟩⟩
  exact (le_max_right _ _).trans (hω.2 c (by simp [hη.le])).1
lemma integrable_env (henv : Assumption5Env M T γ c f K η Bf Bm2) (hγ : 0 < γ) (t : ℕ)
    (ht : (t : ℕ∞) ≤ T) :
    Integrable (fun ω => Bm2 t (St ω t) * Bf t (St ω t)) (law M c) := by
  obtain ⟨hBf, hBm2, -⟩ := henv.2.2.2.1 t ht
  refine ⟨((hBm2.comp (measurable_St t)).mul (hBf.comp (measurable_St t))).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) (lintegral_env_lt_top henv hγ t ht)
  filter_upwards [env_ae henv t ht] with ω hω
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (by nlinarith [hω.1, hω.2.1])]
lemma aemeas_f (hA3 : Assumption3 M T γ c f) (t : ℕ) (ht : (t : ℕ∞) ≤ T) :
    AEMeasurable (fun ω => f t (St ω t) c) (law M c) := by
  have hS : ∀ k : ℕ, MeasurableSet ((fun x : ℝ => (x : EReal)) ''
      Set.Ioc c (c + 1 / ((k : ℝ) + 1))) :=
    fun k => EReal.measurableEmbedding_coe.measurableSet_image.2 measurableSet_Ioc
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun (k : ℕ) ω => ((k : ℝ) + 1) * (M.kZ t (St ω t) ((fun x : ℝ => (x : EReal)) ''
      Set.Ioc c (c + 1 / ((k : ℝ) + 1)))).toReal) (fun k => ?_) ?_
  · exact (measurable_const.mul (ENNReal.measurable_toReal.comp
      (((M.kZ t).measurable_coe (hS k)).comp (measurable_St t)))).aemeasurable
  · filter_upwards [hA3.2.1 t ht] with ω hω
    have := isFiniteMeasure_comap (M.kZ t (St ω t))
    have := density_limit c ((M.kZ t (St ω t)).comap Real.toEReal)
      ((hA3.1 t ht (St ω t)).1 c) (sand_of_density c _ _ (hA3.1 t ht (St ω t)).2 hω)
    simpa [EReal.measurableEmbedding_coe.comap_apply] using this
end Env2
section General
variable {M : Model} {T : ℕ∞} {γ c : ℝ} {f : (t : ℕ) → PHist t → ℝ → ℝ} {K : ℝ → ℝ} {η : ℝ}
  {Bf Bm2 : (t : ℕ) → PHist t → ℝ}
end General
section Weights
variable {c : ℝ}
end Weights
section Tail
variable {M : Model} {γ c : ℝ}
end Tail
section Rates
variable {γ : ℝ}
end Rates
section Bounds
variable {M : Model} {T : ℕ∞} {γ c : ℝ} {f : (t : ℕ) → PHist t → ℝ → ℝ} {K : ℝ → ℝ} {η : ℝ}
  {Bf Bm2 : (t : ℕ) → PHist t → ℝ}
end Bounds
section Misc
end Misc
section Pop
variable {M : Model} {T : ℕ∞} {γ c : ℝ} {f : (t : ℕ) → PHist t → ℝ → ℝ} {K : ℝ → ℝ} {η : ℝ}
  {Bf Bm2 : (t : ℕ) → PHist t → ℝ}
def envE (M : Model) (c : ℝ) (Bf Bm2 : (t : ℕ) → PHist t → ℝ) (t : ℕ) : ℝ :=
  ∫ ω, Bm2 t (St ω t) * Bf t (St ω t) ∂(law M c)
lemma summable_envE (henv : Assumption5Env M T γ c f K η Bf Bm2) (hγ : 0 < γ) :
    Summable (fun t : ℕ => if (t : ℕ∞) ≤ T then γ ^ t * envE M c Bf Bm2 t else 0) := by
  have h := env_tsum_lt_top henv hγ.le
  refine (ENNReal.summable_toReal h.ne).congr fun t => ?_
  split_ifs with ht
  · have hI : envE M c Bf Bm2 t =
        (∫⁻ ω, ENNReal.ofReal (Bm2 t (St ω t) * Bf t (St ω t)) ∂(law M c)).toReal :=
      integral_eq_lintegral_of_nonneg_ae (by
        filter_upwards [env_ae henv t ht] with ω hω
        simp only [Pi.zero_apply]; nlinarith [hω.1, hω.2.1]) (integrable_env henv hγ t ht).1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hγ.le t), hI]
  · simp
lemma abs_Qf_le (hdisc : DiscountOK T γ) (hA3 : Assumption3 M T γ c f)
    (henv : Assumption5Env M T γ c f K η Bf Bm2) {BA : ℝ} (hBA0 : 0 ≤ BA)
    (hBA : ∀ t : ℕ, ∑' j : ℕ, (if ((t + j : ℕ) : ℕ∞) ≤ T then ENNReal.ofReal (γ ^ j) else 0) ≤
      ENNReal.ofReal BA) (t : ℕ) (ht : (t : ℕ∞) ≤ T) :
    ∀ᵐ ω ∂(law M c), ∀ (R : Resp) (a : Bool),
      |Q M T γ c R t (St ω t) (c : EReal) a * f t (St ω t) c| ≤
        (2 + BA) * (Bm2 t (St ω t) * Bf t (St ω t)) := by
  filter_upwards [env_ae henv t ht] with ω hω R a
  have hη : |c - c| ≤ η := by simp [henv.2.2.1.le]
  have hf0 : 0 ≤ f t (St ω t) c := (hA3.1 t ht (St ω t)).1 c
  have hfB := (hω.2.2 c hη).1
  have hQ : |Q M T γ c R t (St ω t) (c : EReal) a| ≤ (2 + BA) * Bm2 t (St ω t) := by
    cases R
    · have := abs_Q_le_of_m2 (M := M) (γ := γ) (c := c) t T .Y (St ω t) (c : EReal) a
          (by linarith [hω.1]) ((hω.2.2 c hη).2 a)
      nlinarith [hω.1]
    · have := abs_Q_A_le (M := M) (c := c) hdisc.1.le hBA0 hBA t (St ω t) (c : EReal) a
      nlinarith [hω.1]
  rw [abs_mul, abs_of_nonneg hf0]
  calc |Q M T γ c R t (St ω t) (c : EReal) a| * f t (St ω t) c
      ≤ (2 + BA) * Bm2 t (St ω t) * f t (St ω t) c := mul_le_mul_of_nonneg_right hQ hf0
    _ ≤ (2 + BA) * Bm2 t (St ω t) * Bf t (St ω t) :=
        mul_le_mul_of_nonneg_left hfB (by nlinarith [hω.1])
    _ = _ := by ring
lemma fc_le (hA3 : Assumption3 M T γ c f) (henv : Assumption5Env M T γ c f K η Bf Bm2) (t : ℕ)
    (ht : (t : ℕ∞) ≤ T) :
    ∀ᵐ ω ∂(law M c), 0 ≤ f t (St ω t) c ∧ f t (St ω t) c ≤ Bm2 t (St ω t) * Bf t (St ω t) := by
  filter_upwards [env_ae henv t ht] with ω hω
  have hη : |c - c| ≤ η := by simp [henv.2.2.1.le]
  have hfB := (hω.2.2 c hη).1
  refine ⟨(hA3.1 t ht (St ω t)).1 c, ?_⟩
  nlinarith [hω.1, hω.2.1]
lemma integrable_fc (hdisc : DiscountOK T γ) (hA3 : Assumption3 M T γ c f)
    (henv : Assumption5Env M T γ c f K η Bf Bm2) (t : ℕ) (ht : (t : ℕ∞) ≤ T) :
    Integrable (fun ω => f t (St ω t) c) (law M c) := by
  refine Integrable.mono' (integrable_env henv hdisc.1 t ht) (aemeas_f hA3 t ht).aestronglyMeasurable ?_
  filter_upwards [fc_le hA3 henv t ht] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; exact hω.2
lemma integrable_Qf (hdisc : DiscountOK T γ) (hA3 : Assumption3 M T γ c f)
    (henv : Assumption5Env M T γ c f K η Bf Bm2) {BA : ℝ} (hBA0 : 0 ≤ BA)
    (hBA : ∀ t : ℕ, ∑' j : ℕ, (if ((t + j : ℕ) : ℕ∞) ≤ T then ENNReal.ofReal (γ ^ j) else 0) ≤
      ENNReal.ofReal BA) (t : ℕ) (ht : (t : ℕ∞) ≤ T) (R : Resp) (a : Bool) :
    Integrable (fun ω => Q M T γ c R t (St ω t) (c : EReal) a * f t (St ω t) c) (law M c) := by
  refine Integrable.mono' ((integrable_env henv hdisc.1 t ht).const_mul (2 + BA)) ?_ ?_
  · refine AEMeasurable.aestronglyMeasurable (AEMeasurable.mul ?_ (aemeas_f hA3 t ht))
    have h1 := measurable_Q M c T γ R t
    have h2 : Measurable (fun ω : ℕ → Obs => ((St ω t, (c : EReal), a) : PHist t × EReal × Bool)) :=
      (measurable_St t).prodMk (measurable_const.prodMk measurable_const)
    exact (Measurable.comp (g := fun p : PHist t × EReal × Bool => Q M T γ c R t p.1 p.2.1 p.2.2)
      (f := fun ω : ℕ → Obs => ((St ω t, (c : EReal), a) : PHist t × EReal × Bool)) h1 h2).aemeasurable
  · filter_upwards [abs_Qf_le hdisc hA3 henv hBA0 hBA t ht] with ω hω
    rw [Real.norm_eq_abs]; exact hω R a
def gterm (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ) (t : ℕ)
    (ω : ℕ → Obs) : ℝ :=
  if (t : ℕ∞) ≤ T then γ ^ t * (dQ M T γ c .A t (St ω t) * f t (St ω t) c) else 0
end Pop
section Theorems
variable {M : Model} {T : ℕ∞} {γ c : ℝ} {f : (t : ℕ) → PHist t → ℝ → ℝ} {K : ℝ → ℝ}
  {h : ℕ → ℝ} {Tn : ℕ → ℕ}
theorem summable_pt (hcond : (DiscountOK T γ ∧ Assumption3 M T γ c f ∧ Assumption4 M T γ c f ∧ Assumption5 M T γ c f K)) :
    Summable (fun t : ℕ => if (t : ℕ∞) ≤ T then γ ^ t * pt M c f t else 0) := by
  obtain ⟨hdisc, hA3, -, ⟨η, Bf, Bm2, henv⟩⟩ := hcond
  have hγ := hdisc.1
  refine Summable.of_nonneg_of_le (fun t => ?_) (fun t => ?_) (summable_envE henv hγ)
  · split_ifs with ht
    · exact mul_nonneg (pow_nonneg hγ.le t) (integral_nonneg_of_ae (by
        filter_upwards [fc_le hA3 henv t ht] with ω hω; exact hω.1))
    · exact le_rfl
  · split_ifs with ht
    · refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ.le t)
      exact integral_mono_of_nonneg (by filter_upwards [fc_le hA3 henv t ht] with ω hω; exact hω.1)
        (integrable_env henv hγ t ht) (by filter_upwards [fc_le hA3 henv t ht] with ω hω; exact hω.2)
    · exact le_rfl
theorem summable_qt (hcond : (DiscountOK T γ ∧ Assumption3 M T γ c f ∧ Assumption4 M T γ c f ∧ Assumption5 M T γ c f K)) (R : Resp) (a : Bool) :
    Summable (fun t : ℕ => if (t : ℕ∞) ≤ T then γ ^ t * qt M T γ c f R t a else 0) := by
  obtain ⟨hdisc, hA3, -, ⟨η, Bf, Bm2, henv⟩⟩ := hcond
  have hγ := hdisc.1
  obtain ⟨BA, hBA0, hBA⟩ := BA_bound hdisc
  refine Summable.of_norm_bounded ((summable_envE henv hγ).mul_left (2 + BA)) fun t => ?_
  split_ifs with ht
  · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hγ.le t)]
    have h1 : ‖qt M T γ c f R t a‖ ≤ (2 + BA) * envE M c Bf Bm2 t := by
      unfold qt envE
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le ((integrable_env henv hγ t ht).const_mul _) ?_
      filter_upwards [abs_Qf_le hdisc hA3 henv hBA0 hBA t ht] with ω hω
      rw [Real.norm_eq_abs]; exact hω R a
    rw [Real.norm_eq_abs] at h1
    calc γ ^ t * |qt M T γ c f R t a| ≤ γ ^ t * ((2 + BA) * envE M c Bf Bm2 t) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hγ.le t)
      _ = _ := by ring
  · simp
theorem Fdens_pos (hcond : (DiscountOK T γ ∧ Assumption3 M T γ c f ∧ Assumption4 M T γ c f ∧ Assumption5 M T γ c f K)) : 0 < Fdens M T γ c f c := by
  have hsum : Summable (fun t : ℕ => if (t : ℕ∞) ≤ T then
      γ ^ t * ∫ ω, f t (St ω t) c ∂(law M c) else 0) := summable_pt hcond
  obtain ⟨hdisc, hA3, -, ⟨η, Bf, Bm2, henv⟩⟩ := hcond
  have hγ := hdisc.1
  have hnn : ∀ t : ℕ, 0 ≤ (if (t : ℕ∞) ≤ T then γ ^ t * ∫ ω, f t (St ω t) c ∂(law M c) else 0) := by
    intro t
    split_ifs with ht
    · exact mul_nonneg (pow_nonneg hγ.le t) (integral_nonneg_of_ae (by
        filter_upwards [fc_le hA3 henv t ht] with ω hω; exact hω.1))
    · exact le_rfl
  have key : ENNReal.ofReal (Fdens M T γ c f c) = ∫⁻ ω, ∑' t : ℕ, (if (t : ℕ∞) ≤ T then
      ENNReal.ofReal (γ ^ t * f t (St ω t) c) else 0) ∂(law M c) := by
    rw [lintegral_tsum (fun t => by
      split_ifs with ht
      · exact ENNReal.measurable_ofReal.comp_aemeasurable ((aemeas_f hA3 t ht).const_mul _)
      · exact aemeasurable_const)]
    unfold Fdens dsum
    rw [ENNReal.ofReal_tsum_of_nonneg hnn hsum]
    refine tsum_congr fun t => ?_
    split_ifs with ht
    · rw [← integral_const_mul]
      refine ofReal_integral_eq_lintegral_ofReal ((integrable_fc hdisc hA3 henv t ht).const_mul _) ?_
      filter_upwards [fc_le hA3 henv t ht] with ω hω
      exact mul_nonneg (pow_nonneg hγ.le t) hω.1
    · simp
  have h3 := hA3.2.2
  rw [← key] at h3
  exact ENNReal.ofReal_pos.1 h3
theorem gradSum_eq (hcond : (DiscountOK T γ ∧ Assumption3 M T γ c f ∧ Assumption4 M T γ c f ∧ Assumption5 M T γ c f K)) (R : Resp) :
    gradSum M T γ c f R =
      dsum T γ (fun t => qt M T γ c f R t true) - dsum T γ (fun t => qt M T γ c f R t false) := by
  have h1 := summable_qt hcond R true
  have h0 := summable_qt hcond R false
  obtain ⟨hdisc, hA3, -, ⟨η, Bf, Bm2, henv⟩⟩ := hcond
  obtain ⟨BA, hBA0, hBA⟩ := BA_bound hdisc
  rw [show dsum T γ (fun t => qt M T γ c f R t true) - dsum T γ (fun t => qt M T γ c f R t false) =
    ∑' t : ℕ, ((if (t : ℕ∞) ≤ T then γ ^ t * qt M T γ c f R t true else 0) -
      (if (t : ℕ∞) ≤ T then γ ^ t * qt M T γ c f R t false else 0)) from (h1.tsum_sub h0).symm]
  unfold gradSum dsum
  refine tsum_congr fun t => ?_
  split_ifs with ht
  · rw [← mul_sub]
    congr 1
    unfold qt dQ
    rw [← integral_sub (integrable_Qf hdisc hA3 henv hBA0 hBA t ht R true)
      (integrable_Qf hdisc hA3 henv hBA0 hBA t ht R false)]
    beta_reduce
    exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
  · simp
theorem tauR_eq (hcond : (DiscountOK T γ ∧ Assumption3 M T γ c f ∧ Assumption4 M T γ c f ∧ Assumption5 M T γ c f K)) (R : Resp) :
    tauR M T γ c f R = gradSum M T γ c f R / Fdens M T γ c f c := by
  rw [gradSum_eq hcond R, sub_div]; rfl
theorem gradSum_A_pos (hcond : (DiscountOK T γ ∧ Assumption3 M T γ c f ∧ Assumption4 M T γ c f ∧ Assumption5 M T γ c f K)) : 0 < gradSum M T γ c f .A := by
  obtain ⟨hdisc, hA3, hA4, ⟨η, Bf, Bm2, henv⟩⟩ := hcond
  obtain ⟨BA, hBA0, hBA⟩ := BA_bound hdisc
  have hγ := hdisc.1
  have hint : ∀ t, Integrable (gterm M T γ c f t) (law M c) := by
    intro t
    unfold gterm
    split_ifs with ht
    · refine Integrable.const_mul ?_ _
      unfold dQ
      simp_rw [sub_mul]
      exact (integrable_Qf hdisc hA3 henv hBA0 hBA t ht .A true).sub
        (integrable_Qf hdisc hA3 henv hBA0 hBA t ht .A false)
    · exact integrable_const _
  have hbd : ∀ t, ∫ ω, ‖gterm M T γ c f t ω‖ ∂(law M c) ≤
      2 * (2 + BA) * (if (t : ℕ∞) ≤ T then γ ^ t * envE M c Bf Bm2 t else 0) := by
    intro t
    unfold gterm
    split_ifs with ht
    · calc ∫ ω, ‖γ ^ t * (dQ M T γ c .A t (St ω t) * f t (St ω t) c)‖ ∂(law M c)
          ≤ ∫ ω, (2 * (2 + BA) * γ ^ t) * (Bm2 t (St ω t) * Bf t (St ω t)) ∂(law M c) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun ω => norm_nonneg _)
              ((integrable_env henv hγ t ht).const_mul _) ?_
            filter_upwards [abs_Qf_le hdisc hA3 henv hBA0 hBA t ht] with ω hω
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ.le t)]
            unfold dQ
            rw [sub_mul]
            calc γ ^ t * |Q M T γ c .A t (St ω t) (c : EReal) true * f t (St ω t) c -
                  Q M T γ c .A t (St ω t) (c : EReal) false * f t (St ω t) c|
                ≤ γ ^ t * (|Q M T γ c .A t (St ω t) (c : EReal) true * f t (St ω t) c| +
                  |Q M T γ c .A t (St ω t) (c : EReal) false * f t (St ω t) c|) := by
                  gcongr; exact abs_sub _ _
              _ ≤ γ ^ t * ((2 + BA) * (Bm2 t (St ω t) * Bf t (St ω t)) +
                  (2 + BA) * (Bm2 t (St ω t) * Bf t (St ω t))) := by
                  gcongr
                  · exact hω .A true
                  · exact hω .A false
              _ = _ := by ring
        _ = 2 * (2 + BA) * (γ ^ t * envE M c Bf Bm2 t) := by
            rw [integral_const_mul]; unfold envE; ring
    · simp
  have hsum : Summable (fun t => ∫ ω, ‖gterm M T γ c f t ω‖ ∂(law M c)) :=
    Summable.of_nonneg_of_le (fun t => integral_nonneg fun _ => norm_nonneg _) hbd
      ((summable_envE henv hγ).mul_left _)
  have h4 : 0 < ∫ ω, ∑' t, gterm M T γ c f t ω ∂(law M c) := hA4.2
  rw [← integral_tsum_of_summable_integral_norm hint hsum] at h4
  refine lt_of_lt_of_eq h4 ?_
  unfold gradSum dsum
  refine tsum_congr fun t => ?_
  unfold gterm
  split_ifs with ht
  · exact integral_const_mul _ _
  · simp
end Theorems
end LOC
end G2
end DynThreshRD
end
end
end
end

open DynThreshRD G2.LOC
theorem solution (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ)
    (K : ℝ → ℝ) (hd : DiscountOK T γ) (h3 : Assumption3 M T γ c f)
    (h4 : Assumption4 M T γ c f) (h5 : Assumption5 M T γ c f K) :
    0 < tauR M T γ c f .A ∧ ratio9 M T γ c f = tauR M T γ c f .Y / tauR M T γ c f .A := by
  have hc : DiscountOK T γ ∧ Assumption3 M T γ c f ∧ Assumption4 M T γ c f ∧ Assumption5 M T γ c f K :=
    ⟨hd, h3, h4, h5⟩
  have hp := Fdens_pos hc
  rw [tauR_eq hc .A, tauR_eq hc .Y]
  exact ⟨div_pos (gradSum_A_pos hc) hp, by unfold ratio9; field_simp⟩
