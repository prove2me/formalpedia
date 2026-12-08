-- Prove2me | solution 1 for DynPrincipalAgent.HJB.lemma_4_7_girsanov_stopped_contract
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T19:58:29.603004+00:00
-- url     : https://prove2.me/submissions/9d63c7b4-f048-44aa-8b50-6f4dd0d48030

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Theorems.hex_94.hex_be.Thm_Peng1990_SMP_ito_unique_ae
import Theorems.hex_78.hex_42.Thm_Peng1990_SMP_ito_zero
import Theorems.hex_a0.hex_c1.Thm_Peng1990_SMP_simple_isometry
import Theorems.hex_bf.hex_d2.Thm_Peng1990_SMP_simple_integral_memLp
import Theorems.hex_e6.hex_96.Thm_DynPrincipalAgent_HJB_simple_exp_martingale
import Theorems.hex_1a.hex_09.Thm_Peng1990_SMP_simple_add
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc
import Theorems.hex_1a.hex_53.Thm_Peng1990_SMP_simple_dense
import Theorems.hex_65.hex_75.Thm_Peng1990_SMP_ito_exists
import Theorems.hex_d9.hex_b6.Thm_Peng1990_SMP_ito_isometry
import Theorems.hex_83.hex_c2.Thm_Peng1990_SMP_ito_memLp
import Theorems.hex_4d.hex_be.Thm_Peng1990_SMP_ito_condExp_cov
import Theorems.hex_7d.hex_9d.Thm_Peng1990_SMP_ito_add
import Theorems.hex_33.hex_22.Thm_Peng1990_SMP_ito_smul
import Theorems.hex_17.hex_b8.Thm_DynPrincipalAgent_HJB_ito_exists_filt
import Theorems.hex_24.hex_1b.Thm_DynPrincipalAgent_HJB_ito_indicator_pullout
import Theorems.hex_53.hex_1f.Thm_DynPrincipalAgent_HJB_exp_bmo_unit_mean
import Theorems.hex_b7.hex_3b.Thm_Peng1990_SMP_ito_congr_integrand
import Theorems.hex_17.hex_7f.Thm_Peng1990_SMP_ito_zero_at_zero
import Theorems.hex_35.hex_d7.Thm_DynPrincipalAgent_HJB_lemma_2_5
import Theorems.hex_33.hex_ca.Thm_DynPrincipalAgent_HJB_girsanov_bmo_mean_zero
import Theorems.hex_20.hex_15.Thm_DynPrincipalAgent_HJB_lemma_3_4
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing
import Theorems.hex_cb.hex_aa.Thm_DynPrincipalAgent_HJB_exp_bmo_cond_unit_mean
import Theorems.hex_a7.hex_c5.Thm_DynPrincipalAgent_HJB_exp_bmo_mart
import Theorems.hex_59.hex_66.Thm_DynPrincipalAgent_HJB_exp_bmo_energy
import Theorems.hex_07.hex_70.Thm_DynPrincipalAgent_HJB_exp_qv_bounded_unit_mean

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
namespace ZeroJ

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The one-dimensional Brownian motion of a setting, as a `Fin 1`-dimensional standard one. -/
lemma stdBrownian (S : Setting Ω) :
    IsStdBrownian S.P (fun s ω (_ : Fin 1) => S.B s ω) := by
  have := S.isProb
  refine ⟨fun s => measurable_pi_lambda _ fun _ => S.meas s, fun _ => S.brownian, ?_⟩
  exact iIndepFun.of_subsingleton

lemma filt_le (S : Setting Ω) (t : ℝ≥0) (s : ℝ≥0) :
    S.filt t s ≤ brownianFiltration (stdBrownian S) s := by
  show (⨆ j ≤ s, MeasurableSpace.comap (S.shiftB t j) inferInstance) ≤
    (⨆ j ≤ s, MeasurableSpace.comap (fun ω (_ : Fin 1) => S.B j ω) inferInstance)
  have hB : ∀ k ≤ s, Measurable[⨆ j ≤ s, MeasurableSpace.comap
      (fun ω (_ : Fin 1) => S.B j ω) inferInstance] (S.B k) := by
    intro k hk
    have h1 : Measurable[MeasurableSpace.comap (fun ω (_ : Fin 1) => S.B k ω) inferInstance]
        (fun ω (_ : Fin 1) => S.B k ω) := comap_measurable _
    have h2 := (measurable_pi_apply (0 : Fin 1)).comp h1
    exact h2.mono (le_iSup₂_of_le k hk le_rfl) le_rfl
  refine iSup₂_le fun j hj => ?_
  refine Measurable.comap_le ?_
  by_cases hts : t ≤ s
  · have : S.shiftB t j = fun ω => S.B (max j t) ω - S.B t ω := rfl
    rw [this]
    exact (hB _ (max_le hj hts)).sub (hB _ hts)
  · have hjt : max j t = t := max_eq_right (le_trans hj (le_of_lt (not_le.1 hts)))
    have : S.shiftB t j = fun _ => 0 := by
      funext ω; simp [Setting.shiftB, hjt]
    rw [this]; exact measurable_const

lemma isStronglyProgressive_mono {𝓕 𝓖 : Filtration ℝ≥0 mΩ} (h : 𝓕 ≤ 𝓖) {u : ℝ≥0 → Ω → ℝ}
    (hu : IsStronglyProgressive 𝓕 u) : IsStronglyProgressive 𝓖 u := by
  intro i
  refine (hu i).mono ?_
  exact sup_le_sup le_rfl (MeasurableSpace.comap_mono (h i))

/-- Transfer a simple integrand to a larger filtration. -/
def liftSI {𝓕 𝓖 : Filtration ℝ≥0 mΩ} (h : 𝓕 ≤ 𝓖) {P : Measure Ω} {T : ℝ≥0}
    (H : SimpleIntegrand 𝓕 P T) : SimpleIntegrand 𝓖 P T where
  r := H.r
  t := H.t
  mono := H.mono
  start := H.start
  finish := H.finish
  ξ := H.ξ
  meas := fun i => (H.meas i).mono (h _)
  sq := H.sq

lemma isItoIntegral_mono {𝓕 𝓖 : Filtration ℝ≥0 mΩ} (h : 𝓕 ≤ 𝓖) {P : Measure Ω} {T : ℝ≥0}
    {W H J : ℝ≥0 → Ω → ℝ} (hJ : IsItoIntegral 𝓕 P T W H J) : IsItoIntegral 𝓖 P T W H J := by
  obtain ⟨⟨hp, hl⟩, ha, Hs, h1, h2⟩ := hJ
  exact ⟨⟨isStronglyProgressive_mono h hp, hl⟩, fun i => (ha i).mono (h i),
    fun m => liftSI h (Hs m), h1, h2⟩

theorem itoIntegral_zero_ae (S : Setting Ω) (t T : ℝ≥0)
    (J : ℝ≥0 → Ω → ℝ) (hJ : IsItoIntegral (S.filt t) S.P T S.B (fun _ _ => 0) J)
    (hc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => J s ω) (Set.Icc t T)) :
    ∀ᵐ ω ∂S.P, ∀ s : ℝ≥0, t ≤ s → s ≤ T → J s ω = 0 := by
  have := S.isProb
  have hB := stdBrownian S
  have hJ' : IsItoIntegral (brownianFiltration hB) S.P T
      (fun s ω => (fun s ω (_ : Fin 1) => S.B s ω) s ω 0) (fun _ _ => 0) J :=
    isItoIntegral_mono (fun s => filt_le S t s) hJ
  have hpt : ∀ u ≤ T, J u =ᵐ[S.P] fun _ => 0 :=
    ito_unique_ae (j := 0) hB hJ' ito_zero (Filter.Eventually.of_forall fun _ => rfl)
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hD : ∀ᵐ ω ∂S.P, ∀ d ∈ D ∩ Set.Iic T, J d ω = 0 := by
    rw [ae_ball_iff (hDc.mono inter_subset_left)]
    intro d hd
    exact hpt d hd.2
  by_cases htT : t ≤ T
  swap
  · exact Filter.Eventually.of_forall fun ω s hts hsT => absurd (le_trans hts hsT) htT
  filter_upwards [hD, hc, hpt t htT] with ω hω hcω htω
  intro s hts hsT
  rcases eq_or_lt_of_le htT with hEq | hlt
  · have : s = t := le_antisymm (hEq ▸ hsT) hts
    rw [this]; exact htω
  · have hEqOn : EqOn (fun s => J s ω) (fun _ => (0:ℝ)) (Icc t T) := by
      refine Set.EqOn.of_subset_closure (s := Ioo t T ∩ D) ?_ hcω continuousOn_const
        (fun d hd => Ioo_subset_Icc_self hd.1) ?_
      · intro d hd
        exact hω d ⟨hd.2, le_of_lt hd.1.2⟩
      · rw [← closure_Ioo (ne_of_lt hlt)]
        calc closure (Ioo t T) ⊆ closure (closure (Ioo t T ∩ D)) :=
              closure_mono (hDd.open_subset_closure_inter isOpen_Ioo)
          _ = closure (Ioo t T ∩ D) := closure_closure
    exact hEqOn ⟨hts, hsT⟩

end ZeroJ
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace K1b

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}

/-- Clamp to `[-N, N]`. -/
def clamp (N x : ℝ) : ℝ := max (-N) (min N x)

lemma clamp_abs {N x : ℝ} (hN : 0 ≤ N) : |clamp N x| ≤ N := by
  unfold clamp; rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

lemma clamp_zero {N : ℝ} (hN : 0 ≤ N) : clamp N 0 = 0 := by
  unfold clamp; rw [min_eq_right hN, max_eq_right (by linarith)]

lemma clamp_sub_le {N x y : ℝ} (hy : |y| ≤ N) : |clamp N x - y| ≤ |x - y| := by
  have hy' := abs_le.1 hy
  have h1 := le_abs_self (x - y)
  have h2 := neg_abs_le (x - y)
  unfold clamp
  rw [abs_le]
  rcases le_total x N with hx1 | hx1
  · rw [min_eq_right hx1]
    rcases le_total (-N) x with hx2 | hx2
    · rw [max_eq_right hx2]; constructor <;> linarith
    · rw [max_eq_left hx2]; constructor <;> linarith
  · rw [min_eq_left hx1, max_eq_right (by linarith)]; constructor <;> linarith

lemma clamp_continuous (N : ℝ) : Continuous (clamp N) := by
  unfold clamp; fun_prop

lemma clamp_sq_le {N x : ℝ} (hN : 0 ≤ N) : (clamp N x) ^ 2 ≤ N ^ 2 := by
  have := clamp_abs (x := x) hN
  calc (clamp N x) ^ 2 = |clamp N x| ^ 2 := (sq_abs _).symm
    _ ≤ N ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2

/-- Truncation of a simple integrand at level `N`. -/
noncomputable def clampSI [IsFiniteMeasure P] (H : SimpleIntegrand 𝓕 P T) (N : ℝ) (hN : 0 ≤ N) :
    SimpleIntegrand 𝓕 P T where
  r := H.r
  t := H.t
  mono := H.mono
  start := H.start
  finish := H.finish
  ξ := fun i ω => clamp N (H.ξ i ω)
  meas := fun i => (clamp_continuous N).comp_stronglyMeasurable (H.meas i)
  sq := fun i => by
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_ : _ ≤ ∫⁻ _, ENNReal.ofReal (N ^ 2) ∂P) ?_
    · rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      exact ENNReal.ofReal_le_ofReal (clamp_sq_le hN)
    · rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- Scaling of a simple integrand. -/
noncomputable def scaleSI (H : SimpleIntegrand 𝓕 P T) (c : ℝ) : SimpleIntegrand 𝓕 P T where
  r := H.r
  t := H.t
  mono := H.mono
  start := H.start
  finish := H.finish
  ξ := fun i ω => c * H.ξ i ω
  meas := fun i => (H.meas i).const_mul c
  sq := fun i => by
    have : ∀ ω, ‖c * H.ξ i ω‖ₑ ^ 2 = ‖c‖ₑ ^ 2 * ‖H.ξ i ω‖ₑ ^ 2 := fun ω => by
      rw [enorm_mul, mul_pow]
    simp_rw [this]
    rw [lintegral_const_mul' _ _ (by simp)]
    exact ENNReal.mul_lt_top (by simp) (H.sq i)

lemma active_unique (H : SimpleIntegrand 𝓕 P T) {s : ℝ≥0} {i j : Fin H.r}
    (hi : H.t i.castSucc < s ∧ s ≤ H.t i.succ) (hj : H.t j.castSucc < s ∧ s ≤ H.t j.succ) :
    i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : H.t i.succ ≤ H.t j.castSucc := H.mono (by simp [Fin.le_def]; omega)
    exact absurd (lt_of_lt_of_le hj.1 hi.2) (not_lt.2 this)
  · have : H.t j.succ ≤ H.t i.castSucc := H.mono (by simp [Fin.le_def]; omega)
    exact absurd (lt_of_lt_of_le hi.1 hj.2) (not_lt.2 this)

lemma sum_ite_map (H : SimpleIntegrand 𝓕 P T) (s : ℝ≥0) (x : Fin H.r → ℝ) (f : ℝ → ℝ)
    (hf : f 0 = 0) :
    (∑ i : Fin H.r, if H.t i.castSucc < s ∧ s ≤ H.t i.succ then f (x i) else 0) =
      f (∑ i : Fin H.r, if H.t i.castSucc < s ∧ s ≤ H.t i.succ then x i else 0) := by
  by_cases h : ∃ i : Fin H.r, H.t i.castSucc < s ∧ s ≤ H.t i.succ
  · obtain ⟨i, hi⟩ := h
    have hu : ∀ j, j ≠ i → ¬ (H.t j.castSucc < s ∧ s ≤ H.t j.succ) :=
      fun j hj hj' => hj (active_unique H hj' hi)
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hu j hj]) (by simp),
      Finset.sum_eq_single i (fun j _ hj => by simp [hu j hj]) (by simp)]
    simp [hi]
  · push_neg at h
    have h1 : ∀ i : Fin H.r, ¬ (H.t i.castSucc < s ∧ s ≤ H.t i.succ) :=
      fun i hi => absurd hi.2 (not_le.2 (h i hi.1))
    simp [h1, hf]

lemma eval_clamp [IsFiniteMeasure P] (H : SimpleIntegrand 𝓕 P T) (N : ℝ) (hN : 0 ≤ N)
    (s : ℝ≥0) (ω : Ω) : (clampSI H N hN).eval s ω = clamp N (H.eval s ω) :=
  sum_ite_map H s (fun i => H.ξ i ω) (clamp N) (clamp_zero hN)

lemma eval_scale (H : SimpleIntegrand 𝓕 P T) (c : ℝ) (s : ℝ≥0) (ω : Ω) :
    (scaleSI H c).eval s ω = c * H.eval s ω := by
  show (∑ i : Fin H.r, if H.t i.castSucc < s ∧ s ≤ H.t i.succ then c * H.ξ i ω else 0) =
    c * ∑ i : Fin H.r, if H.t i.castSucc < s ∧ s ≤ H.t i.succ then H.ξ i ω else 0
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

lemma integral_scale (H : SimpleIntegrand 𝓕 P T) (c : ℝ) (W : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) :
    (scaleSI H c).integral W u ω = c * H.integral W u ω := by
  show (∑ i : Fin H.r, c * H.ξ i ω * (W (min (H.t i.succ) u) ω - W (min (H.t i.castSucc) u) ω)) =
    c * ∑ i : Fin H.r, H.ξ i ω * (W (min (H.t i.succ) u) ω - W (min (H.t i.castSucc) u) ω)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma setIntegral_Ioc_indicator {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ∫ r in Icc (0:ℝ) T, (Ioc a b).indicator (fun _ => c) r = c * (b - a) := by
  have hsub : Ioc a b ∩ Icc (0:ℝ) T = Ioc a b :=
    Set.inter_eq_left.2 (fun r (hr : r ∈ Ioc a b) =>
      (⟨le_trans ha hr.1.le, le_trans hr.2 hb⟩ : r ∈ Icc (0:ℝ) T))
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, hsub,
    setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
  ring

/-- `∫₀ᵀ H² dt = Σ ξᵢ² (tᵢ₊₁ − tᵢ)` for a simple integrand. -/
lemma integral_eval_sq (H : SimpleIntegrand 𝓕 P T) (ω : Ω) :
    ∫ r in Icc (0:ℝ) T, (H.eval r.toNNReal ω) ^ 2 =
      ∑ i : Fin H.r, (H.ξ i ω) ^ 2 * ((H.t i.succ - H.t i.castSucc : ℝ≥0) : ℝ) := by
  have htT : ∀ i : Fin (H.r + 1), H.t i ≤ T :=
    fun i => le_trans (H.mono (Fin.le_last i)) (le_of_eq H.finish)
  have hpt : ∀ r ∈ Icc (0:ℝ) T, (H.eval r.toNNReal ω) ^ 2 = ∑ i : Fin H.r,
      (Ioc (H.t i.castSucc : ℝ) (H.t i.succ)).indicator (fun _ => (H.ξ i ω) ^ 2) r := by
    intro r hr
    have h := sum_ite_map H r.toNNReal (fun i => H.ξ i ω) (fun x => x ^ 2) (by simp)
    simp only [SimpleIntegrand.eval]
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : (H.t i.castSucc < r.toNNReal ∧ r.toNNReal ≤ H.t i.succ) ↔
        r ∈ Ioc (H.t i.castSucc : ℝ) (H.t i.succ) := by
      rw [Set.mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal r hr.1]
    by_cases hc : r ∈ Ioc (H.t i.castSucc : ℝ) (H.t i.succ)
    · simp [hiff.2 hc, hc]
    · simp [show ¬ (H.t i.castSucc < r.toNNReal ∧ r.toNNReal ≤ H.t i.succ) from
        fun h => hc (hiff.1 h), hc]
  rw [setIntegral_congr_fun measurableSet_Icc hpt, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_Ioc_indicator (NNReal.coe_nonneg _)
      (by exact_mod_cast H.mono (Fin.castSucc_le_succ i)) (by exact_mod_cast htT _),
      NNReal.coe_sub (H.mono (Fin.castSucc_le_succ i))]
  · intro i _
    exact (continuous_const.integrableOn_Icc).indicator measurableSet_Ioc

lemma eval_meas_path (H : SimpleIntegrand 𝓕 P T) (ω : Ω) :
    Measurable fun r : ℝ => H.eval r.toNNReal ω := by
  refine Finset.measurable_sum _ fun i _ => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_lt (f := fun _ : ℝ => H.t i.castSucc) (g := fun r : ℝ => r.toNNReal)
    measurable_const measurable_real_toNNReal).inter
    (measurableSet_le (f := fun r : ℝ => r.toNNReal) (g := fun _ : ℝ => H.t i.succ)
      measurable_real_toNNReal measurable_const)

lemma eval_bdd (H : SimpleIntegrand 𝓕 P T) (s : ℝ≥0) (ω : Ω) :
    |H.eval s ω| ≤ ∑ i : Fin H.r, |H.ξ i ω| := by
  unfold SimpleIntegrand.eval
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
  split_ifs <;> simp

lemma eval_sq_integrableOn (H : SimpleIntegrand 𝓕 P T) (ω : Ω) (u : ℝ) :
    IntegrableOn (fun r : ℝ => (H.eval r.toNNReal ω) ^ 2) (Icc 0 u) := by
  refine Measure.integrableOn_of_bounded (M := (∑ i : Fin H.r, |H.ξ i ω|) ^ 2)
    (by simp [Real.volume_Icc]) ((eval_meas_path H ω).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun r => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (eval_bdd H _ ω) 2

lemma lint_eval_sq (H : SimpleIntegrand 𝓕 P T) (ω : Ω) (u : ℝ) :
    ∫⁻ r in Icc (0:ℝ) u, ‖H.eval r.toNNReal ω‖ₑ ^ 2 =
      ENNReal.ofReal (∫ r in Icc (0:ℝ) u, (H.eval r.toNNReal ω) ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal (eval_sq_integrableOn H ω u)
    (Filter.Eventually.of_forall fun r => sq_nonneg _)]
  refine lintegral_congr fun r => ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- Itô isometry for simple integrands, lintegral form (inequality). -/
lemma iso_le {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t T : ℝ≥0)
    (K : SimpleIntegrand (S.filt t) S.P T) {u : ℝ≥0} (hu : u ≤ T) :
    ∫⁻ ω, ‖K.integral S.B u ω‖ₑ ^ 2 ∂S.P ≤
      ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) u, ‖K.eval r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P := by
  have := S.isProb
  have hB := ZeroJ.stdBrownian S
  set K' := ZeroJ.liftSI (fun s => ZeroJ.filt_le S t s) K
  have h1 := Peng1990.SMP.simple_isometry hB K' K' 0 0 hu
  have hm : MemLp (K.integral S.B u) 2 S.P := Peng1990.SMP.simple_integral_memLp hB K' 0 u
  simp only [if_true] at h1
  have hKi : ∀ ω, K'.integral (fun s ω => S.B s ω) u ω = K.integral S.B u ω := fun ω => rfl
  have hKe : ∀ s ω, K'.eval s ω = K.eval s ω := fun s ω => rfl
  simp only [hKi, hKe] at h1
  have hL : ∫⁻ ω, ‖K.integral S.B u ω‖ₑ ^ 2 ∂S.P =
      ENNReal.ofReal (∫ ω, K.integral S.B u ω * K.integral S.B u ω ∂S.P) := by
    rw [ofReal_integral_eq_lintegral_ofReal (by simpa [sq] using hm.integrable_sq)
      (Filter.Eventually.of_forall fun ω => mul_self_nonneg _)]
    refine lintegral_congr fun ω => ?_
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq]
  rw [hL, h1]
  simp_rw [lint_eval_sq K _ u, sq]
  by_cases hint : Integrable (fun ω => ∫ r in Icc (0:ℝ) u, K.eval r.toNNReal ω * K.eval r.toNNReal ω)
    S.P
  · rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun ω =>
      setIntegral_nonneg measurableSet_Icc fun r _ => mul_self_nonneg _)]
  · rw [integral_undef hint]; simp

section Conv
variable {μ : Measure Ω}

lemma ae_tendsto_of_summable {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ k, AEMeasurable (f k) μ)
    (h : ∑' k, ∫⁻ ω, f k ω ∂μ ≠ ⊤) : ∀ᵐ ω ∂μ, Tendsto (fun k => f k ω) atTop (𝓝 0) := by
  rw [← lintegral_tsum hf] at h
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hf) h] with ω hω
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne

lemma extract_summable {s : ℕ → ℝ≥0∞} (hs : Tendsto s atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∑' k, s (φ k) ≠ ⊤ := by
  have h : ∀ n, ∀ᶠ k in atTop, s k ≤ (2⁻¹ : ℝ≥0∞) ^ n := fun n =>
    (ENNReal.tendsto_nhds_zero.1 hs) _ (ENNReal.pow_pos (by simp) n)
  obtain ⟨φ, hφ, hφs⟩ := extraction_forall_of_eventually h
  refine ⟨φ, hφ, ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hφs)⟩
  rw [ENNReal.tsum_geometric]
  simp

lemma le_min_add_sq (x M : ℝ≥0∞) (hM0 : M ≠ 0) (hMt : M ≠ ⊤) : x ≤ min x M + x ^ 2 / M := by
  rcases le_total x M with h | h
  · rw [min_eq_left h]; exact le_self_add
  · refine le_trans ?_ le_add_self
    rw [sq, mul_div_assoc]
    calc x = x * 1 := (mul_one x).symm
      _ ≤ x * (x / M) := by
        gcongr
        rw [ENNReal.le_div_iff_mul_le (Or.inl hM0) (Or.inl hMt), one_mul]; exact h

/-- Unit mean passes to a.e. limits under an `L²` bound. -/
lemma lint_eq_one_of_L2 [IsFiniteMeasure μ] {E : ℕ → Ω → ℝ≥0∞} {e : Ω → ℝ≥0∞}
    (hEm : ∀ k, Measurable (E k)) (h1 : ∀ k, ∫⁻ ω, E k ω ∂μ = 1) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h2 : ∀ k, ∫⁻ ω, E k ω ^ 2 ∂μ ≤ C) (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => E k ω) atTop (𝓝 (e ω))) :
    ∫⁻ ω, e ω ∂μ = 1 := by
  apply le_antisymm
  · calc ∫⁻ ω, e ω ∂μ = ∫⁻ ω, liminf (fun k => E k ω) atTop ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hlim] with ω hω
          exact hω.liminf_eq.symm
      _ ≤ liminf (fun k => ∫⁻ ω, E k ω ∂μ) atTop :=
          lintegral_liminf_le' fun k => (hEm k).aemeasurable
      _ = 1 := by simp [h1]
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    -- choose a truncation level M with C / M ≤ ε
    set M : ℝ≥0∞ := C / ε + 1 with hMdef
    have hM0 : M ≠ 0 := by simp [hMdef]
    have hMt : M ≠ ⊤ := by
      simp only [hMdef, ne_eq, ENNReal.add_eq_top, ENNReal.one_ne_top, or_false]
      exact ENNReal.div_ne_top hC (by simpa using hε.ne')
    have hCM : C / M ≤ ε := by
      rw [ENNReal.div_le_iff hM0 hMt]
      calc C = C / ε * ε := (ENNReal.div_mul_cancel (by simpa using hε.ne') ENNReal.coe_ne_top).symm
        _ ≤ ε * M := by rw [mul_comm]; gcongr; exact le_self_add
    have hk : ∀ k, 1 ≤ ∫⁻ ω, min (E k ω) M ∂μ + ε := by
      intro k
      calc 1 = ∫⁻ ω, E k ω ∂μ := (h1 k).symm
        _ ≤ ∫⁻ ω, (min (E k ω) M + E k ω ^ 2 / M) ∂μ :=
            lintegral_mono fun ω => le_min_add_sq _ _ hM0 hMt
        _ = ∫⁻ ω, min (E k ω) M ∂μ + ∫⁻ ω, E k ω ^ 2 / M ∂μ :=
            lintegral_add_left ((hEm k).min measurable_const) _
        _ ≤ ∫⁻ ω, min (E k ω) M ∂μ + ε := by
            gcongr
            simp_rw [div_eq_mul_inv]
            rw [lintegral_mul_const _ ((hEm k).pow_const 2)]
            calc (∫⁻ ω, E k ω ^ 2 ∂μ) * M⁻¹ ≤ C * M⁻¹ := by gcongr; exact h2 k
              _ = C / M := (div_eq_mul_inv _ _).symm
              _ ≤ ε := hCM
    have hdct : Tendsto (fun k => ∫⁻ ω, min (E k ω) M ∂μ) atTop (𝓝 (∫⁻ ω, min (e ω) M ∂μ)) := by
      refine tendsto_lintegral_of_dominated_convergence' (fun _ => M)
        (fun k => ((hEm k).min measurable_const).aemeasurable)
        (fun k => Filter.Eventually.of_forall fun ω => min_le_right _ _)
        (by rw [lintegral_const]; exact ENNReal.mul_ne_top hMt (measure_ne_top _ _)) ?_
      filter_upwards [hlim] with ω hω
      exact hω.min tendsto_const_nhds
    have hlim1 : 1 ≤ ∫⁻ ω, min (e ω) M ∂μ + ε :=
      ge_of_tendsto (hdct.add tendsto_const_nhds) (Filter.Eventually.of_forall hk)
    calc (1 : ℝ≥0∞) ≤ ∫⁻ ω, min (e ω) M ∂μ + ε := hlim1
      _ ≤ ∫⁻ ω, e ω ∂μ + ε := by gcongr; exact min_le_left _ _

end Conv

lemma enorm_add_sq_le (x y : ℝ) : ‖x + y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
  simp only [Real.enorm_eq_ofReal_abs]
  rw [← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow (abs_nonneg _),
    ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq_abs, sq_abs]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (x - y)])

lemma tendsto_of_enorm_sq {x : ℕ → ℝ} {y : ℝ}
    (h : Tendsto (fun k => ‖x k - y‖ₑ ^ 2) atTop (𝓝 0)) : Tendsto x atTop (𝓝 y) := by
  have h1 : Tendsto (fun k => ‖x k - y‖ₑ) atTop (𝓝 0) := by
    have := (ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).tendsto 0 |>.comp h
    simp only [Function.comp_def] at this
    convert this using 2 with k
    · rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    · simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  simpa [Function.comp_def, toReal_enorm] using this

/-- `L²` convergence of uniformly bounded paths gives convergence of the integrals of squares. -/
lemma int_sq_tendsto {a b : ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {N : ℝ}
    (hf : ∀ k, AEStronglyMeasurable (f k) (volume.restrict (Icc a b)))
    (hg : AEStronglyMeasurable g (volume.restrict (Icc a b)))
    (hfb : ∀ k, ∀ r ∈ Icc a b, |f k r| ≤ N) (hgb : ∀ r ∈ Icc a b, |g r| ≤ N)
    (h : Tendsto (fun k => ∫⁻ r in Icc a b, ‖f k r - g r‖ₑ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ r in Icc a b, (f k r) ^ 2) atTop (𝓝 (∫ r in Icc a b, (g r) ^ 2)) := by
  have hfin : volume (Icc a b) ≠ ⊤ := by simp [Real.volume_Icc]
  have hN : ∀ r ∈ Icc a b, 0 ≤ N := fun r hr => le_trans (abs_nonneg _) (hgb r hr)
  have hgi : IntegrableOn (fun r => (g r) ^ 2) (Icc a b) :=
    Integrable.of_bound (hg.pow 2) (N ^ 2)
      ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun r hr => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hgb r hr) 2))
  have hfi : ∀ k, IntegrableOn (fun r => (f k r) ^ 2) (Icc a b) := fun k =>
    Integrable.of_bound ((hf k).pow 2) (N ^ 2)
      ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun r hr => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hfb k r hr) 2))
  refine tendsto_integral_of_L1 _ hgi.aestronglyMeasurable (Filter.Eventually.of_forall hfi) ?_
  -- `∫ |f² − g²| ≤ 2N ∫ |f − g|`, and `∫ |f − g| → 0`
  have hL1 : Tendsto (fun k => ∫⁻ r in Icc a b, ‖f k r - g r‖ₑ) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    by_cases hεt : ε = ⊤
    · exact Filter.Eventually.of_forall fun _ => by simp [hεt]
    set V := volume (Icc a b) + 1 with hV
    have hV0 : V ≠ 0 := by simp [hV]
    have hVt : V ≠ ⊤ := by simp [hV, hfin]
    set δ : ℝ≥0∞ := ε / 2 / V with hδ
    have hδ0 : δ ≠ 0 := (ENNReal.div_pos (ENNReal.div_pos hε.ne' (by simp)).ne' hVt).ne'
    have hδt : δ ≠ ⊤ := ENNReal.div_ne_top (ENNReal.div_ne_top hεt two_ne_zero) hV0
    have hev := (ENNReal.tendsto_nhds_zero.1 h) (δ * (ε / 2))
      (ENNReal.mul_pos hδ0 (ENNReal.div_pos hε.ne' (by simp)).ne')
    filter_upwards [hev] with k hk
    calc ∫⁻ r in Icc a b, ‖f k r - g r‖ₑ
        ≤ ∫⁻ r in Icc a b, (δ + ‖f k r - g r‖ₑ ^ 2 / δ) := by
          refine lintegral_mono fun r => ?_
          rcases le_total ‖f k r - g r‖ₑ δ with h1 | h1
          · exact le_trans h1 le_self_add
          · refine le_trans ?_ le_add_self
            rw [sq, mul_div_assoc]
            calc ‖f k r - g r‖ₑ = ‖f k r - g r‖ₑ * 1 := (mul_one _).symm
              _ ≤ ‖f k r - g r‖ₑ * (‖f k r - g r‖ₑ / δ) := by
                gcongr
                rw [ENNReal.le_div_iff_mul_le (Or.inl hδ0) (Or.inl hδt), one_mul]; exact h1
      _ ≤ δ * volume (Icc a b) + (∫⁻ r in Icc a b, ‖f k r - g r‖ₑ ^ 2) / δ := by
          rw [lintegral_add_right' _ ?_, setLIntegral_const]
          · simp_rw [div_eq_mul_inv]
            rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hδ0)]
          · exact ((((hf k).sub hg).aemeasurable.enorm).pow_const 2).div_const _
      _ ≤ ε / 2 + ε / 2 := by
          refine add_le_add ?_ ?_
          · calc δ * volume (Icc a b) ≤ δ * V := by gcongr; exact le_self_add
              _ = ε / 2 := ENNReal.div_mul_cancel hV0 hVt
          · rw [ENNReal.div_le_iff hδ0 hδt, mul_comm]; exact hk
      _ = ε := ENNReal.add_halves ε
  have h2N : Tendsto (fun k => ENNReal.ofReal (2 * N) * ∫⁻ r in Icc a b, ‖f k r - g r‖ₑ) atTop
      (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul hL1 (Or.inr (ENNReal.ofReal_ne_top (r := 2 * N)))
    rwa [mul_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2N (fun _ => bot_le)
    fun k => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by
    linarith [hN r hr])]
  apply ENNReal.ofReal_le_ofReal
  rw [show (f k r) ^ 2 - (g r) ^ 2 = (f k r - g r) * (f k r + g r) by ring, abs_mul]
  have := abs_add_le (f k r) (g r)
  have := hfb k r hr
  have := hgb r hr
  nlinarith [abs_nonneg (f k r - g r)]

/-- Joint measurability of a progressive process, read on real times in `[0, T]`. -/
lemma prog_joint {𝓕 : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyProgressive 𝓕 u)
    (T : ℝ≥0) :
    StronglyMeasurable (fun p : ℝ × Ω => u (min p.1.toNNReal T) p.2) := by
  have he : Measurable[borel ℝ |>.prod mΩ, Subtype.instMeasurableSpace.prod (𝓕 T)]
      (fun p : ℝ × Ω => ((⟨min p.1.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic T), p.2)) := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_real_toNNReal.comp measurable_fst).min measurable_const |>.subtype_mk
    · exact measurable_snd.mono le_rfl (𝓕.le T)
  exact (hu T).comp_measurable he

lemma min_toNNReal {T : ℝ≥0} {r : ℝ} (hr : r ≤ T) : min r.toNNReal T = r.toNNReal :=
  min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr)


lemma eval_joint (H : SimpleIntegrand 𝓕 P T) :
    Measurable (fun p : ℝ × Ω => H.eval p.1.toNNReal p.2) := by
  refine Finset.measurable_sum _ fun i _ => ?_
  refine Measurable.ite ?_ ((H.meas i).measurable.mono (𝓕.le _) le_rfl |>.comp measurable_snd)
    measurable_const
  exact (measurableSet_lt (f := fun _ : ℝ × Ω => H.t i.castSucc)
    (g := fun p : ℝ × Ω => p.1.toNNReal) measurable_const
    (measurable_real_toNNReal.comp measurable_fst)).inter
    (measurableSet_le (f := fun p : ℝ × Ω => p.1.toNNReal) (g := fun _ : ℝ × Ω => H.t i.succ)
      (measurable_real_toNNReal.comp measurable_fst) measurable_const)

lemma integral_meas (H : SimpleIntegrand 𝓕 P T) {W : ℝ≥0 → Ω → ℝ} (hW : ∀ s, Measurable (W s))
    (u : ℝ≥0) : Measurable (H.integral W u) := by
  refine Finset.measurable_sum _ fun i _ => ?_
  exact ((H.meas i).measurable.mono (𝓕.le _) le_rfl).mul ((hW _).sub (hW _))

lemma xi_meas (H : SimpleIntegrand 𝓕 P T) (i : Fin H.r) : Measurable (H.ξ i) :=
  (H.meas i).measurable.mono (𝓕.le _) le_rfl

lemma filt_le_past {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t s : ℝ≥0) :
    S.filt t s ≤ MeasurableSpace.comap (fun ω (r : Set.Iic s) => S.B r ω) MeasurableSpace.pi := by
  refine le_trans (ZeroJ.filt_le S t s) ?_
  show (⨆ j ≤ s, MeasurableSpace.comap (fun ω (_ : Fin 1) => S.B j ω) inferInstance) ≤ _
  refine iSup₂_le fun j hj => Measurable.comap_le ?_
  exact @measurable_pi_lambda Ω (Fin 1) (fun _ => ℝ)
    (MeasurableSpace.comap (fun ω (r : Set.Iic s) => S.B r ω) MeasurableSpace.pi) _ _
    (fun _ => (measurable_pi_apply (⟨j, hj⟩ : Set.Iic s)).comp
      (comap_measurable (fun ω (r : Set.Iic s) => S.B r ω)))

lemma meas_err (H : SimpleIntegrand 𝓕 P T) {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G) :
    Measurable (fun ω => ∫⁻ r in Icc (0:ℝ) T, ‖H.eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2) := by
  have hj : Measurable (fun p : ℝ × Ω => ‖H.eval p.1.toNNReal p.2 - G (min p.1.toNNReal T) p.2‖ₑ ^ 2) :=
    ((eval_joint H).sub (prog_joint hG T).measurable).enorm.pow_const 2
  have := hj.lintegral_prod_left' (μ := volume.restrict (Icc (0:ℝ) T))
  convert this using 1
  funext ω
  refine setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  simp only [min_toNNReal hr.2]

lemma meas_diff (H H' : SimpleIntegrand 𝓕 P T) :
    Measurable (fun ω => ∫⁻ r in Icc (0:ℝ) T, ‖H.eval r.toNNReal ω - H'.eval r.toNNReal ω‖ₑ ^ 2) := by
  have hj : Measurable (fun p : ℝ × Ω => ‖H.eval p.1.toNNReal p.2 - H'.eval p.1.toNNReal p.2‖ₑ ^ 2) :=
    ((eval_joint H).sub (eval_joint H')).enorm.pow_const 2
  exact hj.lintegral_prod_left' (μ := volume.restrict (Icc (0:ℝ) T))

theorem exp_bdd {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T)
    (β I : ℝ≥0 → Ω → ℝ) (N : ℝ) (hβ : ∀ r : ℝ≥0, t ≤ r → r ≤ T → ∀ ω, |β r ω| ≤ N)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂S.P = 1 := by
  have := S.isProb
  set P := S.P
  set N₀ := max N 0 with hN₀def
  have hN₀ : 0 ≤ N₀ := le_max_right _ _
  set G := startAt t β with hGdef
  have hG : ∀ s : ℝ≥0, s ≤ T → ∀ ω, |G s ω| ≤ N₀ := by
    intro s hs ω
    simp only [hGdef, startAt]
    split_ifs with h
    · exact le_trans (hβ s h hs ω) (le_max_left _ _)
    · simpa using hN₀
  have hGr : ∀ r ∈ Icc (0:ℝ) T, ∀ ω, |G r.toNNReal ω| ≤ N₀ :=
    fun r hr ω => hG _ (Real.toNNReal_le_iff_le_coe.2 hr.2) ω
  obtain ⟨⟨hGp, -⟩, hIa, Hs, hev, hint⟩ := hI
  have hIm : ∀ u, Measurable (I u) := fun u => ((hIa u).mono ((S.filt t).le u)).measurable
  set H' : ℕ → SimpleIntegrand (S.filt t) P T := fun m => clampSI (Hs m) N₀ hN₀ with hH'
  -- the sequences of errors
  set a : ℕ → ℝ≥0∞ := fun m => ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) T,
    ‖(Hs m).eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P with ha
  set e : ℕ → ℝ≥0∞ := fun m => ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) T,
    ‖(H' m).eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P with he
  have hea : ∀ m, e m ≤ a m := by
    intro m
    refine lintegral_mono fun ω => setLIntegral_mono' measurableSet_Icc fun r hr => ?_
    simp only [hH', eval_clamp]
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    exact pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal (clamp_sub_le (hGr r hr ω))) 2
  have ha0 : Tendsto a atTop (𝓝 0) := hev
  set c : ℝ≥0 → ℕ → ℝ≥0∞ := fun u m => ∫⁻ ω, ‖(H' m).integral S.B u ω - I u ω‖ₑ ^ 2 ∂P with hc
  have hc0 : ∀ u ≤ T, Tendsto (c u) atTop (𝓝 0) := by
    intro u hu
    have hb := hint u hu
    have hbound : ∀ m, c u m ≤ 8 * a m + 2 * ∫⁻ ω, ‖(Hs m).integral S.B u ω - I u ω‖ₑ ^ 2 ∂P := by
      intro m
      obtain ⟨D, hDe, hDi, -⟩ := Peng1990.SMP.simple_add (H' m) (Hs m) (-1)
      have h1 : ∀ ω, ‖(H' m).integral S.B u ω - I u ω‖ₑ ^ 2 ≤
          2 * ‖D.integral S.B u ω‖ₑ ^ 2 + 2 * ‖(Hs m).integral S.B u ω - I u ω‖ₑ ^ 2 := by
        intro ω
        have := enorm_add_sq_le (D.integral S.B u ω) ((Hs m).integral S.B u ω - I u ω)
        rw [hDi] at this ⊢
        convert this using 3; ring
      have hDm : Measurable fun ω => ‖D.integral S.B u ω‖ₑ ^ 2 :=
        (integral_meas D S.meas u).enorm.pow_const 2
      have h2 : ∫⁻ ω, ‖D.integral S.B u ω‖ₑ ^ 2 ∂P ≤ 4 * a m := by
        calc ∫⁻ ω, ‖D.integral S.B u ω‖ₑ ^ 2 ∂P
            ≤ ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) u, ‖D.eval r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P := iso_le S t T D hu
          _ ≤ ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) T, ‖D.eval r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P :=
              lintegral_mono fun ω => lintegral_mono_set (Icc_subset_Icc le_rfl (by exact_mod_cast hu))
          _ ≤ ∫⁻ ω, (2 * ∫⁻ r in Icc (0:ℝ) T,
                ‖(H' m).eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2 ∂volume +
              2 * ∫⁻ r in Icc (0:ℝ) T,
                ‖(Hs m).eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2 ∂volume) ∂P := by
              refine lintegral_mono fun ω => ?_
              have hmeas : ∀ H : SimpleIntegrand (S.filt t) S.P T, Measurable (fun r : ℝ =>
                  ‖H.eval r.toNNReal ω - G (min r.toNNReal T) ω‖ₑ ^ 2) := fun H =>
                (((eval_joint H).comp (measurable_id.prodMk measurable_const)).sub
                  ((prog_joint hGp T).measurable.comp (measurable_id.prodMk measurable_const))).enorm.pow_const 2
              have e1 : ∀ H : SimpleIntegrand (S.filt t) S.P T,
                  ∫⁻ r in Icc (0:ℝ) T, ‖H.eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2 =
                  ∫⁻ r in Icc (0:ℝ) T, ‖H.eval r.toNNReal ω - G (min r.toNNReal T) ω‖ₑ ^ 2 :=
                fun H => setLIntegral_congr_fun measurableSet_Icc fun r hr => by
                  simp only [min_toNNReal hr.2]
              rw [e1, e1, ← lintegral_const_mul _ (hmeas _), ← lintegral_const_mul _ (hmeas _),
                ← lintegral_add_left ((hmeas _).const_mul _)]
              refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
              simp only [min_toNNReal hr.2]
              have := enorm_add_sq_le ((H' m).eval r.toNNReal ω - G r.toNNReal ω)
                (-((Hs m).eval r.toNNReal ω - G r.toNNReal ω))
              rw [enorm_neg] at this
              rw [hDe]
              convert this using 3; ring
          _ = 2 * e m + 2 * a m := by
              rw [lintegral_add_left ((meas_err (H' m) hGp).const_mul _),
                lintegral_const_mul _ (meas_err (H' m) hGp),
                lintegral_const_mul _ (meas_err (Hs m) hGp)]
          _ ≤ 2 * a m + 2 * a m := by gcongr; exact hea m
          _ = 4 * a m := by ring
      calc c u m ≤ ∫⁻ ω, (2 * ‖D.integral S.B u ω‖ₑ ^ 2 +
            2 * ‖(Hs m).integral S.B u ω - I u ω‖ₑ ^ 2) ∂P := lintegral_mono h1
        _ = 2 * ∫⁻ ω, ‖D.integral S.B u ω‖ₑ ^ 2 ∂P +
            2 * ∫⁻ ω, ‖(Hs m).integral S.B u ω - I u ω‖ₑ ^ 2 ∂P := by
            rw [lintegral_add_left (hDm.const_mul _), lintegral_const_mul' _ _ (by simp),
              lintegral_const_mul' _ _ (by simp)]
        _ ≤ 2 * (4 * a m) + 2 * ∫⁻ ω, ‖(Hs m).integral S.B u ω - I u ω‖ₑ ^ 2 ∂P := by
            gcongr
        _ = 8 * a m + 2 * ∫⁻ ω, ‖(Hs m).integral S.B u ω - I u ω‖ₑ ^ 2 ∂P := by ring
    have hup : Tendsto (fun m => 8 * a m + 2 * ∫⁻ ω, ‖(Hs m).integral S.B u ω - I u ω‖ₑ ^ 2 ∂P)
        atTop (𝓝 0) := by
      have := (ENNReal.Tendsto.const_mul ha0 (Or.inr (by simp : (8:ℝ≥0∞) ≠ ⊤))).add
        (ENNReal.Tendsto.const_mul hb (Or.inr (by simp : (2:ℝ≥0∞) ≠ ⊤)))
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ => bot_le) hbound
  -- `I t = 0` almost surely
  have he0 : Tendsto e atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha0 (fun _ => bot_le) hea
  have hIt : ∀ᵐ ω ∂P, I t ω = 0 := by
    have hz : ∀ m, ∫⁻ ω, ‖(H' m).integral S.B t ω‖ₑ ^ 2 ∂P ≤ e m := by
      intro m
      refine (iso_le S t T (H' m) ht).trans (lintegral_mono fun ω => ?_)
      rw [← setLIntegral_congr (Ico_ae_eq_Icc (μ := volume) (a := (0:ℝ)) (b := (t:ℝ)))]
      calc ∫⁻ r in Ico (0:ℝ) t, ‖(H' m).eval r.toNNReal ω‖ₑ ^ 2
          = ∫⁻ r in Ico (0:ℝ) t, ‖(H' m).eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2 := by
            refine setLIntegral_congr_fun measurableSet_Ico fun r hr => ?_
            have hlt : ¬ t ≤ r.toNNReal := not_le.2 ((Real.toNNReal_lt_iff_lt_coe hr.1).2 hr.2)
            simp [hGdef, startAt, hlt]
        _ ≤ ∫⁻ r in Icc (0:ℝ) T, ‖(H' m).eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2 :=
            lintegral_mono_set (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by exact_mod_cast ht)))
    have hbd : ∀ m, ∫⁻ ω, ‖I t ω‖ₑ ^ 2 ∂P ≤ 2 * c t m + 2 * e m := by
      intro m
      have hm1 : Measurable fun ω => ‖(H' m).integral S.B t ω - I t ω‖ₑ ^ 2 :=
        ((integral_meas (H' m) S.meas t).sub (hIm t)).enorm.pow_const 2
      calc ∫⁻ ω, ‖I t ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, (2 * ‖(H' m).integral S.B t ω - I t ω‖ₑ ^ 2 +
            2 * ‖(H' m).integral S.B t ω‖ₑ ^ 2) ∂P := lintegral_mono fun ω => by
            have := enorm_add_sq_le (-((H' m).integral S.B t ω - I t ω)) ((H' m).integral S.B t ω)
            rw [enorm_neg] at this
            convert this using 3; ring
        _ = 2 * c t m + 2 * ∫⁻ ω, ‖(H' m).integral S.B t ω‖ₑ ^ 2 ∂P := by
            rw [lintegral_add_left (hm1.const_mul _), lintegral_const_mul' _ _ (by simp),
              lintegral_const_mul' _ _ (by simp)]
        _ ≤ 2 * c t m + 2 * e m := by gcongr; exact hz m
    have hlim : Tendsto (fun m => 2 * c t m + 2 * e m) atTop (𝓝 0) := by
      have := (ENNReal.Tendsto.const_mul (hc0 t ht) (Or.inr (by simp : (2:ℝ≥0∞) ≠ ⊤))).add
        (ENNReal.Tendsto.const_mul he0 (Or.inr (by simp : (2:ℝ≥0∞) ≠ ⊤)))
      simpa using this
    have h0 : ∫⁻ ω, ‖I t ω‖ₑ ^ 2 ∂P = 0 := le_antisymm (ge_of_tendsto' hlim hbd) bot_le
    rw [lintegral_eq_zero_iff ((hIm t).enorm.pow_const 2)] at h0
    filter_upwards [h0] with ω hω
    simpa using hω
  -- extraction of a subsequence along which everything converges a.e.
  obtain ⟨φ, hφ, hsum⟩ := extract_summable (s := fun m => a m + c T m + c t m)
    (by simpa using ((ha0.add (hc0 T le_rfl)).add (hc0 t ht)))
  -- the quadratic variation of the truncated simple integrands
  set Q : ℕ → Ω → ℝ := fun k ω => ∑ i : Fin (H' (φ k)).r, ((H' (φ k)).ξ i ω) ^ 2 *
    (((H' (φ k)).t i.succ - (H' (φ k)).t i.castSucc : ℝ≥0) : ℝ) with hQ
  have hQm : ∀ k, Measurable (Q k) := fun k => Finset.measurable_sum _ fun i _ =>
    ((((H' (φ k)).meas i).measurable.mono ((S.filt t).le _) le_rfl).pow_const 2).mul_const _
  have hQint : ∀ k ω, Q k ω = ∫ r in Icc (0:ℝ) T, ((H' (φ k)).eval r.toNNReal ω) ^ 2 :=
    fun k ω => (integral_eval_sq (H' (φ k)) ω).symm
  have hQle : ∀ k ω, Q k ω ≤ N₀ ^ 2 * T := by
    intro k ω
    rw [hQint]
    calc ∫ r in Icc (0:ℝ) T, ((H' (φ k)).eval r.toNNReal ω) ^ 2
        ≤ ∫ r in Icc (0:ℝ) T, N₀ ^ 2 :=
          setIntegral_mono_on (eval_sq_integrableOn _ ω T) (integrableOn_const (by simp))
            measurableSet_Icc fun r _ => by
              simp only [hH', eval_clamp]; exact clamp_sq_le hN₀
      _ = N₀ ^ 2 * T := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]
  set E : ℕ → Ω → ℝ≥0∞ := fun k ω =>
    ENNReal.ofReal (Real.exp ((H' (φ k)).integral S.B T ω - (1 / 2) * Q k ω)) with hE
  have hEm : ∀ k, Measurable (E k) := fun k =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((integral_meas (H' (φ k)) S.meas T).sub ((hQm k).const_mul _)))
  have h1 : ∀ k, ∫⁻ ω, E k ω ∂P = 1 := fun k =>
    simple_exp_martingale S (filt_le_past S t) (H' (φ k))
  set C : ℝ≥0∞ := ENNReal.ofReal (Real.exp (N₀ ^ 2 * T)) with hC
  have h2 : ∀ k, ∫⁻ ω, E k ω ^ 2 ∂P ≤ C := by
    intro k
    have hm := simple_exp_martingale S (filt_le_past S t) (scaleSI (H' (φ k)) 2)
    have key : ∀ ω, (scaleSI (H' (φ k)) 2).integral S.B T ω - (1 / 2) *
        ∑ i : Fin (scaleSI (H' (φ k)) 2).r, ((scaleSI (H' (φ k)) 2).ξ i ω) ^ 2 *
          (((scaleSI (H' (φ k)) 2).t i.succ - (scaleSI (H' (φ k)) 2).t i.castSucc : ℝ≥0) : ℝ) =
        2 * (H' (φ k)).integral S.B T ω - 2 * Q k ω := by
      intro ω
      rw [integral_scale]
      show 2 * _ - (1 / 2) * ∑ i : Fin (H' (φ k)).r, (2 * (H' (φ k)).ξ i ω) ^ 2 *
          (((H' (φ k)).t i.succ - (H' (φ k)).t i.castSucc : ℝ≥0) : ℝ) = _
      simp only [hQ]
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    calc ∫⁻ ω, E k ω ^ 2 ∂P
        ≤ ∫⁻ ω, C * ENNReal.ofReal (Real.exp (2 * (H' (φ k)).integral S.B T ω - 2 * Q k ω)) ∂P := by
          refine lintegral_mono fun ω => ?_
          simp only [hE, hC]
          rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← Real.exp_add, ← Real.exp_nat_mul]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          have := hQle k ω
          push_cast
          linarith
      _ = C * 1 := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hm]
          congr 1
          exact lintegral_congr fun ω => by rw [key ω]
      _ = C := mul_one C
  -- pathwise convergence along the subsequence
  have hsl : ∀ m, a m ≤ a m + c T m + c t m := fun m => le_add_right (le_add_right le_rfl)
  have hsT : ∀ m, c T m ≤ a m + c T m + c t m := fun m => le_add_right (le_add_left le_rfl)
  have hfin : ∀ {f : ℕ → ℝ≥0∞}, (∀ k, f k ≤ a (φ k) + c T (φ k) + c t (φ k)) → ∑' k, f k ≠ ⊤ :=
    fun hf => ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum hf)
  have AT : ∀ᵐ ω ∂P, Tendsto (fun k => ‖(H' (φ k)).integral S.B T ω - I T ω‖ₑ ^ 2) atTop (𝓝 0) :=
    ae_tendsto_of_summable (fun k => (((integral_meas (H' (φ k)) S.meas T).sub
      (hIm T)).enorm.pow_const 2).aemeasurable) (hfin fun k => hsT (φ k))
  have AE : ∀ᵐ ω ∂P, Tendsto (fun k => ∫⁻ r in Icc (0:ℝ) T,
      ‖(H' (φ k)).eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2) atTop (𝓝 0) :=
    ae_tendsto_of_summable (fun k => (meas_err (H' (φ k)) hGp).aemeasurable)
      (hfin fun k => (hea (φ k)).trans (hsl (φ k)))
  have hGint : ∀ ω, ∫ r in Icc (0:ℝ) T, (G r.toNNReal ω) ^ 2 =
      ∫ r in Icc (t:ℝ) T, (β r.toNNReal ω) ^ 2 := by
    intro ω
    have hpt : ∀ r ∈ Icc (0:ℝ) T, (G r.toNNReal ω) ^ 2 =
        (Icc (t:ℝ) T).indicator (fun r => (β r.toNNReal ω) ^ 2) r := by
      intro r hr
      by_cases h : (t:ℝ) ≤ r
      · have h' : t ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le hr.1).2 h
        rw [indicator_of_mem (show r ∈ Icc (t:ℝ) T from ⟨h, hr.2⟩)]
        simp [hGdef, startAt, h']
      · have h' : ¬ t ≤ r.toNNReal := not_le.2 ((Real.toNNReal_lt_iff_lt_coe hr.1).2 (not_le.1 h))
        rw [indicator_of_notMem (fun hm => h hm.1)]
        simp [hGdef, startAt, h']
    rw [setIntegral_congr_fun measurableSet_Icc hpt, setIntegral_indicator measurableSet_Icc,
      inter_eq_right.2 (Icc_subset_Icc (by positivity) le_rfl)]
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun k => E k ω) atTop (𝓝 (ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)))) := by
    filter_upwards [AT, AE, hIt] with ω hωT hωE hωt
    have hX := tendsto_of_enorm_sq hωT
    have hgm : AEStronglyMeasurable (fun r : ℝ => G r.toNNReal ω) (volume.restrict (Icc (0:ℝ) T)) :=
      (((prog_joint hGp T).measurable.comp (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable).congr
        ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun r hr => by
          simp only [Function.comp_apply, id, min_toNNReal hr.2]))
    have hQt := int_sq_tendsto (f := fun k r => (H' (φ k)).eval r.toNNReal ω)
      (g := fun r => G r.toNNReal ω) (N := N₀)
      (fun k => (eval_meas_path _ ω).aestronglyMeasurable) hgm
      (fun k r _ => by simp only [hH', eval_clamp]; exact clamp_abs hN₀) (fun r hr => hGr r hr ω) hωE
    rw [hGint] at hQt
    have hexp : Tendsto (fun k => (H' (φ k)).integral S.B T ω - (1 / 2) * Q k ω) atTop
        (𝓝 (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)) := by
      rw [hωt, sub_zero]
      simp only [hQint]
      exact hX.sub (hQt.const_mul _)
    exact ((ENNReal.continuous_ofReal.comp Real.continuous_exp).tendsto _).comp hexp
  exact lint_eq_one_of_L2 hEm h1 ENNReal.ofReal_ne_top h2 hlim

end K1b
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace ItoEx

open K1b

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Itô isometry (inequality, lintegral form) for simple integrands of the Brownian filtration. -/
lemma isoG (S : Setting Ω) {T : ℝ≥0}
    (K : SimpleIntegrand (brownianFiltration (ZeroJ.stdBrownian S)) S.P T) {u : ℝ≥0} (hu : u ≤ T) :
    ∫⁻ ω, ‖K.integral S.B u ω‖ₑ ^ 2 ∂S.P ≤
      ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) u, ‖K.eval r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P := by
  have := S.isProb
  have hB := ZeroJ.stdBrownian S
  have h1 := Peng1990.SMP.simple_isometry hB K K 0 0 hu
  have hm : MemLp (K.integral S.B u) 2 S.P := Peng1990.SMP.simple_integral_memLp hB K 0 u
  simp only [if_true] at h1
  have hL : ∫⁻ ω, ‖K.integral S.B u ω‖ₑ ^ 2 ∂S.P =
      ENNReal.ofReal (∫ ω, K.integral S.B u ω * K.integral S.B u ω ∂S.P) := by
    rw [ofReal_integral_eq_lintegral_ofReal (by simpa [sq] using hm.integrable_sq)
      (Filter.Eventually.of_forall fun ω => mul_self_nonneg _)]
    refine lintegral_congr fun ω => ?_
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq]
  rw [hL]
  have h1' : ∫ ω, K.integral S.B u ω * K.integral S.B u ω ∂S.P =
      ∫ ω, ∫ s in Icc (0:ℝ) u, K.eval s.toNNReal ω * K.eval s.toNNReal ω ∂volume ∂S.P := h1
  rw [h1']
  simp_rw [lint_eval_sq K _ u, sq]
  by_cases hint : Integrable (fun ω => ∫ r in Icc (0:ℝ) u, K.eval r.toNNReal ω * K.eval r.toNNReal ω)
    S.P
  · rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun ω =>
      setIntegral_nonneg measurableSet_Icc fun r _ => mul_self_nonneg _)]
  · rw [integral_undef hint]; simp

/-- Two approximating sequences of simple integrands have the same `L²` limit of integrals. -/
lemma transfer (S : Setting Ω) {T : ℝ≥0}
    (Hs Hs' : ℕ → SimpleIntegrand (brownianFiltration (ZeroJ.stdBrownian S)) S.P T)
    {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive (brownianFiltration (ZeroJ.stdBrownian S)) G)
    (ha : Tendsto (fun m => ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) T,
      ‖(Hs m).eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P) atTop (𝓝 0))
    (ha' : Tendsto (fun m => ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) T,
      ‖(Hs' m).eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P) atTop (𝓝 0))
    {J : Ω → ℝ} {u : ℝ≥0} (hu : u ≤ T)
    (hb : Tendsto (fun m => ∫⁻ ω, ‖(Hs' m).integral S.B u ω - J ω‖ₑ ^ 2 ∂S.P) atTop (𝓝 0)) :
    Tendsto (fun m => ∫⁻ ω, ‖(Hs m).integral S.B u ω - J ω‖ₑ ^ 2 ∂S.P) atTop (𝓝 0) := by
  have := S.isProb
  set P := S.P
  set a : ℕ → ℝ≥0∞ := fun m => ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) T,
    ‖(Hs m).eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P with haDef
  set a' : ℕ → ℝ≥0∞ := fun m => ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) T,
    ‖(Hs' m).eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P with ha'Def
  have hbound : ∀ m, ∫⁻ ω, ‖(Hs m).integral S.B u ω - J ω‖ₑ ^ 2 ∂P ≤
      4 * a m + 4 * a' m + 2 * ∫⁻ ω, ‖(Hs' m).integral S.B u ω - J ω‖ₑ ^ 2 ∂P := by
    intro m
    obtain ⟨D, hDe, hDi, -⟩ := Peng1990.SMP.simple_add (Hs m) (Hs' m) (-1)
    have h1 : ∀ ω, ‖(Hs m).integral S.B u ω - J ω‖ₑ ^ 2 ≤
        2 * ‖D.integral S.B u ω‖ₑ ^ 2 + 2 * ‖(Hs' m).integral S.B u ω - J ω‖ₑ ^ 2 := by
      intro ω
      have := enorm_add_sq_le (D.integral S.B u ω) ((Hs' m).integral S.B u ω - J ω)
      rw [hDi] at this ⊢
      convert this using 3; ring
    have hDm : Measurable fun ω => ‖D.integral S.B u ω‖ₑ ^ 2 :=
      (integral_meas D S.meas u).enorm.pow_const 2
    have h2 : ∫⁻ ω, ‖D.integral S.B u ω‖ₑ ^ 2 ∂P ≤ 2 * a m + 2 * a' m := by
      calc ∫⁻ ω, ‖D.integral S.B u ω‖ₑ ^ 2 ∂P
          ≤ ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) u, ‖D.eval r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P := isoG S D hu
        _ ≤ ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) T, ‖D.eval r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P :=
            lintegral_mono fun ω => lintegral_mono_set (Icc_subset_Icc le_rfl (by exact_mod_cast hu))
        _ ≤ ∫⁻ ω, (2 * ∫⁻ r in Icc (0:ℝ) T,
              ‖(Hs m).eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2 ∂volume +
            2 * ∫⁻ r in Icc (0:ℝ) T,
              ‖(Hs' m).eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2 ∂volume) ∂P := by
            refine lintegral_mono fun ω => ?_
            have hmeas : ∀ H : SimpleIntegrand (brownianFiltration (ZeroJ.stdBrownian S)) S.P T,
                Measurable (fun r : ℝ => ‖H.eval r.toNNReal ω - G (min r.toNNReal T) ω‖ₑ ^ 2) :=
              fun H => by
                have hj : Measurable (fun p : ℝ × Ω =>
                    ‖H.eval p.1.toNNReal p.2 - G (min p.1.toNNReal T) p.2‖ₑ ^ 2) :=
                  ((eval_joint H).sub (prog_joint hG T).measurable).enorm.pow_const 2
                exact Measurable.of_uncurry_right (f := fun (r : ℝ) (w : Ω) =>
                  ‖H.eval r.toNNReal w - G (min r.toNNReal T) w‖ₑ ^ 2) hj
            have e1 : ∀ H : SimpleIntegrand (brownianFiltration (ZeroJ.stdBrownian S)) S.P T,
                ∫⁻ r in Icc (0:ℝ) T, ‖H.eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2 =
                ∫⁻ r in Icc (0:ℝ) T, ‖H.eval r.toNNReal ω - G (min r.toNNReal T) ω‖ₑ ^ 2 :=
              fun H => setLIntegral_congr_fun measurableSet_Icc fun r hr => by
                simp only [min_toNNReal hr.2]
            rw [e1, e1, ← lintegral_const_mul _ (hmeas _), ← lintegral_const_mul _ (hmeas _),
              ← lintegral_add_left ((hmeas _).const_mul _)]
            refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
            simp only [min_toNNReal hr.2]
            have := enorm_add_sq_le ((Hs m).eval r.toNNReal ω - G r.toNNReal ω)
              (-((Hs' m).eval r.toNNReal ω - G r.toNNReal ω))
            rw [enorm_neg] at this
            rw [hDe]
            convert this using 3; ring
        _ = 2 * a m + 2 * a' m := by
            rw [lintegral_add_left ((meas_err (Hs m) hG).const_mul _),
              lintegral_const_mul _ (meas_err (Hs m) hG),
              lintegral_const_mul _ (meas_err (Hs' m) hG)]
    calc ∫⁻ ω, ‖(Hs m).integral S.B u ω - J ω‖ₑ ^ 2 ∂P
        ≤ ∫⁻ ω, (2 * ‖D.integral S.B u ω‖ₑ ^ 2 +
          2 * ‖(Hs' m).integral S.B u ω - J ω‖ₑ ^ 2) ∂P := lintegral_mono h1
      _ = 2 * ∫⁻ ω, ‖D.integral S.B u ω‖ₑ ^ 2 ∂P +
          2 * ∫⁻ ω, ‖(Hs' m).integral S.B u ω - J ω‖ₑ ^ 2 ∂P := by
          rw [lintegral_add_left (hDm.const_mul _), lintegral_const_mul' _ _ (by simp),
            lintegral_const_mul' _ _ (by simp)]
      _ ≤ 2 * (2 * a m + 2 * a' m) + 2 * ∫⁻ ω, ‖(Hs' m).integral S.B u ω - J ω‖ₑ ^ 2 ∂P := by
          gcongr
      _ = 4 * a m + 4 * a' m + 2 * ∫⁻ ω, ‖(Hs' m).integral S.B u ω - J ω‖ₑ ^ 2 ∂P := by ring
  have hup : Tendsto (fun m => 4 * a m + 4 * a' m +
      2 * ∫⁻ ω, ‖(Hs' m).integral S.B u ω - J ω‖ₑ ^ 2 ∂P) atTop (𝓝 0) := by
    have := ((ENNReal.Tendsto.const_mul ha (Or.inr (by simp : (4:ℝ≥0∞) ≠ ⊤))).add
      (ENNReal.Tendsto.const_mul ha' (Or.inr (by simp : (4:ℝ≥0∞) ≠ ⊤)))).add
      (ENNReal.Tendsto.const_mul hb (Or.inr (by simp : (2:ℝ≥0∞) ≠ ⊤)))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ => bot_le) hbound

/-- Integrating against the shifted Brownian motion removes the part of the simple integral
before time `t`. -/
lemma integral_shiftB (S : Setting Ω) (t : ℝ≥0) {𝓕 : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    (H : SimpleIntegrand 𝓕 S.P T) (u : ℝ≥0) (ω : Ω) :
    H.integral (S.shiftB t) u ω = H.integral S.B u ω - H.integral S.B (min u t) ω := by
  simp only [SimpleIntegrand.integral, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : ∀ a : ℝ≥0, S.shiftB t a ω = S.B a ω - S.B (min a t) ω := by
    intro a
    simp only [Setting.shiftB]
    rcases le_total a t with h | h
    · rw [max_eq_right h, min_eq_left h]; ring
    · rw [max_eq_left h, min_eq_right h]
  rw [key, key, min_assoc, min_assoc]
  ring

/-- The simple integral against the shifted Brownian motion is adapted to the shifted
filtration. -/
lemma integral_shiftB_meas (S : Setting Ω) (t : ℝ≥0) {T : ℝ≥0}
    (H : SimpleIntegrand (S.filt t) S.P T) (u : ℝ≥0) :
    StronglyMeasurable[S.filt t u] (H.integral (S.shiftB t) u) := by
  have hsh : ∀ j : ℝ≥0, j ≤ u → StronglyMeasurable[S.filt t u] (S.shiftB t j) := fun j hj =>
    (Filtration.stronglyAdapted_natural (u := S.shiftB t)
      (fun _ => ((S.meas _).sub (S.meas _)).stronglyMeasurable) j).mono ((S.filt t).mono hj)
  show StronglyMeasurable[S.filt t u] (fun ω => ∑ i : Fin H.r, H.ξ i ω *
    (S.shiftB t (min (H.t i.succ) u) ω - S.shiftB t (min (H.t i.castSucc) u) ω))
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_
  by_cases hi : H.t i.castSucc ≤ u
  · exact ((H.meas i).mono ((S.filt t).mono hi)).mul
      ((hsh _ (min_le_right _ _)).sub (hsh _ (min_le_right _ _)))
  · have h1 : u ≤ H.t i.castSucc := le_of_lt (not_le.1 hi)
    have h2 : u ≤ H.t i.succ := le_trans h1 (H.mono (Fin.castSucc_le_succ i))
    have : (fun ω => H.ξ i ω * (S.shiftB t (min (H.t i.succ) u) ω -
        S.shiftB t (min (H.t i.castSucc) u) ω)) = fun _ => 0 := by
      funext ω; rw [min_eq_right h1, min_eq_right h2]; ring
    rw [this]; exact stronglyMeasurable_const

/-- Existence of the Itô integral in the shifted filtration `𝔽ᵗ` for an `L²` progressive
integrand vanishing before `t`. -/
theorem ito_exists_filt (S : Setting Ω) (t T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ)
    (hH : L2F (S.filt t) S.P T H) (h0 : ∀ s : ℝ≥0, s < t → ∀ ω, H s ω = 0) :
    ∃ J, IsItoIntegral (S.filt t) S.P T S.B H J := by
  have := S.isProb
  set P := S.P
  have hB := ZeroJ.stdBrownian S
  have hle : S.filt t ≤ brownianFiltration hB := fun s => ZeroJ.filt_le S t s
  have hHG : L2F (brownianFiltration hB) P T H := ⟨ZeroJ.isStronglyProgressive_mono hle hH.1, hH.2⟩
  obtain ⟨J', hJ', -⟩ := Peng1990.SMP.ito_exists hB 0 hHG
  obtain ⟨-, hJ'a, Hs', ha', hb'⟩ := hJ'
  have hJ'm : ∀ u, Measurable (J' u) := fun u => ((hJ'a u).mono ((brownianFiltration hB).le u)).measurable
  obtain ⟨Hs, hHs⟩ := Peng1990.SMP.simple_dense H hH
  have ha : Tendsto (fun m => ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) T,
      ‖(Hs m).eval s.toNNReal ω - H s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P) atTop (𝓝 0) :=
    (hHs 2 one_le_two hH).2
  set HsG := fun m => ZeroJ.liftSI hle (Hs m) with hHsG
  have hc : ∀ u ≤ T, Tendsto (fun m => ∫⁻ ω, ‖(Hs m).integral S.B u ω - J' u ω‖ₑ ^ 2 ∂P)
      atTop (𝓝 0) := fun u hu => transfer S HsG Hs' hHG.1 ha ha' hu (hb' u hu)
  -- the part of the simple integrals before `t` vanishes in `L²`
  have hpre : ∀ u ≤ T, Tendsto (fun m => ∫⁻ ω, ‖(Hs m).integral S.B (min u t) ω‖ₑ ^ 2 ∂P)
      atTop (𝓝 0) := by
    intro u hu
    have hut : min u t ≤ T := le_trans (min_le_left _ _) hu
    have hz : ∀ m, ∫⁻ ω, ‖(Hs m).integral S.B (min u t) ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) T,
        ‖(Hs m).eval s.toNNReal ω - H s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P := by
      intro m
      refine (isoG S (HsG m) hut).trans (lintegral_mono fun ω => ?_)
      rw [← setLIntegral_congr (Ico_ae_eq_Icc (μ := volume) (a := (0:ℝ)) (b := ((min u t : ℝ≥0) : ℝ)))]
      calc ∫⁻ r in Ico (0:ℝ) (min u t : ℝ≥0), ‖(HsG m).eval r.toNNReal ω‖ₑ ^ 2
          = ∫⁻ r in Ico (0:ℝ) (min u t : ℝ≥0), ‖(Hs m).eval r.toNNReal ω - H r.toNNReal ω‖ₑ ^ 2 := by
            refine setLIntegral_congr_fun measurableSet_Ico fun r hr => ?_
            have hlt : r.toNNReal < t := lt_of_lt_of_le ((Real.toNNReal_lt_iff_lt_coe hr.1).2 hr.2)
              (min_le_right _ _)
            rw [h0 _ hlt ω, sub_zero]; rfl
        _ ≤ ∫⁻ r in Icc (0:ℝ) T, ‖(Hs m).eval r.toNNReal ω - H r.toNNReal ω‖ₑ ^ 2 :=
            lintegral_mono_set (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by exact_mod_cast hut)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha (fun _ => bot_le) hz
  -- the shifted simple integrals converge to `J'`
  have hsh : ∀ u ≤ T, Tendsto (fun m => ∫⁻ ω, ‖(Hs m).integral (S.shiftB t) u ω - J' u ω‖ₑ ^ 2 ∂P)
      atTop (𝓝 0) := by
    intro u hu
    have hbd : ∀ m, ∫⁻ ω, ‖(Hs m).integral (S.shiftB t) u ω - J' u ω‖ₑ ^ 2 ∂P ≤
        2 * ∫⁻ ω, ‖(Hs m).integral S.B u ω - J' u ω‖ₑ ^ 2 ∂P +
        2 * ∫⁻ ω, ‖(Hs m).integral S.B (min u t) ω‖ₑ ^ 2 ∂P := by
      intro m
      have hm1 : Measurable fun ω => ‖(Hs m).integral S.B u ω - J' u ω‖ₑ ^ 2 :=
        ((integral_meas (Hs m) S.meas u).sub (hJ'm u)).enorm.pow_const 2
      rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp),
        ← lintegral_add_left (hm1.const_mul _)]
      refine lintegral_mono fun ω => ?_
      have := enorm_add_sq_le ((Hs m).integral S.B u ω - J' u ω) (-(Hs m).integral S.B (min u t) ω)
      rw [enorm_neg] at this
      rw [integral_shiftB]
      convert this using 3; ring
    have hup := (ENNReal.Tendsto.const_mul (hc u hu) (Or.inr (by simp : (2:ℝ≥0∞) ≠ ⊤))).add
      (ENNReal.Tendsto.const_mul (hpre u hu) (Or.inr (by simp : (2:ℝ≥0∞) ≠ ⊤)))
    simp only [mul_zero, add_zero] at hup
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ => bot_le) hbd
  -- a.e. convergent subsequences, time by time
  have hφ : ∀ u : ℝ≥0, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∑' k, ∫⁻ ω,
      ‖(Hs (φ k)).integral (S.shiftB t) (min u T) ω - J' (min u T) ω‖ₑ ^ 2 ∂P ≠ ⊤ :=
    fun u => extract_summable (hsh _ (min_le_right _ _))
  choose φ _hφm hφs using hφ
  have hshm : ∀ m u, Measurable ((Hs m).integral (S.shiftB t) u) := fun m u =>
    integral_meas (Hs m) (fun s => (S.meas _).sub (S.meas _)) u
  set J : ℝ≥0 → Ω → ℝ := fun u ω =>
    limUnder atTop (fun k => (Hs (φ u k)).integral (S.shiftB t) (min u T) ω) with hJdef
  have hJm : ∀ u, StronglyMeasurable[S.filt t u] (J u) := by
    intro u
    have h := @StronglyMeasurable.limUnder ℕ Ω ℝ (S.filt t (min u T)) _ _ atTop _
      (fun k => (Hs (φ u k)).integral (S.shiftB t) (min u T)) _ _
      (fun k => integral_shiftB_meas S t (Hs (φ u k)) (min u T))
    exact h.mono ((S.filt t).mono (min_le_left _ _))
  have hJae : ∀ u ≤ T, J u =ᵐ[P] J' u := by
    intro u hu
    have hae := ae_tendsto_of_summable (μ := P) (fun k => (((hshm (φ u k) (min u T)).sub
      (hJ'm (min u T))).enorm.pow_const 2).aemeasurable) (hφs u)
    filter_upwards [hae] with ω hω
    have h1 := tendsto_of_enorm_sq hω
    simp only [hJdef]
    rw [h1.limUnder_eq, min_eq_left hu]
  refine ⟨J, hH, hJm, Hs, ha, fun u hu => ?_⟩
  refine (hc u hu).congr' (Eventually.of_forall fun m => ?_)
  refine lintegral_congr_ae ?_
  filter_upwards [hJae u hu] with ω hω
  rw [hω]

end ItoEx
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Pull

open K1b

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Equal conditional expectations give equal integrals over sets of the sub-σ-algebra. -/
lemma setInt_eq_of_condExp (𝓕 : Filtration ℝ≥0 mΩ) (u : ℝ≥0) {P : Measure Ω}
    [IsFiniteMeasure P] {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (h : P[f|𝓕 u] =ᵐ[P] P[g|𝓕 u]) {A : Set Ω} (hA : MeasurableSet[𝓕 u] A) :
    ∫ ω in A, f ω ∂P = ∫ ω in A, g ω ∂P := by
  calc ∫ ω in A, f ω ∂P = ∫ ω in A, (P[f|𝓕 u]) ω ∂P := (setIntegral_condExp (𝓕.le u) hf hA).symm
    _ = ∫ ω in A, (P[g|𝓕 u]) ω ∂P :=
        setIntegral_congr_ae (𝓕.le u A hA) (h.mono fun ω hω _ => hω)
    _ = ∫ ω in A, g ω ∂P := setIntegral_condExp (𝓕.le u) hg hA

/-- The energy of a square-integrable progressive process over a subinterval is integrable. -/
lemma energy_integrable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {G : ℝ≥0 → Ω → ℝ}
    (hG : L2F 𝓕 P T G) {a b : ℝ≥0} (hbT : b ≤ T) :
    Integrable (fun ω => ∫ r in Ioc (a:ℝ) b, G r.toNNReal ω * G r.toNNReal ω) P := by
  have hj : StronglyMeasurable (fun p : ℝ × Ω =>
      (Ioc (a:ℝ) b).indicator (fun r => G (min r.toNNReal T) p.2 * G (min r.toNNReal T) p.2) p.1) := by
    refine (Measurable.indicator ?_ (measurableSet_Ioc.preimage measurable_fst)).stronglyMeasurable
    exact (prog_joint hG.1 T).measurable.mul (prog_joint hG.1 T).measurable
  have hm := hj.integral_prod_left' (μ := (volume : Measure ℝ))
  have heq : (fun ω => ∫ r in Ioc (a:ℝ) b, G r.toNNReal ω * G r.toNNReal ω) =
      fun ω => ∫ r, (Ioc (a:ℝ) b).indicator
        (fun r => G (min r.toNNReal T) ω * G (min r.toNNReal T) ω) r := by
    funext ω
    rw [integral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    simp only [min_toNNReal (le_trans hr.2 (by exact_mod_cast hbT))]
  refine ⟨heq ▸ hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) hG.2
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  refine le_trans (le_of_eq (lintegral_congr fun r => ?_)) (lintegral_mono_set ?_)
  · rw [enorm_mul, sq]
  · intro r hr
    exact ⟨le_trans (by positivity) (le_of_lt hr.1), le_trans hr.2 (by exact_mod_cast hbT)⟩

/-- The integrand `1_A 1_{(a,b]} G`. -/
noncomputable def cut (A : Set Ω) (a b : ℝ≥0) (G : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun s ω => if a < s ∧ s ≤ b then A.indicator (G s) ω else 0

lemma cut_mul_eq (A : Set Ω) {a b : ℝ≥0} (G H : ℝ≥0 → Ω → ℝ) (hH : ∀ s ω, ω ∈ A → a < s → s ≤ b →
    H s ω = G s ω) (ω : Ω) :
    ∫ r in Ioc (a:ℝ) b, cut A a b G r.toNNReal ω * H r.toNNReal ω =
      A.indicator (fun ω => ∫ r in Ioc (a:ℝ) b, G r.toNNReal ω * G r.toNNReal ω) ω := by
  by_cases hω : ω ∈ A
  · rw [indicator_of_mem hω]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have h1 : a < r.toNNReal := (Real.lt_toNNReal_iff_coe_lt).2 hr.1
    have h2 : r.toNNReal ≤ b := Real.toNNReal_le_iff_le_coe.2 hr.2
    simp only [cut, h1, h2, and_self, if_true, indicator_of_mem hω, hH _ _ hω h1 h2]
  · rw [indicator_of_notMem hω]
    refine setIntegral_eq_zero_of_forall_eq_zero fun r _ => ?_
    simp only [cut]
    split_ifs <;> simp [indicator_of_notMem hω]

lemma cut_eq_zero_of_le (A : Set Ω) {a b : ℝ≥0} (G : ℝ≥0 → Ω → ℝ) {s : ℝ≥0} (h : s ≤ a ∨ b < s)
    (ω : Ω) : cut A a b G s ω = 0 := by
  simp only [cut]
  rw [if_neg]
  rintro ⟨h1, h2⟩
  rcases h with h | h
  · exact absurd h1 (not_lt.2 h)
  · exact absurd h2 (not_le.2 h)

/-- Pull-out of an `𝓕ᵗ_a`-measurable indicator: the Itô integral over `[0, T]` of
`1_A 1_{(a,b]} G` is `1_A (I_b - I_a)`. -/
theorem pullout (S : Setting Ω) {t T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T)
    {G I J : ℝ≥0 → Ω → ℝ} {A : Set Ω} (hA : MeasurableSet[S.filt t a] A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B G I)
    (hJ : IsItoIntegral (S.filt t) S.P T S.B (cut A a b G) J) :
    J T =ᵐ[S.P] A.indicator (fun ω => I b ω - I a ω) := by
  have := S.isProb
  set P := S.P
  have hB := ZeroJ.stdBrownian S
  have hle : S.filt t ≤ brownianFiltration hB := fun s => ZeroJ.filt_le S t s
  have hI' : IsItoIntegral (brownianFiltration hB) P T
      (fun s ω => (fun s ω (_ : Fin 1) => S.B s ω) s ω 0) G I := ZeroJ.isItoIntegral_mono hle hI
  have hJ' : IsItoIntegral (brownianFiltration hB) P T
      (fun s ω => (fun s ω (_ : Fin 1) => S.B s ω) s ω 0) (cut A a b G) J :=
    ZeroJ.isItoIntegral_mono hle hJ
  have hAG : MeasurableSet[brownianFiltration hB a] A := hle a A hA
  have haT : a ≤ T := hab.trans hbT
  have hIL : ∀ u ≤ T, MemLp (I u) 2 P := fun u hu => ito_memLp (j := 0) hB hI' hu
  have hJL : ∀ u ≤ T, MemLp (J u) 2 P := fun u hu => ito_memLp (j := 0) hB hJ' hu
  have hint2 : ∀ {f g : Ω → ℝ}, MemLp f 2 P → MemLp g 2 P → Integrable (fun ω => f ω * g ω) P :=
    fun hf hg => hf.integrable_mul hg
  have hle0 : ∀ u, brownianFiltration hB u ≤ mΩ := fun u => (brownianFiltration hB).le u
  -- (1) `J a = 0`
  have hJa : J a =ᵐ[P] 0 := by
    have iso := ito_isometry (j := 0) (j' := 0) hB hJ' hJ' haT
    simp only [if_true] at iso
    have h0 : ∫ ω, J a ω * J a ω ∂P = 0 := by
      rw [iso]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun ω => ?_)
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
      have : r.toNNReal ≤ a := Real.toNNReal_le_iff_le_coe.2 hr.2
      simp [cut_eq_zero_of_le A G (Or.inl this)]
    have h1 := (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg (J a ω))
      (hint2 (hJL a haT) (hJL a haT))).1 h0
    filter_upwards [h1] with ω hω
    exact mul_self_eq_zero.1 hω
  -- (2) `J T = J b`
  have hJT : (fun ω => J T ω - J b ω) =ᵐ[P] 0 := by
    have hcov := ito_condExp_cov (j := 0) (j' := 0) hB hJ' hJ' hbT le_rfl
    have hz : (fun ω => if (0 : Fin 1) = 0 then
        ∫ r in Ioc (b:ℝ) T, cut A a b G r.toNNReal ω * cut A a b G r.toNNReal ω else 0) =
        fun _ => (0:ℝ) := by
      funext ω
      simp only [if_true]
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
      have : b < r.toNNReal := (Real.lt_toNNReal_iff_coe_lt).2 hr.1
      simp [cut_eq_zero_of_le A G (Or.inr this)]
    have hc0 : P[fun _ => (0:ℝ) | brownianFiltration hB b] = 0 := condExp_zero
    rw [hz, hc0] at hcov
    have h0 : ∫ ω, (J T ω - J b ω) * (J T ω - J b ω) ∂P = 0 := by
      rw [← integral_condExp (hle0 b)]
      exact integral_eq_zero_of_ae hcov
    have h1 := (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg (J T ω - J b ω))
      (hint2 ((hJL T le_rfl).sub (hJL b hbT)) ((hJL T le_rfl).sub (hJL b hbT)))).1 h0
    filter_upwards [h1] with ω hω
    exact mul_self_eq_zero.1 hω
  -- (3) `J b - J a = 1_A (I b - I a)`
  set F : Ω → ℝ := fun ω => ∫ r in Ioc (a:ℝ) b, G r.toNNReal ω * G r.toNNReal ω with hF
  have hFi : Integrable F P := energy_integrable hI.1 hbT
  set D : Ω → ℝ := fun ω => J b ω - J a ω with hD
  set E : Ω → ℝ := fun ω => I b ω - I a ω with hE
  have hDL : MemLp D 2 P := (hJL b hbT).sub (hJL a haT)
  have hEL : MemLp E 2 P := (hIL b hbT).sub (hIL a haT)
  have hDD : ∫ ω, D ω * D ω ∂P = ∫ ω in A, F ω ∂P := by
    have hcov := ito_condExp_cov (j := 0) (j' := 0) hB hJ' hJ' hab hbT
    simp only [if_true] at hcov
    have hfe : (fun ω => ∫ r in Ioc (a:ℝ) b, cut A a b G r.toNNReal ω * cut A a b G r.toNNReal ω) =
        A.indicator F := funext fun ω => by
      rw [cut_mul_eq A G (cut A a b G) (fun s ω hω h1 h2 => by
        simp [cut, h1, h2, indicator_of_mem hω]) ω]
    rw [hfe] at hcov
    have := setInt_eq_of_condExp (brownianFiltration hB) a (hint2 hDL hDL) (hFi.indicator (hle0 a A hAG)) hcov
      MeasurableSet.univ
    simp only [Measure.restrict_univ] at this
    rw [this, integral_indicator (hle0 a A hAG)]
  have hDE : ∫ ω in A, D ω * E ω ∂P = ∫ ω in A, F ω ∂P := by
    have hcov := ito_condExp_cov (j := 0) (j' := 0) hB hJ' hI' hab hbT
    simp only [if_true] at hcov
    have hfe : (fun ω => ∫ r in Ioc (a:ℝ) b, cut A a b G r.toNNReal ω * G r.toNNReal ω) =
        A.indicator F := funext fun ω => by
      rw [cut_mul_eq A G G (fun _ _ _ _ _ => rfl) ω]
    rw [hfe] at hcov
    rw [setInt_eq_of_condExp (brownianFiltration hB) a (hint2 hDL hEL) (hFi.indicator (hle0 a A hAG)) hcov hAG,
      setIntegral_indicator (hle0 a A hAG), inter_self]
  have hEE : ∫ ω in A, E ω * E ω ∂P = ∫ ω in A, F ω ∂P := by
    have hcov := ito_condExp_cov (j := 0) (j' := 0) hB hI' hI' hab hbT
    simp only [if_true] at hcov
    exact setInt_eq_of_condExp (brownianFiltration hB) a (hint2 hEL hEL) hFi hcov hAG
  have hsq : ∫ ω, (D ω - A.indicator E ω) * (D ω - A.indicator E ω) ∂P = 0 := by
    have hpt : ∀ ω, (D ω - A.indicator E ω) * (D ω - A.indicator E ω) =
        D ω * D ω - 2 * A.indicator (fun ω => D ω * E ω) ω + A.indicator (fun ω => E ω * E ω) ω := by
      intro ω
      by_cases hω : ω ∈ A
      · simp only [indicator_of_mem hω]; ring
      · simp only [indicator_of_notMem hω]; ring
    simp_rw [hpt]
    have i1 := hint2 hDL hDL
    have i2 := (hint2 hDL hEL).indicator (hle0 a A hAG)
    have i3 := (hint2 hEL hEL).indicator (hle0 a A hAG)
    rw [integral_add (f := fun ω => D ω * D ω - 2 * A.indicator (fun ω => D ω * E ω) ω)
      (g := fun ω => A.indicator (fun ω => E ω * E ω) ω) (i1.sub (i2.const_mul 2)) i3,
      integral_sub (f := fun ω => D ω * D ω) (g := fun ω => 2 * A.indicator (fun ω => D ω * E ω) ω)
        i1 (i2.const_mul 2),
      integral_const_mul, integral_indicator (hle0 a A hAG), integral_indicator (hle0 a A hAG),
      hDD, hDE, hEE]
    ring
  have hDiff : (fun ω => D ω - A.indicator E ω) =ᵐ[P] 0 := by
    have hDEL : MemLp (fun ω => D ω - A.indicator E ω) 2 P :=
      hDL.sub (hEL.indicator (hle0 a A hAG))
    have h1 := (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg (D ω - A.indicator E ω))
      (hint2 hDEL hDEL)).1 hsq
    filter_upwards [h1] with ω hω
    exact mul_self_eq_zero.1 hω
  filter_upwards [hJa, hJT, hDiff] with ω h1 h2 h3
  simp only [Pi.zero_apply] at h1 h2 h3
  simp only [hD] at h3
  show J T ω = A.indicator E ω
  linarith

end Pull
end DynPrincipalAgent.HJB



open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
namespace Grid

/-- The uniform grid `t = p₀ < p₁ < ⋯ < p_N = T`. -/
noncomputable def gp (t T : ℝ≥0) (N j : ℕ) : ℝ≥0 := t + (T - t) * ((j : ℝ≥0) / N)

variable {t T : ℝ≥0} {N : ℕ}

lemma gp_coe (htT : t ≤ T) (j : ℕ) :
    (gp t T N j : ℝ) = t + ((T : ℝ) - t) * ((j : ℝ) / N) := by
  simp [gp, NNReal.coe_sub htT]

lemma gp_zero : gp t T N 0 = t := by simp [gp]

lemma gp_last (hN : N ≠ 0) (htT : t ≤ T) : gp t T N N = T := by
  rw [gp, div_self (show (N : ℝ≥0) ≠ 0 by exact_mod_cast hN), mul_one, add_tsub_cancel_of_le htT]

lemma le_gp (j : ℕ) : t ≤ gp t T N j := le_self_add

lemma gp_mono (htT : t ≤ T) : Monotone (gp t T N) := by
  intro j k h
  rw [← NNReal.coe_le_coe, gp_coe htT, gp_coe htT]
  have : (T : ℝ) - t ≥ 0 := sub_nonneg.2 (by exact_mod_cast htT)
  gcongr

lemma gp_strictMono (htT : t < T) (hN : N ≠ 0) : StrictMono (gp t T N) := by
  intro j k h
  rw [← NNReal.coe_lt_coe, gp_coe htT.le, gp_coe htT.le]
  have h1 : (T : ℝ) - t > 0 := sub_pos.2 (by exact_mod_cast htT)
  have h2 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h3 : (j : ℝ) / N < k / N := div_lt_div_of_pos_right (by exact_mod_cast h) h2
  nlinarith

lemma gp_le (htT : t ≤ T) {j : ℕ} (hj : j ≤ N) : gp t T N j ≤ T := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; have : j = 0 := by omega
    subst this; simpa [gp_zero] using htT
  · calc gp t T N j ≤ gp t T N N := gp_mono htT hj
      _ = T := gp_last h.ne' htT

lemma gp_succ (htT : t ≤ T) (j : ℕ) :
    (gp t T N (j + 1) : ℝ) = gp t T N j + ((T : ℝ) - t) / N := by
  rw [gp_coe htT, gp_coe htT]; push_cast; ring

/-- A downward closed subset of `range N` is an initial segment. -/
lemma filter_range_eq {P : ℕ → Prop} [DecidablePred P] (hP : ∀ j k, j ≤ k → P k → P j) :
    ∀ N : ℕ, (Finset.range N).filter P = Finset.range ((Finset.range N).filter P).card := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hN : P N
    · have hall : (Finset.range N).filter P = Finset.range N := by
        rw [Finset.filter_eq_self]
        intro j hj
        exact hP j N (le_of_lt (Finset.mem_range.1 hj)) hN
      rw [if_pos hN, hall, Finset.card_insert_of_notMem (by simp), Finset.card_range,
        Finset.range_add_one]
    · rw [if_neg hN]; exact ih

lemma lt_card_iff {P : ℕ → Prop} [DecidablePred P] (hP : ∀ j k, j ≤ k → P k → P j) (N j : ℕ) :
    j < ((Finset.range N).filter P).card ↔ j < N ∧ P j := by
  rw [← Finset.mem_range, ← filter_range_eq hP N, Finset.mem_filter, Finset.mem_range]

lemma card_le (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : ((Finset.range N).filter P).card ≤ N :=
  le_trans (Finset.card_filter_le _ _) (by simp)

/-- Telescoping along an initial segment. -/
lemma sum_tele (x : ℕ → ℝ) {K N : ℕ} (hK : K ≤ N) :
    ∑ j ∈ Finset.range N, (if j < K then x (j + 1) - x j else 0) = x K - x 0 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have : (Finset.range N).filter (fun j => j < K) = Finset.range K := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.sum_range_sub]

section Stop

variable {Ω : Type} (q : ℝ≥0 → Ω → ℝ≥0∞) (n : ℝ≥0∞) (t T : ℝ≥0) (N : ℕ)

open Classical in
/-- Number of grid points before the energy first exceeds `n`. -/
noncomputable def cnt (ω : Ω) : ℕ :=
  ((Finset.range N).filter (fun j => q (gp t T N j) ω ≤ n)).card

/-- The grid stopping time. -/
noncomputable def tau (ω : Ω) : ℝ≥0 := gp t T N (cnt q n t T N ω)

variable {q n t T N}

lemma cnt_spec (hq : ∀ ω, Monotone (q · ω)) (htT : t ≤ T) (ω : Ω) (j : ℕ) :
    j < cnt q n t T N ω ↔ j < N ∧ q (gp t T N j) ω ≤ n := by
  classical
  unfold cnt
  convert lt_card_iff (P := fun j => q (gp t T N j) ω ≤ n)
    (fun j k hjk hk => le_trans (hq ω (gp_mono htT hjk)) hk) N j

lemma cnt_le (ω : Ω) : cnt q n t T N ω ≤ N := by
  classical
  unfold cnt; exact card_le _ N

lemma tau_le (htT : t ≤ T) (ω : Ω) : tau q n t T N ω ≤ T := gp_le htT (cnt_le ω)

lemma le_tau (ω : Ω) : t ≤ tau q n t T N ω := le_gp _

/-- On `(t, T]`, the sum of the grid cuts is the indicator of `r ≤ τ`. -/
lemma sum_cells (hq : ∀ ω, Monotone (q · ω)) (htT : t < T) (hN : N ≠ 0) (ω : Ω) {r : ℝ≥0}
    (hr1 : t < r) (hr2 : r ≤ T) (g : ℝ) :
    ∑ j ∈ Finset.range N, (if gp t T N j < r ∧ r ≤ gp t T N (j + 1) then
      (if q (gp t T N j) ω ≤ n then g else 0) else 0) =
      if r ≤ tau q n t T N ω then g else 0 := by
  classical
  have hsm := gp_strictMono htT hN (t := t) (T := T)
  -- the cell containing `r`
  set F := (Finset.range (N + 1)).filter (fun j => gp t T N j < r) with hF
  have hFne : F.Nonempty := ⟨0, by simp [hF, gp_zero, hr1]⟩
  set j₀ := F.max' hFne with hj₀
  have hj₀F : j₀ ∈ F := F.max'_mem hFne
  have hj₀lt : gp t T N j₀ < r := (Finset.mem_filter.1 hj₀F).2
  have hj₀N : j₀ < N := by
    have h1 := Finset.mem_range.1 (Finset.mem_filter.1 hj₀F).1
    rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
    · exact h
    · exfalso; rw [h, gp_last hN htT.le] at hj₀lt; exact absurd hr2 (not_le.2 hj₀lt)
  have hj₀le : r ≤ gp t T N (j₀ + 1) := by
    by_contra h
    have hmem : j₀ + 1 ∈ F := Finset.mem_filter.2 ⟨by simp; omega, not_le.1 h⟩
    have := F.le_max' _ hmem
    omega
  have hcell : ∀ j, (gp t T N j < r ∧ r ≤ gp t T N (j + 1)) ↔ j = j₀ := by
    intro j
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy j j₀ with h | h | h
      · exfalso
        have : gp t T N (j + 1) ≤ gp t T N j₀ := hsm.monotone (by omega)
        exact absurd (lt_of_le_of_lt (h2.trans this) hj₀lt) (lt_irrefl _)
      · exact h
      · exfalso
        have : gp t T N (j₀ + 1) ≤ gp t T N j := hsm.monotone (by omega)
        exact absurd (lt_of_le_of_lt (hj₀le.trans this) h1) (lt_irrefl _)
    · rintro rfl; exact ⟨hj₀lt, hj₀le⟩
  rw [Finset.sum_eq_single j₀]
  · rw [if_pos ⟨hj₀lt, hj₀le⟩]
    have key : q (gp t T N j₀) ω ≤ n ↔ r ≤ tau q n t T N ω := by
      rw [show (q (gp t T N j₀) ω ≤ n) ↔ (j₀ < N ∧ q (gp t T N j₀) ω ≤ n) from
        ⟨fun h => ⟨hj₀N, h⟩, fun h => h.2⟩, ← cnt_spec hq htT.le ω j₀]
      constructor
      · intro h
        exact hj₀le.trans (hsm.monotone (by omega))
      · intro h
        exact hsm.lt_iff_lt.1 (lt_of_lt_of_le hj₀lt h)
    by_cases h : q (gp t T N j₀) ω ≤ n
    · rw [if_pos h, if_pos (key.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (key.2 h'))]
  · intro j _ hj
    rw [if_neg (fun h => hj ((hcell j).1 h))]
  · intro h; exact absurd (Finset.mem_range.2 hj₀N) h

/-- As the grid is refined, `r ≤ τ_N` becomes equivalent to `q(r) ≤ n`. -/
lemma tau_conv (hq : ∀ ω, Monotone (q · ω)) (htT : t < T) (ω : Ω) {r : ℝ≥0}
    (hr1 : t < r) (hr2 : r ≤ T) (hlc : n < q r ω → ∃ s < r, n < q s ω) :
    ∀ᶠ N in atTop, (r ≤ tau q n t T N ω ↔ q r ω ≤ n) := by
  by_cases hqr : q r ω ≤ n
  · filter_upwards [eventually_ge_atTop 1] with N hN1
    simp only [hqr, iff_true]
    by_contra h
    push_neg at h
    have hK := cnt_le (q := q) (n := n) (t := t) (T := T) (N := N) ω
    have hKN : cnt q n t T N ω < N := by
      rcases lt_or_eq_of_le hK with h' | h'
      · exact h'
      · exfalso
        simp only [tau, h', gp_last (show N ≠ 0 by omega) htT.le] at h
        exact absurd hr2 (not_le.2 h)
    have := (cnt_spec hq htT.le ω (cnt q n t T N ω)).2 ⟨hKN, le_trans (hq ω (le_of_lt h)) hqr⟩
    exact lt_irrefl _ this
  · obtain ⟨s, hsr, hs⟩ := hlc (not_le.1 hqr)
    have hpos : (0 : ℝ) < r - s := sub_pos.2 (by exact_mod_cast hsr)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((T : ℝ) - t) / (r - s))
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
    simp only [hqr, iff_false, not_le]
    have hN1 : N ≠ 0 := by have := le_trans (le_max_right N₀ 1) hN; omega
    have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN1
    have hmesh : ((T : ℝ) - t) / N < r - s := by
      rw [div_lt_iff₀ hNpos]
      rw [div_lt_iff₀ hpos] at hN₀
      have : (N₀ : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_left N₀ 1) hN
      nlinarith
    by_contra h
    push_neg at h
    set K := cnt q n t T N ω with hK
    rcases Nat.eq_zero_or_pos K with hK0 | hK0
    · simp only [tau, ← hK, hK0, gp_zero] at h
      exact absurd hr1 (not_lt.2 h)
    · have hprev := (cnt_spec (n := n) (N := N) hq htT.le ω (K - 1)).1 (by rw [← hK]; omega)
      have hgp : (gp t T N (K - 1) : ℝ) = gp t T N K - ((T : ℝ) - t) / N := by
        have := gp_succ (N := N) htT.le (K - 1)
        rw [Nat.sub_add_cancel hK0] at this
        linarith
      have hle : (r : ℝ) ≤ gp t T N K := by exact_mod_cast h
      have hsp : s ≤ gp t T N (K - 1) := by
        rw [← NNReal.coe_le_coe, hgp]; linarith
      exact absurd (le_trans (hq ω hsp) hprev.2) (not_le.2 hs)

end Stop

end Grid
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace GridIto

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Summing the cells of a strictly increasing grid against an initial segment of indices. -/
lemma sum_cells_gen {t T : ℝ≥0} (p : ℕ → ℝ≥0) {N : ℕ} (hp : StrictMono p) (hp0 : p 0 = t)
    (hpN : p N = T) {K : ℕ} (hK : K ≤ N) {r : ℝ≥0} (hr1 : t < r) (hr2 : r ≤ T) (g : ℝ) :
    ∑ j ∈ Finset.range N, (if p j < r ∧ r ≤ p (j + 1) then (if j < K then g else 0) else 0) =
      if r ≤ p K then g else 0 := by
  classical
  set F := (Finset.range (N + 1)).filter (fun j => p j < r) with hF
  have hFne : F.Nonempty := ⟨0, by simp [hF, hp0, hr1]⟩
  set j₀ := F.max' hFne with hj₀
  have hj₀F : j₀ ∈ F := F.max'_mem hFne
  have hj₀lt : p j₀ < r := (Finset.mem_filter.1 hj₀F).2
  have hj₀N : j₀ < N := by
    have h1 := Finset.mem_range.1 (Finset.mem_filter.1 hj₀F).1
    rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
    · exact h
    · exfalso; rw [h, hpN] at hj₀lt; exact absurd hr2 (not_le.2 hj₀lt)
  have hj₀le : r ≤ p (j₀ + 1) := by
    by_contra h
    have hmem : j₀ + 1 ∈ F := Finset.mem_filter.2 ⟨by simp; omega, not_le.1 h⟩
    have := F.le_max' _ hmem
    omega
  have hcell : ∀ j, (p j < r ∧ r ≤ p (j + 1)) ↔ j = j₀ := by
    intro j
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy j j₀ with h | h | h
      · exfalso
        have : p (j + 1) ≤ p j₀ := hp.monotone (by omega)
        exact absurd (lt_of_le_of_lt (h2.trans this) hj₀lt) (lt_irrefl _)
      · exact h
      · exfalso
        have : p (j₀ + 1) ≤ p j := hp.monotone (by omega)
        exact absurd (lt_of_le_of_lt (hj₀le.trans this) h1) (lt_irrefl _)
    · rintro rfl; exact ⟨hj₀lt, hj₀le⟩
  rw [Finset.sum_eq_single j₀]
  · rw [if_pos ⟨hj₀lt, hj₀le⟩]
    have key : j₀ < K ↔ r ≤ p K := by
      constructor
      · intro h; exact hj₀le.trans (hp.monotone (by omega))
      · intro h; exact hp.lt_iff_lt.1 (lt_of_lt_of_le hj₀lt h)
    by_cases h : j₀ < K
    · rw [if_pos h, if_pos (key.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (key.2 h'))]
  · intro j _ hj
    rw [if_neg (fun h => hj ((hcell j).1 h))]
  · intro h; exact absurd (Finset.mem_range.2 hj₀N) h

lemma cut_prog {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    {A : Set Ω} {a b : ℝ≥0} (hA : MeasurableSet[𝓕 a] A) :
    IsStronglyProgressive 𝓕 (Pull.cut A a b G) := by
  classical
  intro i
  let _ : MeasurableSpace Ω := 𝓕 i
  by_cases hai : a ≤ i
  · have hS : MeasurableSet {q : Iic i × Ω | (a < (q.1 : ℝ≥0) ∧ (q.1 : ℝ≥0) ≤ b) ∧ q.2 ∈ A} :=
      (((measurableSet_lt measurable_const measurable_subtype_coe).inter
        (measurableSet_le measurable_subtype_coe measurable_const)).preimage measurable_fst).inter
        (measurable_snd ((𝓕.mono hai) _ hA))
    have heq : (fun q : Iic i × Ω => Pull.cut A a b G q.1 q.2) = fun q =>
        if (a < (q.1 : ℝ≥0) ∧ (q.1 : ℝ≥0) ≤ b) ∧ q.2 ∈ A then G q.1 q.2 else 0 := by
      funext q
      simp only [Pull.cut]
      by_cases h1 : a < (q.1 : ℝ≥0) ∧ (q.1 : ℝ≥0) ≤ b
      · by_cases h2 : q.2 ∈ A
        · simp [h1, h2]
        · simp [h1, h2]
      · simp [h1]
    rw [heq]
    exact StronglyMeasurable.ite hS (hG i) stronglyMeasurable_const
  · have heq : (fun q : Iic i × Ω => Pull.cut A a b G q.1 q.2) = fun _ => 0 := by
      funext q
      simp only [Pull.cut]
      rw [if_neg]
      rintro ⟨h1, -⟩
      exact hai (le_of_lt (lt_of_lt_of_le h1 q.1.2))
    rw [heq]; exact stronglyMeasurable_const

lemma cut_L2F {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {G : ℝ≥0 → Ω → ℝ}
    (hG : L2F 𝓕 P T G) {A : Set Ω} {a b : ℝ≥0} (hA : MeasurableSet[𝓕 a] A) :
    L2F 𝓕 P T (Pull.cut A a b G) := by
  refine ⟨cut_prog hG.1 hA, lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun r => ?_) hG.2⟩
  simp only [Pull.cut]
  split_ifs
  · by_cases h : ω ∈ A
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]
  · simp

lemma ito_sum {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {T : ℝ≥0} {W : ℝ≥0 → Ω → ℝ}
    (hW : ∀ u, Measurable (W u)) {ι : Type} (s : Finset ι) (H J : ι → ℝ≥0 → Ω → ℝ)
    (h : ∀ i ∈ s, IsItoIntegral 𝓕 P T W (H i) (J i)) :
    IsItoIntegral 𝓕 P T W (fun u ω => ∑ i ∈ s, H i u ω) (fun u ω => ∑ i ∈ s, J i u ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (ito_zero : IsItoIntegral 𝓕 P T W (fun _ _ => 0) (fun _ _ => 0))
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact ito_add hW (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Optional stopping for the Itô integral at a stopping time with values in a finite grid:
`∫₀ᵀ 1_{(t, τ]} G dB = I_τ - I_t`. -/
theorem ito_stopped (S : Setting Ω) {t T : ℝ≥0} (p : ℕ → ℝ≥0) (N : ℕ) (hp : StrictMono p)
    (hp0 : p 0 = t) (hpN : p N = T) {G I J : ℝ≥0 → Ω → ℝ} (κ : Ω → ℕ) (hκ : ∀ ω, κ ω ≤ N)
    (hκm : ∀ j, MeasurableSet[S.filt t (p j)] {ω | j < κ ω})
    (hI : IsItoIntegral (S.filt t) S.P T S.B G I)
    (hJ : IsItoIntegral (S.filt t) S.P T S.B
      (fun s ω => if t < s ∧ s ≤ p (κ ω) then G s ω else 0) J) :
    J T =ᵐ[S.P] fun ω => I (p (κ ω)) ω - I t ω := by
  have := S.isProb
  set P := S.P
  set A : ℕ → Set Ω := fun j => {ω | j < κ ω} with hA
  set C : ℕ → ℝ≥0 → Ω → ℝ := fun j => Pull.cut (A j) (p j) (p (j + 1)) G with hC
  have hL2 : ∀ j, L2F (S.filt t) P T (C j) := fun j => cut_L2F hI.1 (hκm j)
  have h0 : ∀ j, ∀ s : ℝ≥0, s < t → ∀ ω, C j s ω = 0 := by
    intro j s hs ω
    simp only [hC, Pull.cut]
    rw [if_neg]
    rintro ⟨h1, -⟩
    have : t ≤ p j := hp0 ▸ hp.monotone (Nat.zero_le j)
    exact absurd (lt_trans h1 hs) (not_lt.2 this)
  choose Jj hJj using fun j => ItoEx.ito_exists_filt S t T (C j) (hL2 j) (h0 j)
  have hpT : ∀ j, j < N → p (j + 1) ≤ T := fun j hj => hpN ▸ hp.monotone (by omega)
  have hpull : ∀ j, j < N → Jj j T =ᵐ[P] (A j).indicator (fun ω => I (p (j + 1)) ω - I (p j) ω) :=
    fun j hj => Pull.pullout S (hp.monotone (Nat.le_succ j)) (hpT j hj) (hκm j) hI (hJj j)
  have hsum := ito_sum S.meas (Finset.range N) C Jj (fun j _ => hJj j)
  have hint : (fun s ω => ∑ j ∈ Finset.range N, C j s ω) =
      fun s ω => if t < s ∧ s ≤ p (κ ω) then G s ω else 0 := by
    funext s ω
    have hCj : ∀ j, C j s ω = if p j < s ∧ s ≤ p (j + 1) then
        (if j < κ ω then G s ω else 0) else 0 := by
      intro j
      simp only [hC, Pull.cut, hA]
      by_cases h1 : p j < s ∧ s ≤ p (j + 1)
      · by_cases h2 : j < κ ω
        · simp [h1, h2]
        · simp [h1, h2]
      · simp [h1]
    simp_rw [hCj]
    by_cases hts : t < s
    · by_cases hsT : s ≤ T
      · rw [sum_cells_gen p hp hp0 hpN (hκ ω) hts hsT]
        simp [hts]
      · have hz : ∀ j ∈ Finset.range N, (if p j < s ∧ s ≤ p (j + 1) then
            (if j < κ ω then G s ω else 0) else 0) = 0 := by
          intro j hj
          rw [if_neg]
          rintro ⟨-, h2⟩
          exact hsT (h2.trans (hpT j (Finset.mem_range.1 hj)))
        rw [Finset.sum_eq_zero hz, if_neg]
        rintro ⟨-, h2⟩
        exact hsT (h2.trans (hpN ▸ hp.monotone (hκ ω)))
    · have hz : ∀ j ∈ Finset.range N, (if p j < s ∧ s ≤ p (j + 1) then
          (if j < κ ω then G s ω else 0) else 0) = 0 := by
        intro j _
        rw [if_neg]
        rintro ⟨h1, -⟩
        have : t ≤ p j := hp0 ▸ hp.monotone (Nat.zero_le j)
        exact hts (lt_of_le_of_lt this h1)
      rw [Finset.sum_eq_zero hz, if_neg]
      rintro ⟨h1, -⟩
      exact hts h1
  rw [hint] at hsum
  -- uniqueness in the Brownian filtration
  have hB := ZeroJ.stdBrownian S
  have hle : S.filt t ≤ brownianFiltration hB := fun s => ZeroJ.filt_le S t s
  have hu := ito_unique_ae (j := 0) hB
    (ZeroJ.isItoIntegral_mono hle hJ : IsItoIntegral (brownianFiltration hB) P T
      (fun s ω => (fun s ω (_ : Fin 1) => S.B s ω) s ω 0) _ J)
    (ZeroJ.isItoIntegral_mono hle hsum : IsItoIntegral (brownianFiltration hB) P T
      (fun s ω => (fun s ω (_ : Fin 1) => S.B s ω) s ω 0) _ _)
    (Eventually.of_forall fun _ => rfl) T le_rfl
  have hall : ∀ᵐ ω ∂P, ∀ j, j < N →
      Jj j T ω = (A j).indicator (fun ω => I (p (j + 1)) ω - I (p j) ω) ω := by
    rw [ae_all_iff]
    intro j
    by_cases hj : j < N
    · exact (hpull j hj).mono fun ω h _ => h
    · exact Eventually.of_forall fun ω h => absurd h hj
  filter_upwards [hu, hall] with ω h1 h2
  rw [h1]
  show ∑ j ∈ Finset.range N, Jj j T ω = I (p (κ ω)) ω - I t ω
  rw [Finset.sum_congr rfl fun j hj => h2 j (Finset.mem_range.1 hj)]
  have hind : ∀ j, (A j).indicator (fun ω => I (p (j + 1)) ω - I (p j) ω) ω =
      if j < κ ω then I (p (j + 1)) ω - I (p j) ω else 0 := by
    intro j
    by_cases h : j < κ ω
    · rw [indicator_of_mem (show ω ∈ A j from h), if_pos h]
    · rw [indicator_of_notMem (show ω ∉ A j from h), if_neg h]
  simp_rw [hind]
  rw [Grid.sum_tele (fun j => I (p j) ω) (hκ ω), hp0]

/-- The stopped integrand `1_{(t, τ]} G` at a grid-valued stopping time has an Itô integral. -/
theorem stopped_exists (S : Setting Ω) {t T : ℝ≥0} (p : ℕ → ℝ≥0) (N : ℕ) (hp : StrictMono p)
    (hp0 : p 0 = t) (hpN : p N = T) {G : ℝ≥0 → Ω → ℝ} (κ : Ω → ℕ) (hκ : ∀ ω, κ ω ≤ N)
    (hκm : ∀ j, MeasurableSet[S.filt t (p j)] {ω | j < κ ω})
    (hG : L2F (S.filt t) S.P T G) :
    ∃ J, IsItoIntegral (S.filt t) S.P T S.B
      (fun s ω => if t < s ∧ s ≤ p (κ ω) then G s ω else 0) J := by
  have := S.isProb
  set P := S.P
  set A : ℕ → Set Ω := fun j => {ω | j < κ ω} with hA
  set C : ℕ → ℝ≥0 → Ω → ℝ := fun j => Pull.cut (A j) (p j) (p (j + 1)) G with hC
  have hL2 : ∀ j, L2F (S.filt t) P T (C j) := fun j => cut_L2F hG (hκm j)
  have h0 : ∀ j, ∀ s : ℝ≥0, s < t → ∀ ω, C j s ω = 0 := by
    intro j s hs ω
    simp only [hC, Pull.cut]
    rw [if_neg]
    rintro ⟨h1, -⟩
    have : t ≤ p j := hp0 ▸ hp.monotone (Nat.zero_le j)
    exact absurd (lt_trans h1 hs) (not_lt.2 this)
  choose Jj hJj using fun j => ItoEx.ito_exists_filt S t T (C j) (hL2 j) (h0 j)
  have hpT : ∀ j, j < N → p (j + 1) ≤ T := fun j hj => hpN ▸ hp.monotone (by omega)
  have hsum := ito_sum S.meas (Finset.range N) C Jj (fun j _ => hJj j)
  have hint : (fun s ω => ∑ j ∈ Finset.range N, C j s ω) =
      fun s ω => if t < s ∧ s ≤ p (κ ω) then G s ω else 0 := by
    funext s ω
    have hCj : ∀ j, C j s ω = if p j < s ∧ s ≤ p (j + 1) then
        (if j < κ ω then G s ω else 0) else 0 := by
      intro j
      simp only [hC, Pull.cut, hA]
      by_cases h1 : p j < s ∧ s ≤ p (j + 1)
      · by_cases h2 : j < κ ω
        · simp [h1, h2]
        · simp [h1, h2]
      · simp [h1]
    simp_rw [hCj]
    by_cases hts : t < s
    · by_cases hsT : s ≤ T
      · rw [sum_cells_gen p hp hp0 hpN (hκ ω) hts hsT]
        simp [hts]
      · have hz : ∀ j ∈ Finset.range N, (if p j < s ∧ s ≤ p (j + 1) then
            (if j < κ ω then G s ω else 0) else 0) = 0 := by
          intro j hj
          rw [if_neg]
          rintro ⟨-, h2⟩
          exact hsT (h2.trans (hpT j (Finset.mem_range.1 hj)))
        rw [Finset.sum_eq_zero hz, if_neg]
        rintro ⟨-, h2⟩
        exact hsT (h2.trans (hpN ▸ hp.monotone (hκ ω)))
    · have hz : ∀ j ∈ Finset.range N, (if p j < s ∧ s ≤ p (j + 1) then
          (if j < κ ω then G s ω else 0) else 0) = 0 := by
        intro j _
        rw [if_neg]
        rintro ⟨h1, -⟩
        have : t ≤ p j := hp0 ▸ hp.monotone (Nat.zero_le j)
        exact hts (lt_of_le_of_lt this h1)
      rw [Finset.sum_eq_zero hz, if_neg]
      rintro ⟨h1, -⟩
      exact hts h1
  rw [hint] at hsum
  exact ⟨_, hsum⟩

end GridIto
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Cut

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Cumulative energy `q(s) = ∫₀ˢ |G|²`. -/
noncomputable def qq (G : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x in Icc (0:ℝ) s, ‖G x.toNNReal ω‖ₑ ^ 2

lemma qq_mono (G : ℝ≥0 → Ω → ℝ) (ω : Ω) : Monotone (fun s => qq G s ω) := fun _ _ h =>
  lintegral_mono_set (Icc_subset_Icc le_rfl (by exact_mod_cast h))

/-- The cumulative energy of a progressive process is progressive. -/
lemma qq_prog {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (i : ℝ≥0) :
    Measurable[Subtype.instMeasurableSpace.prod (𝓕 i)] (fun p : Iic i × Ω => qq G p.1 p.2) := by
  let _ : MeasurableSpace Ω := 𝓕 i
  have he : Measurable (fun q : (Iic i × Ω) × ℝ =>
      ((⟨min q.2.toNNReal i, mem_Iic.2 (min_le_right _ _)⟩ : Iic i), q.1.2)) :=
    ((measurable_real_toNNReal.comp measurable_snd).min measurable_const).subtype_mk.prodMk
      (measurable_snd.comp measurable_fst)
  have hg : Measurable (fun q : (Iic i × Ω) × ℝ => ‖G (min q.2.toNNReal i) q.1.2‖ₑ ^ 2) :=
    (((hG i).comp_measurable he).measurable.enorm).pow_const 2
  set S : Set ((Iic i × Ω) × ℝ) := {q | 0 ≤ q.2 ∧ q.2 ≤ ((q.1.1 : ℝ≥0) : ℝ)} with hSdef
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_snd).inter (measurableSet_le measurable_snd
      ((measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)).coe_nnreal_real))
  have hf := (hg.indicator hS).lintegral_prod_right' (ν := (volume : Measure ℝ))
  have heq : (fun p : Iic i × Ω => qq G p.1 p.2) = fun p => ∫⁻ y : ℝ,
      S.indicator (fun q => ‖G (min q.2.toNNReal i) q.1.2‖ₑ ^ 2) (p, y) := by
    funext p
    rw [qq, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Icc (0:ℝ) ((p.1 : ℝ≥0) : ℝ)
    · rw [indicator_of_mem hx, indicator_of_mem (show (p, x) ∈ S from hx)]
      have : x.toNNReal ≤ i :=
        Real.toNNReal_le_iff_le_coe.2 (le_trans hx.2 (by exact_mod_cast p.1.2))
      simp only [min_eq_left this]
    · rw [indicator_of_notMem hx, indicator_of_notMem (show (p, x) ∉ S from hx)]
  rw [heq]; exact hf

/-- The quadratic-variation cut `G · 1{q ≤ n}`. -/
noncomputable def cutQ (n : ℝ≥0∞) (G : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun s ω => if qq G s ω ≤ n then G s ω else 0

lemma cutQ_prog {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (n : ℝ≥0∞) : IsStronglyProgressive 𝓕 (cutQ n G) := by
  intro i
  have hs : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 i)]
      {p : Iic i × Ω | qq G p.1 p.2 ≤ n} := measurableSet_le (qq_prog hG i) measurable_const
  exact StronglyMeasurable.ite hs (hG i) stronglyMeasurable_const

lemma cutQ_abs (n : ℝ≥0∞) (G : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : |cutQ n G s ω| ≤ |G s ω| := by
  simp only [cutQ]; split_ifs <;> simp

lemma cutQ_L2F {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {G : ℝ≥0 → Ω → ℝ}
    (hG : L2F 𝓕 P T G) (n : ℝ≥0∞) : L2F 𝓕 P T (cutQ n G) := by
  refine ⟨cutQ_prog hG.1 n, lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun r => ?_) hG.2⟩
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
  exact pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal (cutQ_abs n G _ ω)) 2

/-- The quadratic variation of the cut process is at most `n`. -/
lemma cutQ_qv (n : ℝ≥0∞) (G : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    ∫⁻ x in Icc (0:ℝ) T, ‖cutQ n G x.toNNReal ω‖ₑ ^ 2 ≤ n := by
  set f : ℝ → ℝ≥0∞ := fun x => ‖G x.toNNReal ω‖ₑ ^ 2 with hf
  set D : Set ℝ := {x | qq G x.toNNReal ω ≤ n} with hD
  have hDm : MeasurableSet D :=
    measurableSet_le (show Monotone (fun x : ℝ => qq G x.toNNReal ω) from
      fun _ _ h => qq_mono G ω (Real.toNNReal_le_toNNReal h)).measurable measurable_const
  have h1 : ∫⁻ x in Icc (0:ℝ) T, ‖cutQ n G x.toNNReal ω‖ₑ ^ 2 = ∫⁻ x in Icc (0:ℝ) T ∩ D, f x := by
    rw [inter_comm, ← setLIntegral_indicator hDm]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]; simp only [cutQ, show qq G x.toNNReal ω ≤ n from hx, if_true, hf]
    · rw [indicator_of_notMem hx]
      simp only [cutQ, show ¬ qq G x.toNNReal ω ≤ n from hx, if_false]; simp
  rw [h1]
  set S := Icc (0:ℝ) T ∩ D with hS
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · rw [hSe]; simp
  have hbdd : BddAbove S := ⟨T, fun x hx => hx.1.2⟩
  obtain ⟨u, hu, hut, huS⟩ := exists_seq_tendsto_sSup hSne hbdd
  set d := sSup S
  have hsub : S ⊆ (⋃ k, Icc (0:ℝ) (u k)) ∪ {d} := by
    intro x hx
    rcases eq_or_lt_of_le (le_csSup hbdd hx) with h | h
    · exact Or.inr h
    · obtain ⟨k, hk⟩ := (hut.eventually (lt_mem_nhds h)).exists
      exact Or.inl (mem_iUnion.2 ⟨k, hx.1.1, le_of_lt hk⟩)
  calc ∫⁻ x in S, f x ≤ ∫⁻ x in (⋃ k, Icc (0:ℝ) (u k)) ∪ {d}, f x := lintegral_mono_set hsub
    _ ≤ (∫⁻ x in ⋃ k, Icc (0:ℝ) (u k), f x) + ∫⁻ x in ({d} : Set ℝ), f x := lintegral_union_le _ _ _
    _ = ∫⁻ x in ⋃ k, Icc (0:ℝ) (u k), f x := by
        rw [setLIntegral_measure_zero ({d} : Set ℝ) f (by simp), add_zero]
    _ = ⨆ k, ∫⁻ x in Icc (0:ℝ) (u k), f x := by
        rw [← withDensity_apply _ (MeasurableSet.iUnion fun k => measurableSet_Icc),
          Monotone.measure_iUnion (fun k k' h => Icc_subset_Icc le_rfl (hu h))]
        exact iSup_congr fun k => withDensity_apply _ measurableSet_Icc
    _ ≤ n := by
        refine iSup_le fun k => ?_
        have hk := (huS k).2
        have h0 : 0 ≤ u k := (huS k).1.1
        simp only [hD, mem_setOf_eq, qq, Real.coe_toNNReal _ h0] at hk
        exact hk

end Cut
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Conv

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma ofReal_int_le {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : 0 ≤ᵐ[μ] f) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi hf]
  · rw [integral_undef hi]; simp

lemma min_toNNReal {T : ℝ≥0} {r : ℝ} (hr : r ≤ T) : min r.toNNReal T = r.toNNReal :=
  min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr)

lemma prog_joint {𝓕 : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyProgressive 𝓕 u)
    (T : ℝ≥0) :
    StronglyMeasurable (fun p : ℝ × Ω => u (min p.1.toNNReal T) p.2) := by
  have he : Measurable[borel ℝ |>.prod mΩ, Subtype.instMeasurableSpace.prod (𝓕 T)]
      (fun p : ℝ × Ω => ((⟨min p.1.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic T), p.2)) := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_real_toNNReal.comp measurable_fst).min measurable_const |>.subtype_mk
    · exact measurable_snd.mono le_rfl (𝓕.le T)
  exact (hu T).comp_measurable he

lemma energy_meas {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (a s : ℝ≥0) :
    StronglyMeasurable[𝓕 s] (fun ω => ∫ r in Icc (a : ℝ) s, (G r.toNNReal ω) ^ 2) := by
  have he : Measurable[borel ℝ |>.prod (𝓕 s), Subtype.instMeasurableSpace.prod (𝓕 s)]
      (fun p : ℝ × Ω => ((⟨min p.1.toNNReal s, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic s),
        p.2)) := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_real_toNNReal.comp measurable_fst).min measurable_const |>.subtype_mk
    · exact measurable_snd
  have hj : StronglyMeasurable[borel ℝ |>.prod (𝓕 s)]
      (fun p : ℝ × Ω => (G (min p.1.toNNReal s) p.2) ^ 2) :=
    ((hG s).comp_measurable he).pow 2
  have hi : StronglyMeasurable[𝓕 s]
      (fun ω => ∫ r in Icc (a : ℝ) s, (G (min r.toNNReal s) ω) ^ 2) := by
    let _ : MeasurableSpace Ω := 𝓕 s
    exact StronglyMeasurable.integral_prod_left' (μ := volume.restrict (Icc (a : ℝ) s)) hj
  have heq : (fun ω => ∫ r in Icc (a : ℝ) s, (G r.toNNReal ω) ^ 2) =
      (fun ω => ∫ r in Icc (a : ℝ) s, (G (min r.toNNReal s) ω) ^ 2) :=
    funext fun ω => setIntegral_congr_fun measurableSet_Icc fun r hr => by
      simp only [min_toNNReal hr.2]
  rw [heq]; exact hi

/-- The path `r ↦ G_r(ω)²` is integrable on `[a, T]` when the energy on `[0, T]` is finite. -/
lemma integrableOn_sq {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (T : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) (ω : Ω)
    (hfin : ∫⁻ r in Icc (0:ℝ) T, ‖G r.toNNReal ω‖ₑ ^ 2 < ⊤) :
    IntegrableOn (fun r : ℝ => (G r.toNNReal ω) ^ 2) (Icc a T) := by
  have h0 : Measurable (fun r : ℝ => (G (min r.toNNReal T) ω) ^ 2) :=
    (Measurable.of_uncurry_right (f := fun (r : ℝ) (ω : Ω) => G (min r.toNNReal T) ω)
      (prog_joint hG T).measurable).pow_const 2
  refine ⟨h0.aestronglyMeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall fun r hr => ?_)), ?_⟩
  · simp only [min_toNNReal hr.2]
  · have h1 : ∫⁻ r in Icc a T, ‖G r.toNNReal ω‖ₑ ^ 2 < ⊤ :=
      lt_of_le_of_lt (lintegral_mono_set (Icc_subset_Icc ha le_rfl)) hfin
    simpa [HasFiniteIntegral, enorm_pow] using h1

lemma energy_ae_fin {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {G : ℝ≥0 → Ω → ℝ}
    (hG : L2F 𝓕 P T G) : ∀ᵐ ω ∂P, ∫⁻ r in Icc (0:ℝ) T, ‖G r.toNNReal ω‖ₑ ^ 2 < ⊤ := by
  have hGm : Measurable (fun ω => ∫⁻ r in Icc (0:ℝ) T, ‖G r.toNNReal ω‖ₑ ^ 2) := by
    have hj : Measurable (fun p : ℝ × Ω => ‖G (min p.1.toNNReal T) p.2‖ₑ ^ 2) :=
      (prog_joint hG.1 T).measurable.enorm.pow_const 2
    have := hj.lintegral_prod_left' (μ := volume.restrict (Icc (0:ℝ) T))
    convert this using 1
    funext ω
    exact setLIntegral_congr_fun measurableSet_Icc fun r hr => by simp only [min_toNNReal hr.2]
  exact ae_lt_top' hGm.aemeasurable hG.2.ne

/-- Itô isometry for the difference of two Itô integrals, bounded on `[0, u]`. -/
lemma ito_iso_diff_u (S : Setting Ω) {t T : ℝ≥0} {H₁ H₂ J₁ J₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsItoIntegral (S.filt t) S.P T S.B H₁ J₁) (h₂ : IsItoIntegral (S.filt t) S.P T S.B H₂ J₂)
    {u : ℝ≥0} (hu : u ≤ T) :
    ∫⁻ ω, ‖J₁ u ω - J₂ u ω‖ₑ ^ 2 ∂S.P ≤
      ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) u, ‖H₁ r.toNNReal ω - H₂ r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P := by
  have := S.isProb
  have hB := ZeroJ.stdBrownian S
  have hle : S.filt t ≤ brownianFiltration hB := fun s => ZeroJ.filt_le S t s
  have h₁' : IsItoIntegral (brownianFiltration hB) S.P T
      (fun s ω => (fun s ω (_ : Fin 1) => S.B s ω) s ω 0) H₁ J₁ := ZeroJ.isItoIntegral_mono hle h₁
  have h₂' : IsItoIntegral (brownianFiltration hB) S.P T
      (fun s ω => (fun s ω (_ : Fin 1) => S.B s ω) s ω 0) H₂ J₂ := ZeroJ.isItoIntegral_mono hle h₂
  have hd := Peng1990.SMP.ito_add (fun s => S.meas s) h₁' (Peng1990.SMP.ito_smul h₂' (-1))
  have iso := Peng1990.SMP.ito_isometry (j := 0) (j' := 0) hB hd hd hu
  have hm := Peng1990.SMP.ito_memLp (j := 0) hB hd hu
  simp only [if_true] at iso
  have hL : ∫⁻ ω, ‖J₁ u ω - J₂ u ω‖ₑ ^ 2 ∂S.P =
      ENNReal.ofReal (∫ ω, (J₁ u ω + -1 * J₂ u ω) * (J₁ u ω + -1 * J₂ u ω) ∂S.P) := by
    rw [ofReal_integral_eq_lintegral_ofReal (by simpa [sq] using hm.integrable_sq)
      (Filter.Eventually.of_forall fun ω => mul_self_nonneg _)]
    refine lintegral_congr fun ω => ?_
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq]
    ring_nf
  rw [hL, iso]
  refine (ofReal_int_le (Filter.Eventually.of_forall fun ω =>
    setIntegral_nonneg measurableSet_Icc fun r _ => mul_self_nonneg _)).trans
    (lintegral_mono fun ω => ?_)
  refine (ofReal_int_le (Filter.Eventually.of_forall fun r => mul_self_nonneg _)).trans ?_
  refine le_of_eq (lintegral_congr fun r => ?_)
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq]
  ring_nf

/-- An Itô integral whose integrand vanishes before `t` vanishes at time `t`. -/
lemma ito_eq_zero_at (S : Setting Ω) {t T : ℝ≥0} (htT : t ≤ T) {H J : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral (S.filt t) S.P T S.B H J) (h0 : ∀ s : ℝ≥0, s < t → ∀ ω, H s ω = 0) :
    J t =ᵐ[S.P] fun _ => 0 := by
  have hle := ito_iso_diff_u S hJ (ito_zero (W := S.B)) htT
  have hz : ∀ ω, ∫⁻ r in Icc (0:ℝ) t, ‖H r.toNNReal ω - (fun _ _ => (0:ℝ)) r.toNNReal ω‖ₑ ^ 2
      = 0 := by
    intro ω
    rw [← setLIntegral_congr (Ico_ae_eq_Icc (a := (0:ℝ)) (b := (t:ℝ)))]
    rw [setLIntegral_congr_fun measurableSet_Ico (g := fun _ => (0:ℝ≥0∞)) fun r hr => ?_]
    · simp
    have : r.toNNReal < t := (Real.toNNReal_lt_iff_lt_coe hr.1).2 hr.2
    simp [h0 _ this ω]
  simp only [hz, lintegral_zero, nonpos_iff_eq_zero] at hle
  have hJm : Measurable (J t) := ((hJ.2.1 t).mono ((S.filt t).le t)).measurable
  have := (lintegral_eq_zero_iff ((hJm.sub measurable_const).enorm.pow_const 2)).1 hle
  filter_upwards [this] with ω hω
  simpa using hω

/-- `L²` convergence of Itô integrals from dominated almost-everywhere convergence of the
integrands (dominated convergence + Itô isometry). -/
lemma ito_L2_conv (S : Setting Ω) {t T : ℝ≥0} {H : ℕ → ℝ≥0 → Ω → ℝ} {H₀ G : ℝ≥0 → Ω → ℝ}
    {J : ℕ → ℝ≥0 → Ω → ℝ} {J₀ : ℝ≥0 → Ω → ℝ}
    (hJ : ∀ N, IsItoIntegral (S.filt t) S.P T S.B (H N) (J N))
    (hJ₀ : IsItoIntegral (S.filt t) S.P T S.B H₀ J₀)
    (hG : L2F (S.filt t) S.P T G)
    (hbd : ∀ N s ω, |H N s ω - H₀ s ω| ≤ |G s ω|)
    (hconv : ∀ ω, ∫⁻ r in Icc (0:ℝ) T, ‖G r.toNNReal ω‖ₑ ^ 2 < ⊤ →
      ∀ᵐ r ∂(volume.restrict (Icc (0:ℝ) T)),
        Tendsto (fun N => H N r.toNNReal ω) atTop (𝓝 (H₀ r.toNNReal ω))) :
    Tendsto (fun N => ∫⁻ ω, ‖J N T ω - J₀ T ω‖ₑ ^ 2 ∂S.P) atTop (𝓝 0) := by
  have := S.isProb
  set P := S.P
  set e : ℕ → ℝ≥0∞ := fun N => ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) T,
    ‖H N r.toNNReal ω - H₀ r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P with he
  have hle : ∀ N, ∫⁻ ω, ‖J N T ω - J₀ T ω‖ₑ ^ 2 ∂P ≤ e N := fun N =>
    ito_iso_diff_u S (hJ N) hJ₀ le_rfl
  have hpt : ∀ N ω r, ‖H N r ω - H₀ r ω‖ₑ ^ 2 ≤ ‖G r ω‖ₑ ^ 2 := by
    intro N ω r
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    exact pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal (hbd N r ω)) 2
  have hGm : Measurable (fun ω => ∫⁻ r in Icc (0:ℝ) T, ‖G r.toNNReal ω‖ₑ ^ 2) := by
    have hj : Measurable (fun p : ℝ × Ω => ‖G (min p.1.toNNReal T) p.2‖ₑ ^ 2) :=
      (prog_joint hG.1 T).measurable.enorm.pow_const 2
    have := hj.lintegral_prod_left' (μ := volume.restrict (Icc (0:ℝ) T))
    convert this using 1
    funext ω
    exact setLIntegral_congr_fun measurableSet_Icc fun r hr => by simp only [min_toNNReal hr.2]
  have hjN : ∀ N, Measurable (fun p : ℝ × Ω =>
      ‖H N (min p.1.toNNReal T) p.2 - H₀ (min p.1.toNNReal T) p.2‖ₑ ^ 2) := fun N =>
    ((prog_joint (hJ N).1.1 T).measurable.sub
      (prog_joint hJ₀.1.1 T).measurable).enorm.pow_const 2
  have hmeasN : ∀ N, Measurable (fun ω => ∫⁻ r in Icc (0:ℝ) T,
      ‖H N r.toNNReal ω - H₀ r.toNNReal ω‖ₑ ^ 2) := by
    intro N
    have := (hjN N).lintegral_prod_left' (μ := volume.restrict (Icc (0:ℝ) T))
    convert this using 1
    funext ω
    refine setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    simp only [min_toNNReal hr.2]
  have he0 : Tendsto e atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ∫⁻ ω, (0 : ℝ≥0∞) ∂P := by simp
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence _ hmeasN
      (fun N => Eventually.of_forall fun ω => lintegral_mono fun r => hpt N ω _) hG.2.ne ?_
    filter_upwards [ae_lt_top' hGm.aemeasurable hG.2.ne] with ω hω
    have h0' : (0 : ℝ≥0∞) = ∫⁻ r in Icc (0:ℝ) T, (0 : ℝ≥0∞) := by simp
    rw [h0']
    refine tendsto_lintegral_of_dominated_convergence' (fun r => ‖G r.toNNReal ω‖ₑ ^ 2) ?_
      (fun N => Eventually.of_forall fun r => hpt N ω _) hω.ne ?_
    · intro N
      have hm := Measurable.of_uncurry_right (f := fun (r : ℝ) (w : Ω) =>
        ‖H N (min r.toNNReal T) w - H₀ (min r.toNNReal T) w‖ₑ ^ 2) (hjN N) (y := ω)
      refine hm.aemeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
        (Eventually.of_forall fun r hr => ?_))
      simp only [min_toNNReal hr.2]
    · filter_upwards [hconv ω hω] with r hr
      have h1 : Tendsto (fun N => H N r.toNNReal ω - H₀ r.toNNReal ω) atTop (𝓝 0) := by
        simpa using hr.sub_const (H₀ r.toNNReal ω)
      have h2 := (ENNReal.continuous_pow 2).tendsto _ |>.comp (continuous_enorm.tendsto _ |>.comp h1)
      simpa [Function.comp_def] using h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he0 (fun _ => bot_le) hle

/-- `L²` convergence gives almost-everywhere convergence along a subsequence. -/
lemma subseq_of_L2 {P : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ N, AEMeasurable (f N) P) (hg : AEMeasurable g P)
    (h : Tendsto (fun N => ∫⁻ ω, ‖f N ω - g ω‖ₑ ^ 2 ∂P) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, Tendsto (fun k => f (ns k) ω) atTop (𝓝 (g ω)) := by
  refine TendstoInMeasure.exists_seq_tendsto_ae ?_
  refine tendstoInMeasure_of_ne_top fun ε hε hεt => ?_
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
  have hb : ∀ N, P {ω | ε ≤ edist (f N ω) (g ω)} ≤ (∫⁻ ω, ‖f N ω - g ω‖ₑ ^ 2 ∂P) / ε ^ 2 := by
    intro N
    refine le_trans (measure_mono fun ω hω => ?_)
      (meas_ge_le_lintegral_div (((hf N).sub hg).enorm.pow_const 2) hε2 (ENNReal.pow_ne_top hεt))
    simp only [mem_setOf_eq, edist_eq_enorm_sub] at hω ⊢
    exact pow_le_pow_left₀ bot_le hω 2
  have h' := ENNReal.Tendsto.div_const h (Or.inr hε2)
  rw [ENNReal.zero_div] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ => bot_le) hb

/-- The cumulative energy is left-continuous: if it exceeds `n` at `r > 0`, it already exceeds
`n` strictly before `r`. -/
lemma qq_left (G : ℝ≥0 → Ω → ℝ) (ω : Ω) {r : ℝ≥0} (hr : 0 < r) {n : ℝ≥0∞}
    (h : n < Cut.qq G r ω) : ∃ s < r, n < Cut.qq G s ω := by
  obtain ⟨u, hu, hu1, hu2⟩ := exists_seq_strictMono_tendsto' hr
  set f : ℝ → ℝ≥0∞ := fun x => ‖G x.toNNReal ω‖ₑ ^ 2 with hf
  have hsub : Ico (0:ℝ) r ⊆ ⋃ k, Icc (0:ℝ) (u k) := by
    intro x hx
    have hx' : x.toNNReal < r := (Real.toNNReal_lt_iff_lt_coe hx.1).2 hx.2
    obtain ⟨k, hk⟩ := (hu2.eventually (lt_mem_nhds hx')).exists
    refine mem_iUnion.2 ⟨k, hx.1, ?_⟩
    have := (Real.toNNReal_lt_iff_lt_coe hx.1).1 hk
    exact this.le
  have hq : Cut.qq G r ω ≤ ⨆ k, Cut.qq G (u k) ω := by
    calc Cut.qq G r ω = ∫⁻ x in Ico (0:ℝ) r, f x := by
          rw [Cut.qq]; exact (setLIntegral_congr Ico_ae_eq_Icc).symm
      _ ≤ ∫⁻ x in ⋃ k, Icc (0:ℝ) (u k), f x := lintegral_mono_set hsub
      _ = ⨆ k, ∫⁻ x in Icc (0:ℝ) (u k), f x := by
          rw [← withDensity_apply _ (MeasurableSet.iUnion fun k => measurableSet_Icc),
            Monotone.measure_iUnion (fun k k' h => Icc_subset_Icc le_rfl
              (by exact_mod_cast hu.monotone h))]
          exact iSup_congr fun k => withDensity_apply _ measurableSet_Icc
      _ = ⨆ k, Cut.qq G (u k) ω := rfl
  obtain ⟨k, hk⟩ := lt_iSup_iff.1 (lt_of_lt_of_le h hq)
  exact ⟨u k, (hu1 k).2, hk⟩

end Conv
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace StopG

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

open Grid

lemma ge_meas (S : Setting Ω) {t : ℝ≥0} {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω ≤ s}) (u : ℝ≥0) :
    MeasurableSet[S.filt t u] {ω | u ≤ τ ω} := by
  have h' : IsStoppingTime (S.filt t) (fun ω => ((τ ω : ℝ≥0) : WithTop ℝ≥0)) := fun i => by
    simpa only [WithTop.coe_le_coe] using hτ i
  simpa only [WithTop.coe_le_coe] using h'.measurableSet_ge u

/-- The indicator-type "energy" whose level-`0` crossing time is `τ`. -/
noncomputable def qτ (τ : Ω → ℝ≥0) : ℝ≥0 → Ω → ℝ≥0∞ := fun s ω => if τ ω < s then ⊤ else 0

lemma qτ_mono (τ : Ω → ℝ≥0) (ω : Ω) : Monotone (qτ τ · ω) := by
  intro s s' h
  simp only [qτ]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans_le h) h2
  · exact bot_le
  · exact le_rfl

lemma qτ_le_zero (τ : Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) : qτ τ s ω ≤ 0 ↔ s ≤ τ ω := by
  simp only [qτ]
  split_ifs with h
  · constructor
    · intro h'; exact absurd (top_le_iff.1 h') ENNReal.zero_ne_top
    · intro h'; exact absurd h (not_lt.2 h')
  · simp only [le_refl, true_iff]; exact not_lt.1 h

lemma cnt_iff {t T : ℝ≥0} (htT : t ≤ T) {N : ℕ} (τ : Ω → ℝ≥0) (ω : Ω) (j : ℕ) :
    j < cnt (qτ τ) 0 t T N ω ↔ j < N ∧ gp t T N j ≤ τ ω := by
  rw [cnt_spec (qτ_mono τ) htT ω j, qτ_le_zero]

lemma tau_ge {t T : ℝ≥0} (htT : t ≤ T) {N : ℕ} (hN : N ≠ 0) (τ : Ω → ℝ≥0) (ω : Ω)
    (hτT : τ ω ≤ T) : τ ω ≤ tau (qτ τ) 0 t T N ω := by
  set K := cnt (qτ τ) 0 t T N ω with hK
  have hKle : K ≤ N := cnt_le ω
  rcases lt_or_eq_of_le hKle with h | h
  · have := mt (cnt_iff htT (N := N) τ ω K).2
    simp only [← hK, lt_irrefl, not_false_eq_true, true_implies, not_and, not_le] at this
    exact (this h).le
  · simp only [tau, ← hK, h, gp_last hN htT]; exact hτT

lemma tau_le_add {t T : ℝ≥0} (htT : t ≤ T) {N : ℕ} (hN : N ≠ 0) (τ : Ω → ℝ≥0) (ω : Ω)
    (hτt : t ≤ τ ω) :
    (tau (qτ τ) 0 t T N ω : ℝ) ≤ τ ω + ((T : ℝ) - t) / N := by
  set K := cnt (qτ τ) 0 t T N ω with hK
  have hK0 : 0 < K := by
    rw [hK, cnt_iff htT τ ω 0]
    exact ⟨Nat.pos_of_ne_zero hN, by rw [gp_zero]; exact hτt⟩
  have hprev := ((cnt_iff htT (N := N) τ ω (K - 1)).1 (by omega)).2
  have hs := gp_succ (N := N) htT (K - 1)
  rw [show K - 1 + 1 = K by omega] at hs
  simp only [tau, ← hK]
  rw [hs]
  have : (gp t T N (K - 1) : ℝ) ≤ τ ω := by exact_mod_cast hprev
  linarith

lemma tau_tendsto {t T : ℝ≥0} (htT : t ≤ T) (τ : Ω → ℝ≥0) (ω : Ω) (hτt : t ≤ τ ω)
    (hτT : τ ω ≤ T) :
    Tendsto (fun m : ℕ => tau (qτ τ) 0 t T (m + 1) ω) atTop (𝓝 (τ ω)) := by
  rw [← NNReal.tendsto_coe]
  have hup : Tendsto (fun m : ℕ => (τ ω : ℝ) + ((T : ℝ) - t) / ((m + 1 : ℕ) : ℝ)) atTop
      (𝓝 (τ ω)) := by
    have h0 : Tendsto (fun m : ℕ => ((T : ℝ) - t) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
      have h2 := this.const_mul ((T : ℝ) - t)
      rw [mul_zero] at h2
      refine h2.congr fun m => ?_
      push_cast; ring
    simpa using tendsto_const_nhds.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun m => ?_)
    (fun m => tau_le_add htT (Nat.succ_ne_zero m) τ ω hτt)
  exact_mod_cast tau_ge htT (Nat.succ_ne_zero m) τ ω hτT

/-- **Stopped Itô integrals.** Let `I = ∫ G dB` (for `𝔽^t`) have almost surely continuous paths on
`[t, T]`, and let `τ` be an `𝔽^t`-stopping time with values in `[t, T]`. If `J` is the Itô integral of
`G 1_{(t, τ]}`, then `J_T = I_τ − I_t` almost surely. -/
theorem ito_stopped_gen (S : Setting Ω) {t T : ℝ≥0} (htT : t < T) {G I J : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegral (S.filt t) S.P T S.B G I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t T))
    {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω ≤ s})
    (hτt : ∀ ω, t ≤ τ ω) (hτT : ∀ ω, τ ω ≤ T)
    (hJ : IsItoIntegral (S.filt t) S.P T S.B (fun s ω => if t < s ∧ s ≤ τ ω then G s ω else 0) J) :
    J T =ᵐ[S.P] fun ω => I (τ ω) ω - I t ω := by
  have hPprob := S.isProb
  set q := qτ τ with hqdef
  set κ : ℕ → Ω → ℕ := fun m => cnt q 0 t T (m + 1) with hκ
  have hstrict : ∀ m : ℕ, StrictMono (gp t T (m + 1)) := fun m =>
    gp_strictMono htT (Nat.succ_ne_zero m)
  have hlast : ∀ m : ℕ, gp t T (m + 1) (m + 1) = T := fun m => gp_last (Nat.succ_ne_zero m) htT.le
  have hκm : ∀ m j, MeasurableSet[S.filt t (gp t T (m + 1) j)] {ω | j < κ m ω} := by
    intro m j
    by_cases hj : j < m + 1
    · have : {ω | j < κ m ω} = {ω | gp t T (m + 1) j ≤ τ ω} := by
        ext ω
        show j < cnt (qτ τ) 0 t T (m + 1) ω ↔ _
        rw [cnt_iff htT.le τ ω j]; simp [hj]
      rw [this]; exact ge_meas S hτ _
    · have : {ω | j < κ m ω} = ∅ := by
        ext ω
        show j < cnt (qτ τ) 0 t T (m + 1) ω ↔ _
        rw [cnt_iff htT.le τ ω j]; simp [hj]
      rw [this]; exact @MeasurableSet.empty Ω (S.filt t (gp t T (m + 1) j))
  choose Jm hJm using fun m : ℕ => GridIto.stopped_exists S (gp t T (m + 1)) (m + 1) (hstrict m)
    gp_zero (hlast m) (κ m) (fun ω => cnt_le ω) (hκm m) hI.1
  have hJmT : ∀ m, Jm m T =ᵐ[S.P] fun ω => I (gp t T (m + 1) (κ m ω)) ω - I t ω := fun m =>
    GridIto.ito_stopped S (gp t T (m + 1)) (m + 1) (hstrict m) gp_zero (hlast m) (κ m)
      (fun ω => cnt_le ω) (hκm m) hI (hJm m)
  -- `L²` convergence of the stopped integrals
  have hconvL2 := Conv.ito_L2_conv S
    (H := fun m s ω => if t < s ∧ s ≤ gp t T (m + 1) (κ m ω) then G s ω else 0)
    (H₀ := fun s ω => if t < s ∧ s ≤ τ ω then G s ω else 0) (G := G) hJm hJ hI.1
    (fun m s ω => by
      split_ifs <;> simp)
    (fun ω _ => Eventually.of_forall fun r => by
      set r' := r.toNNReal
      by_cases h1 : t < r'
      · by_cases h2 : r' ≤ T
        · have hlc : (0 : ℝ≥0∞) < q r' ω → ∃ s < r', (0 : ℝ≥0∞) < q s ω := by
            intro hq
            have hlt : τ ω < r' := by
              by_contra h; rw [not_lt] at h
              have := (qτ_le_zero τ r' ω).2 h
              exact absurd this (not_le.2 hq)
            obtain ⟨s, hs1, hs2⟩ := exists_between hlt
            refine ⟨s, hs2, ?_⟩
            simp only [hqdef, qτ, if_pos hs1]; exact ENNReal.zero_lt_top
          have hev := tau_conv (qτ_mono τ) htT ω h1 h2 hlc
          have hev' := (tendsto_add_atTop_nat 1).eventually hev
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev'] with m hm
          have hm' : r' ≤ gp t T (m + 1) (κ m ω) ↔ r' ≤ τ ω := by
            rw [qτ_le_zero] at hm; exact hm
          simp only [h1, true_and, hm']
        · have hτr : ¬ r' ≤ τ ω := fun h => h2 (h.trans (hτT ω))
          refine tendsto_const_nhds.congr' (Eventually.of_forall fun m => ?_)
          have : ¬ r' ≤ gp t T (m + 1) (κ m ω) := fun h => h2 (h.trans (gp_le htT.le (cnt_le ω)))
          simp only [h1, true_and, hτr, this, if_false]
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun m => ?_)
        simp only [h1, false_and, if_false])
  -- a subsequence converges almost surely
  have hmeasm : ∀ m, AEMeasurable (Jm m T) S.P := fun m =>
    (((hJm m).2.1 T).mono ((S.filt t).le T)).measurable.aemeasurable
  have hmeas : AEMeasurable (J T) S.P := ((hJ.2.1 T).mono ((S.filt t).le T)).measurable.aemeasurable
  obtain ⟨ns, hns, hsub⟩ := Conv.subseq_of_L2 hmeasm hmeas hconvL2
  filter_upwards [hsub, hIc, ae_all_iff.2 hJmT] with ω h1 h2 h3
  have hτlim := tau_tendsto htT.le τ ω (hτt ω) (hτT ω)
  have hIlim : Tendsto (fun m : ℕ => I (gp t T (m + 1) (κ m ω)) ω - I t ω) atTop
      (𝓝 (I (τ ω) ω - I t ω)) := by
    refine Tendsto.sub_const ?_ _
    have hw : Tendsto (fun m : ℕ => gp t T (m + 1) (κ m ω)) atTop (𝓝[Icc t T] (τ ω)) :=
      tendsto_nhdsWithin_iff.2 ⟨hτlim, Eventually.of_forall fun m =>
        ⟨le_gp _, gp_le htT.le (cnt_le ω)⟩⟩
    exact (h2 (τ ω) ⟨hτt ω, hτT ω⟩).tendsto.comp hw
  have h4 : Tendsto (fun k => Jm (ns k) T ω) atTop (𝓝 (I (τ ω) ω - I t ω)) := by
    refine (hIlim.comp hns.tendsto_atTop).congr fun k => ?_
    simp only [Function.comp_apply]; exact (h3 (ns k)).symm
  exact tendsto_nhds_unique h1 h4

end StopG
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace K2a

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The cut `1_A 1_{(a,b]} G`. -/
lemma cut_prog {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    {A : Set Ω} {a b : ℝ≥0} (hA : MeasurableSet[𝓕 a] A) :
    IsStronglyProgressive 𝓕 (fun s ω => if a < s ∧ s ≤ b then A.indicator (G s) ω else 0) := by
  classical
  intro i
  let _ : MeasurableSpace Ω := 𝓕 i
  by_cases hai : a ≤ i
  · have hS : MeasurableSet {q : Iic i × Ω | (a < (q.1 : ℝ≥0) ∧ (q.1 : ℝ≥0) ≤ b) ∧ q.2 ∈ A} :=
      (((measurableSet_lt measurable_const measurable_subtype_coe).inter
        (measurableSet_le measurable_subtype_coe measurable_const)).preimage measurable_fst).inter
        (measurable_snd ((𝓕.mono hai) _ hA))
    have heq : (fun q : Iic i × Ω => if a < (q.1 : ℝ≥0) ∧ (q.1 : ℝ≥0) ≤ b then
        A.indicator (G q.1) q.2 else 0) = fun q =>
        if (a < (q.1 : ℝ≥0) ∧ (q.1 : ℝ≥0) ≤ b) ∧ q.2 ∈ A then G q.1 q.2 else 0 := by
      funext q
      by_cases h1 : a < (q.1 : ℝ≥0) ∧ (q.1 : ℝ≥0) ≤ b
      · by_cases h2 : q.2 ∈ A
        · simp [h1, h2]
        · simp [h1, h2]
      · simp [h1]
    rw [heq]
    exact StronglyMeasurable.ite hS (hG i) stronglyMeasurable_const
  · have heq : (fun q : Iic i × Ω => if a < (q.1 : ℝ≥0) ∧ (q.1 : ℝ≥0) ≤ b then
        A.indicator (G q.1) q.2 else 0) = fun _ => 0 := by
      funext q
      rw [if_neg]
      rintro ⟨h1, -⟩
      exact hai (le_of_lt (lt_of_lt_of_le h1 q.1.2))
    rw [heq]; exact stronglyMeasurable_const

lemma cut_abs (G : ℝ≥0 → Ω → ℝ) (A : Set Ω) (a b s : ℝ≥0) (ω : Ω) :
    |(if a < s ∧ s ≤ b then A.indicator (G s) ω else 0)| ≤ |G s ω| := by
  split_ifs
  · by_cases h : ω ∈ A
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]
  · simp

lemma cut_L2F {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {G : ℝ≥0 → Ω → ℝ}
    (hG : L2F 𝓕 P T G) {A : Set Ω} {a b : ℝ≥0} (hA : MeasurableSet[𝓕 a] A) :
    L2F 𝓕 P T (fun s ω => if a < s ∧ s ≤ b then A.indicator (G s) ω else 0) := by
  refine ⟨cut_prog hG.1 hA, lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun r => ?_) hG.2⟩
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
  exact pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal (cut_abs G A a b _ ω)) 2

/-- Conditional unit mean of a BMO stochastic exponential: for `A ∈ 𝓕ᵗₛ`,
`E[1_A exp(∫ₛᵀ β dB - ½ ∫ₛᵀ β²)] = P(A)`. -/
theorem cond_unit_mean (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T) (β I : ℝ≥0 → Ω → ℝ) (K : ℝ)
    (hβ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I)
    (s : ℝ≥0) (hts : t ≤ s) (hsT : s ≤ T) (A : Set Ω) (hA : MeasurableSet[S.filt t s] A) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp
      (I T ω - I s ω - (1 / 2) * ∫ r in Icc (s : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂S.P = S.P A := by
  have := S.isProb
  set P := S.P with hPdef
  set G := startAt t β with hGdef
  have hG : L2F (S.filt t) P T G := hI.1
  set G' : ℝ≥0 → Ω → ℝ := fun r ω => if s < r ∧ r ≤ T then A.indicator (G r) ω else 0
    with hG'def
  have hG'L : L2F (S.filt t) P T G' := cut_L2F hG hA
  have h0' : ∀ r : ℝ≥0, r < t → ∀ ω, G' r ω = 0 := by
    intro r hr ω
    simp only [hG'def]
    rw [if_neg]
    rintro ⟨h1, -⟩
    exact absurd (lt_of_lt_of_le h1 (le_of_lt (lt_of_lt_of_le hr hts))) (lt_irrefl _)
  obtain ⟨J', hJ'⟩ := DynPrincipalAgent.HJB.ito_exists_filt S t T G' hG'L h0'
  have hstart : startAt t G' = G' := by
    funext r ω; simp only [startAt]; split_ifs with h
    · rfl
    · exact (h0' r (not_le.1 h) ω).symm
  have hpull := DynPrincipalAgent.HJB.ito_indicator_pullout S hsT le_rfl hA hI hJ'
  have hJ't := Conv.ito_eq_zero_at S ht hJ' h0'
  have hbmo' : ∀ u : ℝ≥0, t ≤ u → u ≤ T → ∀ A' : Set Ω, MeasurableSet[S.filt t u] A' →
      ∫⁻ ω in A', ∫⁻ r in Icc (u : ℝ) T, ‖G' r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P
        ≤ ENNReal.ofReal K * P A' := by
    intro u h1 h2 A' hA'
    refine le_trans (lintegral_mono fun ω => lintegral_mono fun r => ?_) (hβ u h1 h2 A' hA')
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    refine pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal ?_) 2
    refine (cut_abs G A s T _ ω).trans ?_
    simp only [hGdef, startAt]; split_ifs <;> simp
  have hK1 := DynPrincipalAgent.HJB.exp_bmo_unit_mean S t T ht G' J' K hbmo'
    (by rw [hstart]; exact hJ')
  -- the energy of the cut
  have hE : ∀ ω, ∫ r in Icc (t : ℝ) T, (G' r.toNNReal ω) ^ 2 =
      A.indicator (fun ω => ∫ r in Icc (s : ℝ) T, (β r.toNNReal ω) ^ 2) ω := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      have h1 : ∫ r in Icc (t : ℝ) T, (G' r.toNNReal ω) ^ 2 =
          ∫ r in Icc (t : ℝ) T, (Ioc (s : ℝ) T).indicator (fun r => (β r.toNNReal ω) ^ 2) r := by
        refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
        have hr0 : (0 : ℝ) ≤ r := le_trans t.2 hr.1
        have htr : t ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le hr0).2 hr.1
        have hrT : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hr.2
        simp only [hG'def, hGdef, startAt, htr, if_true, indicator_of_mem hω]
        by_cases hsr : (s : ℝ) < r
        · have hsr' : s < r.toNNReal := Real.lt_toNNReal_iff_coe_lt.2 hsr
          rw [if_pos ⟨hsr', hrT⟩, indicator_of_mem (show r ∈ Ioc (s : ℝ) T from ⟨hsr, hr.2⟩)]
        · have hsr' : ¬ s < r.toNNReal := fun h => hsr (Real.lt_toNNReal_iff_coe_lt.1 h)
          rw [if_neg (fun h => hsr' h.1), indicator_of_notMem (fun h => hsr h.1)]
          simp
      rw [h1, setIntegral_indicator measurableSet_Ioc,
        show Icc (t : ℝ) T ∩ Ioc (s : ℝ) T = Ioc (s : ℝ) T from
          inter_eq_right.2 (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by exact_mod_cast hts) le_rfl)),
        integral_Icc_eq_integral_Ioc]
    · rw [indicator_of_notMem hω]
      have : ∀ r : ℝ, (G' r.toNNReal ω) ^ 2 = 0 := fun r => by
        simp only [hG'def, indicator_of_notMem hω]; split_ifs <;> simp
      simp [this]
  have hae : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp
      (J' T ω - J' t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (G' r.toNNReal ω) ^ 2)) =
      A.indicator (fun ω => ENNReal.ofReal (Real.exp
        (I T ω - I s ω - (1 / 2) * ∫ r in Icc (s : ℝ) T, (β r.toNNReal ω) ^ 2))) ω +
      Aᶜ.indicator (fun _ => 1) ω := by
    filter_upwards [hpull, hJ't] with ω h1 h2
    rw [h1, h2, hE ω]
    by_cases hω : ω ∈ A
    · simp [indicator_of_mem hω, hω]
    · simp [indicator_of_notMem hω, hω]
  have hAm : MeasurableSet A := (S.filt t).le s _ hA
  rw [lintegral_congr_ae hae, lintegral_add_right _ (measurable_const.indicator hAm.compl),
    lintegral_indicator hAm, lintegral_indicator hAm.compl] at hK1
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    one_mul] at hK1
  have hsum : P A + P Aᶜ = 1 := prob_add_prob_compl hAm
  have hne : P Aᶜ ≠ ⊤ := measure_ne_top _ _
  rw [← hsum] at hK1
  exact (ENNReal.add_left_inj hne).1 hK1

end K2a
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
namespace Q42g

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- **A stochastic integral does not move where the integrand vanishes.** If `I = ∫ G dB` (for the
filtration `𝔽^t`) and `G_s = 0` for `a < s < b`, then `I_b = I_a` almost surely. -/
theorem ito_flat (S : Setting Ω) {t T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T)
    {G I : ℝ≥0 → Ω → ℝ} (hI : IsItoIntegral (S.filt t) S.P T S.B G I)
    (hG : ∀ s ω, a < s → s < b → G s ω = 0) :
    I b =ᵐ[S.P] I a := by
  have hPprob := S.isProb
  set H' : ℝ≥0 → Ω → ℝ := fun s ω => if a < s ∧ s ≤ b then (univ : Set Ω).indicator (G s) ω else 0
    with hH'
  have hL2 : L2F (S.filt t) S.P T H' := K2a.cut_L2F hI.1 MeasurableSet.univ
  have h0 : IsItoIntegral (S.filt t) S.P T S.B (fun _ _ => 0) (fun _ _ => 0) := ito_zero
  have hnull : ((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).prod S.P
      ({(b : ℝ)} ×ˢ (univ : Set Ω)) = 0 := by
    rw [Measure.prod_prod]
    have : (volume.restrict (Icc 0 (T : ℝ))) {(b : ℝ)} = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans Real.volume_singleton.le) bot_le
    rw [this, zero_mul]
  have hae : ∀ᵐ q : ℝ × Ω ∂((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).prod S.P,
      (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) q.1.toNNReal q.2 = H' q.1.toNNReal q.2 := by
    refine (measure_eq_zero_iff_ae_notMem.1 hnull).mono fun q hq => ?_
    simp only [mem_prod, mem_singleton_iff, mem_univ, and_true] at hq
    simp only [hH', indicator_univ]
    split_ifs with h
    · rcases h.2.lt_or_eq with hlt | heq
      · exact (hG _ q.2 h.1 hlt).symm
      · exfalso
        have hbpos : (0 : ℝ≥0) < b := lt_of_le_of_lt (zero_le (a := a)) (heq ▸ h.1)
        have hq0 : 0 < q.1 := by
          by_contra hneg
          rw [not_lt] at hneg
          rw [Real.toNNReal_of_nonpos hneg] at heq
          exact (ne_of_gt hbpos) heq.symm
        apply hq
        rw [← heq, Real.coe_toNNReal _ hq0.le]
    · rfl
  have hJ' : IsItoIntegral (S.filt t) S.P T S.B H' (fun _ _ => 0) := ito_congr_integrand h0 hL2 hae
  have hp := ito_indicator_pullout S hab hbT MeasurableSet.univ hI hJ'
  filter_upwards [hp] with ω hω
  simp only [indicator_univ] at hω
  linarith

end Q42g
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace StopH

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma min_meas {𝓕 : Filtration ℝ≥0 mΩ} {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[𝓕 s] {ω | τ ω ≤ s}) (i : ℝ≥0) :
    Measurable[𝓕 i] (fun ω => min (τ ω) i) := by
  let _ : MeasurableSpace Ω := 𝓕 i
  apply measurable_of_Iic
  intro a
  by_cases hia : i ≤ a
  · have : (fun ω => min (τ ω) i) ⁻¹' Iic a = univ := by
      ext ω; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact (min_le_right _ _).trans hia
    rw [this]; exact MeasurableSet.univ
  · have : (fun ω => min (τ ω) i) ⁻¹' Iic a = {ω | τ ω ≤ a} := by
      ext ω; simp only [mem_preimage, mem_Iic, mem_setOf_eq, min_le_iff, hia, or_false]
    rw [this]; exact 𝓕.mono (not_le.1 hia).le _ (hτ a)

lemma min_stop {𝓕 : Filtration ℝ≥0 mΩ} {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[𝓕 s] {ω | τ ω ≤ s}) (c : ℝ≥0) :
    ∀ s, MeasurableSet[𝓕 s] {ω | min (τ ω) c ≤ s} := by
  intro s
  by_cases hcs : c ≤ s
  · have : {ω | min (τ ω) c ≤ s} = univ := by
      ext ω; simp only [mem_setOf_eq, mem_univ, iff_true]; exact (min_le_right _ _).trans hcs
    rw [this]; exact @MeasurableSet.univ Ω (𝓕 s)
  · have : {ω | min (τ ω) c ≤ s} = {ω | τ ω ≤ s} := by
      ext ω; simp only [mem_setOf_eq, min_le_iff, hcs, or_false]
    rw [this]; exact hτ s

/-- The integrand `G 1_{(t, τ]}` is progressive when `τ` is a stopping time. -/
lemma stop_prog {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (t : ℝ≥0) {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[𝓕 s] {ω | τ ω ≤ s}) :
    IsStronglyProgressive 𝓕 (fun s ω => if t < s ∧ s ≤ τ ω then G s ω else 0) := by
  intro i
  have hm0 := min_meas hτ i
  let _ : MeasurableSpace Ω := 𝓕 i
  have hS : MeasurableSet {q : Iic i × Ω | t < (q.1 : ℝ≥0) ∧ (q.1 : ℝ≥0) ≤ τ q.2} := by
    have : {q : Iic i × Ω | t < (q.1 : ℝ≥0) ∧ (q.1 : ℝ≥0) ≤ τ q.2} =
        {q : Iic i × Ω | t < (q.1 : ℝ≥0)} ∩ {q : Iic i × Ω | (q.1 : ℝ≥0) ≤ min (τ q.2) i} := by
      ext q
      simp only [mem_setOf_eq, mem_inter_iff, le_min_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2, q.1.2⟩
      · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
    rw [this]
    have hm : Measurable (fun ω => min (τ ω) i) := hm0
    exact (measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_fst)).inter
      (measurableSet_le (measurable_subtype_coe.comp measurable_fst) (hm.comp measurable_snd))
  exact StronglyMeasurable.ite hS (hG i) stronglyMeasurable_const

lemma stop_L2F {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {G : ℝ≥0 → Ω → ℝ}
    (hG : L2F 𝓕 P T G) (t : ℝ≥0) {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[𝓕 s] {ω | τ ω ≤ s}) :
    L2F 𝓕 P T (fun s ω => if t < s ∧ s ≤ τ ω then G s ω else 0) := by
  refine ⟨stop_prog hG.1 t hτ, lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun r => ?_)
    hG.2⟩
  show ‖(if t < r.toNNReal ∧ r.toNNReal ≤ τ ω then G r.toNNReal ω else 0)‖ₑ ^ 2 ≤ _
  split_ifs
  · exact le_rfl
  · simp

/-- **Existence of stopped Itô integrals.** -/
theorem stop_exists (S : Setting Ω) {t T : ℝ≥0} {G : ℝ≥0 → Ω → ℝ}
    (hG : L2F (S.filt t) S.P T G) {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω ≤ s}) :
    ∃ J, IsItoIntegral (S.filt t) S.P T S.B
      (fun s ω => if t < s ∧ s ≤ τ ω then G s ω else 0) J :=
  ito_exists_filt S t T _ (stop_L2F hG t hτ) (fun s hs ω => by
    rw [if_neg]; exact fun h => absurd h.1 (not_lt.2 hs.le))

/-- **The stopped integral as a process.** With `I = ∫ G dB` a.s. continuous on `[t, T]`, `τ` a stopping
time in `[t, T]`, and `J = ∫ G 1_{(t, τ]} dB`, for every `s ∈ [0, T]`,
`J_s = I_{τ ∧ (s ∨ t)} − I_t` almost surely. -/
theorem stop_process (S : Setting Ω) {t T : ℝ≥0} (htT : t < T) {G I J : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegral (S.filt t) S.P T S.B G I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t T))
    {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω ≤ s})
    (hτt : ∀ ω, t ≤ τ ω) (hτT : ∀ ω, τ ω ≤ T)
    (hJ : IsItoIntegral (S.filt t) S.P T S.B (fun s ω => if t < s ∧ s ≤ τ ω then G s ω else 0) J) :
    ∀ s ≤ T, J s =ᵐ[S.P] fun ω => I (min (τ ω) (max s t)) ω - I t ω := by
  intro s hsT
  have hJ0 := ito_zero_at_zero hJ
  by_cases hst : t ≤ s
  · set H : ℝ≥0 → Ω → ℝ := fun r ω => if t < r ∧ r ≤ τ ω then G r ω else 0 with hH
    obtain ⟨J', hJ'⟩ := ito_exists_filt S t T
      (fun r ω => if 0 < r ∧ r ≤ s then (univ : Set Ω).indicator (H r) ω else 0)
      (K2a.cut_L2F hJ.1 MeasurableSet.univ) (fun r hr ω => by
        have : ¬ (t < r ∧ r ≤ τ ω) := fun h => absurd h.1 (not_lt.2 hr.le)
        simp only [hH, indicator_univ, if_neg this, ite_self])
    have hp := ito_indicator_pullout S (zero_le (a := s)) hsT MeasurableSet.univ hJ hJ'
    have heq : (fun r ω => if 0 < r ∧ r ≤ s then (univ : Set Ω).indicator (H r) ω else 0) =
        fun r ω => if t < r ∧ r ≤ min (τ ω) s then G r ω else 0 := by
      funext r ω
      simp only [hH, indicator_univ, le_min_iff]
      by_cases h1 : t < r ∧ r ≤ τ ω ∧ r ≤ s
      · obtain ⟨a, b, c⟩ := h1
        rw [if_pos ⟨lt_of_le_of_lt (zero_le (a := t)) a, c⟩, if_pos ⟨a, b⟩, if_pos ⟨a, b, c⟩]
      · rw [if_neg h1]
        by_cases h2 : 0 < r ∧ r ≤ s
        · rw [if_pos h2, if_neg (fun h3 => h1 ⟨h3.1, h3.2, h2.2⟩)]
        · rw [if_neg h2]
    rw [heq] at hJ'
    have hst' := StopG.ito_stopped_gen S htT hI hIc (τ := fun ω => min (τ ω) s) (min_stop hτ s)
      (fun ω => le_min (hτt ω) hst) (fun ω => (min_le_right _ _).trans hsT) hJ'
    filter_upwards [hp, hst', hJ0] with ω h1 h2 h3
    simp only [indicator_univ, Pi.zero_apply] at h1 h3
    rw [max_eq_left hst]
    linarith
  · have hst' : s < t := not_le.1 hst
    have hflat := Q42g.ito_flat S (zero_le (a := s)) hsT hJ (fun r ω _ hr => by
      rw [if_neg]; exact fun h => absurd h.1 (not_lt.2 (hr.le.trans hst'.le)))
    filter_upwards [hflat, hJ0] with ω h1 h2
    simp only [Pi.zero_apply] at h2
    rw [max_eq_right hst'.le, min_eq_right (hτt ω), sub_self, h1, h2]

end StopH
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
namespace Q23

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- `B^t_k` is `𝓕^t_i`-measurable for `k ≤ i`. -/
lemma shiftB_meas (S : Setting Ω) (t : ℝ≥0) {k i : ℝ≥0} (hki : k ≤ i) :
    Measurable[S.filt t i] (S.shiftB t k) := by
  have h := (Filtration.stronglyAdapted_natural
    (u := S.shiftB t) (fun _ => ((S.meas _).sub (S.meas _)).stronglyMeasurable) k)
  exact (h.mono ((S.filt t).mono hki)).measurable

/-- **Nested shifted filtrations.** For `t ≤ t'`, `𝓕^{t'}_s ⊆ 𝓕^t_s` for every `s`. -/
theorem filt_anti (S : Setting Ω) {t t' : ℝ≥0} (htt' : t ≤ t') (s : ℝ≥0) :
    S.filt t' s ≤ S.filt t s := by
  show (⨆ j ≤ s, MeasurableSpace.comap (S.shiftB t' j) _) ≤ S.filt t s
  refine iSup₂_le fun j hj => ?_
  refine Measurable.comap_le ?_
  by_cases hts : t' ≤ s
  · have heq : S.shiftB t' j = fun ω => S.shiftB t (max j t') ω - S.shiftB t t' ω := by
      funext ω
      simp only [Setting.shiftB, max_eq_left (le_max_of_le_right htt' : t ≤ max j t'),
        max_eq_left htt']
      ring
    rw [heq]
    exact (shiftB_meas S t (max_le hj hts)).sub (shiftB_meas S t hts)
  · have heq : S.shiftB t' j = fun _ => 0 := by
      funext ω
      simp only [Setting.shiftB]
      rw [max_eq_right (le_trans hj (le_of_lt (not_le.1 hts)))]
      ring
    rw [heq]; exact measurable_const

/-- **Itô integrals and larger filtrations.** If `J` is the Itô integral of `H` for a filtration `𝓕`,
it is also the Itô integral of `H` for every larger filtration `𝓖 ≥ 𝓕`. -/
theorem ito_mono {𝓕 𝓖 : Filtration ℝ≥0 mΩ} (h𝓕𝓖 : ∀ s, 𝓕 s ≤ 𝓖 s) {P : Measure Ω}
    {T : ℝ≥0} {W H J : ℝ≥0 → Ω → ℝ} (hJ : IsItoIntegral 𝓕 P T W H J) :
    IsItoIntegral 𝓖 P T W H J := by
  obtain ⟨⟨hprog, hsq⟩, hadapt, Hs, hconv, hconvJ⟩ := hJ
  refine ⟨⟨fun i => (hprog i).mono ?_, hsq⟩, fun i => (hadapt i).mono (h𝓕𝓖 i), ?_⟩
  · exact sup_le_sup le_rfl (MeasurableSpace.comap_mono (h𝓕𝓖 i))
  · let Gs : ℕ → SimpleIntegrand 𝓖 P T := fun m =>
      { r := (Hs m).r, t := (Hs m).t, mono := (Hs m).mono, start := (Hs m).start,
        finish := (Hs m).finish, ξ := (Hs m).ξ,
        meas := fun i => ((Hs m).meas i).mono (h𝓕𝓖 _), sq := (Hs m).sq }
    exact ⟨Gs, hconv, hconvJ⟩

end Q23
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q42h

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- **Itô integrals are determined up to versions.** An adapted version of an Itô integral is again
an Itô integral of the same integrand. -/
theorem ito_version {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {W H J J' : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral 𝓕 P T W H J) (hJ' : StronglyAdapted 𝓕 J')
    (hver : ∀ s ≤ T, J' s =ᵐ[P] J s) : IsItoIntegral 𝓕 P T W H J' := by
  obtain ⟨hL2, -, Hs, hconv, hconvJ⟩ := hJ
  refine ⟨hL2, hJ', Hs, hconv, fun s hs => ?_⟩
  refine (hconvJ s hs).congr fun m => ?_
  refine lintegral_congr_ae ?_
  filter_upwards [hver s hs] with ω hω
  rw [hω]

/-- **Concatenated sensitivity, stochastic integral** (proof of Proposition 4.2 (ii), Step 1). Let
`t ≤ t₁ ≤ T` and let `J₁` be a continuous version of `∫ Z dB` on `[t₁, T]` for `𝔽^{t₁}`. The
concatenated sensitivity `Z^δ = 0` on `[t, t₁)`, `Z` on `[t₁, T]` has the continuous version
`J_s = J₁_{s ∨ t₁} − J₁_{t₁}` of `∫ Z^δ dB` on `[t, T]` for `𝔽^t`. -/
theorem concat_stochInt {Θ : Type} (M : Model Θ) (S : Setting Ω) {t t₁ : ℝ≥0} (htt₁ : t ≤ t₁)
    (ht₁T : t₁ ≤ M.T) {Z J₁ : ℝ≥0 → Ω → ℝ} (hJ₁ : M.IsStochInt S t₁ Z J₁) :
    M.IsStochInt S t (fun r ω => if r < t₁ then 0 else Z r ω)
      (fun s ω => J₁ (max s t₁) ω - J₁ t₁ ω) := by
  obtain ⟨hI₁, hcont⟩ := hJ₁
  have hst : startAt t (fun r ω => if r < t₁ then 0 else Z r ω) = startAt t₁ Z := by
    funext r ω
    simp only [startAt]
    by_cases h : t₁ ≤ r
    · rw [if_pos (htt₁.trans h), if_neg (not_lt.2 h), if_pos h]
    · rw [if_neg h, if_pos (lt_of_not_ge h)]
      split_ifs <;> rfl
  -- `J₁` does not move on `[0, t₁]`
  have hflat : ∀ s ≤ t₁, J₁ s =ᵐ[S.P] 0 := by
    intro s hs
    have h1 := Q42g.ito_flat S (zero_le (a := s)) (hs.trans ht₁T) hI₁
      (fun r ω _ hr => by
        simp only [startAt]
        rw [if_neg (not_le.2 (lt_of_lt_of_le hr hs))])
    filter_upwards [h1, ito_zero_at_zero hI₁] with ω hω h0
    rw [hω, h0]
  refine ⟨?_, ?_⟩
  · rw [hst]
    refine ito_version (Q23.ito_mono (fun s => Q23.filt_anti S htt₁ s) hI₁) ?_ ?_
    · intro s
      by_cases h : s < t₁
      · have : (fun ω => J₁ (max s t₁) ω - J₁ t₁ ω) = fun _ => (0 : ℝ) := by
          funext ω; rw [max_eq_right h.le, sub_self]
        show StronglyMeasurable[S.filt t s] (fun ω => J₁ (max s t₁) ω - J₁ t₁ ω)
        rw [this]; exact stronglyMeasurable_const
      · have hle : t₁ ≤ s := not_lt.1 h
        have : (fun ω => J₁ (max s t₁) ω - J₁ t₁ ω) = fun ω => J₁ s ω - J₁ t₁ ω := by
          funext ω; rw [max_eq_left hle]
        show StronglyMeasurable[S.filt t s] (fun ω => J₁ (max s t₁) ω - J₁ t₁ ω)
        rw [this]
        refine StronglyMeasurable.mono ?_ (Q23.filt_anti S htt₁ s)
        exact (hI₁.2.1 s).sub ((hI₁.2.1 t₁).mono ((S.filt t₁).mono hle))
    · intro s hs
      by_cases h : s < t₁
      · filter_upwards [hflat s h.le] with ω hω
        simp only [max_eq_right h.le, sub_self, hω, Pi.zero_apply]
      · have hle : t₁ ≤ s := not_lt.1 h
        filter_upwards [hflat t₁ le_rfl] with ω hω
        simp only [max_eq_left hle, hω, Pi.zero_apply, sub_zero]
  · filter_upwards [hcont] with ω hω
    have hmap : MapsTo (fun s : ℝ≥0 => max s t₁) (Icc t M.T) (Icc t₁ M.T) :=
      fun s hs => ⟨le_max_right _ _, max_le hs.2 ht₁T⟩
    exact (hω.comp (continuous_id.max continuous_const).continuousOn hmap).sub continuousOn_const

end Q42h
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace StopI

/-- Dyadic approximation of `σ` from above, capped at `u`. -/
noncomputable def dy (n : ℕ) (u σ : ℝ≥0) : ℝ≥0 := min u ((⌈(2:ℝ≥0) ^ n * σ⌉₊ : ℝ≥0) / 2 ^ n)

lemma dy_ge {n : ℕ} {u σ : ℝ≥0} (h : σ ≤ u) : σ ≤ dy n u σ := by
  refine le_min h ?_
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact Nat.le_ceil _

lemma dy_le {n : ℕ} {u σ : ℝ≥0} : dy n u σ ≤ u := min_le_left _ _

lemma dy_le_add {n : ℕ} {u σ : ℝ≥0} : dy n u σ ≤ σ + (1/2) ^ n := by
  refine (min_le_right _ _).trans ?_
  rw [div_le_iff₀ (by positivity), add_mul, ← mul_pow, one_div, inv_mul_cancel₀ (by norm_num),
    one_pow, mul_comm σ]
  exact (Nat.ceil_lt_add_one (zero_le (a := (2:ℝ≥0) ^ n * σ))).le

lemma dy_tendsto {u σ : ℝ≥0} (h : σ ≤ u) : Tendsto (fun n => dy n u σ) atTop (𝓝 σ) := by
  have h2 : Tendsto (fun n : ℕ => σ + (1/2 : ℝ≥0) ^ n) atTop (𝓝 σ) := by
    simpa using tendsto_const_nhds.add
      (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1/2) (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun n => dy_ge h) (fun n => dy_le_add)

section generic
variable {α : Type} [m : MeasurableSpace α]

lemma eval_meas {I : ℝ≥0 → α → ℝ} {k : α → ℕ} (hk : Measurable k) (g : ℕ → ℝ≥0)
    (hI : ∀ j, StronglyMeasurable (I (g j))) : StronglyMeasurable (fun ω => I (g (k ω)) ω) := by
  have hF : Measurable (fun p : α × ℕ => I (g p.2) p.1) :=
    measurable_from_prod_countable_left (fun j => (hI j).measurable)
  exact (hF.comp (measurable_id.prodMk hk)).stronglyMeasurable

lemma lim_meas {f : ℕ → α → ℝ} (hf : ∀ n, StronglyMeasurable (f n)) :
    StronglyMeasurable (fun ω => limUnder atTop (fun n => f n ω)) :=
  StronglyMeasurable.limUnder hf

lemma ceil_meas {σ : α → ℝ≥0} (hσ : Measurable σ) (n : ℕ) :
    Measurable (fun ω => ⌈(2:ℝ≥0) ^ n * σ ω⌉₊) :=
  (hσ.const_mul _).nat_ceil

end generic

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The cap `u_s = (s ∨ t) ∧ T`. -/
noncomputable def cap (t T s : ℝ≥0) : ℝ≥0 := min (max s t) T

/-- The regularised stopped integral `J'_s = lim_n I_{σ_n} − I_t`, `σ_n ↓ τ ∧ u_s` dyadic. -/
noncomputable def stopV (t T : ℝ≥0) (I : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) : ℝ :=
  limUnder atTop (fun n => I (dy n (cap t T s) (min (τ ω) (cap t T s))) ω) - I t ω

lemma stopV_eq {t T : ℝ≥0} (htT : t ≤ T) {I : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} {ω : Ω}
    (hτt : t ≤ τ ω) (hc : ContinuousOn (fun s => I s ω) (Icc t T)) (s : ℝ≥0) :
    stopV t T I τ s ω = I (min (τ ω) (cap t T s)) ω - I t ω := by
  unfold stopV
  congr 1
  set u := cap t T s
  have hu1 : t ≤ u := le_min (le_max_right _ _) htT
  have hu2 : u ≤ T := min_le_right _ _
  set σ := min (τ ω) u
  have hσu : σ ≤ u := min_le_right _ _
  have hσ : σ ∈ Icc t T := ⟨le_min hτt hu1, hσu.trans hu2⟩
  have hd : Tendsto (fun n => dy n u σ) atTop (𝓝[Icc t T] σ) :=
    tendsto_nhdsWithin_iff.2 ⟨dy_tendsto hσu, Eventually.of_forall fun n =>
      ⟨hσ.1.trans (dy_ge hσu), dy_le.trans hu2⟩⟩
  exact ((hc σ hσ).tendsto.comp hd).limUnder_eq

lemma stopV_adapted (S : Setting Ω) {t T : ℝ≥0} {I : ℝ≥0 → Ω → ℝ}
    (hIa : StronglyAdapted (S.filt t) I) {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω ≤ s}) (hτt : ∀ ω, t ≤ τ ω) (htT : t ≤ T) :
    StronglyAdapted (S.filt t) (stopV t T I τ) := by
  intro s
  by_cases hts : t ≤ s
  · have hus : cap t T s ≤ s := (min_le_left _ _).trans (max_eq_left hts).le
    have hσ : Measurable[S.filt t s] (fun ω => min (τ ω) (cap t T s)) :=
      (StopH.min_meas hτ (cap t T s)).mono ((S.filt t).mono hus) le_rfl
    have hn : ∀ n, StronglyMeasurable[S.filt t s]
        (fun ω => I (dy n (cap t T s) (min (τ ω) (cap t T s))) ω) := by
      intro n
      have hk := @ceil_meas Ω (S.filt t s) _ hσ n
      have := @eval_meas Ω (S.filt t s) I _ hk
        (fun j => min (cap t T s) ((j : ℝ≥0) / 2 ^ n))
        (fun j => ((hIa _).mono ((S.filt t).mono ((min_le_left _ _).trans hus))))
      exact this
    exact (@lim_meas Ω (S.filt t s) _ hn).sub ((hIa t).mono ((S.filt t).mono hts))
  · have hst : s ≤ t := (not_le.1 hts).le
    have hcap : cap t T s = t := by
      unfold cap; rw [max_eq_right hst, min_eq_left htT]
    have h0 : stopV t T I τ s = fun _ => 0 := by
      funext ω
      unfold stopV
      rw [hcap, min_eq_right (hτt ω)]
      have : ∀ n, dy n t t = t := fun n => le_antisymm dy_le (dy_ge le_rfl)
      simp only [this, tendsto_const_nhds.limUnder_eq, sub_self]
    rw [h0]; exact stronglyMeasurable_const

/-- **Continuous adapted version of the stopped Itô integral.** With `I = ∫ G dB` a.s. continuous on
`[t, T]` and `τ` an `𝔽^t`-stopping time in `[t, T]`, the integrand `G 1_{(t, τ]}` has an Itô integral
`J` such that almost surely, for every `s`, `J_s = I_{τ ∧ ((s ∨ t) ∧ T)} − I_t`; in particular `J` has
a.s. continuous paths on `[t, T]`. -/
theorem stop_version (S : Setting Ω) {t T : ℝ≥0} (htT : t < T) {G I : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegral (S.filt t) S.P T S.B G I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t T))
    {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω ≤ s})
    (hτt : ∀ ω, t ≤ τ ω) (hτT : ∀ ω, τ ω ≤ T) :
    ∃ J, IsItoIntegral (S.filt t) S.P T S.B (fun s ω => if t < s ∧ s ≤ τ ω then G s ω else 0) J ∧
      ∀ᵐ ω ∂S.P, ∀ s, J s ω = I (min (τ ω) (min (max s t) T)) ω - I t ω := by
  obtain ⟨J, hJ⟩ := StopH.stop_exists S hI.1 hτ
  have hp := StopH.stop_process S htT hI hIc hτ hτt hτT hJ
  refine ⟨stopV t T I τ, Q42h.ito_version hJ (stopV_adapted S hI.2.1 hτ hτt htT.le) ?_, ?_⟩
  · intro s hs
    filter_upwards [hp s hs, hIc] with ω h1 h2
    rw [stopV_eq htT.le (hτt ω) h2, h1]
    unfold cap
    rw [min_eq_left (max_le hs htT.le)]
  · filter_upwards [hIc] with ω h2 s
    exact stopV_eq htT.le (hτt ω) h2 s

end StopI
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace L34

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ)

lemma Λ₀_pos (hM : M.A22) : 0 < M.Λ₀ := lt_of_lt_of_le one_pos hM.Λ₀_ge_one

lemma dh_strictMono (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    StrictMono (deriv (M.h θ s)) := by
  have hΛ := Λ₀_pos M hM
  apply strictMono_of_deriv_pos
  intro α
  exact lt_of_lt_of_le (by positivity) (hM.h_deriv2 θ s hs α).1

lemma dh_zero (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    deriv (M.h θ s) 0 = 0 := by
  have hmin : IsLocalMin (M.h θ s) 0 := Filter.Eventually.of_forall (fun α => by
    rw [hM.h_zero θ s hs]; exact hM.h_nonneg θ s hs α)
  exact hmin.deriv_eq_zero

lemma Ih_zero (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) : M.Ih θ s 0 = 0 := by
  have hinj := (dh_strictMono M hM θ hs).injective
  unfold Model.Ih
  conv_lhs => rw [← dh_zero M hM θ hs]
  exact Function.leftInverse_invFun hinj 0

lemma H_zero (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) : M.H θ s 0 = 0 := by
  unfold Model.H
  rw [Ih_zero M hM θ hs, hM.h_zero θ s hs]; ring

lemma f_strictMonoOn (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    StrictMonoOn (M.f θ s) (Iic M.C₀) := by
  have hΛ := Λ₀_pos M hM
  apply strictMonoOn_of_deriv_pos (convex_Iic _)
  · exact (hM.f_diff θ s hs).1.continuous.continuousOn
  · intro x hx
    rw [interior_Iic] at hx
    exact lt_of_lt_of_le (by positivity) (hM.f_deriv_ge θ s hs x (le_of_lt hx))

/-- `f'(η) ≥ f'(C₀) + (C₀ - η)/Λ₀` for `η ≤ C₀`. -/
lemma df_lower (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    deriv (M.f θ s) M.C₀ + (M.C₀ - η) / M.Λ₀ ≤ deriv (M.f θ s) η := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, hd2⟩ := hM.f_diff θ s hs
  set g : ℝ → ℝ := fun y => deriv (M.f θ s) y + y / M.Λ₀ with hg
  have hgd : ∀ y, HasDerivAt g (deriv (deriv (M.f θ s)) y + 1 / M.Λ₀) y := by
    intro y
    have h1 := (hd2 y).hasDerivAt
    have h2 := (hasDerivAt_id y).div_const M.Λ₀
    have := h1.add h2
    simp only [id] at this
    exact this
  have hanti : AntitoneOn g (Iic M.C₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic _)
    · exact (continuous_iff_continuousAt.2 fun y => (hgd y).continuousAt).continuousOn
    · exact fun y _ => (hgd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Iic] at hy
      rw [(hgd y).deriv]
      have := hM.f_deriv2_le θ s hs y (le_of_lt hy)
      have : -1 / M.Λ₀ + 1 / M.Λ₀ = 0 := by ring
      linarith
  have := hanti hη (le_refl M.C₀) hη
  simp only [g] at this
  have e : (M.C₀ - η) / M.Λ₀ = M.C₀ / M.Λ₀ - η / M.Λ₀ := by ring
  linarith

/-- Quadratic bound: `f(η) ≤ f(C₀) - (C₀ - η)^2 / (2 Λ₀)` for `η ≤ C₀`. -/
lemma f_quad (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    M.f θ s η ≤ M.f θ s M.C₀ - (M.C₀ - η) ^ 2 / (2 * M.Λ₀) := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, hd2⟩ := hM.f_diff θ s hs
  set ψ : ℝ → ℝ := fun y => M.f θ s y + (M.C₀ - y) ^ 2 / (2 * M.Λ₀) with hψ
  have hψd : ∀ y, HasDerivAt ψ (deriv (M.f θ s) y - (M.C₀ - y) / M.Λ₀) y := by
    intro y
    have h1 := (hd1 y).hasDerivAt
    have h2 : HasDerivAt (fun y => (M.C₀ - y) ^ 2 / (2 * M.Λ₀))
        (2 * (M.C₀ - y) ^ 1 * (-1) / (2 * M.Λ₀)) y := by
      have := ((hasDerivAt_id y).const_sub M.C₀).pow 2
      simpa using this.div_const (2 * M.Λ₀)
    have : M.Λ₀ ≠ 0 := hΛ.ne'
    exact (h1.add h2).congr_deriv (by field_simp; ring)
  have hmono : MonotoneOn ψ (Iic M.C₀) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic _)
    · exact (continuous_iff_continuousAt.2 fun y => (hψd y).continuousAt).continuousOn
    · exact fun y _ => (hψd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Iic] at hy
      rw [(hψd y).deriv]
      have h1 := df_lower M hM θ hs (le_of_lt hy)
      have h2 := hM.f_deriv_ge θ s hs M.C₀ le_rfl
      have : 0 < 1 / M.Λ₀ := by positivity
      linarith
  have := hmono hη (le_refl M.C₀) hη
  simp only [ψ, sub_self] at this
  have h0 : (0:ℝ) ^ 2 / (2 * M.Λ₀) = 0 := by simp
  linarith

lemma f_continuous (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    Continuous (M.f θ s) := (hM.f_diff θ s hs).1.continuous

/-- Existence of a preimage `η ≤ C₀` of any `y ≤ f(C₀)`. -/
lemma f_surj (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y : ℝ}
    (hy : y ≤ M.f θ s M.C₀) : ∃ η, η ≤ M.C₀ ∧ M.f θ s η = y := by
  have hΛ := Λ₀_pos M hM
  set η₀ := M.C₀ - Real.sqrt (2 * M.Λ₀ * (M.f θ s M.C₀ - y)) with hη₀
  have hsq : 0 ≤ Real.sqrt (2 * M.Λ₀ * (M.f θ s M.C₀ - y)) := Real.sqrt_nonneg _
  have hle : η₀ ≤ M.C₀ := by linarith
  have hfη₀ : M.f θ s η₀ ≤ y := by
    have := f_quad M hM θ hs hle
    have e : (M.C₀ - η₀) ^ 2 = 2 * M.Λ₀ * (M.f θ s M.C₀ - y) := by
      rw [hη₀, sub_sub_cancel, Real.sq_sqrt (by nlinarith)]
    rw [e] at this
    have : 2 * M.Λ₀ * (M.f θ s M.C₀ - y) / (2 * M.Λ₀) = M.f θ s M.C₀ - y := by
      field_simp
    linarith
  obtain ⟨η, hη, hfη⟩ := intermediate_value_Icc hle (f_continuous M hM θ hs).continuousOn
    ⟨hfη₀, hy⟩
  exact ⟨η, hη.2, hfη⟩

lemma If_spec (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y : ℝ}
    (hy : y ≤ M.f θ s M.C₀) : M.If θ s y ≤ M.C₀ ∧ M.f θ s (M.If θ s y) = y := by
  obtain ⟨η, hη, hfη⟩ := f_surj M hM θ hs hy
  refine ⟨(Function.invFun (fun η : Set.Iic M.C₀ => M.f θ s η) y).2, ?_⟩
  have := @Function.invFun_eq (Set.Iic M.C₀) ℝ ⟨⟨M.C₀, Set.mem_Iic.mpr le_rfl⟩⟩
    (fun η : Set.Iic M.C₀ => M.f θ s η) y ⟨⟨η, hη⟩, hfη⟩
  exact this

lemma If_sq (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y : ℝ}
    (hy : y ≤ M.f θ s M.C₀) :
    (M.C₀ - M.If θ s y) ^ 2 ≤ 2 * M.Λ₀ * (M.f θ s M.C₀ - y) := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨h1, h2⟩ := If_spec M hM θ hs hy
  have := f_quad M hM θ hs h1
  rw [h2] at this
  have h3 : (M.C₀ - M.If θ s y) ^ 2 / (2 * M.Λ₀) ≤ M.f θ s M.C₀ - y := by linarith
  rwa [div_le_iff₀ (by positivity), mul_comm] at h3

lemma If_le_iff (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y a : ℝ}
    (hy : y ≤ M.f θ s M.C₀) (ha : a ≤ M.C₀) :
    M.If θ s y ≤ a ↔ y ≤ M.f θ s a := by
  obtain ⟨h1, h2⟩ := If_spec M hM θ hs hy
  conv_rhs => rw [← h2]
  exact ((f_strictMonoOn M hM θ hs).le_iff_le h1 ha).symm


/-! ### The deterministic contract (3.6) -/

section Eta
variable (θ : Θ) (t : ℝ≥0) (x : ℝ) (n : ℕ)

/-- `ε_n = (L̄ - x)/n`. -/
noncomputable def eps : ℝ := (M.Lbar θ t - x) / n

lemma eps_nonneg (hx : x ≤ M.Lbar θ t) : 0 ≤ eps M θ t x n := by
  unfold eps; apply div_nonneg <;> [linarith; positivity]

lemma eta_b1 {s : ℝ} (h1 : (t:ℝ) ≤ s) (h2 : s < t + eps M θ t x n) :
    M.eta36 θ t x n s = M.If θ s (M.f θ s M.C₀ - n) := by
  unfold Model.eta36; rw [if_pos ⟨h1, h2⟩]

lemma eta_b2 {s : ℝ} (h1 : (t:ℝ) + eps M θ t x n ≤ s) (h2 : s ≤ M.T) :
    M.eta36 θ t x n s = M.C₀ := by
  unfold Model.eta36
  rw [if_neg (fun h => by unfold eps at h1; linarith [h.2]), if_pos ⟨h1, h2⟩]

lemma s_mem_of (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ} (h1 : (t:ℝ) ≤ s)
    (h2 : s < t + eps M θ t x n) : s ∈ Icc (0:ℝ) M.T :=
  ⟨le_trans (NNReal.coe_nonneg t) h1, by linarith⟩

lemma f_eta_b1 (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ} (h1 : (t:ℝ) ≤ s)
    (h2 : s < t + eps M θ t x n) :
    M.f θ s (M.eta36 θ t x n s) = M.f θ s M.C₀ - n := by
  rw [eta_b1 M θ t x n h1 h2]
  exact (If_spec M hM θ (s_mem_of M θ t x n hε h1 h2) (by linarith [Nat.cast_nonneg (α := ℝ) n])).2

lemma eta_le (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ} (h1 : (t:ℝ) ≤ s) (h2 : s ≤ M.T) :
    M.eta36 θ t x n s ≤ M.C₀ := by
  rcases lt_or_ge s (t + eps M θ t x n) with h | h
  · rw [eta_b1 M θ t x n h1 h]
    exact (If_spec M hM θ (s_mem_of M θ t x n hε h1 h) (by linarith [Nat.cast_nonneg (α := ℝ) n])).1
  · rw [eta_b2 M θ t x n h h2]

lemma eta_ge (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ} (h1 : (t:ℝ) ≤ s) (h2 : s ≤ M.T) :
    M.C₀ - Real.sqrt (2 * M.Λ₀ * n) ≤ M.eta36 θ t x n s := by
  have hΛ := Λ₀_pos M hM
  rcases lt_or_ge s (t + eps M θ t x n) with h | h
  · rw [eta_b1 M θ t x n h1 h]
    have hs := s_mem_of M θ t x n hε h1 h
    have hy : M.f θ s M.C₀ - n ≤ M.f θ s M.C₀ := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsq := If_sq M hM θ hs hy
    have h3 : M.C₀ - M.If θ s (M.f θ s M.C₀ - n) ≤ Real.sqrt (2 * M.Λ₀ * n) := by
      rw [show M.f θ s M.C₀ - (M.f θ s M.C₀ - n) = (n:ℝ) by ring] at hsq
      exact Real.le_sqrt_of_sq_le hsq
    linarith
  · rw [eta_b2 M θ t x n h h2]
    linarith [Real.sqrt_nonneg (2 * M.Λ₀ * n)]

lemma If_measSet (hM : M.A22) (A : Set ℝ) (hA : MeasurableSet A) (hAT : A ⊆ Icc (0:ℝ) M.T) (g : ℝ → ℝ)
    (hg : Measurable g) (hgle : ∀ s ∈ A, g s ≤ M.f θ s M.C₀) (a : ℝ) :
    MeasurableSet (A ∩ {s | M.If θ s (g s) ≤ a}) := by
  by_cases ha : M.C₀ ≤ a
  · have : A ∩ {s | M.If θ s (g s) ≤ a} = A := by
      ext s; simp only [mem_inter_iff, mem_setOf_eq, and_iff_left_iff_imp]
      intro hs; exact le_trans (If_spec M hM θ (hAT hs) (hgle s hs)).1 ha
    rw [this]; exact hA
  · have : A ∩ {s | M.If θ s (g s) ≤ a} = A ∩ {s | g s ≤ M.f θ s a} := by
      ext s; simp only [mem_inter_iff, mem_setOf_eq, and_congr_right_iff]
      intro hs; exact If_le_iff M hM θ (hAT hs) (hgle s hs) (le_of_lt (not_le.1 ha))
    rw [this]
    refine hA.inter (measurableSet_le hg ?_)
    exact hM.f_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

lemma f_meas_s (hM : M.A22) {a : ℝ} : Measurable (fun s => M.f θ s a) :=
  hM.f_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

lemma eta_measurable (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) :
    Measurable (fun s : ℝ => M.eta36 θ t x n s) := by
  apply measurable_of_Iic
  intro a
  set e := eps M θ t x n with he
  have key : (fun s : ℝ => M.eta36 θ t x n s) ⁻¹' Iic a =
      (Ico (t:ℝ) (t + e) ∩ {s | M.If θ s (M.f θ s M.C₀ - n) ≤ a}) ∪
      (((Ico (t:ℝ) (t + e))ᶜ ∩ Icc ((t:ℝ) + e) M.T) ∩ {_s | M.C₀ ≤ a}) ∪
      (((Ico (t:ℝ) (t + e))ᶜ ∩ (Icc ((t:ℝ) + e) M.T)ᶜ) ∩ {_s | (0:ℝ) ≤ a}) := by
    ext s
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_Ico, mem_Icc, mem_compl_iff,
      mem_setOf_eq, Model.eta36, he, eps]
    split_ifs <;> tauto
  rw [key]
  refine MeasurableSet.union (MeasurableSet.union ?_ ?_) ?_
  · refine If_measSet M θ hM _ measurableSet_Ico ?_ _ ?_ ?_ a
    · intro s hs; exact s_mem_of M θ t x n hε hs.1 hs.2
    · exact (f_meas_s M θ hM).sub measurable_const
    · intro s _; linarith [Nat.cast_nonneg (α := ℝ) n]
  · exact (measurableSet_Ico.compl.inter measurableSet_Icc).inter
      (by by_cases h : M.C₀ ≤ a <;> simp [h])
  · exact (measurableSet_Ico.compl.inter measurableSet_Icc.compl).inter
      (by by_cases h : (0:ℝ) ≤ a <;> simp [h])


lemma f_eta_eq (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {r : ℝ} (h1 : (t:ℝ) ≤ r)
    (h2 : r ≤ M.T) :
    M.f θ r (M.eta36 θ t x n r) =
      M.f θ r M.C₀ - (if r < t + eps M θ t x n then (n:ℝ) else 0) := by
  split_ifs with h
  · exact f_eta_b1 M θ t x n hM hε h1 h
  · rw [eta_b2 M θ t x n (not_lt.1 h) h2]; ring

lemma f_C₀_bound (hM : M.A22) {r : ℝ} (hr : r ∈ Icc (0:ℝ) M.T) : |M.f θ r M.C₀| ≤ M.Λ₀ := by
  have hΛ := Λ₀_pos M hM
  have h1 := hM.f_le θ r hr M.C₀ le_rfl
  have h2 := hM.f_C₀_ge θ r hr
  have : 0 < 1 / M.Λ₀ := by positivity
  have : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
  rw [abs_le]; constructor <;> linarith

lemma intOn_fC₀ (hM : M.A22) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ M.T) :
    IntegrableOn (fun r => M.f θ r M.C₀) (Icc a b) := by
  refine Measure.integrableOn_of_bounded (M := M.Λ₀) (by simp)
    (f_meas_s M θ hM).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall fun r hr =>
    by rw [Real.norm_eq_abs]; exact f_C₀_bound M θ hM ⟨le_trans ha hr.1, le_trans hr.2 hb⟩

lemma intOn_feta (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {a b : ℝ} (ha : (t:ℝ) ≤ a)
    (hb : b ≤ M.T) :
    IntegrableOn (fun r => M.f θ r (M.eta36 θ t x n r)) (Icc a b) := by
  have hmeas : Measurable (fun r => M.f θ r (M.eta36 θ t x n r)) :=
    hM.f_meas.comp (measurable_const.prodMk (measurable_id.prodMk (eta_measurable M θ t x n hM hε)))
  refine Measure.integrableOn_of_bounded (M := M.Λ₀ + n) (by simp) hmeas.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun r hr => ?_
  have hr1 : (t:ℝ) ≤ r := le_trans ha hr.1
  have hr2 : r ≤ M.T := le_trans hr.2 hb
  rw [Real.norm_eq_abs, f_eta_eq M θ t x n hM hε hr1 hr2]
  have hb' := f_C₀_bound M θ hM ⟨le_trans (NNReal.coe_nonneg t) hr1, hr2⟩
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  split_ifs <;> rw [abs_le] at hb' ⊢ <;> constructor <;> linarith [hb'.1, hb'.2]

lemma int_f_eta (hM : M.A22) (hx : x ≤ M.Lbar θ t) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ}
    (h1 : (t:ℝ) ≤ s) (h2 : s ≤ M.T) :
    ∫ r in Icc (t:ℝ) s, M.f θ r (M.eta36 θ t x n r) =
      (∫ r in Icc (t:ℝ) s, M.f θ r M.C₀) - n * (min s (t + eps M θ t x n) - t) := by
  set e := eps M θ t x n with he
  have he0 : 0 ≤ e := eps_nonneg M θ t x n hx
  rcases lt_or_ge s (t + e) with hs | hs
  · rw [min_eq_left hs.le]
    have : ∫ r in Icc (t:ℝ) s, M.f θ r (M.eta36 θ t x n r) =
        ∫ r in Icc (t:ℝ) s, (M.f θ r M.C₀ - n) := by
      refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      exact f_eta_b1 M θ t x n hM hε hr.1 (lt_of_le_of_lt hr.2 hs)
    have h3 := integral_sub (μ := volume.restrict (Icc (t:ℝ) s)) (intOn_fC₀ M θ hM (NNReal.coe_nonneg t) h2)
      (integrableOn_const (C := (n:ℝ)) (by simp))
    rw [this, h3, setIntegral_const, Real.volume_real_Icc_of_le h1, smul_eq_mul]
    ring
  · rw [min_eq_right hs]
    have hU : Ico (t:ℝ) (t + e) ∪ Icc (t + e) s = Icc (t:ℝ) s :=
      Set.Ico_union_Icc_eq_Icc (by linarith) hs
    have hD : Disjoint (Ico (t:ℝ) (t + e)) (Icc (t + e) s) :=
      Set.disjoint_left.2 fun r h1 h2 => by linarith [h1.2, h2.1]
    have hI1 : IntegrableOn (fun r => M.f θ r M.C₀) (Ico (t:ℝ) (t + e)) :=
      (intOn_fC₀ M θ hM (NNReal.coe_nonneg t) h2).mono_set (fun r hr => ⟨hr.1, by linarith [hr.2]⟩)
    have hI2 : IntegrableOn (fun r => M.f θ r M.C₀) (Icc (t + e) s) :=
      (intOn_fC₀ M θ hM (NNReal.coe_nonneg t) h2).mono_set (fun r hr => ⟨by have := (mem_Icc.1 hr).1; linarith, hr.2⟩)
    have hJ1 : IntegrableOn (fun r => M.f θ r (M.eta36 θ t x n r)) (Ico (t:ℝ) (t + e)) :=
      (intOn_feta M θ t x n hM hε le_rfl h2).mono_set (fun r hr => ⟨hr.1, by linarith [hr.2]⟩)
    have hJ2 : IntegrableOn (fun r => M.f θ r (M.eta36 θ t x n r)) (Icc (t + e) s) :=
      (intOn_feta M θ t x n hM hε le_rfl h2).mono_set (fun r hr => ⟨by have := (mem_Icc.1 hr).1; linarith, hr.2⟩)
    rw [← hU, setIntegral_union hD measurableSet_Icc hJ1 hJ2, setIntegral_union hD measurableSet_Icc hI1 hI2]
    have e1 : ∫ r in Ico (t:ℝ) (t + e), M.f θ r (M.eta36 θ t x n r) =
        ∫ r in Ico (t:ℝ) (t + e), (M.f θ r M.C₀ - n) :=
      setIntegral_congr_fun measurableSet_Ico fun r hr => f_eta_b1 M θ t x n hM hε hr.1 hr.2
    have e2 : ∫ r in Icc (t + e) s, M.f θ r (M.eta36 θ t x n r) =
        ∫ r in Icc (t + e) s, M.f θ r M.C₀ :=
      setIntegral_congr_fun measurableSet_Icc fun r hr => by
        rw [eta_b2 M θ t x n hr.1 (le_trans hr.2 h2)]
    have h3 := integral_sub (μ := volume.restrict (Ico (t:ℝ) (t + e))) hI1
      (integrableOn_const (C := (n:ℝ)) (by simp))
    rw [e1, e2, h3, setIntegral_const, Real.volume_real_Ico_of_le (by linarith), smul_eq_mul]
    ring

end Eta

end L34
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q42f

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- **Concatenated contracts, forward utility** (proof of Proposition 4.2 (ii), Step 1, p. 23). Put
`(η^δ, Z^δ) = (η⁰, 0)` on `[t, t₁)` and `(η, Z)` on `[t₁, T]`. If the stochastic integral does not move
on `[t, t₁]` (`J_{t₁} = J_t`, as `Z^δ = 0` there), then for `s ∈ [t₁, T]`
`𝒳^{θ;t,x,η^δ,Z^δ}_s = 𝒳^{θ;t₁,x₁,η,Z}_s` with `x₁ = x − ∫_t^{t₁} f(θ; r, η⁰_r) dr`. -/
theorem concat_fwd (hM : M.A22) {Ω : Type} (t t₁ : ℝ≥0) (htt₁ : t ≤ t₁) (x : ℝ)
    (η₀ : ℝ≥0 → ℝ) (η Z J : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (h₀ : IntegrableOn (fun r : ℝ => M.f θ r (η₀ r.toNNReal)) (Icc (t : ℝ) t₁))
    (hJ : J t₁ ω = J t ω) (s : ℝ≥0) (hs : t₁ ≤ s) (hsT : s ≤ M.T)
    (hint : IntegrableOn (M.drift θ η Z ω) (Icc (t₁ : ℝ) s)) :
    M.fwd θ t x (fun r ω => if r < t₁ then η₀ r else η r ω)
        (fun r ω => if r < t₁ then 0 else Z r ω) J s ω =
      M.fwd θ t₁ (x - ∫ r in Icc (t : ℝ) t₁, M.f θ r (η₀ r.toNNReal)) η Z J s ω := by
  have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
  have htt₁' : (t : ℝ) ≤ t₁ := by exact_mod_cast htt₁
  have hs' : (t₁ : ℝ) ≤ s := by exact_mod_cast hs
  have hsT' : (s : ℝ) ≤ M.T := by exact_mod_cast hsT
  set dc := M.drift θ (fun r ω => if r < t₁ then η₀ r else η r ω)
    (fun r ω => if r < t₁ then 0 else Z r ω) ω with hdc
  -- on `[t, t₁)` the drift is `f(θ; r, η⁰_r)`
  have h1 : ∀ r ∈ Ico (t : ℝ) t₁, dc r = M.f θ r (η₀ r.toNNReal) := by
    intro r hr
    have hr0 : 0 ≤ r := ht0.trans hr.1
    have hlt : r.toNNReal < t₁ := (Real.toNNReal_lt_iff_lt_coe hr0).2 hr.2
    simp only [hdc, Model.drift, if_pos hlt]
    rw [L34.H_zero M hM θ ⟨hr0, by linarith [hr.2]⟩, add_zero]
  -- on `[t₁, s]` it is the drift of `(η, Z)`
  have h2 : ∀ r ∈ Icc (t₁ : ℝ) s, dc r = M.drift θ η Z ω r := by
    intro r hr
    have hr0 : 0 ≤ r := (NNReal.coe_nonneg _).trans hr.1
    have hge : ¬ r.toNNReal < t₁ := not_lt.2 ((Real.le_toNNReal_iff_coe_le hr0).2 hr.1)
    simp only [hdc, Model.drift, if_neg hge]
  have hi1 : IntegrableOn dc (Ico (t : ℝ) t₁) :=
    (h₀.mono_set Ico_subset_Icc_self).congr_fun (fun r hr => (h1 r hr).symm) measurableSet_Ico
  have hi2 : IntegrableOn dc (Icc (t₁ : ℝ) s) :=
    hint.congr_fun (fun r hr => (h2 r hr).symm) measurableSet_Icc
  have hsplit : ∫ r in Icc (t : ℝ) s, dc r =
      (∫ r in Ico (t : ℝ) t₁, dc r) + ∫ r in Icc (t₁ : ℝ) s, dc r := by
    rw [← Ico_union_Icc_eq_Icc htt₁' hs']
    exact setIntegral_union (Set.disjoint_left.2 fun a ha hb => absurd hb.1 (not_le.2 ha.2))
      measurableSet_Icc hi1 hi2
  have he1 : ∫ r in Ico (t : ℝ) t₁, dc r = ∫ r in Icc (t : ℝ) t₁, M.f θ r (η₀ r.toNNReal) := by
    rw [setIntegral_congr_fun measurableSet_Ico h1, integral_Icc_eq_integral_Ico]
  have he2 : ∫ r in Icc (t₁ : ℝ) s, dc r = ∫ r in Icc (t₁ : ℝ) s, M.drift θ η Z ω r :=
    setIntegral_congr_fun measurableSet_Icc h2
  simp only [Model.fwd]
  rw [← hdc, hsplit, he1, he2, hJ]
  ring

/-- **Concatenated contracts, quitting time.** If two utility processes agree on `[t₁, T]` and the
first stays strictly above the lower barrier on `[t, t₁)`, their quitting times (first hitting of
`L̲^θ` in `[t, T]`, resp. `[t₁, T]`) agree. -/
theorem concat_hit {Ω : Type} (t t₁ : ℝ≥0) (htt₁ : t ≤ t₁) (u v : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hpre : ∀ s, t ≤ s → s < t₁ → 0 < u s ω)
    (huv : ∀ s, t₁ ≤ s → s ≤ M.T → u s ω = v s ω) :
    hittingBtwn u (Iic 0) t M.T ω = hittingBtwn v (Iic 0) t₁ M.T ω := by
  have hset : Icc t M.T ∩ {i | u i ω ∈ Iic (0 : ℝ)} = Icc t₁ M.T ∩ {i | v i ω ∈ Iic (0 : ℝ)} := by
    ext i
    simp only [mem_inter_iff, mem_Icc, mem_setOf_eq, mem_Iic]
    constructor
    · rintro ⟨⟨hti, hiT⟩, hu⟩
      have ht1i : t₁ ≤ i := by
        by_contra h
        exact absurd hu (not_le.2 (hpre i hti (not_le.1 h)))
      exact ⟨⟨ht1i, hiT⟩, by rw [← huv i ht1i hiT]; exact hu⟩
    · rintro ⟨⟨ht1i, hiT⟩, hv⟩
      exact ⟨⟨htt₁.trans ht1i, hiT⟩, by rw [huv i ht1i hiT]; exact hv⟩
  have hex : (∃ j ∈ Icc t M.T, u j ω ∈ Iic (0 : ℝ)) ↔ (∃ j ∈ Icc t₁ M.T, v j ω ∈ Iic (0 : ℝ)) := by
    constructor
    · rintro ⟨j, hj, hju⟩
      have : j ∈ Icc t M.T ∩ {i | u i ω ∈ Iic (0 : ℝ)} := ⟨hj, hju⟩
      rw [hset] at this
      exact ⟨j, this.1, this.2⟩
    · rintro ⟨j, hj, hjv⟩
      have : j ∈ Icc t₁ M.T ∩ {i | v i ω ∈ Iic (0 : ℝ)} := ⟨hj, hjv⟩
      rw [← hset] at this
      exact ⟨j, this.1, this.2⟩
  simp only [hittingBtwn]
  by_cases h : ∃ j ∈ Icc t M.T, u j ω ∈ Iic (0 : ℝ)
  · rw [if_pos h, if_pos (hex.1 h), hset]
  · rw [if_neg h, if_neg (fun h' => h (hex.2 h'))]

end Q42f
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q42i

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- **Conditional bounds survive an independent enlargement.** Let `𝒢` be independent of `ℋ`, let
`ℱ' ≤ ℋ`, and let `Y ≥ 0` be `ℋ`-measurable with `E[Y; A'] ≤ c P(A')` for every `A' ∈ ℱ'`. Then
`E[Y; A] ≤ c P(A)` for every `A ∈ 𝒢 ∨ ℱ'`. -/
theorem indep_bmo {G F' H : MeasurableSpace Ω} (hG : G ≤ mΩ) (hFH : F' ≤ H) (hH : H ≤ mΩ)
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P] (hind : Indep G H P) {Y : Ω → ℝ≥0∞}
    (hY : Measurable[H] Y) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hbmo : ∀ A, MeasurableSet[F'] A → ∫⁻ ω in A, Y ω ∂P ≤ c * P A) :
    ∀ A, MeasurableSet[G ⊔ F'] A → ∫⁻ ω in A, Y ω ∂P ≤ c * P A := by
  have hF : F' ≤ mΩ := hFH.trans hH
  have hYfin : ∫⁻ ω, Y ω ∂P ≠ ∞ := by
    have := hbmo univ MeasurableSet.univ
    rw [Measure.restrict_univ, measure_univ, mul_one] at this
    exact ne_top_of_le_ne_top hc this
  haveI : IsFiniteMeasure (P.withDensity Y) := isFiniteMeasure_withDensity hYfin
  -- the density of `Y P` on `ℱ'`
  set ρ := P.trim hF with hρ
  set ν := (P.withDensity Y).trim hF with hν
  have hνρ : ν ≪ ρ := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
    rw [hρ, trim_measurableSet_eq hF hs] at hs0
    rw [hν, trim_measurableSet_eq hF hs]
    exact withDensity_absolutelyContinuous P Y hs0
  set Y' := ν.rnDeriv ρ with hY'
  have hY'm : Measurable[F'] Y' := Measure.measurable_rnDeriv ν ρ
  have hY'set : ∀ A, MeasurableSet[F'] A → ∫⁻ ω in A, Y' ω ∂P = ∫⁻ ω in A, Y ω ∂P := by
    intro A hA
    rw [← setLIntegral_trim hF hY'm hA, Measure.setLIntegral_rnDeriv hνρ, hν,
      trim_measurableSet_eq hF hA, withDensity_apply _ (hF _ hA)]
  -- `Y' ≤ c` almost surely
  have hY'c : ∀ᵐ ω ∂P, Y' ω ≤ c := by
    have : ∀ᵐ ω ∂ρ, Y' ω ≤ (fun _ => c) ω := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hY'm fun s hs _ => ?_
      rw [setLIntegral_trim hF hY'm hs, hY'set s hs, setLIntegral_const, hρ,
        trim_measurableSet_eq hF hs]
      exact hbmo s hs
    exact ae_of_ae_trim hF this
  -- rectangles `g ∩ a`
  have hrect : ∀ g a, MeasurableSet[G] g → MeasurableSet[F'] a →
      ∫⁻ ω in g ∩ a, Y ω ∂P = ∫⁻ ω in g ∩ a, Y' ω ∂P := by
    intro g a hg ha
    have key : ∀ W : Ω → ℝ≥0∞, Measurable[H] W →
        ∫⁻ ω in g ∩ a, W ω ∂P = P g * ∫⁻ ω in a, W ω ∂P := by
      intro W hW
      rw [← lintegral_indicator ((hG _ hg).inter (hF _ ha)), ← lintegral_indicator (hF _ ha)]
      have : (g ∩ a).indicator W = fun ω => g.indicator (fun _ => (1 : ℝ≥0∞)) ω * a.indicator W ω := by
        funext ω
        by_cases h1 : ω ∈ g <;> by_cases h2 : ω ∈ a <;> simp [h1, h2, indicator]
      have hgm : Measurable[G] (g.indicator (fun _ => (1 : ℝ≥0∞))) :=
        Measurable.indicator measurable_const hg
      have ham : Measurable[H] (a.indicator W) := hW.indicator (hFH _ ha)
      rw [this, lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace hG hH hind
        hgm ham, lintegral_indicator_const (hG _ hg), one_mul]
    rw [key Y hY, key Y' (hY'm.mono hFH le_rfl), hY'set a ha]
  -- extension to `𝒢 ∨ ℱ'`
  have hGF : G ⊔ F' ≤ mΩ := sup_le hG hF
  set C : Set (Set Ω) := {s | ∃ g a, MeasurableSet[G] g ∧ MeasurableSet[F'] a ∧ s = g ∩ a} with hC
  have hgen : G ⊔ F' = MeasurableSpace.generateFrom C := by
    refine le_antisymm (sup_le (fun g hg => ?_) (fun a ha => ?_)) ?_
    · exact MeasurableSpace.measurableSet_generateFrom ⟨g, univ, hg, MeasurableSet.univ,
        (inter_univ g).symm⟩
    · exact MeasurableSpace.measurableSet_generateFrom ⟨univ, a, MeasurableSet.univ, ha,
        (univ_inter a).symm⟩
    · refine MeasurableSpace.generateFrom_le fun s hs => ?_
      obtain ⟨g, a, hg, ha, rfl⟩ := hs
      exact MeasurableSet.inter ((le_sup_left : G ≤ G ⊔ F') _ hg) ((le_sup_right : F' ≤ G ⊔ F') _ ha)
  have hpi : IsPiSystem C := by
    rintro s ⟨g1, a1, hg1, ha1, rfl⟩ t ⟨g2, a2, hg2, ha2, rfl⟩ _
    refine ⟨g1 ∩ g2, a1 ∩ a2, hg1.inter hg2, ha1.inter ha2, ?_⟩
    ext ω; simp only [mem_inter_iff]; tauto
  have hY'fin : ∫⁻ ω, Y' ω ∂P ≠ ∞ := by
    have := hY'set univ MeasurableSet.univ
    rw [Measure.restrict_univ] at this
    rw [this]; exact hYfin
  haveI : IsFiniteMeasure (P.withDensity Y') := isFiniteMeasure_withDensity hY'fin
  have hext : (P.withDensity Y).trim hGF = (P.withDensity Y').trim hGF := by
    refine ext_of_generate_finite C hgen hpi (fun s hs => ?_) ?_
    · obtain ⟨g, a, hg, ha, rfl⟩ := hs
      have hm : MeasurableSet[G ⊔ F'] (g ∩ a) :=
        MeasurableSet.inter ((le_sup_left : G ≤ G ⊔ F') _ hg) ((le_sup_right : F' ≤ G ⊔ F') _ ha)
      rw [trim_measurableSet_eq hGF hm, trim_measurableSet_eq hGF hm,
        withDensity_apply _ (hGF _ hm), withDensity_apply _ (hGF _ hm), hrect g a hg ha]
    · rw [trim_measurableSet_eq hGF MeasurableSet.univ, trim_measurableSet_eq hGF MeasurableSet.univ,
        withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
        ← inter_univ univ, hrect univ univ MeasurableSet.univ MeasurableSet.univ]
  intro A hA
  have h1 : ∫⁻ ω in A, Y ω ∂P = ∫⁻ ω in A, Y' ω ∂P := by
    rw [← withDensity_apply _ (hGF _ hA), ← withDensity_apply _ (hGF _ hA),
      ← trim_measurableSet_eq hGF hA, ← trim_measurableSet_eq hGF hA, hext]
  rw [h1]
  calc ∫⁻ ω in A, Y' ω ∂P ≤ ∫⁻ _ in A, c ∂P := lintegral_mono_ae (ae_restrict_of_ae hY'c)
    _ = c * P A := setLIntegral_const _ _

end Q42i
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q42j

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- `σ(B_r : r ≤ t₁)`. -/
abbrev pastσ (S : Setting Ω) (t₁ : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (q : Iic t₁) => S.B q ω) MeasurableSpace.pi

/-- `σ(B_{t₁+u} − B_{t₁} : u ≥ 0)`. -/
abbrev futσ (S : Setting Ω) (t₁ : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (u : ℝ≥0) => S.B (t₁ + u) ω - S.B t₁ ω) MeasurableSpace.pi

lemma past_le (S : Setting Ω) (t₁ : ℝ≥0) : pastσ S t₁ ≤ mΩ := by
  have h : Measurable (fun ω (q : Iic t₁) => S.B q ω) := measurable_pi_lambda _ fun q => S.meas q
  exact h.comap_le

lemma fut_le (S : Setting Ω) (t₁ : ℝ≥0) : futσ S t₁ ≤ mΩ :=
  (measurable_pi_lambda _ fun _ => (S.meas _).sub (S.meas _)).comap_le

lemma indep_past_fut (S : Setting Ω) (t₁ : ℝ≥0) : Indep (pastσ S t₁) (futσ S t₁) S.P := by
  have h := S.brownian.toIsPreBrownianReal.indepFun_shift t₁
  rw [IndepFun_iff_Indep] at h
  exact h.symm

lemma B_past (S : Setting Ω) {t₁ r : ℝ≥0} (hr : r ≤ t₁) : Measurable[pastσ S t₁] (S.B r) := by
  have h : Measurable[pastσ S t₁] (fun ω (q : Iic t₁) => S.B q ω) := comap_measurable _
  exact (measurable_pi_apply (⟨r, hr⟩ : Iic t₁)).comp h

lemma shift_fut (S : Setting Ω) (t₁ j : ℝ≥0) : Measurable[futσ S t₁] (S.shiftB t₁ j) := by
  have : S.shiftB t₁ j = (fun f : ℝ≥0 → ℝ => f (max j t₁ - t₁)) ∘
      (fun ω (u : ℝ≥0) => S.B (t₁ + u) ω - S.B t₁ ω) := by
    funext ω
    simp only [Setting.shiftB, Function.comp_apply, add_tsub_cancel_of_le (le_max_right j t₁)]
  rw [this]
  exact (measurable_pi_apply _).comp (comap_measurable _)

lemma filt_fut (S : Setting Ω) (t₁ s : ℝ≥0) : S.filt t₁ s ≤ futσ S t₁ := by
  show (⨆ j ≤ s, MeasurableSpace.comap (S.shiftB t₁ j) _) ≤ _
  exact iSup₂_le fun j _ => (shift_fut S t₁ j).comap_le

lemma filt_split (S : Setting Ω) {t t₁ : ℝ≥0} (htt₁ : t ≤ t₁) {s s' : ℝ≥0} (hss' : s ≤ s') :
    S.filt t s ≤ pastσ S t₁ ⊔ S.filt t₁ s' := by
  show (⨆ j ≤ s, MeasurableSpace.comap (S.shiftB t j) _) ≤ _
  refine iSup₂_le fun j hj => Measurable.comap_le ?_
  by_cases hj1 : j ≤ t₁
  · have : Measurable[pastσ S t₁] (S.shiftB t j) :=
      (B_past S (max_le hj1 htt₁)).sub (B_past S htt₁)
    exact this.mono le_sup_left le_rfl
  · have hj1' : t₁ ≤ j := (not_le.1 hj1).le
    have heq : S.shiftB t j = fun ω => S.shiftB t₁ j ω + (S.B t₁ ω - S.B t ω) := by
      funext ω
      simp only [Setting.shiftB, max_eq_left hj1', max_eq_left (htt₁.trans hj1')]
      ring
    rw [heq]
    exact ((Q23.shiftB_meas S t₁ (hj.trans hss')).mono le_sup_right le_rfl).add
      (((B_past S le_rfl).sub (B_past S htt₁)).mono le_sup_left le_rfl)

lemma lint_meas {α : Type} (m : MeasurableSpace α) {g : ℝ × α → ℝ≥0∞}
    (hg : Measurable[(borel ℝ).prod m] g) (a b : ℝ) :
    Measurable[m] (fun x => ∫⁻ r in Icc a b, g (r, x)) := by
  letI : MeasurableSpace α := m
  have hg' : Measurable g := hg
  have h := (hg'.indicator (measurableSet_Icc.prod MeasurableSet.univ :
    MeasurableSet (Icc a b ×ˢ (univ : Set α)))).lintegral_prod_left' (μ := volume)
  have heq : (fun x => ∫⁻ r in Icc a b, g (r, x)) =
      fun x => ∫⁻ r, (Icc a b ×ˢ (univ : Set α)).indicator g (r, x) := by
    funext x
    rw [← lintegral_indicator measurableSet_Icc]
    congr 1
    funext r
    by_cases hr : r ∈ Icc a b <;> simp [indicator, hr, mem_prod]
  rw [heq]; exact h

lemma joint_sq {α : Type} (m : MeasurableSpace α) {f : ℝ × α → ℝ}
    (hf : StronglyMeasurable[(borel ℝ).prod m] f) :
    Measurable[(borel ℝ).prod m] (fun p => ‖f p‖ₑ ^ 2) := by
  letI : MeasurableSpace α := m
  have h : StronglyMeasurable f := hf
  exact h.measurable.enorm.pow_const 2

/-- The remaining energy `∫_s^T |Z_r|² dr` of an `𝔽`-progressive `Z` is `𝓕_T`-measurable. -/
lemma energy_meas {𝓕 : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ} (hZ : IsStronglyProgressive 𝓕 Z)
    (s : ℝ) (T : ℝ≥0) :
    Measurable[𝓕 T] (fun ω => ∫⁻ r in Icc s (T : ℝ), ‖Z r.toNNReal ω‖ₑ ^ 2) := by
  have he : Measurable[(borel ℝ).prod (𝓕 T), Subtype.instMeasurableSpace.prod (𝓕 T)]
      (fun p : ℝ × Ω => ((⟨min p.1.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic T),
        p.2)) := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_real_toNNReal.comp measurable_fst).min measurable_const |>.subtype_mk
    · exact measurable_snd
  have hj : Measurable[(borel ℝ).prod (𝓕 T)]
      (fun p : ℝ × Ω => ‖Z (min p.1.toNNReal T) p.2‖ₑ ^ 2) :=
    joint_sq (𝓕 T) ((hZ T).comp_measurable he)
  have h := lint_meas (𝓕 T) hj s T
  have heq : (fun ω => ∫⁻ r in Icc s (T : ℝ), ‖Z r.toNNReal ω‖ₑ ^ 2) =
      fun ω => ∫⁻ r in Icc s (T : ℝ), ‖Z (min r.toNNReal T) ω‖ₑ ^ 2 := by
    funext ω
    refine setLIntegral_congr_fun measurableSet_Icc (fun r hr => ?_)
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr.2)]
  rw [heq]; exact h

/-- **Concatenated sensitivity is admissible** (proof of Proposition 4.2 (ii), Step 1). If
`Z ∈ 𝒜^A_{t₁}` and `t ≤ t₁ ≤ T`, then `Z^δ = 0` on `[t, t₁)`, `Z` on `[t₁, T]` is in `𝒜^A_t`. -/
theorem concat_AA {Θ : Type} (M : Model Θ) (S : Setting Ω) {t t₁ : ℝ≥0} (htt₁ : t ≤ t₁)
    (ht₁T : t₁ ≤ M.T) {Z : ℝ≥0 → Ω → ℝ} (hZ : M.IsAA S t₁ Z) :
    M.IsAA S t (fun r ω => if r < t₁ then 0 else Z r ω) := by
  have := S.isProb
  obtain ⟨hprog, K, hK⟩ := hZ
  refine ⟨fun i => ?_, K, fun s hts hsT A hA => ?_⟩
  · have hZi : StronglyMeasurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
        (fun p : Iic i × Ω => Z p.1 p.2) :=
      (hprog i).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (Q23.filt_anti S htt₁ i)))
    have hf : Measurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
        (fun p : Iic i × Ω => (p.1 : ℝ≥0)) :=
      measurable_subtype_coe.comp (@measurable_fst (Iic i) Ω _ (S.filt t i))
    have hset : MeasurableSet[Subtype.instMeasurableSpace.prod (S.filt t i)]
        {p : Iic i × Ω | (p.1 : ℝ≥0) < t₁} :=
      measurableSet_lt (f := fun p : Iic i × Ω => (p.1 : ℝ≥0)) (g := fun _ => t₁) hf measurable_const
    exact StronglyMeasurable.ite hset stronglyMeasurable_const hZi
  · set s' := max s t₁ with hs'
    have hs'T : s' ≤ M.T := max_le hsT ht₁T
    have heq : ∀ ω, ∫⁻ r in Icc (s : ℝ) M.T,
        ‖(fun r ω => if r < t₁ then (0 : ℝ) else Z r ω) r.toNNReal ω‖ₑ ^ 2 =
        ∫⁻ r in Icc (s' : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 := by
      intro ω
      have hsub : Icc (s' : ℝ) M.T ⊆ Icc (s : ℝ) M.T :=
        Icc_subset_Icc_left (by exact_mod_cast le_max_left s t₁)
      rw [← inter_eq_left.2 hsub,
        ← setLIntegral_indicator (measurableSet_Icc : MeasurableSet (Icc (s' : ℝ) M.T))]
      refine setLIntegral_congr_fun (measurableSet_Icc : MeasurableSet (Icc (s : ℝ) M.T))
        (fun r hr => ?_)
      have hr0 : 0 ≤ r := (NNReal.coe_nonneg s).trans hr.1
      by_cases h : r < t₁
      · have h' : r.toNNReal < t₁ := (Real.toNNReal_lt_iff_lt_coe hr0).2 h
        have hn : r ∉ Icc (s' : ℝ) M.T := fun hm => by
          have : (t₁ : ℝ) ≤ s' := by exact_mod_cast le_max_right s t₁
          linarith [hm.1]
        simp only [if_pos h', indicator_of_notMem hn, enorm_zero]
        norm_num
      · have h' : ¬ r.toNNReal < t₁ := fun hlt => h ((Real.toNNReal_lt_iff_lt_coe hr0).1 hlt)
        have hm : r ∈ Icc (s' : ℝ) M.T := by
          refine ⟨?_, hr.2⟩
          rw [hs', NNReal.coe_max]
          exact max_le hr.1 (not_lt.1 h)
        simp only [if_neg h', indicator_of_mem hm]
    have hYm : Measurable[futσ S t₁]
        (fun ω => ∫⁻ r in Icc (s' : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2) :=
      (energy_meas hprog (s' : ℝ) M.T).mono (filt_fut S t₁ M.T) le_rfl
    have h2 := Q42i.indep_bmo (past_le S t₁) (filt_fut S t₁ s') (fut_le S t₁)
      (indep_past_fut S t₁) hYm ENNReal.ofReal_ne_top
      (fun A' hA' => hK s' (le_max_right _ _) hs'T A' hA')
    calc _ = ∫⁻ ω in A, (∫⁻ r in Icc (s' : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2) ∂S.P :=
          lintegral_congr (fun ω => heq ω)
      _ ≤ _ := h2 A (filt_split S htt₁ (le_max_left s t₁) A hA)

end Q42j
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q42k

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- **The concatenated contract is admissible** (proof of Proposition 4.2 (ii), Step 1, p. 23).
Let `t ≤ t₁ ≤ T`, let `η⁰` be a deterministic, measurable, bounded (`η⁰ ≤ C₀`) payment on `[t, t₁)`
with `f(θ; ·, η⁰)` integrable on `[t, t₁]`, and let `(η, Z) ∈ 𝒜^θ_{t₁, x₁}` with
`x₁ = x − ∫_t^{t₁} f(θ; r, η⁰_r) dr` (with continuous version `J¹` of `∫ Z dB`). Then the
concatenation `(η^δ, Z^δ) = (η⁰, 0)` on `[t, t₁)`, `(η, Z)` on `[t₁, T]` is in `𝒜^θ_{t,x}`, with
continuous version `J_s = J¹_{s∨t₁} − J¹_{t₁}` of `∫ Z^δ dB`. -/
theorem concat_InA (hM : M.A22) (S : Setting Ω) {t t₁ : ℝ≥0} (htt₁ : t ≤ t₁) (ht₁T : t₁ ≤ M.T)
    (x : ℝ) (η₀ : ℝ≥0 → ℝ) (hη₀m : Measurable η₀)
    (hη₀b : ∃ K₀ : ℝ, ∀ r : ℝ≥0, t ≤ r → r < t₁ → -K₀ ≤ η₀ r ∧ η₀ r ≤ M.C₀)
    (h₀ : IntegrableOn (fun r : ℝ => M.f θ r (η₀ r.toNNReal)) (Icc (t : ℝ) t₁))
    {η Z J₁ : ℝ≥0 → Ω → ℝ}
    (hA : M.InAWith S θ t₁ (x - ∫ r in Icc (t : ℝ) t₁, M.f θ r (η₀ r.toNNReal)) η Z J₁) :
    M.InAWith S θ t x (fun r ω => if r < t₁ then η₀ r else η r ω)
      (fun r ω => if r < t₁ then 0 else Z r ω) (fun s ω => J₁ (max s t₁) ω - J₁ t₁ ω) := by
  obtain ⟨⟨hprogη, K, hK⟩, hAA, hSI, hae⟩ := hA
  obtain ⟨K₀, hK₀⟩ := hη₀b
  have htt₁' : (t : ℝ) ≤ t₁ := by exact_mod_cast htt₁
  have ht₁T' : (t₁ : ℝ) ≤ M.T := by exact_mod_cast ht₁T
  refine ⟨⟨fun i => ?_, max K K₀, fun s hts hsT ω => ?_⟩, Q42j.concat_AA M S htt₁ ht₁T hAA,
    Q42h.concat_stochInt M S htt₁ ht₁T hSI, ?_⟩
  · -- progressive measurability
    have hηi : StronglyMeasurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
        (fun p : Iic i × Ω => η p.1 p.2) :=
      (hprogη i).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (Q23.filt_anti S htt₁ i)))
    have hfst : Measurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
        (fun p : Iic i × Ω => (p.1 : ℝ≥0)) :=
      measurable_subtype_coe.comp (@measurable_fst (Iic i) Ω _ (S.filt t i))
    have h0i : StronglyMeasurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
        (fun p : Iic i × Ω => η₀ p.1) := (hη₀m.comp hfst).stronglyMeasurable
    have hset : MeasurableSet[Subtype.instMeasurableSpace.prod (S.filt t i)]
        {p : Iic i × Ω | (p.1 : ℝ≥0) < t₁} :=
      measurableSet_lt (f := fun p : Iic i × Ω => (p.1 : ℝ≥0)) (g := fun _ => t₁) hfst
        measurable_const
    exact StronglyMeasurable.ite hset h0i hηi
  · -- bounds
    by_cases h : s < t₁
    · simp only [if_pos h]
      obtain ⟨h1, h2⟩ := hK₀ s hts h
      exact ⟨le_trans (neg_le_neg (le_max_right K K₀)) h1, h2⟩
    · simp only [if_neg h]
      obtain ⟨h1, h2⟩ := hK s (not_lt.1 h) hsT ω
      exact ⟨le_trans (neg_le_neg (le_max_left K K₀)) h1, h2⟩
  · filter_upwards [hae] with ω ⟨hint, hfwd⟩
    set dc := M.drift θ (fun r ω => if r < t₁ then η₀ r else η r ω)
      (fun r ω => if r < t₁ then 0 else Z r ω) ω with hdc
    have h1 : ∀ r ∈ Ico (t : ℝ) t₁, dc r = M.f θ r (η₀ r.toNNReal) := by
      intro r hr
      have hr0 : 0 ≤ r := (NNReal.coe_nonneg t).trans hr.1
      have hlt : r.toNNReal < t₁ := (Real.toNNReal_lt_iff_lt_coe hr0).2 hr.2
      simp only [hdc, Model.drift, if_pos hlt]
      rw [L34.H_zero M hM θ ⟨hr0, by linarith [hr.2]⟩, add_zero]
    have h2 : ∀ r ∈ Icc (t₁ : ℝ) M.T, dc r = M.drift θ η Z ω r := by
      intro r hr
      have hr0 : 0 ≤ r := (NNReal.coe_nonneg _).trans hr.1
      have hge : ¬ r.toNNReal < t₁ := not_lt.2 ((Real.le_toNNReal_iff_coe_le hr0).2 hr.1)
      simp only [hdc, Model.drift, if_neg hge]
    have hi1 : IntegrableOn dc (Ico (t : ℝ) t₁) :=
      (h₀.mono_set Ico_subset_Icc_self).congr_fun (fun r hr => (h1 r hr).symm) measurableSet_Ico
    have hi2 : IntegrableOn dc (Icc (t₁ : ℝ) M.T) :=
      hint.congr_fun (fun r hr => (h2 r hr).symm) measurableSet_Icc
    refine ⟨?_, ?_⟩
    · rw [← Ico_union_Icc_eq_Icc htt₁' ht₁T']
      exact hi1.union hi2
    · have hJ : (fun s ω => J₁ (max s t₁) ω - J₁ t₁ ω) t₁ ω =
          (fun s ω => J₁ (max s t₁) ω - J₁ t₁ ω) t ω := by
        simp only [max_self, max_eq_right htt₁]
      rw [Q42f.concat_fwd M θ hM t t₁ htt₁ x η₀ η Z _ ω h₀ hJ M.T ht₁T le_rfl hint]
      rw [← hfwd]
      simp only [Model.fwd, max_self, max_eq_left ht₁T, sub_self, sub_zero]

end Q42k
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace StopJ

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma le_prog {𝓕 : Filtration ℝ≥0 mΩ} {G G' : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (hG' : IsStronglyProgressive 𝓕 G') {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[𝓕 s] {ω | τ ω ≤ s}) :
    IsStronglyProgressive 𝓕 (fun s ω => if s ≤ τ ω then G s ω else G' s ω) := by
  intro i
  have hm0 := StopH.min_meas hτ i
  let _ : MeasurableSpace Ω := 𝓕 i
  have hS : MeasurableSet {q : Iic i × Ω | (q.1 : ℝ≥0) ≤ τ q.2} := by
    have : {q : Iic i × Ω | (q.1 : ℝ≥0) ≤ τ q.2} =
        {q : Iic i × Ω | (q.1 : ℝ≥0) ≤ min (τ q.2) i} := by
      ext q; simp only [mem_setOf_eq, le_min_iff]
      exact ⟨fun h => ⟨h, q.1.2⟩, fun h => h.1⟩
    rw [this]
    have hm : Measurable (fun ω => min (τ ω) i) := hm0
    exact measurableSet_le (measurable_subtype_coe.comp measurable_fst) (hm.comp measurable_snd)
  exact StronglyMeasurable.ite hS (hG i) (hG' i)

/-- Itô integrals only depend on the integrand up to `ds`-null sets, path by path. -/
lemma ito_congr {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {W H H' J : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral 𝓕 P T W H J) (hH' : IsStronglyProgressive 𝓕 H')
    (hae : ∀ ω, ∀ᵐ r ∂(volume.restrict (Icc (0:ℝ) T)), H' r.toNNReal ω = H r.toNNReal ω) :
    IsItoIntegral 𝓕 P T W H' J := by
  obtain ⟨⟨-, hL⟩, hJa, Hs, hconv, hconvJ⟩ := hJ
  refine ⟨⟨hH', ?_⟩, hJa, Hs, ?_, hconvJ⟩
  · refine lt_of_le_of_lt (le_of_eq ?_) hL
    refine lintegral_congr fun ω => lintegral_congr_ae ?_
    filter_upwards [hae ω] with r hr
    rw [hr]
  · refine hconv.congr fun m => lintegral_congr fun ω => lintegral_congr_ae ?_
    filter_upwards [hae ω] with r hr
    rw [hr]

lemma pt {t s a : ℝ≥0} (z : ℝ) (hst : s ≠ t) :
    (if t ≤ s then (if s ≤ a then z else 0) else 0) =
      (if t < s ∧ s ≤ a then (if t ≤ s then z else 0) else 0) := by
  by_cases h1 : t ≤ s
  · have h2 : t < s := lt_of_le_of_ne h1 (Ne.symm hst)
    by_cases h3 : s ≤ a <;> simp [h1, h2, h3]
  · have h2 : ¬ t < s := fun h => h1 h.le
    simp [h1, h2]

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- **Stopping a contract at the upper barrier** (proof of Proposition 4.2 (i), the branch
`1_{τ = τ̄}(C₀, 0)` of (4.15), p. 21). Let `(η, Z) ∈ 𝒜^θ_{t,x}` with continuous version `J` of
`∫ Z dB`, and let `τ ∈ [t, T]` be an `𝔽^t`-stopping time at which the agent's continuation value sits
on the upper barrier, `𝒳_τ = L̄^θ_τ` a.s. Then the contract `(η, Z)` on `[t, τ]`, `(C₀, 0)` after `τ`,
is again in `𝒜^θ_{t,x}`, with continuous version `J'_s = J_{τ ∧ ((s ∨ t) ∧ T)} − J_t` of its
stochastic integral. -/
theorem stop_upper_InA (hM : M.A22) (S : Setting Ω) {t : ℝ≥0} (htT : t < M.T) {x : ℝ}
    {η Z J : ℝ≥0 → Ω → ℝ} (hA : M.InAWith S θ t x η Z J) {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω ≤ s}) (hτt : ∀ ω, t ≤ τ ω)
    (hτT : ∀ ω, τ ω ≤ M.T)
    (hhit : ∀ᵐ ω ∂S.P, M.fwd θ t x η Z J (τ ω) ω = M.Lbar θ (τ ω)) :
    ∃ J', M.InAWith S θ t x (fun s ω => if s ≤ τ ω then η s ω else M.C₀)
        (fun s ω => if s ≤ τ ω then Z s ω else 0) J' ∧
      ∀ᵐ ω ∂S.P, ∀ s, J' s ω = J (min (τ ω) (min (max s t) M.T)) ω - J t ω := by
  obtain ⟨⟨hpη, K, hK⟩, ⟨hpZ, KZ, hKZ⟩, ⟨hJI, hJc⟩, hae⟩ := hA
  obtain ⟨J', hJ', hJ'eq⟩ := StopI.stop_version S htT hJI hJc hτ hτt hτT
  have hC0 := hM.C₀_pos
  -- the integrand of the new stochastic integral
  have hst_eq : startAt t (fun s ω => if s ≤ τ ω then Z s ω else 0) =
      fun s ω => if s ≤ τ ω then startAt t Z s ω else 0 := by
    funext s ω; simp only [startAt]; split_ifs <;> rfl
  have hSI : IsItoIntegral (S.filt t) S.P M.T S.B
      (startAt t (fun s ω => if s ≤ τ ω then Z s ω else 0)) J' := by
    refine ito_congr hJ' ?_ fun ω => ?_
    · rw [hst_eq]; exact le_prog hJI.1.1 (fun _ => stronglyMeasurable_const) hτ
    · have h1 : ∀ᵐ r ∂(volume : Measure ℝ), r ∉ ({(t : ℝ)} : Set ℝ) :=
        measure_eq_zero_iff_ae_notMem.1 (measure_singleton _)
      filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_Icc] with r hr hr0
      have hne : r.toNNReal ≠ t := by
        intro h; apply hr; rw [mem_singleton_iff, ← h, Real.coe_toNNReal _ hr0.1]
      simp only [startAt]
      exact pt (Z r.toNNReal ω) hne
  refine ⟨J', ⟨⟨le_prog hpη (fun _ => stronglyMeasurable_const) hτ, max K 0,
      fun s hts hsT ω => ?_⟩, ⟨le_prog hpZ (fun _ => stronglyMeasurable_const) hτ, KZ,
      fun s hts hsT A hA => ?_⟩, ⟨hSI, ?_⟩, ?_⟩, hJ'eq⟩
  · -- bounds on the payment
    dsimp only
    split_ifs
    · obtain ⟨h1, h2⟩ := hK s hts hsT ω
      exact ⟨le_trans (neg_le_neg (le_max_left K 0)) h1, h2⟩
    · exact ⟨by linarith [le_max_right K 0], le_rfl⟩
  · -- energy bound
    refine le_trans (lintegral_mono fun ω => lintegral_mono fun r => ?_) (hKZ s hts hsT A hA)
    dsimp only
    split_ifs
    · exact le_rfl
    · simp
  · -- continuity
    filter_upwards [hJ'eq, hJc] with ω h1 h2
    have hmap : MapsTo (fun s : ℝ≥0 => min (τ ω) (min (max s t) M.T)) (Icc t M.T) (Icc t M.T) :=
      fun s _ => ⟨le_min (hτt ω) (le_min (le_max_right _ _) htT.le),
        (min_le_right _ _).trans (min_le_right _ _)⟩
    have hc : Continuous (fun s : ℝ≥0 => min (τ ω) (min (max s t) M.T)) :=
      continuous_const.min ((continuous_id.max continuous_const).min continuous_const)
    exact ((h2.comp hc.continuousOn hmap).sub continuousOn_const).congr fun s _ => h1 s
  · -- integrability of the drift and the terminal condition
    filter_upwards [hae, hhit, hJ'eq] with ω ⟨hint, hfwd⟩ hh hj
    set a : ℝ := (τ ω : ℝ) with ha_def
    have ht' : (t : ℝ) ≤ a := by exact_mod_cast hτt ω
    have ha' : a ≤ M.T := by exact_mod_cast hτT ω
    have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
    set dc := M.drift θ (fun s ω => if s ≤ τ ω then η s ω else M.C₀)
      (fun s ω => if s ≤ τ ω then Z s ω else 0) ω with hdc
    have e1 : ∀ r ∈ Icc (t : ℝ) a, dc r = M.drift θ η Z ω r := by
      intro r hr
      have hr0 : 0 ≤ r := ht0.trans hr.1
      have hle : r.toNNReal ≤ τ ω := (Real.toNNReal_le_iff_le_coe).2 hr.2
      simp only [hdc, Model.drift, if_pos hle]
    have e2 : ∀ r ∈ Ioc a M.T, dc r = M.f θ r M.C₀ := by
      intro r hr
      have hr0 : 0 ≤ r := (NNReal.coe_nonneg _).trans hr.1.le
      have hgt : ¬ r.toNNReal ≤ τ ω := by
        rw [Real.toNNReal_le_iff_le_coe]; exact not_le.2 hr.1
      simp only [hdc, Model.drift, if_neg hgt]
      rw [L34.H_zero M hM θ ⟨hr0, hr.2⟩, add_zero]
    have hi1 : IntegrableOn dc (Icc (t : ℝ) a) :=
      (hint.mono_set (Icc_subset_Icc_right ha')).congr_fun (fun r hr => (e1 r hr).symm)
        measurableSet_Icc
    have hi2 : IntegrableOn dc (Ioc a M.T) :=
      ((L34.intOn_fC₀ M θ hM (ht0.trans ht') le_rfl).mono_set Ioc_subset_Icc_self).congr_fun
        (fun r hr => (e2 r hr).symm) measurableSet_Ioc
    have hdisj : Disjoint (Icc (t : ℝ) a) (Ioc a M.T) :=
      (Set.Iic_disjoint_Ioi le_rfl).mono Icc_subset_Iic_self Ioc_subset_Ioi_self
    refine ⟨?_, ?_⟩
    · rw [← Icc_union_Ioc_eq_Icc ht' ha']; exact hi1.union hi2
    · have hsplit : ∫ r in Icc (t : ℝ) M.T, dc r =
          (∫ r in Icc (t : ℝ) a, M.drift θ η Z ω r) + ∫ r in Ioc a M.T, M.f θ r M.C₀ := by
        rw [← Icc_union_Ioc_eq_Icc ht' ha', setIntegral_union hdisj measurableSet_Ioc hi1 hi2,
          setIntegral_congr_fun measurableSet_Icc e1, setIntegral_congr_fun measurableSet_Ioc e2]
      have hL : M.Lbar θ a = ∫ r in Ioc a M.T, M.f θ r M.C₀ := by
        unfold Model.Lbar; rw [intervalIntegral.integral_of_le ha']
      have hjT := hj M.T
      have hjt := hj t
      rw [max_eq_left htT.le, min_self, min_eq_left (hτT ω)] at hjT
      rw [max_self, min_eq_left htT.le, min_eq_right (hτt ω), sub_self] at hjt
      unfold Model.fwd at hh ⊢
      rw [← hdc, hsplit, hjT, hjt]
      rw [← hL]
      linarith

end StopJ
end DynPrincipalAgent.HJB



open MeasureTheory Set Filter Topology
open scoped NNReal

namespace DynPrincipalAgent.HJB
set_option linter.unusedSectionVars false

namespace LB

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ)

lemma Λ_pos (hM : M.A22) : 0 < M.Λ₀ := lt_of_lt_of_le one_pos hM.Λ₀_ge_one

lemma fC_meas (hM : M.A22) (θ : Θ) : Measurable (fun s => M.f θ s M.C₀) :=
  hM.f_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

lemma fC_bounds (hM : M.A22) (θ : Θ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) M.T) :
    -M.Λ₀ ≤ M.f θ r M.C₀ ∧ M.f θ r M.C₀ ≤ -(1 / M.Λ₀) := by
  have h1 := hM.f_le θ r hr M.C₀ le_rfl
  have h2 := hM.f_C₀_ge θ r hr
  refine ⟨h2, ?_⟩
  have : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
  linarith

lemma fC_ii (hM : M.A22) (θ : Θ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ M.T) :
    IntervalIntegrable (fun s => M.f θ s M.C₀) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := M.Λ₀) (by simp)
    (fC_meas M hM θ).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun r hr => ?_
  have := fC_bounds M hM θ ⟨le_trans ha hr.1, le_trans hr.2 hb⟩
  have hp : 0 < 1 / M.Λ₀ := by have := Λ_pos M hM; positivity
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]

lemma Lbar_sub (hM : M.A22) (θ : Θ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ M.T) :
    M.Lbar θ t - M.Lbar θ s = -∫ r in s..t, M.f θ r M.C₀ := by
  unfold Model.Lbar
  rw [← intervalIntegral.integral_add_adjacent_intervals (fC_ii M hM θ hs hst ht)
    (fC_ii M hM θ (le_trans hs hst) ht le_rfl)]
  ring

theorem Lbar_bilip (hM : M.A22) (θ : Θ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ M.T) :
    (t - s) / M.Λ₀ ≤ M.Lbar θ t - M.Lbar θ s ∧ M.Lbar θ t - M.Lbar θ s ≤ M.Λ₀ * (t - s) := by
  rw [Lbar_sub M hM θ hs hst ht]
  have hi := fC_ii M hM θ hs hst ht
  have hb : ∀ r ∈ Icc s t, -M.Λ₀ ≤ M.f θ r M.C₀ ∧ M.f θ r M.C₀ ≤ -(1 / M.Λ₀) :=
    fun r hr => fC_bounds M hM θ ⟨le_trans hs hr.1, le_trans hr.2 ht⟩
  have up : (∫ r in s..t, M.f θ r M.C₀) ≤ ∫ r in s..t, -(1 / M.Λ₀) :=
    intervalIntegral.integral_mono_on hst hi intervalIntegrable_const fun r hr => (hb r hr).2
  have lo : (∫ r in s..t, -M.Λ₀) ≤ ∫ r in s..t, M.f θ r M.C₀ :=
    intervalIntegral.integral_mono_on hst intervalIntegrable_const hi fun r hr => (hb r hr).1
  simp only [intervalIntegral.integral_const, smul_eq_mul] at up lo
  constructor
  · have : (t - s) / M.Λ₀ = (t - s) * (1 / M.Λ₀) := by ring
    linarith
  · linarith

end LB
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace StopK

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

lemma Lbar_contOn (hM : M.A22) : ContinuousOn (fun s => M.Lbar θ s) (Icc 0 M.T) := by
  have hT : (0 : ℝ) ≤ M.T := NNReal.coe_nonneg _
  have hi : IntegrableOn (fun r => M.f θ r M.C₀) (uIcc 0 M.T) := by
    rw [uIcc_of_le hT]; exact L34.intOn_fC₀ M θ hM le_rfl le_rfl
  have hprim := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le hT] at hprim
  have heq : EqOn (fun s => M.Lbar θ s)
      (fun s => M.Lbar θ 0 - ∫ r in (0:ℝ)..s, M.f θ r M.C₀) (Icc 0 M.T) := by
    intro s hs
    simp only
    have := LB.Lbar_sub M hM θ le_rfl hs.1 hs.2
    linarith
  exact (continuousOn_const.sub hprim).congr heq

lemma Lbar_meas (hM : M.A22) : Measurable (fun a : ℝ≥0 => M.Lbar θ ((min a M.T : ℝ≥0) : ℝ)) := by
  have hc : Continuous (fun a : ℝ≥0 => ((min a M.T : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.comp (continuous_id.min continuous_const)
  exact ((Lbar_contOn M θ hM).comp_continuous hc fun a =>
    ⟨NNReal.coe_nonneg _, by exact_mod_cast min_le_right a M.T⟩).measurable

lemma gI_meas (hM : M.A22) (n : ℕ) :
    Measurable (fun r : ℝ => if r ∈ Icc (0:ℝ) M.T then M.If θ r (M.f θ r M.C₀ - n) else 0) := by
  apply measurable_of_Iic
  intro a
  have : (fun r : ℝ => if r ∈ Icc (0:ℝ) M.T then M.If θ r (M.f θ r M.C₀ - n) else 0) ⁻¹' Iic a =
      (Icc (0:ℝ) M.T ∩ {s | M.If θ s (M.f θ s M.C₀ - n) ≤ a}) ∪
        ((Icc (0:ℝ) M.T)ᶜ ∩ {_s | (0:ℝ) ≤ a}) := by
    ext s
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff, mem_setOf_eq]
    split_ifs <;> tauto
  rw [this]
  refine MeasurableSet.union ?_ (measurableSet_Icc.compl.inter
    (by by_cases h : (0:ℝ) ≤ a <;> simp [h]))
  exact L34.If_measSet M θ hM _ measurableSet_Icc subset_rfl _
    ((L34.f_meas_s M θ hM).sub measurable_const)
    (fun s _ => by show M.f θ s M.C₀ - (n:ℝ) ≤ M.f θ s M.C₀; linarith [Nat.cast_nonneg (α := ℝ) n]) a

/-- The contract (3.6) as a function of `(start time, start value, time)`, clamped beyond `T`. -/
noncomputable def E (n : ℕ) (p : ℝ≥0 × ℝ × ℝ≥0) : ℝ :=
  if (p.2.2 : ℝ) ≤ M.T then
    (if ((min p.1 M.T : ℝ≥0) : ℝ) ≤ p.2.2 ∧
        (p.2.2 : ℝ) < ((min p.1 M.T : ℝ≥0) : ℝ) + (M.Lbar θ ((min p.1 M.T : ℝ≥0) : ℝ) - p.2.1) / n
      then (if (p.2.2 : ℝ) ∈ Icc (0:ℝ) M.T then M.If θ p.2.2 (M.f θ p.2.2 M.C₀ - n) else 0)
      else if ((min p.1 M.T : ℝ≥0) : ℝ) +
          (M.Lbar θ ((min p.1 M.T : ℝ≥0) : ℝ) - p.2.1) / n ≤ p.2.2 ∧ (p.2.2 : ℝ) ≤ M.T
        then M.C₀ else 0)
  else M.C₀

lemma E_meas (hM : M.A22) (n : ℕ) : Measurable (E M θ n) := by
  have ha : Measurable (fun p : ℝ≥0 × ℝ × ℝ≥0 => ((min p.1 M.T : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (measurable_fst.min measurable_const)
  have hr : Measurable (fun p : ℝ≥0 × ℝ × ℝ≥0 => ((p.2.2 : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (measurable_snd.snd)
  have hb : Measurable (fun p : ℝ≥0 × ℝ × ℝ≥0 => p.2.1) := measurable_snd.fst
  have hL : Measurable (fun p : ℝ≥0 × ℝ × ℝ≥0 => M.Lbar θ ((min p.1 M.T : ℝ≥0) : ℝ)) :=
    (Lbar_meas M θ hM).comp measurable_fst
  have he : Measurable (fun p : ℝ≥0 × ℝ × ℝ≥0 =>
      ((min p.1 M.T : ℝ≥0) : ℝ) + (M.Lbar θ ((min p.1 M.T : ℝ≥0) : ℝ) - p.2.1) / n) :=
    ha.add ((hL.sub hb).div_const _)
  unfold E
  refine Measurable.ite (measurableSet_le hr measurable_const) ?_ measurable_const
  refine Measurable.ite ((measurableSet_le ha hr).inter (measurableSet_lt hr he))
    ((gI_meas M θ hM n).comp hr) ?_
  exact Measurable.ite ((measurableSet_le he hr).inter (measurableSet_le hr measurable_const))
    measurable_const measurable_const

lemma E_eq (n : ℕ) {a r : ℝ≥0} (b : ℝ) (har : a ≤ r) (hr : (r : ℝ) ≤ M.T) :
    E M θ n (a, b, r) = M.eta36 θ a b n r := by
  have haT : min a M.T = a := min_eq_left (le_trans har (by exact_mod_cast hr))
  unfold E Model.eta36
  simp only [haT, if_pos hr]
  have hmem : (r : ℝ) ∈ Icc (0:ℝ) M.T := ⟨NNReal.coe_nonneg _, hr⟩
  simp only [if_pos hmem]

lemma eta36_bounds (hM : M.A22) (n : ℕ) (a : ℝ≥0) (b : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    -Real.sqrt (2 * M.Λ₀ * n) ≤ M.eta36 θ a b n s ∧ M.eta36 θ a b n s ≤ M.C₀ := by
  have hC := hM.C₀_pos
  have hsq0 := Real.sqrt_nonneg (2 * M.Λ₀ * n)
  unfold Model.eta36
  split_ifs
  · have hy : M.f θ s M.C₀ - n ≤ M.f θ s M.C₀ := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsq := L34.If_sq M hM θ hs hy
    rw [show M.f θ s M.C₀ - (M.f θ s M.C₀ - n) = (n:ℝ) by ring] at hsq
    have h3 := Real.le_sqrt_of_sq_le hsq
    exact ⟨by linarith, (L34.If_spec M hM θ hs hy).1⟩
  · exact ⟨by linarith, le_rfl⟩
  · exact ⟨by linarith, hC.le⟩

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- **Remark 3.5 (random version of Lemma 3.4), p. 14.** Let `(η, Z) ∈ 𝒜^θ_{t,x}` with continuous
version `J` of `∫ Z dB`, `τ ∈ [t, T]` an `𝔽^t`-stopping time, and `ξ` a version of `𝒳_τ` such that
`1_{τ < s} ξ` is progressive. If, almost surely, `ξ = 𝒳_τ ≤ L̄^θ_τ` and `ε_n = (L̄^θ_τ − ξ)/n` fits
before `T`, then the concatenation
`(η̃, Z̃) = (η, Z) 1_{[t, τ]} + (η^{θ; τ, 𝒳_τ}, 0) 1_{(τ, T]}`, with `η^{θ;τ,𝒳_τ}` the contract (3.6),
is in `𝒜^θ_{t,x}`. -/
theorem rem35_core (hM : M.A22) (S : Setting Ω) {t : ℝ≥0} (htT : t < M.T) {x : ℝ}
    {η Z J : ℝ≥0 → Ω → ℝ} (hA : M.InAWith S θ t x η Z J) {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω ≤ s}) (hτt : ∀ ω, t ≤ τ ω)
    (hτT : ∀ ω, τ ω ≤ M.T) {ξ : Ω → ℝ}
    (hξ : ∀ i, StronglyMeasurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
      (fun q : Iic i × Ω => if τ q.2 < (q.1 : ℝ≥0) then ξ q.2 else 0))
    (n : ℕ) (hn : 0 < n)
    (hε : ∀ᵐ ω ∂S.P, M.fwd θ t x η Z J (τ ω) ω = ξ ω ∧ ξ ω ≤ M.Lbar θ (τ ω) ∧
      (τ ω : ℝ) + (M.Lbar θ (τ ω) - ξ ω) / n ≤ M.T) :
    ∃ J', M.InAWith S θ t x
        (fun s ω => if s ≤ τ ω then η s ω else
          if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
        (fun s ω => if s ≤ τ ω then Z s ω else 0) J' ∧
      ∀ᵐ ω ∂S.P, ∀ s, J' s ω = J (min (τ ω) (min (max s t) M.T)) ω - J t ω := by
  obtain ⟨⟨hpη, K, hK⟩, ⟨hpZ, KZ, hKZ⟩, ⟨hJI, hJc⟩, hae⟩ := hA
  obtain ⟨J', hJ', hJ'eq⟩ := StopI.stop_version S htT hJI hJc hτ hτt hτT
  have hC0 := hM.C₀_pos
  have hst_eq : startAt t (fun s ω => if s ≤ τ ω then Z s ω else 0) =
      fun s ω => if s ≤ τ ω then startAt t Z s ω else 0 := by
    funext s ω; simp only [startAt]; split_ifs <;> rfl
  have hSI : IsItoIntegral (S.filt t) S.P M.T S.B
      (startAt t (fun s ω => if s ≤ τ ω then Z s ω else 0)) J' := by
    refine StopJ.ito_congr hJ' ?_ fun ω => ?_
    · rw [hst_eq]; exact StopJ.le_prog hJI.1.1 (fun _ => stronglyMeasurable_const) hτ
    · have h1 : ∀ᵐ r ∂(volume : Measure ℝ), r ∉ ({(t : ℝ)} : Set ℝ) :=
        measure_eq_zero_iff_ae_notMem.1 (measure_singleton _)
      filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_Icc] with r hr hr0
      have hne : r.toNNReal ≠ t := by
        intro h; apply hr; rw [mem_singleton_iff, ← h, Real.coe_toNNReal _ hr0.1]
      simp only [startAt]
      exact StopJ.pt (Z r.toNNReal ω) hne
  -- progressive measurability of the concatenated payment
  have hprog : IsStronglyProgressive (S.filt t) (fun s ω => if s ≤ τ ω then η s ω else
      if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀) := by
    intro i
    have hm0 := StopH.min_meas hτ i
    have hξi := hξ i
    have hηi := hpη i
    have hEm := E_meas M θ hM n
    let _ : MeasurableSpace Ω := S.filt t i
    have hS : MeasurableSet {q : Iic i × Ω | (q.1 : ℝ≥0) ≤ τ q.2} := by
      have : {q : Iic i × Ω | (q.1 : ℝ≥0) ≤ τ q.2} =
          {q : Iic i × Ω | (q.1 : ℝ≥0) ≤ min (τ q.2) i} := by
        ext q; simp only [mem_setOf_eq, le_min_iff]
        exact ⟨fun h => ⟨h, q.1.2⟩, fun h => h.1⟩
      rw [this]
      have hm : Measurable (fun ω => min (τ ω) i) := hm0
      exact measurableSet_le (measurable_subtype_coe.comp measurable_fst) (hm.comp measurable_snd)
    have hm : Measurable (fun ω => min (τ ω) i) := hm0
    have hξm : Measurable (fun q : Iic i × Ω => if τ q.2 < (q.1 : ℝ≥0) then ξ q.2 else 0) :=
      hξi.measurable
    have hE : StronglyMeasurable (fun q : Iic i × Ω =>
        E M θ n (min (τ q.2) i, (if τ q.2 < (q.1 : ℝ≥0) then ξ q.2 else 0), (q.1 : ℝ≥0))) :=
      (hEm.comp ((hm.comp measurable_snd).prodMk
        (hξm.prodMk (measurable_subtype_coe.comp measurable_fst)))).stronglyMeasurable
    have key : StronglyMeasurable (fun q : Iic i × Ω => if (q.1 : ℝ≥0) ≤ τ q.2 then η q.1 q.2
        else E M θ n (min (τ q.2) i, (if τ q.2 < (q.1 : ℝ≥0) then ξ q.2 else 0), (q.1 : ℝ≥0))) :=
      StronglyMeasurable.ite hS hηi hE
    have heq : (fun q : Iic i × Ω => if (q.1 : ℝ≥0) ≤ τ q.2 then η q.1 q.2
        else E M θ n (min (τ q.2) i, (if τ q.2 < (q.1 : ℝ≥0) then ξ q.2 else 0), (q.1 : ℝ≥0))) =
        (fun q : Iic i × Ω => if (q.1 : ℝ≥0) ≤ τ q.2 then η q.1 q.2 else
          if ((q.1 : ℝ≥0) : ℝ) ≤ M.T then M.eta36 θ (τ q.2) (ξ q.2) n (q.1 : ℝ≥0) else M.C₀) := by
      funext q
      by_cases h : (q.1 : ℝ≥0) ≤ τ q.2
      · simp only [if_pos h]
      · have hlt : τ q.2 < (q.1 : ℝ≥0) := not_le.1 h
        have hmin : min (τ q.2) i = τ q.2 := min_eq_left (hlt.le.trans q.1.2)
        simp only [if_neg h, hmin, if_pos hlt]
        by_cases hT : ((q.1 : ℝ≥0) : ℝ) ≤ M.T
        · rw [if_pos hT, E_eq M θ n (ξ q.2) hlt.le hT]
        · rw [if_neg hT]; unfold E; rw [if_neg hT]
    rw [heq] at key
    exact key
  refine ⟨J', ⟨⟨hprog, max K (Real.sqrt (2 * M.Λ₀ * n)), fun s hts hsT ω => ?_⟩,
      ⟨StopJ.le_prog hpZ (fun _ => stronglyMeasurable_const) hτ, KZ,
      fun s hts hsT A hA => ?_⟩, ⟨hSI, ?_⟩, ?_⟩, hJ'eq⟩
  · -- bounds on the payment
    dsimp only
    have hsT' : (s : ℝ) ≤ M.T := by exact_mod_cast hsT
    by_cases h : s ≤ τ ω
    · rw [if_pos h]
      obtain ⟨h1, h2⟩ := hK s hts hsT ω
      exact ⟨le_trans (neg_le_neg (le_max_left _ _)) h1, h2⟩
    · rw [if_neg h, if_pos hsT']
      obtain ⟨h1, h2⟩ := eta36_bounds M θ hM n (τ ω) (ξ ω) ⟨NNReal.coe_nonneg s, hsT'⟩
      exact ⟨le_trans (neg_le_neg (le_max_right _ _)) h1, h2⟩
  · -- energy bound
    refine le_trans (lintegral_mono fun ω => lintegral_mono fun r => ?_) (hKZ s hts hsT A hA)
    dsimp only
    split_ifs
    · exact le_rfl
    · simp
  · -- continuity
    filter_upwards [hJ'eq, hJc] with ω h1 h2
    have hmap : MapsTo (fun s : ℝ≥0 => min (τ ω) (min (max s t) M.T)) (Icc t M.T) (Icc t M.T) :=
      fun s _ => ⟨le_min (hτt ω) (le_min (le_max_right _ _) htT.le),
        (min_le_right _ _).trans (min_le_right _ _)⟩
    have hc : Continuous (fun s : ℝ≥0 => min (τ ω) (min (max s t) M.T)) :=
      continuous_const.min ((continuous_id.max continuous_const).min continuous_const)
    exact ((h2.comp hc.continuousOn hmap).sub continuousOn_const).congr fun s _ => h1 s
  · -- integrability of the drift and the terminal condition
    filter_upwards [hae, hε, hJ'eq] with ω ⟨hint, hfwd⟩ ⟨hX, hξL, hfit⟩ hj
    set a : ℝ := (τ ω : ℝ) with ha_def
    have ht' : (t : ℝ) ≤ a := by exact_mod_cast hτt ω
    have ha' : a ≤ M.T := by exact_mod_cast hτT ω
    have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
    have hfit' : (τ ω : ℝ) + L34.eps M θ (τ ω) (ξ ω) n ≤ M.T := hfit
    set dc := M.drift θ (fun s ω => if s ≤ τ ω then η s ω else
          if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
      (fun s ω => if s ≤ τ ω then Z s ω else 0) ω with hdc
    have e1 : ∀ r ∈ Icc (t : ℝ) a, dc r = M.drift θ η Z ω r := by
      intro r hr
      have hle : r.toNNReal ≤ τ ω := (Real.toNNReal_le_iff_le_coe).2 hr.2
      simp only [hdc, Model.drift, if_pos hle]
    have e2 : ∀ r ∈ Ioc a M.T, dc r = M.f θ r (M.eta36 θ (τ ω) (ξ ω) n r) := by
      intro r hr
      have hr0 : 0 ≤ r := (NNReal.coe_nonneg _).trans hr.1.le
      have hgt : ¬ r.toNNReal ≤ τ ω := by
        rw [Real.toNNReal_le_iff_le_coe]; exact not_le.2 hr.1
      simp only [hdc, Model.drift, if_neg hgt, Real.coe_toNNReal _ hr0, if_pos hr.2]
      rw [L34.H_zero M hM θ ⟨hr0, hr.2⟩, add_zero]
    have hi1 : IntegrableOn dc (Icc (t : ℝ) a) :=
      (hint.mono_set (Icc_subset_Icc_right ha')).congr_fun (fun r hr => (e1 r hr).symm)
        measurableSet_Icc
    have hiE : IntegrableOn (fun r => M.f θ r (M.eta36 θ (τ ω) (ξ ω) n r)) (Icc a M.T) :=
      L34.intOn_feta M θ (τ ω) (ξ ω) n hM hfit' le_rfl le_rfl
    have hi2 : IntegrableOn dc (Ioc a M.T) :=
      (hiE.mono_set Ioc_subset_Icc_self).congr_fun (fun r hr => (e2 r hr).symm) measurableSet_Ioc
    have hdisj : Disjoint (Icc (t : ℝ) a) (Ioc a M.T) :=
      (Set.Iic_disjoint_Ioi le_rfl).mono Icc_subset_Iic_self Ioc_subset_Ioi_self
    refine ⟨?_, ?_⟩
    · rw [← Icc_union_Ioc_eq_Icc ht' ha']; exact hi1.union hi2
    · have hsplit : ∫ r in Icc (t : ℝ) M.T, dc r =
          (∫ r in Icc (t : ℝ) a, M.drift θ η Z ω r) +
            ∫ r in Ioc a M.T, M.f θ r (M.eta36 θ (τ ω) (ξ ω) n r) := by
        rw [← Icc_union_Ioc_eq_Icc ht' ha', setIntegral_union hdisj measurableSet_Ioc hi1 hi2,
          setIntegral_congr_fun measurableSet_Icc e1, setIntegral_congr_fun measurableSet_Ioc e2]
      have hE2 : ∫ r in Ioc a M.T, M.f θ r (M.eta36 θ (τ ω) (ξ ω) n r) = ξ ω := by
        have hτT' : ((τ ω : ℝ≥0) : ℝ) ≤ M.T := by exact_mod_cast hτT ω
        rw [← integral_Icc_eq_integral_Ioc, ha_def,
          L34.int_f_eta M θ (τ ω) (ξ ω) n hM hξL hfit' hτT' le_rfl, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hτT', min_eq_right hfit']
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        unfold L34.eps
        unfold Model.Lbar
        field_simp
        ring
      have hjT := hj M.T
      have hjt := hj t
      rw [max_eq_left htT.le, min_self, min_eq_left (hτT ω)] at hjT
      rw [max_self, min_eq_left htT.le, min_eq_right (hτt ω), sub_self] at hjt
      unfold Model.fwd at hX ⊢
      rw [← hdc, hsplit, hE2, hjT, hjt]
      linarith

end StopK
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace DynPrincipalAgent.HJB
namespace L25

open L34

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

lemma dh_bounds (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (a : ℝ) :
    |a| / M.Λ₀ ≤ |deriv (M.h θ s) a| ∧ |deriv (M.h θ s) a| ≤ M.Λ₀ * |a| := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, hd2⟩ := hM.h_diff θ s hs
  -- g(a) = Λ₀ a - h'(a) and k(a) = h'(a) - a/Λ₀ are monotone
  have hg : Monotone (fun a => M.Λ₀ * a - deriv (M.h θ s) a) := by
    apply monotone_of_deriv_nonneg
    · exact ((differentiable_id.const_mul _).sub hd2)
    · intro y
      have h1 : HasDerivAt (fun a => M.Λ₀ * a - deriv (M.h θ s) a)
          (M.Λ₀ * 1 - deriv (deriv (M.h θ s)) y) y :=
        ((hasDerivAt_id y).const_mul M.Λ₀).sub (hd2 y).hasDerivAt
      rw [h1.deriv]; linarith [(hM.h_deriv2 θ s hs y).2]
  have hk : Monotone (fun a => deriv (M.h θ s) a - a / M.Λ₀) := by
    apply monotone_of_deriv_nonneg
    · exact hd2.sub (differentiable_id.div_const _)
    · intro y
      have h1 : HasDerivAt (fun a => deriv (M.h θ s) a - a / M.Λ₀)
          (deriv (deriv (M.h θ s)) y - 1 / M.Λ₀) y :=
        (hd2 y).hasDerivAt.sub ((hasDerivAt_id y).div_const M.Λ₀)
      rw [h1.deriv]; linarith [(hM.h_deriv2 θ s hs y).1]
  have h0 := dh_zero M hM θ hs
  rcases le_total 0 a with ha | ha
  · have g1 := hg ha
    have k1 := hk ha
    simp only [h0, mul_zero, sub_zero, zero_div] at g1 k1
    have : 0 ≤ a / M.Λ₀ := div_nonneg ha hΛ.le
    rw [abs_of_nonneg ha, abs_of_nonneg (by linarith)]
    constructor <;> linarith
  · have g1 := hg ha
    have k1 := hk ha
    simp only [h0, mul_zero, sub_zero, zero_div] at g1 k1
    have : a / M.Λ₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha hΛ.le
    rw [abs_of_nonpos ha, abs_of_nonpos (by linarith)]
    have e : -a / M.Λ₀ = -(a / M.Λ₀) := by ring
    rw [e]
    constructor <;> nlinarith

lemma dh_surj (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    ∃ a, deriv (M.h θ s) a = z := by
  have hΛ := Λ₀_pos M hM
  have hcont : Continuous (deriv (M.h θ s)) := (hM.h_diff θ s hs).2.continuous
  have hmono := dh_strictMono M hM θ hs
  have h0 := dh_zero M hM θ hs
  -- at a = Λ₀ |z| the derivative is ≥ |z|, at a = -Λ₀ |z| it is ≤ -|z|
  have hp : z ≤ deriv (M.h θ s) (M.Λ₀ * |z|) := by
    have := (dh_bounds M θ hM hs (M.Λ₀ * |z|)).1
    have hpos : 0 ≤ deriv (M.h θ s) (M.Λ₀ * |z|) := by
      rw [← h0]; exact hmono.monotone (by positivity)
    rw [abs_of_nonneg hpos, abs_of_nonneg (by positivity),
      mul_div_cancel_left₀ _ hΛ.ne'] at this
    linarith [le_abs_self z]
  have hn : deriv (M.h θ s) (-(M.Λ₀ * |z|)) ≤ z := by
    have := (dh_bounds M θ hM hs (-(M.Λ₀ * |z|))).1
    have hneg : deriv (M.h θ s) (-(M.Λ₀ * |z|)) ≤ 0 := by
      rw [← h0]; exact hmono.monotone (by
        have : 0 ≤ M.Λ₀ * |z| := by positivity
        linarith)
    rw [abs_of_nonpos hneg, abs_neg, abs_of_nonneg (by positivity),
      mul_div_cancel_left₀ _ hΛ.ne'] at this
    linarith [neg_abs_le z]
  have hle : -(M.Λ₀ * |z|) ≤ M.Λ₀ * |z| := by
    have : 0 ≤ M.Λ₀ * |z| := by positivity
    linarith
  obtain ⟨a, -, ha⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨hn, hp⟩
  exact ⟨a, ha⟩

lemma dh_Ih (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    deriv (M.h θ s) (M.Ih θ s z) = z :=
  Function.invFun_eq (dh_surj M θ hM hs z)

lemma Ih_bound (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    |M.Ih θ s z| ≤ M.Λ₀ * |z| := by
  have hΛ := Λ₀_pos M hM
  have := (dh_bounds M θ hM hs (M.Ih θ s z)).1
  rw [dh_Ih M θ hM hs z, div_le_iff₀ hΛ] at this
  linarith

lemma h_lower (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (a : ℝ) :
    a ^ 2 / (2 * M.Λ₀) ≤ M.h θ s a := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, hd2⟩ := hM.h_diff θ s hs
  set ψ : ℝ → ℝ := fun a => M.h θ s a - a ^ 2 / (2 * M.Λ₀) with hψ
  have hψd : ∀ y, HasDerivAt ψ (deriv (M.h θ s) y - y / M.Λ₀) y := by
    intro y
    have h2 : HasDerivAt (fun a => a ^ 2 / (2 * M.Λ₀)) (2 * y ^ 1 * 1 / (2 * M.Λ₀)) y := by
      simpa using ((hasDerivAt_id y).pow 2).div_const (2 * M.Λ₀)
    have : M.Λ₀ ≠ 0 := hΛ.ne'
    exact ((hd1 y).hasDerivAt.sub h2).congr_deriv (by field_simp)
  have hcont : Continuous ψ := continuous_iff_continuousAt.2 fun y => (hψd y).continuousAt
  have hdiff : Differentiable ℝ ψ := fun y => (hψd y).differentiableAt
  have hψ0 : ψ 0 = 0 := by simp [ψ, hM.h_zero θ s hs]
  have hb := fun y => dh_bounds M θ hM hs y
  have key : 0 ≤ ψ a := by
    rcases le_total 0 a with ha | ha
    · have hm : MonotoneOn ψ (Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
          hdiff.differentiableOn
        intro y hy
        rw [interior_Ici] at hy
        rw [(hψd y).deriv]
        have hy0 : 0 ≤ y := le_of_lt hy
        have hpos : 0 ≤ deriv (M.h θ s) y := by
          rw [← dh_zero M hM θ hs]; exact (dh_strictMono M hM θ hs).monotone hy0
        have := (hb y).1
        rw [abs_of_nonneg hy0, abs_of_nonneg hpos] at this
        linarith
      have := hm (le_refl (0:ℝ)) ha ha
      rwa [hψ0] at this
    · have hm : AntitoneOn ψ (Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0) hcont.continuousOn
          hdiff.differentiableOn
        intro y hy
        rw [interior_Iic] at hy
        rw [(hψd y).deriv]
        have hy0 : y ≤ 0 := le_of_lt hy
        have hneg : deriv (M.h θ s) y ≤ 0 := by
          rw [← dh_zero M hM θ hs]; exact (dh_strictMono M hM θ hs).monotone hy0
        have := (hb y).1
        rw [abs_of_nonpos hy0, abs_of_nonpos hneg] at this
        have e : -y / M.Λ₀ = -(y / M.Λ₀) := by ring
        linarith
      have := hm ha (le_refl (0:ℝ)) ha
      rwa [hψ0] at this
  simp only [ψ] at key
  linarith

/-- `|z|² ≤ 2 Λ₀³ h(I^h(z))`. -/
lemma z_sq_le (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    z ^ 2 ≤ 2 * M.Λ₀ ^ 3 * M.h θ s (M.Ih θ s z) := by
  have hΛ := Λ₀_pos M hM
  set a := M.Ih θ s z
  have h1 := (dh_bounds M θ hM hs a).2
  rw [dh_Ih M θ hM hs z] at h1
  have h2 := h_lower M θ hM hs a
  have h3 : z ^ 2 ≤ M.Λ₀ ^ 2 * a ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg z) h1
    rw [← sq_abs z, ← sq_abs a]; nlinarith [sq_abs z, sq_abs a]
  rw [div_le_iff₀ (by positivity)] at h2
  nlinarith

/-- `C₀ - η ≤ Λ₀ (f(C₀) - f(η))` for `η ≤ C₀`. -/
lemma C₀_sub_le (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    M.C₀ - η ≤ M.Λ₀ * (M.f θ s M.C₀ - M.f θ s η) := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, -⟩ := hM.f_diff θ s hs
  have hm : MonotoneOn (fun y => M.f θ s y - y / M.Λ₀) (Iic M.C₀) := by
    have hd : ∀ y, HasDerivAt (fun y => M.f θ s y - y / M.Λ₀) (deriv (M.f θ s) y - 1 / M.Λ₀) y :=
      fun y => (hd1 y).hasDerivAt.sub ((hasDerivAt_id y).div_const M.Λ₀)
    apply monotoneOn_of_deriv_nonneg (convex_Iic _)
      (continuous_iff_continuousAt.2 fun y => (hd y).continuousAt).continuousOn
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    intro y hy
    rw [interior_Iic] at hy
    rw [(hd y).deriv]
    linarith [hM.f_deriv_ge θ s hs y (le_of_lt hy)]
  have := hm hη (le_refl M.C₀) hη
  simp only at this
  have e : (M.C₀ - η) = M.Λ₀ * (M.C₀ / M.Λ₀ - η / M.Λ₀) := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) hΛ.le

/-- `η² ≤ (2 C₀² + 4 Λ₀)(1 - f(η))` for `η ≤ C₀`. -/
lemma eta_sq_le (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    η ^ 2 ≤ (2 * M.C₀ ^ 2 + 4 * M.Λ₀) * (1 - M.f θ s η) := by
  have hΛ := Λ₀_pos M hM
  have hq := f_quad M hM θ hs hη
  have hfC := hM.f_le θ s hs M.C₀ le_rfl
  have hfη := hM.f_le θ s hs η hη
  have : 0 < 1 / M.Λ₀ := by positivity
  have e : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
  have h1 : (M.C₀ - η) ^ 2 ≤ 2 * M.Λ₀ * (- M.f θ s η) := by
    have : (M.C₀ - η) ^ 2 / (2 * M.Λ₀) ≤ - M.f θ s η := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have h2 : η ^ 2 ≤ 2 * M.C₀ ^ 2 + 2 * (M.C₀ - η) ^ 2 := by nlinarith [sq_nonneg (M.C₀ + (M.C₀ - η))]
  have h3 : 0 ≤ 2 * M.C₀ ^ 2 := by positivity
  nlinarith

end L25
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q61e

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- `λ (f + H) ≤ ½ α² − ½ (α − λ z)²` with `α = I^h(z)`, `λ = Λ₀⁻³`. -/
lemma drift_bound (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) (z : ℝ) :
    (1 / M.Λ₀ ^ 3) * (M.f θ s η + M.H θ s z) ≤
      (1 / 2) * (M.Ih θ s z) ^ 2 - (1 / 2) * (M.Ih θ s z - (1 / M.Λ₀ ^ 3) * z) ^ 2 := by
  have hΛ := L34.Λ₀_pos M hM
  have hz := L25.z_sq_le M θ hM hs z
  have hf := hM.f_le θ s hs η hη
  have hf0 : M.f θ s η ≤ 0 := hf.trans (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
  unfold Model.H
  set a := M.Ih θ s z
  set l : ℝ := 1 / M.Λ₀ ^ 3 with hl
  have hl0 : 0 < l := by positivity
  have h1 : l * z ^ 2 ≤ 2 * M.h θ s a := by
    rw [hl, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hl0.le, mul_nonpos_of_nonneg_of_nonpos hl0.le hf0]

/-- (2.12): `0 ≤ H(θ; s, z) ≤ Λ₀ z² / 2`. -/
lemma H_bounds (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    0 ≤ M.H θ s z ∧ M.H θ s z ≤ M.Λ₀ * z ^ 2 / 2 := by
  have hΛ := L34.Λ₀_pos M hM
  have hza := L25.dh_Ih M θ hM hs z
  have hlow := L25.h_lower M θ hM hs (M.Ih θ s z)
  have hmono := L34.dh_strictMono M hM θ hs
  obtain ⟨hd1, -⟩ := hM.h_diff θ s hs
  have h0 := hM.h_zero θ s hs
  unfold Model.H
  set a := M.Ih θ s z with ha
  constructor
  · -- `h(a) ≤ a h'(a) = a z` by the mean value theorem and monotonicity of `h'`
    rcases lt_trichotomy 0 a with hpos | hzero | hneg
    · obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope (M.h θ s) hpos hd1.continuous.continuousOn
        hd1.differentiableOn
      rw [h0, sub_zero, sub_zero, eq_div_iff hpos.ne'] at hcd
      have : deriv (M.h θ s) c ≤ z := hza ▸ hmono.monotone hc.2.le
      nlinarith
    · rw [← hzero, h0]; simp
    · obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope (M.h θ s) hneg hd1.continuous.continuousOn
        hd1.differentiableOn
      rw [h0, zero_sub, zero_sub, eq_div_iff (by linarith)] at hcd
      have : z ≤ deriv (M.h θ s) c := hza ▸ hmono.monotone hc.1.le
      nlinarith
  · rw [div_le_iff₀ (by positivity)] at hlow
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    nlinarith [sq_nonneg (a - M.Λ₀ * z)]

end Q61e
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q61h

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- Clamping a time into `[0, T]`. -/
def clampT (r : ℝ) : ℝ := max 0 (min r M.T)

lemma clampT_mem (r : ℝ) : clampT M r ∈ Icc (0:ℝ) M.T :=
  ⟨le_max_left _ _, max_le (by positivity) (min_le_right _ _)⟩

lemma clampT_eq {r : ℝ} (hr : r ∈ Icc (0:ℝ) M.T) : clampT M r = r := by
  unfold clampT; rw [min_eq_left hr.2, max_eq_right hr.1]

lemma measurable_clampT : Measurable (clampT M) :=
  measurable_const.max (measurable_id.min measurable_const)

/-- `(s, z) ↦ I^h(θ; s, z)` is jointly measurable on `[0, T] × ℝ` (after clamping the time). -/
lemma Ih_meas (hM : M.A22) : Measurable (fun p : ℝ × ℝ => M.Ih θ (clampT M p.1) p.2) := by
  refine measurable_of_Iio fun x => ?_
  have hset : (fun p : ℝ × ℝ => M.Ih θ (clampT M p.1) p.2) ⁻¹' Iio x =
      {p : ℝ × ℝ | p.2 < deriv (M.h θ (clampT M p.1)) x} := by
    ext p
    simp only [mem_preimage, mem_Iio, mem_setOf_eq]
    have hs := clampT_mem M p.1
    have hmono := L34.dh_strictMono M hM θ hs
    rw [← hmono.lt_iff_lt, L25.dh_Ih M θ hM hs]
  rw [hset]
  have hdh : Measurable (fun p : ℝ × ℝ => deriv (M.h θ (clampT M p.1)) x) :=
    hM.dh_meas.comp (measurable_const.prodMk (((measurable_clampT M).comp measurable_fst).prodMk
      measurable_const))
  exact measurableSet_lt measurable_snd hdh

/-- The drift `r ↦ f(θ; r, η_r) + H(θ; r, Z_r)` of a fixed type is integrable on `[a, b] ⊆ [0, T]`
when `η` is bounded and `Z` is square integrable there. -/
lemma drift_int (hM : M.A22) {Ω : Type} (η Z : ℝ≥0 → Ω → ℝ) (ω : Ω) {a b : ℝ≥0} (hb : b ≤ M.T)
    (K : ℝ) (hηm : Measurable fun r : ℝ => η (min r.toNNReal M.T) ω)
    (hZm : Measurable fun r : ℝ => Z (min r.toNNReal M.T) ω)
    (hηb : ∀ s : ℝ≥0, a ≤ s → s ≤ b → -K ≤ η s ω ∧ η s ω ≤ M.C₀)
    (hZ2 : IntegrableOn (fun r : ℝ => (Z r.toNNReal ω) ^ 2) (Icc (a : ℝ) b)) :
    IntegrableOn (M.drift θ η Z ω) (Icc (a : ℝ) b) := by
  have hΛ := L34.Λ₀_pos M hM
  -- a measurable function agreeing with the drift on `[a, b]`
  set e : ℝ → ℝ := fun r => η (min r.toNNReal M.T) ω with he
  set z : ℝ → ℝ := fun r => Z (min r.toNNReal M.T) ω with hz
  set φ : ℝ → ℝ := fun r => M.f θ (clampT M r) (e r) +
    (z r * M.Ih θ (clampT M r) (z r) - M.h θ (clampT M r) (M.Ih θ (clampT M r) (z r))) with hφ
  have hφm : Measurable φ := by
    have hc := measurable_clampT M
    have hI : Measurable (fun r => M.Ih θ (clampT M r) (z r)) :=
      (Ih_meas M θ hM).comp (measurable_id.prodMk hZm)
    refine (hM.f_meas.comp (measurable_const.prodMk (hc.prodMk hηm))).add
      ((hZm.mul hI).sub (hM.h_meas.comp (measurable_const.prodMk (hc.prodMk hI))))
  have hab : ∀ r ∈ Icc (a : ℝ) b, r ∈ Icc (0:ℝ) M.T := fun r hr =>
    ⟨(NNReal.coe_nonneg a).trans hr.1, hr.2.trans (by exact_mod_cast hb)⟩
  have hmin : ∀ r ∈ Icc (a : ℝ) b, min r.toNNReal M.T = r.toNNReal := fun r hr =>
    min_eq_left (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hab r hr).1]; exact (hab r hr).2)
  have heq : EqOn (M.drift θ η Z ω) φ (Icc (a : ℝ) b) := by
    intro r hr
    simp only [Model.drift, Model.H, hφ, he, hz, hmin r hr, clampT_eq M (hab r hr)]
  refine IntegrableOn.congr_fun ?_ heq.symm measurableSet_Icc
  -- domination
  set C : ℝ := |M.f θ 0 (-K)| + M.ρ M.T with hC
  refine Integrable.mono' ((integrableOn_const (C := C) (by simp)).add (hZ2.const_mul (M.Λ₀ / 2)))
    hφm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun r hr => ?_)
  have hr0 := hab r hr
  rw [← heq hr]
  have hrnn : (r.toNNReal : ℝ) = r := Real.coe_toNNReal _ hr0.1
  have hηr := hηb r.toNNReal (by rw [← NNReal.coe_le_coe, hrnn]; exact hr.1)
    (by rw [← NNReal.coe_le_coe, hrnn]; exact hr.2)
  have hH := Q61e.H_bounds M θ hM hr0 (Z r.toNNReal ω)
  have hf := hM.f_le θ r hr0 _ hηr.2
  have hfmono : M.f θ r (-K) ≤ M.f θ r (η r.toNNReal ω) :=
    (L34.f_strictMonoOn M hM θ hr0).monotoneOn (hηr.1.trans hηr.2) hηr.2 hηr.1
  have hfu := hM.f_unif θ r hr0 0 ⟨le_rfl, by positivity⟩ (-K) (hηr.1.trans hηr.2)
  have hρ : M.ρ |r - 0| ≤ M.ρ M.T := by
    rw [sub_zero, abs_of_nonneg hr0.1]
    exact hM.modulus.mono hr0.1 (by positivity : (0:ℝ) ≤ M.T) hr0.2
  have hf0 : M.f θ r (η r.toNNReal ω) ≤ 0 := hf.trans (by
    rw [neg_div]; exact neg_nonpos.2 (by positivity))
  simp only [Model.drift, Pi.add_apply, Real.norm_eq_abs]
  have h1 := (abs_le.1 hfu).1
  have h2 : |M.f θ 0 (-K)| ≥ -M.f θ 0 (-K) := neg_le_abs _
  rw [abs_le]
  constructor <;> nlinarith [hH.1, hH.2]

end Q61h
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace StopL

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The version of `𝒳_τ`: the stochastic integral at `τ` is taken as the limit along the dyadic
stopping times `σ_k ↓ τ`. -/
noncomputable def xiV (t : ℝ≥0) (x : ℝ) (η Z J : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) (ω : Ω) : ℝ :=
  x - (∫ r in Icc (t : ℝ) (τ ω), M.drift θ η Z ω r) +
    (limUnder atTop (fun k => J (StopI.dy k M.T (τ ω)) ω) - J t ω)

lemma xiV_eq {t : ℝ≥0} {x : ℝ} {η Z J : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} {ω : Ω}
    (hτt : t ≤ τ ω) (hτT : τ ω ≤ M.T) (hc : ContinuousOn (fun s => J s ω) (Icc t M.T)) :
    xiV M θ t x η Z J τ ω = M.fwd θ t x η Z J (τ ω) ω := by
  unfold xiV Model.fwd
  have hσ : τ ω ∈ Icc t M.T := ⟨hτt, hτT⟩
  have hd : Tendsto (fun k => StopI.dy k M.T (τ ω)) atTop (𝓝[Icc t M.T] (τ ω)) :=
    tendsto_nhdsWithin_iff.2 ⟨StopI.dy_tendsto hτT, Eventually.of_forall fun n =>
      ⟨hτt.trans (StopI.dy_ge hτT), StopI.dy_le⟩⟩
  have hl := ((hc _ hσ).tendsto.comp hd).limUnder_eq
  simp only [Function.comp_def] at hl
  rw [hl]

/-- Joint measurability of the clamped drift. -/
lemma dc_meas (hM : M.A22) {𝓕 : Filtration ℝ≥0 mΩ} {η Z : ℝ≥0 → Ω → ℝ}
    (hη : IsStronglyProgressive 𝓕 η) (hZ : IsStronglyProgressive 𝓕 Z) (i : ℝ≥0) :
    Measurable[borel ℝ |>.prod (𝓕 i)] (fun p : ℝ × Ω =>
      M.f θ (Q61h.clampT M p.1) (η (min p.1.toNNReal i) p.2) +
      (Z (min p.1.toNNReal i) p.2 * M.Ih θ (Q61h.clampT M p.1) (Z (min p.1.toNNReal i) p.2)
        - M.h θ (Q61h.clampT M p.1)
            (M.Ih θ (Q61h.clampT M p.1) (Z (min p.1.toNNReal i) p.2)))) := by
  have he : Measurable[borel ℝ |>.prod (𝓕 i), Subtype.instMeasurableSpace.prod (𝓕 i)]
      (fun p : ℝ × Ω => ((⟨min p.1.toNNReal i, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic i),
        p.2)) := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_real_toNNReal.comp measurable_fst).min measurable_const |>.subtype_mk
    · exact measurable_snd
  have hZj : Measurable[borel ℝ |>.prod (𝓕 i)] (fun p : ℝ × Ω => Z (min p.1.toNNReal i) p.2) :=
    ((hZ i).comp_measurable he).measurable
  have hηj : Measurable[borel ℝ |>.prod (𝓕 i)] (fun p : ℝ × Ω => η (min p.1.toNNReal i) p.2) :=
    ((hη i).comp_measurable he).measurable
  let _ : MeasurableSpace Ω := 𝓕 i
  have hZj' : Measurable (fun p : ℝ × Ω => Z (min p.1.toNNReal i) p.2) := hZj
  have hηj' : Measurable (fun p : ℝ × Ω => η (min p.1.toNNReal i) p.2) := hηj
  have hIh := Q61h.Ih_meas M θ hM
  have hc : Measurable (fun p : ℝ × Ω => Q61h.clampT M p.1) :=
    (Q61h.measurable_clampT M).comp measurable_fst
  have hI : Measurable (fun p : ℝ × Ω =>
      M.Ih θ (Q61h.clampT M p.1) (Z (min p.1.toNNReal i) p.2)) :=
    hIh.comp (measurable_fst.prodMk hZj')
  have hf : Measurable (fun p : ℝ × Ω =>
      M.f θ (Q61h.clampT M p.1) (η (min p.1.toNNReal i) p.2)) :=
    hM.f_meas.comp (measurable_const.prodMk (hc.prodMk hηj'))
  have hh : Measurable (fun p : ℝ × Ω =>
      M.h θ (Q61h.clampT M p.1) (M.Ih θ (Q61h.clampT M p.1) (Z (min p.1.toNNReal i) p.2))) :=
    hM.h_meas.comp (measurable_const.prodMk (hc.prodMk hI))
  exact hf.add ((hZj'.mul hI).sub hh)

/-- **A progressive version of `𝒳_τ`.** For `(η, Z) ∈ 𝒜^θ_{t,x}` and an `𝔽^t`-stopping time
`τ ∈ [t, T]`, there is `ξ` with `ξ = 𝒳_τ` a.s. such that `s ↦ 1_{τ < s} ξ` is progressive. -/
theorem xi_version (hM : M.A22) (S : Setting Ω) {t : ℝ≥0} {x : ℝ}
    {η Z J : ℝ≥0 → Ω → ℝ} (hA : M.InAWith S θ t x η Z J) {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω ≤ s}) (hτt : ∀ ω, t ≤ τ ω)
    (hτT : ∀ ω, τ ω ≤ M.T) :
    ∃ ξ : Ω → ℝ,
      (∀ i, StronglyMeasurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
        (fun q : Iic i × Ω => if τ q.2 < (q.1 : ℝ≥0) then ξ q.2 else 0)) ∧
      ∀ᵐ ω ∂S.P, ξ ω = M.fwd θ t x η Z J (τ ω) ω := by
  obtain ⟨⟨hpη, -⟩, ⟨hpZ, -⟩, ⟨hJI, hJc⟩, -⟩ := hA
  have hJa : StronglyAdapted (S.filt t) J := hJI.2.1
  refine ⟨xiV M θ t x η Z J τ, fun i => ?_, ?_⟩
  swap
  · filter_upwards [hJc] with ω hc
    exact xiV_eq M θ (hτt ω) (hτT ω) hc
  by_cases hti : i < t
  · -- before `t` the indicator vanishes
    have h0 : (fun q : Iic i × Ω => if τ q.2 < (q.1 : ℝ≥0) then xiV M θ t x η Z J τ q.2 else 0) =
        fun _ => 0 := by
      funext q
      rw [if_neg]
      exact not_lt.2 ((q.1.2 : (q.1 : ℝ≥0) ≤ i).trans (hti.le.trans (hτt q.2)))
    rw [h0]; exact stronglyMeasurable_const
  have hti' : t ≤ i := not_lt.1 hti
  -- the dyadic terms
  set G : ℕ → ℕ → Iic i × Ω → ℝ := fun k j q =>
    if min M.T ((j : ℝ≥0) / 2 ^ k) < (q.1 : ℝ≥0) then J (min M.T ((j : ℝ≥0) / 2 ^ k)) q.2
    else J t q.2 with hG
  have hJt : StronglyMeasurable[S.filt t i] (J t) := (hJa t).mono ((S.filt t).mono hti')
  have hm0 := StopH.min_meas hτ i
  have hGm : ∀ k j, Measurable[Subtype.instMeasurableSpace.prod (S.filt t i)] (G k j) := by
    intro k j
    by_cases hv : min M.T ((j : ℝ≥0) / 2 ^ k) < i
    · have hJv : StronglyMeasurable[S.filt t i] (J (min M.T ((j : ℝ≥0) / 2 ^ k))) :=
        (hJa _).mono ((S.filt t).mono hv.le)
      let _ : MeasurableSpace Ω := S.filt t i
      have h1 : Measurable (J (min M.T ((j : ℝ≥0) / 2 ^ k))) := hJv.measurable
      have h2 : Measurable (J t) := hJt.measurable
      exact Measurable.ite (measurableSet_lt measurable_const
        (measurable_subtype_coe.comp measurable_fst)) (h1.comp measurable_snd)
        (h2.comp measurable_snd)
    · have : G k j = fun q => J t q.2 := by
        funext q
        simp only [hG]
        rw [if_neg]
        exact not_lt.2 ((q.1.2 : (q.1 : ℝ≥0) ≤ i).trans (not_lt.1 hv))
      rw [this]
      let _ : MeasurableSpace Ω := S.filt t i
      have h2 : Measurable (J t) := hJt.measurable
      exact h2.comp measurable_snd
  have hdc := dc_meas M θ hM hpη hpZ i
  clear_value G
  let _ : MeasurableSpace Ω := S.filt t i
  have hm : Measurable (fun ω => min (τ ω) i) := hm0
  have hJt' : Measurable (J t) := hJt.measurable
  -- the selected dyadic term
  have hsel : ∀ k, Measurable (fun q : Iic i × Ω =>
      G k (⌈(2:ℝ≥0) ^ k * min (τ q.2) i⌉₊) q) := by
    intro k
    have hF : Measurable (fun p : (Iic i × Ω) × ℕ => G k p.2 p.1) :=
      measurable_from_prod_countable_left (fun j => hGm k j)
    have hj : Measurable (fun q : Iic i × Ω => ⌈(2:ℝ≥0) ^ k * min (τ q.2) i⌉₊) :=
      ((hm.comp measurable_snd).const_mul _).nat_ceil
    exact hF.comp (measurable_id.prodMk hj)
  have hlim : StronglyMeasurable (fun q : Iic i × Ω => limUnder atTop
      (fun k => G k (⌈(2:ℝ≥0) ^ k * min (τ q.2) i⌉₊) q)) :=
    StronglyMeasurable.limUnder fun k => (hsel k).stronglyMeasurable
  -- the drift integral
  set m : Iic i × Ω → ℝ := fun q => ((min (min (τ q.2) i) (q.1 : ℝ≥0) : ℝ≥0) : ℝ) with hm_def
  have hmm : Measurable m :=
    NNReal.continuous_coe.measurable.comp ((hm.comp measurable_snd).min
      (measurable_subtype_coe.comp measurable_fst))
  clear_value m
  have hdc' : Measurable (fun p : ℝ × Ω =>
      M.f θ (Q61h.clampT M p.1) (η (min p.1.toNNReal i) p.2) +
      (Z (min p.1.toNNReal i) p.2 * M.Ih θ (Q61h.clampT M p.1) (Z (min p.1.toNNReal i) p.2)
        - M.h θ (Q61h.clampT M p.1)
            (M.Ih θ (Q61h.clampT M p.1) (Z (min p.1.toNNReal i) p.2)))) := hdc
  have hF : StronglyMeasurable (fun p : (Iic i × Ω) × ℝ =>
      if (t : ℝ) ≤ p.2 ∧ p.2 ≤ m p.1 then
        M.f θ (Q61h.clampT M p.2) (η (min p.2.toNNReal i) p.1.2) +
        (Z (min p.2.toNNReal i) p.1.2 * M.Ih θ (Q61h.clampT M p.2) (Z (min p.2.toNNReal i) p.1.2)
          - M.h θ (Q61h.clampT M p.2)
              (M.Ih θ (Q61h.clampT M p.2) (Z (min p.2.toNNReal i) p.1.2)))
      else 0) := by
    refine Measurable.stronglyMeasurable (Measurable.ite ?_ ?_ measurable_const)
    · exact (measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (hmm.comp measurable_fst))
    · exact hdc'.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hD := hF.integral_prod_right' (ν := (volume : Measure ℝ))
  -- assemble
  have hset : MeasurableSet {q : Iic i × Ω | min (τ q.2) i < (q.1 : ℝ≥0)} :=
    measurableSet_lt (hm.comp measurable_snd) (measurable_subtype_coe.comp measurable_fst)
  have key : StronglyMeasurable (fun q : Iic i × Ω => if min (τ q.2) i < (q.1 : ℝ≥0) then
      x - (∫ r, (if (t : ℝ) ≤ r ∧ r ≤ m q then
        M.f θ (Q61h.clampT M r) (η (min r.toNNReal i) q.2) +
        (Z (min r.toNNReal i) q.2 * M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal i) q.2)
          - M.h θ (Q61h.clampT M r)
              (M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal i) q.2)))
      else 0)) + (limUnder atTop (fun k => G k (⌈(2:ℝ≥0) ^ k * min (τ q.2) i⌉₊) q) - J t q.2)
      else 0) :=
    StronglyMeasurable.ite hset ((stronglyMeasurable_const.sub hD).add
      (hlim.sub (hJt'.comp measurable_snd).stronglyMeasurable)) stronglyMeasurable_const
  have heq : (fun q : Iic i × Ω => if min (τ q.2) i < (q.1 : ℝ≥0) then
      x - (∫ r, (if (t : ℝ) ≤ r ∧ r ≤ m q then
        M.f θ (Q61h.clampT M r) (η (min r.toNNReal i) q.2) +
        (Z (min r.toNNReal i) q.2 * M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal i) q.2)
          - M.h θ (Q61h.clampT M r)
              (M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal i) q.2)))
      else 0)) + (limUnder atTop (fun k => G k (⌈(2:ℝ≥0) ^ k * min (τ q.2) i⌉₊) q) - J t q.2)
      else 0) =
      (fun q : Iic i × Ω => if τ q.2 < (q.1 : ℝ≥0) then xiV M θ t x η Z J τ q.2 else 0) := by
    funext q
    have hqi : (q.1 : ℝ≥0) ≤ i := q.1.2
    by_cases h : τ q.2 < (q.1 : ℝ≥0)
    · have hmin : min (τ q.2) i = τ q.2 := min_eq_left (h.le.trans hqi)
      have hmq : m q = (τ q.2 : ℝ) := by
        simp only [hm_def, hmin, min_eq_left h.le]
      rw [if_pos (by rwa [hmin]), if_pos h]
      unfold xiV
      congr 2
      · -- the drift integrals agree
        have : (fun r : ℝ => if (t : ℝ) ≤ r ∧ r ≤ m q then
            M.f θ (Q61h.clampT M r) (η (min r.toNNReal i) q.2) +
            (Z (min r.toNNReal i) q.2 * M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal i) q.2)
              - M.h θ (Q61h.clampT M r)
                  (M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal i) q.2)))
            else 0) = (Icc (t : ℝ) (τ q.2)).indicator (M.drift θ η Z q.2) := by
          funext r
          simp only [indicator, mem_Icc, hmq]
          split_ifs with hr
          · have hr0 : r ∈ Icc (0:ℝ) M.T :=
              ⟨(NNReal.coe_nonneg t).trans hr.1, hr.2.trans (by exact_mod_cast hτT q.2)⟩
            have hri : r ≤ (i : ℝ) := hr.2.trans (by exact_mod_cast (h.le.trans hqi))
            simp only [Model.drift, Model.H, Conv.min_toNNReal hri, Q61h.clampT_eq M hr0]
          · rfl
        rw [this, integral_indicator measurableSet_Icc]
      · -- the dyadic limits agree
        rw [hmin]
        have hd := StopI.dy_tendsto (hτT q.2)
        have hev : (fun k => G k (⌈(2:ℝ≥0) ^ k * τ q.2⌉₊) q) =ᶠ[atTop]
            (fun k => J (StopI.dy k M.T (τ q.2)) q.2) := by
          filter_upwards [hd.eventually (gt_mem_nhds h)] with k hk
          simp only [hG]
          unfold StopI.dy at hk
          rw [if_pos hk]
          rfl
        unfold limUnder
        rw [Filter.map_congr hev]
    · have hn : ¬ min (τ q.2) i < (q.1 : ℝ≥0) := by
        intro h'
        rcases min_lt_iff.1 h' with h1 | h1
        · exact h h1
        · exact absurd hqi (not_le.2 h1)
      rw [if_neg hn, if_neg h]
  rw [heq] at key
  exact key

/-- **Remark 3.5, p. 14 (random version of Lemma 3.4).** Let `(η, Z) ∈ 𝒜^θ_{t,x}`, `τ ≥ t` an
`𝔽^t`-stopping time with `τ ≤ T − δ`, and suppose `L̄^θ_τ − D ≤ 𝒳_τ ≤ L̄^θ_τ` a.s. Then there is a
version `ξ` of `𝒳_τ` such that for every `n ≥ 1` with `D ≤ n δ` the concatenation
`(η, Z) 1_{[t, τ]} + (η^{θ; τ, ξ}, 0) 1_{(τ, T]}` with the contract (3.6) is in `𝒜^θ_{t,x}`. -/
theorem remark_3_5 (hM : M.A22) (S : Setting Ω) {t : ℝ≥0} (htT : t < M.T) {x : ℝ}
    {η Z J : ℝ≥0 → Ω → ℝ} (hA : M.InAWith S θ t x η Z J) {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω ≤ s}) (hτt : ∀ ω, t ≤ τ ω)
    {δ D : ℝ} (hδ : 0 ≤ δ) (hτδ : ∀ ω, (τ ω : ℝ) + δ ≤ M.T)
    (hX : ∀ᵐ ω ∂S.P, M.Lbar θ (τ ω) - D ≤ M.fwd θ t x η Z J (τ ω) ω ∧
      M.fwd θ t x η Z J (τ ω) ω ≤ M.Lbar θ (τ ω)) :
    ∃ ξ : Ω → ℝ, (∀ᵐ ω ∂S.P, ξ ω = M.fwd θ t x η Z J (τ ω) ω) ∧
      ∀ n : ℕ, 0 < n → D ≤ n * δ →
        ∃ J', M.InAWith S θ t x
            (fun s ω => if s ≤ τ ω then η s ω else
              if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
            (fun s ω => if s ≤ τ ω then Z s ω else 0) J' ∧
          ∀ᵐ ω ∂S.P, ∀ s, J' s ω = J (min (τ ω) (min (max s t) M.T)) ω - J t ω := by
  have hτT : ∀ ω, τ ω ≤ M.T := fun ω => by
    have := hτδ ω
    exact_mod_cast (show (τ ω : ℝ) ≤ M.T by linarith)
  obtain ⟨ξ, hξm, hξe⟩ := xi_version M θ hM S hA hτ hτt hτT
  refine ⟨ξ, hξe, fun n hn hDn => StopK.rem35_core M θ hM S htT hA hτ hτt hτT hξm n hn ?_⟩
  filter_upwards [hξe, hX] with ω h1 ⟨h2, h3⟩
  refine ⟨h1.symm, h1 ▸ h3, ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : (M.Lbar θ (τ ω) - ξ ω) / n ≤ δ := by
    rw [div_le_iff₀ hn']; rw [h1]; linarith
  linarith [hτδ ω]

end StopL
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace R35

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ)

lemma Lbar_le_zero (hM : M.A22) (θ : Θ) {a : ℝ} (ha : 0 ≤ a) (haT : a ≤ M.T) : M.Lbar θ a ≤ 0 := by
  unfold Model.Lbar
  rw [intervalIntegral.integral_of_le haT]
  refine setIntegral_nonpos measurableSet_Ioc fun r hr => ?_
  have := hM.f_le θ r ⟨ha.trans hr.1.le, hr.2⟩ M.C₀ le_rfl
  have hp : 0 < 1 / M.Λ₀ := by have := L34.Λ₀_pos M hM; positivity
  have : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
  linarith

lemma Lund_ge (h31 : M.A31) (θ : Θ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) M.T) : -2 * M.Λ₀ ≤ M.Lund θ a := by
  have h1 := (h31.a27.R_bounds θ a ha).1
  have h2 := (abs_le.1 (h31.c_bdd θ a ha)).2
  unfold Model.Lund; linarith

lemma Lbar_eq_set (θ : Θ) {a : ℝ} (haT : a ≤ M.T) :
    M.Lbar θ a = ∫ r in Icc a M.T, M.f θ r M.C₀ := by
  unfold Model.Lbar
  rw [intervalIntegral.integral_of_le haT, integral_Icc_eq_integral_Ioc]

/-- Remark 3.5 (deterministic part): for `δ > 0` one index `n` and one bound `K` serve every
restart `(τ, X)` with `τ ≤ T − δ` and `L̲^θ_τ ≤ X ≤ L̄^θ_τ`. -/
theorem uniform (hM : M.A22) (h31 : M.A31) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∃ K : ℝ, 0 < n ∧ ∀ (θ : Θ) (τ : ℝ≥0) (X : ℝ), (τ : ℝ) ≤ M.T - δ →
      M.Lund θ τ ≤ X → X ≤ M.Lbar θ τ →
      (τ : ℝ) + (M.Lbar θ τ - X) / n < M.T ∧
      (∀ s : ℝ, (τ : ℝ) ≤ s → s ≤ M.T → -K ≤ M.eta36 θ τ X n s ∧ M.eta36 θ τ X n s ≤ M.C₀) ∧
      ∫ s in Icc (τ : ℝ) M.T, M.f θ s (M.eta36 θ τ X n s) = X := by
  have hΛ := L34.Λ₀_pos M hM
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * M.Λ₀ / δ)
  have hn0 : (0:ℝ) < n := lt_trans (by positivity) hn
  refine ⟨n, |M.C₀| + Real.sqrt (2 * M.Λ₀ * n), Nat.cast_pos.1 hn0, ?_⟩
  intro θ τ X hτ hX1 hX2
  have hτ0 : (τ : ℝ) ∈ Icc (0:ℝ) M.T := ⟨τ.2, by linarith⟩
  have hgap : M.Lbar θ τ - X ≤ 2 * M.Λ₀ := by
    have := Lbar_le_zero M hM θ hτ0.1 hτ0.2
    have := Lund_ge M h31 θ hτ0
    linarith
  have hε : (M.Lbar θ τ - X) / n < δ := by
    rw [div_lt_iff₀ hn0]
    have : 2 * M.Λ₀ < δ * n := by
      have h' := hn; rw [div_lt_iff₀ hδ] at h'; linarith
    linarith
  have hεT : (τ : ℝ) + L34.eps M θ τ X n ≤ M.T := by unfold L34.eps; linarith
  refine ⟨by linarith, fun s h1 h2 => ⟨?_, L34.eta_le M θ τ X n hM hεT h1 h2⟩, ?_⟩
  · have := L34.eta_ge M θ τ X n hM hεT h1 h2
    have := neg_abs_le M.C₀
    linarith
  · rw [L34.int_f_eta M θ τ X n hM hX2 hεT hτ0.2 le_rfl, min_eq_right hεT,
      ← Lbar_eq_set M θ hτ0.2]
    unfold L34.eps
    field_simp
    ring
end R35
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q36

lemma amgm {l a : ℝ} (hl : 0 < l) : a ≤ (l * a ^ 2 + 1 / l) / 2 := by
  have key : l * ((l * a ^ 2 + 1 / l) / 2) = ((l * a) ^ 2 + 1) / 2 := by field_simp
  have h2 : l * a ≤ l * ((l * a ^ 2 + 1 / l) / 2) := by
    rw [key]; nlinarith [sq_nonneg (l * a - 1)]
  exact le_of_mul_le_mul_left h2 hl

lemma pt {l Λ K C0 z e ih : ℝ} (hl : 0 < l) (hΛ : 0 ≤ Λ) (hK1 : 1 ≤ K) (hKΛ : Λ ^ 2 ≤ K)
    (hih : |ih| ≤ Λ * |z|) (he : e ≤ C0) :
    |ih - e| ≤ (l * K / 2) * ((z ^ 2 + C0 - e) + e ^ 2) + 1 / l := by
  have h1 := amgm (a := Λ * |z|) hl
  have h2 := amgm (a := |e|) hl
  have h3 : |ih - e| ≤ Λ * |z| + |e| := (abs_sub _ _).trans (by linarith)
  have hz : (Λ * |z|) ^ 2 = Λ ^ 2 * z ^ 2 := by rw [mul_pow, sq_abs]
  have he2 : |e| ^ 2 = e ^ 2 := sq_abs e
  rw [hz] at h1; rw [he2] at h2
  have h4 : Λ ^ 2 * z ^ 2 + e ^ 2 ≤ K * ((z ^ 2 + C0 - e) + e ^ 2) := by
    have := sq_nonneg z; have := sq_nonneg e
    nlinarith
  have h5 : l * (Λ ^ 2 * z ^ 2 + e ^ 2) ≤ l * (K * ((z ^ 2 + C0 - e) + e ^ 2)) :=
    mul_le_mul_of_nonneg_left h4 hl.le
  nlinarith

theorem reward_bound (T : ℝ≥0) (C₀ Λ₀ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ≥0) (x : ℝ),
      t < M.T → x ≤ M.Lbar θ t →
      ∀ η Z : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z →
      ∀ I : ℝ≥0 → Ω → ℝ,
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I →
        ∫⁻ ω, ∫⁻ r in Icc (t : ℝ) M.T,
            ENNReal.ofReal |M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω|
            ∂volume ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)
          ≤ ENNReal.ofReal (C * Real.sqrt (((M.T : ℝ) - t) *
              (M.Lbar θ t - x + ((M.T : ℝ) - t - x)))) := by
  obtain ⟨C2, hC2, h25⟩ := lemma_2_5 T C₀ Λ₀
  set K : ℝ := max (Λ₀ ^ 2) 1 with hKdef
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK1
  refine ⟨Real.sqrt (2 * K * C2), by positivity, ?_⟩
  intro Θ _ M hT hC hΛ hM Ω _ S θ t x ht hx η Z hA I hI
  obtain ⟨h1, h2⟩ := h25 M hT hC hΛ hM S θ t x ht hx η Z hA I hI
  have hA' := hA
  obtain ⟨J, ⟨hηp, Kη, hηb⟩, ⟨hZp, Kz, hZb⟩, ⟨hJ, _⟩, _⟩ := hA'
  have hΛp := L34.Λ₀_pos M hM
  have hKΛ : M.Λ₀ ^ 2 ≤ K := by rw [hΛ]; exact le_max_left _ _
  -- the Girsanov measure is a probability measure
  set K' : ℝ := max (max Kz 0) M.Λ₀ with hK'
  have hZK : ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K' * S.P A := fun s h1 h2 A hA' =>
    (hZb s h1 h2 A hA').trans (by
      gcongr; exact (le_max_left _ _).trans (le_max_left _ _))
  have hαZ : ∀ r : ℝ≥0, t ≤ r → r ≤ M.T → ∀ ω,
      |M.alpha (fun _ _ => θ) Z r ω| ≤ K' * |Z r ω| := fun r _ hr ω =>
    (L25.Ih_bound M θ hM ⟨r.2, by exact_mod_cast hr⟩ _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  have hQprob : IsProbabilityMeasure (M.girsanov S t (M.alpha (fun _ _ => θ) Z) I) :=
    (girsanov_bmo_mean_zero S t M.T ht.le Z _ J I K' hZK hαZ hJ hI).1
  set Q := M.girsanov S t (M.alpha (fun _ _ => θ) Z) I with hQ
  -- constants
  have ht' : (t : ℝ) < M.T := by exact_mod_cast ht
  have hLbar0 := R35.Lbar_le_zero M hM θ (NNReal.coe_nonneg t) ht'.le
  set b : ℝ := (M.T : ℝ) - t with hb
  have hb0 : 0 < b := by rw [hb]; linarith
  set Sm : ℝ := M.Lbar θ t - x + ((M.T : ℝ) - t - x) with hSm
  have hS0 : 0 < Sm := by rw [hSm]; linarith
  set u : ℝ := K * C2 * Sm with hu
  have hu0 : 0 < u := by positivity
  set l : ℝ := Real.sqrt (2 * b / u) with hl
  have hl0 : 0 < l := Real.sqrt_pos.2 (by positivity)
  have hl2 : l ^ 2 = 2 * b / u := Real.sq_sqrt (by positivity)
  set c : ℝ := l * K / 2 with hc
  have hc0 : 0 ≤ c := by positivity
  -- measurability
  have hj1 : Measurable (fun p : ℝ × Ω => ENNReal.ofReal
      ((Z (min p.1.toNNReal M.T) p.2) ^ 2 + M.C₀ - η (min p.1.toNNReal M.T) p.2)) :=
    ENNReal.measurable_ofReal.comp ((((Conv.prog_joint hZp M.T).measurable.pow_const 2).add_const _).sub
      (Conv.prog_joint hηp M.T).measurable)
  have hj2 : Measurable (fun p : ℝ × Ω => ENNReal.ofReal ((η (min p.1.toNNReal M.T) p.2) ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((Conv.prog_joint hηp M.T).measurable.pow_const 2)
  set F1 : Ω → ℝ≥0∞ := fun ω => ∫⁻ r in Icc (t : ℝ) M.T,
    ENNReal.ofReal ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω) with hF1
  set F2 : Ω → ℝ≥0∞ := fun ω => ∫⁻ r in Icc (t : ℝ) M.T,
    ENNReal.ofReal ((η r.toNNReal ω) ^ 2) with hF2
  have hF1m : Measurable F1 := by
    have := hj1.lintegral_prod_left' (μ := volume.restrict (Icc (t : ℝ) M.T))
    convert this using 1
    funext ω
    refine setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    simp only [Conv.min_toNNReal hr.2]
  -- pointwise bound
  have hpt : ∀ ω, ∀ r ∈ Icc (t : ℝ) M.T,
      ENNReal.ofReal |M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω| ≤
        ENNReal.ofReal c * (ENNReal.ofReal ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω)
          + ENNReal.ofReal ((η r.toNNReal ω) ^ 2)) + ENNReal.ofReal (1 / l) := by
    intro ω r hr
    have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨(NNReal.coe_nonneg t).trans hr.1, hr.2⟩
    have htr : t ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le hr0.1).2 hr.1
    have hrT : r.toNNReal ≤ M.T := by
      rw [← Real.toNNReal_coe (r := M.T)]; exact Real.toNNReal_le_toNNReal hr.2
    have hηr := (hηb r.toNNReal htr hrT ω).2
    have hp := pt (l := l) (K := K) (C0 := M.C₀) hl0 hΛp.le hK1 hKΛ
      (L25.Ih_bound M θ hM hr0 (Z r.toNNReal ω)) hηr
    have hq1 : 0 ≤ (Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω := by nlinarith [sq_nonneg (Z r.toNNReal ω)]
    rw [← ENNReal.ofReal_add hq1 (sq_nonneg _), ← ENNReal.ofReal_mul hc0,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hp
  -- integrate in time
  have hinner : ∀ ω, ∫⁻ r in Icc (t : ℝ) M.T,
      ENNReal.ofReal |M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω| ≤
        ENNReal.ofReal c * (F1 ω + F2 ω) + ENNReal.ofReal (1 / l) * ENNReal.ofReal b := by
    intro ω
    have hae1 : AEMeasurable (fun r : ℝ => ENNReal.ofReal ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω))
        (volume.restrict (Icc (t : ℝ) M.T)) := by
      refine (hj1.comp (measurable_id.prodMk (measurable_const (a := ω)))).aemeasurable.congr
        ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun r hr => ?_))
      simp only [Function.comp, id, Conv.min_toNNReal hr.2]
    calc ∫⁻ r in Icc (t : ℝ) M.T, ENNReal.ofReal |M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω|
        ≤ ∫⁻ r in Icc (t : ℝ) M.T, (ENNReal.ofReal c *
            (ENNReal.ofReal ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω)
              + ENNReal.ofReal ((η r.toNNReal ω) ^ 2)) + ENNReal.ofReal (1 / l)) :=
          setLIntegral_mono' measurableSet_Icc (hpt ω)
      _ = ENNReal.ofReal c * (F1 ω + F2 ω) + ENNReal.ofReal (1 / l) * ENNReal.ofReal b := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left' hae1, lintegral_const, Measure.restrict_apply_univ,
            Real.volume_Icc]
  -- integrate in ω
  calc ∫⁻ ω, ∫⁻ r in Icc (t : ℝ) M.T, ENNReal.ofReal |M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω| ∂volume ∂Q
      ≤ ∫⁻ ω, (ENNReal.ofReal c * (F1 ω + F2 ω) + ENNReal.ofReal (1 / l) * ENNReal.ofReal b) ∂Q :=
        lintegral_mono hinner
    _ = ENNReal.ofReal c * (∫⁻ ω, F1 ω ∂Q + ∫⁻ ω, F2 ω ∂Q)
          + ENNReal.ofReal (1 / l) * ENNReal.ofReal b := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left hF1m, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal (C2 * (M.Lbar θ t - x))
          + ENNReal.ofReal (C2 * ((M.T : ℝ) - t - x)))
          + ENNReal.ofReal (1 / l) * ENNReal.ofReal b := by
        gcongr
    _ = ENNReal.ofReal (c * (C2 * Sm) + 1 / l * b) := by
        have hA0 : 0 ≤ C2 * (M.Lbar θ t - x) := by have := sub_nonneg.2 hx; positivity
        have hB0 : 0 ≤ C2 * ((M.T : ℝ) - t - x) := by
          apply mul_nonneg hC2.le; linarith
        rw [← ENNReal.ofReal_add hA0 hB0, ← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; rw [hSm]; ring
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        -- c * C2 * Sm = l * u / 2 and b / l = l * u / 2
        have e1 : c * (C2 * Sm) = l * u / 2 := by rw [hc, hu]; ring
        have e2 : 1 / l * b = l * u / 2 := by
          field_simp
          have : l ^ 2 * u = 2 * b := by rw [hl2]; field_simp
          nlinarith [this]
        rw [e1, e2]
        have hsq : Real.sqrt (2 * K * C2) * Real.sqrt (b * Sm) = Real.sqrt (2 * b * u) := by
          rw [← Real.sqrt_mul (by positivity), hu]; congr 1; ring
        rw [hsq]
        have hlu : l * u = Real.sqrt (2 * b * u) := by
          rw [hl, show 2 * b * u = (2 * b / u) * u ^ 2 by field_simp]
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hu0.le]
        linarith
end Q36
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q218

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- The time-clamped effort `α'_r = I^h(θ; r ∧ T, Z_r)` started at `t` is progressive. -/
lemma alphac_prog (hM : M.A22) {Ω : Type} [mΩ : MeasurableSpace Ω] (S : Setting Ω) (t : ℝ≥0)
    (Z : ℝ≥0 → Ω → ℝ) (hZ : IsStronglyProgressive (S.filt t) Z) :
    IsStronglyProgressive (S.filt t)
      (startAt t (fun r ω => M.Ih θ (Q61h.clampT M r) (Z r ω))) := by
  classical
  intro s
  have heq : (fun p : Set.Iic s × Ω =>
      startAt t (fun r ω => M.Ih θ (Q61h.clampT M r) (Z r ω)) p.1 p.2) =
      fun p => if p ∈ {p : Set.Iic s × Ω | t ≤ (p.1 : ℝ≥0)} then
        M.Ih θ (Q61h.clampT M ((p.1 : ℝ≥0) : ℝ)) (Z p.1 p.2) else 0 := by
    funext p; by_cases hp : t ≤ (p.1 : ℝ≥0) <;> simp [startAt, hp]
  rw [heq]
  letI : MeasurableSpace Ω := S.filt t s
  have hcoe : Measurable (fun p : Set.Iic s × Ω => ((p.1 : ℝ≥0) : ℝ)) :=
    (measurable_subtype_coe.comp measurable_fst).coe_nnreal_real
  have hc : MeasurableSet {p : Set.Iic s × Ω | t ≤ (p.1 : ℝ≥0)} :=
    measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_fst)
  refine (Measurable.ite hc ?_ measurable_const).stronglyMeasurable
  exact (Q61h.Ih_meas M θ hM).comp (hcoe.prodMk (hZ s).measurable)

lemma alphac_bound (hM : M.A22) (r z : ℝ) :
    |M.Ih θ (Q61h.clampT M r) z| ≤ M.Λ₀ * |z| :=
  L25.Ih_bound M θ hM (Q61h.clampT_mem M r) z

lemma Lbar_eq_set {a : ℝ} (haT : a ≤ M.T) :
    M.Lbar θ a = ∫ r in Icc a M.T, M.f θ r M.C₀ := by
  unfold Model.Lbar
  rw [intervalIntegral.integral_of_le haT, integral_Icc_eq_integral_Ioc]

/-- (2.18), "only if": an admissible contract for `(t, x)` forces `x ≤ L̄^θ_t`. -/
theorem le_Lbar (hM : M.A22) {Ω : Type} [mΩ : MeasurableSpace Ω] (S : Setting Ω) (t : ℝ≥0)
    (x : ℝ) (ht : t < M.T) (η Z : ℝ≥0 → Ω → ℝ) (hA : M.InA S θ t x η Z) :
    x ≤ M.Lbar θ t := by
  classical
  obtain ⟨J, ⟨hηp, Kη, hηb⟩, ⟨hZp, Kz, hZb⟩, ⟨hJ, hJc⟩, hfin⟩ := hA
  have hΛ := L34.Λ₀_pos M hM
  set α' : ℝ≥0 → Ω → ℝ := fun r ω => M.Ih θ (Q61h.clampT M r) (Z r ω) with hα'
  have hαp := alphac_prog M θ hM S t Z hZp
  -- square integrability of the clamped effort
  have hpt : ∀ r ω, ‖startAt t α' r ω‖ₑ ^ 2 ≤ ENNReal.ofReal (M.Λ₀ ^ 2) * ‖startAt t Z r ω‖ₑ ^ 2 := by
    intro r ω
    by_cases hr : t ≤ r
    · simp only [startAt, if_pos hr, hα', Real.enorm_eq_ofReal_abs]
      rw [ENNReal.ofReal_pow hΛ.le, ← mul_pow, ← ENNReal.ofReal_mul hΛ.le]
      gcongr
      exact alphac_bound M θ hM _ _
    · simp [startAt, hr]
  have hL2 : L2F (S.filt t) S.P M.T (startAt t α') := by
    refine ⟨hαp, ?_⟩
    have hb : ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) M.T, ‖startAt t α' s.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P ≤
        ENNReal.ofReal (M.Λ₀ ^ 2) *
          ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) M.T, ‖startAt t Z s.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P := by
      calc ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) M.T, ‖startAt t α' s.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
          ≤ ∫⁻ ω, ENNReal.ofReal (M.Λ₀ ^ 2) *
              ∫⁻ s in Icc (0:ℝ) M.T, ‖startAt t Z s.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P := by
            refine lintegral_mono fun ω => ?_
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact lintegral_mono fun r => hpt _ _
        _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    exact lt_of_le_of_lt hb (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ.1.2)
  obtain ⟨I, hI⟩ := ito_exists_filt S t M.T (startAt t α') hL2
    (fun s hs ω => by simp [startAt, not_le.2 hs])
  set K : ℝ := max (max Kz 0) M.Λ₀ with hK
  have hZK : ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A := fun s h1 h2 A hA' =>
    (hZb s h1 h2 A hA').trans (by
      gcongr; exact (le_max_left _ _).trans (le_max_left _ _))
  have hαZ : ∀ r : ℝ≥0, t ≤ r → r ≤ M.T → ∀ ω, |α' r ω| ≤ K * |Z r ω| := fun r _ _ ω =>
    (alphac_bound M θ hM _ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  obtain ⟨hQprob, hMint, hM0⟩ := girsanov_bmo_mean_zero S t M.T ht.le Z α' J I K hZK hαZ hJ hI
  -- the pathwise inequality
  have hpath : ∀ᵐ ω ∂S.P, x + (J M.T ω - J t ω -
      ∫ r in Icc (t : ℝ) M.T, Z r.toNNReal ω * α' r.toNNReal ω) ≤ M.Lbar θ t := by
    filter_upwards [hfin, Conv.energy_ae_fin hJ.1] with ω ⟨hint, hfwd⟩ hE
    have hmem : ∀ r ∈ Icc (t : ℝ) M.T, r ∈ Icc (0:ℝ) M.T := fun r hr =>
      ⟨(NNReal.coe_nonneg t).trans hr.1, hr.2⟩
    have htr : ∀ r ∈ Icc (t : ℝ) M.T, t ≤ r.toNNReal := fun r hr => by
      rw [← Real.toNNReal_coe (r := t)]; exact Real.toNNReal_le_toNNReal hr.1
    have hrT : ∀ r ∈ Icc (t : ℝ) M.T, r.toNNReal ≤ M.T := fun r hr => by
      rw [← Real.toNNReal_coe (r := M.T)]; exact Real.toNNReal_le_toNNReal hr.2
    have hZ2 : IntegrableOn (fun r : ℝ => (Z r.toNNReal ω) ^ 2) (Icc (t : ℝ) M.T) :=
      (Conv.integrableOn_sq hJ.1.1 M.T (NNReal.coe_nonneg t) ω hE).congr_fun
        (fun r hr => by simp only [startAt, if_pos (htr r hr)]) measurableSet_Icc
    -- measurable versions of the paths
    have hzm : Measurable fun r : ℝ => Z (min r.toNNReal M.T) ω :=
      Measurable.of_uncurry_right (f := fun (r : ℝ) (ω : Ω) => Z (min r.toNNReal M.T) ω)
        (Conv.prog_joint hZp M.T).measurable
    have hprod : Measurable fun r : ℝ => Z (min r.toNNReal M.T) ω *
        M.Ih θ (Q61h.clampT M ((min r.toNNReal M.T : ℝ≥0) : ℝ)) (Z (min r.toNNReal M.T) ω) :=
      hzm.mul ((Q61h.Ih_meas M θ hM).comp
        (((measurable_real_toNNReal.min measurable_const).coe_nnreal_real).prodMk hzm))
    have hZα : IntegrableOn (fun r : ℝ => Z r.toNNReal ω * α' r.toNNReal ω) (Icc (t : ℝ) M.T) := by
      refine Integrable.mono' (hZ2.const_mul M.Λ₀) ?_ ?_
      · refine hprod.aestronglyMeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
          (Eventually.of_forall fun r hr => ?_))
        simp only [hα', min_eq_left (hrT r hr)]
      · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun r hr => ?_)
        have hb := alphac_bound M θ hM (r.toNNReal : ℝ) (Z r.toNNReal ω)
        simp only [hα', Real.norm_eq_abs, abs_mul]
        nlinarith [abs_nonneg (Z r.toNNReal ω), sq_abs (Z r.toNNReal ω)]
    have hdiff : IntegrableOn (fun r => M.drift θ η Z ω r - Z r.toNNReal ω * α' r.toNNReal ω)
        (Icc (t : ℝ) M.T) := hint.sub hZα
    have hle : ∫ r in Icc (t : ℝ) M.T, (M.drift θ η Z ω r - Z r.toNNReal ω * α' r.toNNReal ω) ≤
        ∫ r in Icc (t : ℝ) M.T, M.f θ r M.C₀ := by
      refine setIntegral_mono_on hdiff (L34.intOn_fC₀ M θ hM (NNReal.coe_nonneg t) le_rfl)
        measurableSet_Icc fun r hr => ?_
      have hr0 := hmem r hr
      have hrr : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal _ hr0.1
      have hηr := (hηb r.toNNReal (htr r hr) (hrT r hr) ω).2
      have hfm : M.f θ r (η r.toNNReal ω) ≤ M.f θ r M.C₀ :=
        (L34.f_strictMonoOn M hM θ hr0).monotoneOn hηr (mem_Iic.2 le_rfl) hηr
      have hh := hM.h_nonneg θ r hr0 (M.Ih θ r (Z r.toNNReal ω))
      simp only [Model.drift, Model.H, hα', hrr, Q61h.clampT_eq M hr0]
      linarith
    have hsplit : ∫ r in Icc (t : ℝ) M.T, M.drift θ η Z ω r =
        (∫ r in Icc (t : ℝ) M.T, (M.drift θ η Z ω r - Z r.toNNReal ω * α' r.toNNReal ω)) +
        ∫ r in Icc (t : ℝ) M.T, Z r.toNNReal ω * α' r.toNNReal ω := by
      rw [← integral_add hdiff hZα]; congr 1; funext r; ring
    have hf := hfwd
    simp only [Model.fwd] at hf
    rw [Lbar_eq_set M θ (by exact_mod_cast ht.le)]
    linarith
  -- integrate under the Girsanov measure
  set Q := S.P.withDensity fun ω => ENNReal.ofReal (Real.exp
      (I M.T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) M.T, (α' r.toNNReal ω) ^ 2)) with hQ
  have hQP : Q ≪ S.P := withDensity_absolutelyContinuous _ _
  haveI := hQprob
  calc x = ∫ ω, (x + (J M.T ω - J t ω -
        ∫ r in Icc (t : ℝ) M.T, Z r.toNNReal ω * α' r.toNNReal ω)) ∂Q := by
        rw [integral_add (integrable_const x) hMint, hM0, integral_const]
        simp
    _ ≤ ∫ _ω, M.Lbar θ t ∂Q :=
        integral_mono_ae ((integrable_const x).add hMint) (integrable_const _) (hQP.ae_le hpath)
    _ = M.Lbar θ t := by rw [integral_const]; simp

/-- (2.18): for `t < T`, `𝒜^θ_{t,x} ≠ ∅` if and only if `x ≤ L̄^θ_t`. -/
theorem eq218 (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t : ℝ≥0) (x : ℝ)
    (ht : t < M.T) : (∃ η Z : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z) ↔ x ≤ M.Lbar θ t := by
  constructor
  · rintro ⟨η, Z, h⟩; exact le_Lbar M θ hM S t x ht η Z h
  · intro hx
    obtain ⟨N, hN⟩ := (lemma_3_4 M hM S θ t ht 1 one_pos).1 x hx
    exact ⟨_, _, (hN N le_rfl).2.2.2.1⟩

end Q218
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q36b

theorem val_bound (T : ℝ≥0) (C₀ Λ₀ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ≥0), t < M.T →
    ∀ v ∈ M.valSet0 S θ t,
      |v| ≤ C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - M.R θ t + ((M.T : ℝ) - t - M.R θ t))) := by
  obtain ⟨C, hC, hb⟩ := Q36.reward_bound T C₀ Λ₀
  refine ⟨C, hC, ?_⟩
  intro Θ _ M hT hC0 hΛ hM Ω _ S θ t ht v hv
  obtain ⟨x, η, Z, J, I, hA, hR, hI, _, _, rfl⟩ := hv
  have := S.isProb
  -- `R_t ≤ x ≤ L̄_t`
  have hxR : M.R θ t ≤ x := by
    obtain ⟨ω, hω⟩ := hR.exists
    have h := hω t le_rfl ht.le
    simpa [Model.fwd] using h
  have hxL : x ≤ M.Lbar θ t := Q218.le_Lbar M θ hM S t x ht η Z ⟨J, hA⟩
  have hbd := hb M hT hC0 hΛ hM S θ t x ht hxL η Z ⟨J, hA⟩ I hI
  set Q := M.girsanov S t (M.alpha (fun _ _ => θ) Z) I
  set f : Ω → ℝ → ℝ := fun ω r => M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω
  have hG : ∀ ω, ENNReal.ofReal |∫ r in Icc (t : ℝ) M.T, f ω r| ≤
      ∫⁻ r in Icc (t : ℝ) M.T, ENNReal.ofReal |f ω r| := fun ω =>
    (ENNReal.ofReal_le_ofReal MeasureTheory.abs_integral_le_integral_abs).trans
      (Conv.ofReal_int_le (Eventually.of_forall fun _ => abs_nonneg _))
  have hmain : ENNReal.ofReal |∫ ω, (∫ r in Icc (t : ℝ) M.T, f ω r) ∂Q| ≤
      ENNReal.ofReal (C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - x + ((M.T : ℝ) - t - x)))) :=
    calc _ ≤ ENNReal.ofReal (∫ ω, |∫ r in Icc (t : ℝ) M.T, f ω r| ∂Q) :=
          ENNReal.ofReal_le_ofReal MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫⁻ ω, ENNReal.ofReal |∫ r in Icc (t : ℝ) M.T, f ω r| ∂Q :=
          Conv.ofReal_int_le (Eventually.of_forall fun _ => abs_nonneg _)
      _ ≤ ∫⁻ ω, ∫⁻ r in Icc (t : ℝ) M.T, ENNReal.ofReal |f ω r| ∂volume ∂Q := lintegral_mono hG
      _ ≤ _ := hbd
  have hmono : C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - x + ((M.T : ℝ) - t - x))) ≤
      C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - M.R θ t + ((M.T : ℝ) - t - M.R θ t))) := by
    have ht' : (t : ℝ) < M.T := by exact_mod_cast ht
    gcongr
  have hfin := hmain.trans (ENNReal.ofReal_le_ofReal hmono)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfin

/-- The bound for `V^P_0(θ; t) = sup valSet0`, which also covers an empty value set. -/
theorem V0P_bound (T : ℝ≥0) (C₀ Λ₀ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ), 0 ≤ t → t < M.T →
      |M.V0P S θ t| ≤ C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - M.R θ t + ((M.T : ℝ) - t - M.R θ t))) := by
  obtain ⟨C, hC, hb⟩ := val_bound T C₀ Λ₀
  refine ⟨C, hC, ?_⟩
  intro Θ _ M hT hC0 hΛ hM Ω _ S θ t h0 ht
  have ht' : t.toNNReal < M.T := by
    rw [← Real.toNNReal_coe (r := M.T)]; exact (Real.toNNReal_lt_toNNReal_iff (lt_of_le_of_lt h0 ht)).2 ht
  have hcoe : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal _ h0
  have hb' := hb M hT hC0 hΛ hM S θ t.toNNReal ht'
  rw [hcoe] at hb'
  set B := C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - M.R θ t + ((M.T : ℝ) - t - M.R θ t)))
  have hB0 : 0 ≤ B := by positivity
  unfold Model.V0P
  rcases (M.valSet0 S θ t.toNNReal).eq_empty_or_nonempty with he | hne
  · rw [he, Real.sSup_empty, abs_zero]; exact hB0
  · have hbdd : BddAbove (M.valSet0 S θ t.toNNReal) :=
      ⟨B, fun v hv => (le_abs_self v).trans (hb' v hv)⟩
    rw [abs_le]
    obtain ⟨v, hv⟩ := hne
    constructor
    · have := neg_abs_le v
      have := hb' v hv
      have := le_csSup hbdd hv
      linarith
    · exact csSup_le ⟨v, hv⟩ fun w hw => (le_abs_self w).trans (hb' w hw)
end Q36b
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q36c

theorem u0bar_bound (T : ℝ≥0) (C₀ Λ₀ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    M.A27 → ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t : ℝ), 0 ≤ t → t < M.T →
      |M.u0bar S t + M.cP t| ≤ C * Real.sqrt ((M.T : ℝ) - t) := by
  obtain ⟨C, hC, hb⟩ := Q36b.V0P_bound T C₀ Λ₀
  set K : ℝ := (T : ℝ) + 2 * max Λ₀ 0 + 1 with hK
  have hK0 : 0 < K := by have := T.2; have := le_max_right Λ₀ 0; rw [hK]; linarith
  refine ⟨C * Real.sqrt K, by positivity, ?_⟩
  intro Θ _ M hT hC0 hΛ hM h27 Ω _ S t h0 ht
  have hmem : t ∈ Icc (0:ℝ) M.T := ⟨h0, ht.le⟩
  set B := C * Real.sqrt K * Real.sqrt ((M.T : ℝ) - t) with hB
  have hB0 : 0 ≤ B := by positivity
  have hθ : ∀ θ : Θ, |M.V0P S θ t| ≤ B := by
    intro θ
    refine (hb M hT hC0 hΛ hM S θ t h0 ht).trans ?_
    have hL := R35.Lbar_le_zero M hM θ h0 ht.le
    have hR := (h27.R_bounds θ t hmem).1
    have hle : ((M.T : ℝ) - t) * (M.Lbar θ t - M.R θ t + ((M.T : ℝ) - t - M.R θ t)) ≤
        ((M.T : ℝ) - t) * K := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have h1 : M.Λ₀ ≤ max Λ₀ 0 := by rw [hΛ]; exact le_max_left _ _
      have h2 : (M.T : ℝ) = T := by rw [hT]
      rw [hK]; linarith
    calc C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - M.R θ t + ((M.T : ℝ) - t - M.R θ t)))
        ≤ C * Real.sqrt (((M.T : ℝ) - t) * K) := by gcongr
      _ = B := by
        rw [hB, Real.sqrt_mul (by linarith)]; ring
  have heq : M.u0bar S t + M.cP t = ⨆ θ : Θ, M.V0P S θ t := by
    unfold Model.u0bar; ring
  rw [heq]
  rcases isEmpty_or_nonempty Θ with hE | hN
  · rw [Real.iSup_of_isEmpty, abs_zero]; exact hB0
  · have hbdd : BddAbove (Set.range fun θ : Θ => M.V0P S θ t) :=
      ⟨B, by rintro _ ⟨θ, rfl⟩; exact (le_abs_self _).trans (hθ θ)⟩
    rw [abs_le]
    obtain ⟨θ0⟩ := id hN
    constructor
    · have := le_ciSup hbdd θ0
      have := neg_abs_le (M.V0P S θ0 t)
      have := hθ θ0
      linarith
    · exact ciSup_le fun θ => (le_abs_self _).trans (hθ θ)
end Q36c
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q76f

theorem val_le (T : ℝ≥0) (C₀ Λ₀ : ℝ) : ∃ C1 : ℝ, 0 < C1 ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (g : ℝ → ℝ) (D : ℝ), 0 ≤ D →
      (∀ s : ℝ, 0 ≤ s → s < M.T → g s ≤ D * Real.sqrt ((M.T : ℝ) - s)) →
      ∀ (θ : Θ) (t' : ℝ≥0) (x : ℝ), t' < M.T → x ≤ M.Lbar θ t' →
      ∀ v ∈ M.valSetWith S g θ t' x, v ≤ Real.sqrt ((M.T : ℝ) - t') *
        (C1 * Real.sqrt (M.Lbar θ t' - x + ((M.T : ℝ) - t' - x)) + D) := by
  obtain ⟨C1, hC1, hb1⟩ := Q36.reward_bound T C₀ Λ₀
  refine ⟨C1, hC1, ?_⟩
  intro Θ _ M hT hC0 hΛ hM Ω _ S g D hD hg θ t' x ht' hx
  set t : ℝ := (t' : ℝ) with htdef
  have hcoe : ((t' : ℝ≥0) : ℝ) = t := rfl
  have ht : t < M.T := by exact_mod_cast ht'
  set B : ℝ := Real.sqrt ((M.T : ℝ) - t) *
    (C1 * Real.sqrt (M.Lbar θ t - x + ((M.T : ℝ) - t - x)) + D) with hB
  have hB0 : 0 ≤ B := by positivity
  rintro v ⟨η, Z, J, I, hA, hI, hint, hInt, rfl⟩
  have := S.isProb
  have hx' : x ≤ M.Lbar θ t' := by rw [hcoe]; exact hx
  have hbd := hb1 M hT hC0 hΛ hM S θ t' x ht' hx' η Z ⟨J, hA⟩ I hI
  try rw [hcoe] at hbd
  -- the Girsanov measure is a probability measure
  obtain ⟨⟨hηp, Kη, hηb⟩, ⟨hZp, Kz, hZb⟩, ⟨hJ, _⟩, _⟩ := hA
  set K' : ℝ := max (max Kz 0) M.Λ₀ with hK'
  have hZK : ∀ s : ℝ≥0, t' ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt t' s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K' * S.P A := fun s h1 h2 A hA' =>
    (hZb s h1 h2 A hA').trans (by
      gcongr; exact (le_max_left _ _).trans (le_max_left _ _))
  have hαZ : ∀ r : ℝ≥0, t' ≤ r → r ≤ M.T → ∀ ω,
      |M.alpha (fun _ _ => θ) Z r ω| ≤ K' * |Z r ω| := fun r _ hr ω =>
    (L25.Ih_bound M θ hM ⟨r.2, by exact_mod_cast hr⟩ _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  have hQprob : IsProbabilityMeasure (M.girsanov S t' (M.alpha (fun _ _ => θ) Z) I) :=
    (girsanov_bmo_mean_zero S t' M.T ht'.le Z _ J I K' hZK hαZ hJ hI).1
  set Q := M.girsanov S t' (M.alpha (fun _ _ => θ) Z) I
  set τ : Ω → ℝ≥0 := M.hitTime θ t' x η Z J with hτ
  set f : Ω → ℝ → ℝ := fun ω r => M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω with hf
  set F : Ω → ℝ := fun ω => (∫ r in Icc (t' : ℝ) (τ ω), f ω r) +
    (if τ ω < M.T then g (τ ω) else 0) with hF
  set B2 : ℝ := D * Real.sqrt ((M.T : ℝ) - t) with hB2
  -- pointwise bound
  have hpt : ∀ᵐ ω ∂S.P, F ω ≤ (∫ r in Icc (t : ℝ) M.T, |f ω r|) + B2 := by
    filter_upwards [hint] with ω hω
    have hτT : τ ω ≤ M.T := hittingBtwn_le ω
    have htτ : t' ≤ τ ω := le_hittingBtwn ht'.le ω
    have h1 : ∫ r in Icc (t' : ℝ) (τ ω), f ω r ≤ ∫ r in Icc (t : ℝ) M.T, |f ω r| := by
      rw [← hcoe]
      refine (le_abs_self _).trans ((abs_integral_le_integral_abs).trans ?_)
      refine setIntegral_mono_set hω.abs (Eventually.of_forall fun _ => abs_nonneg _) ?_
      exact Eventually.of_forall (Icc_subset_Icc le_rfl (by exact_mod_cast hτT))
    have h2 : (if τ ω < M.T then g (τ ω) else 0) ≤ B2 := by
      split_ifs with hlt
      · have hτ0 : (0:ℝ) ≤ τ ω := (τ ω).2
        have hτlt : ((τ ω : ℝ≥0) : ℝ) < M.T := by exact_mod_cast hlt
        have htτ' : t ≤ ((τ ω : ℝ≥0) : ℝ) := by rw [← hcoe]; exact_mod_cast htτ
        have hs : Real.sqrt ((M.T : ℝ) - (τ ω)) ≤ Real.sqrt ((M.T : ℝ) - t) :=
          Real.sqrt_le_sqrt (by linarith)
        calc g (τ ω) ≤ D * Real.sqrt ((M.T : ℝ) - (τ ω)) := hg _ hτ0 hτlt
          _ ≤ B2 := by rw [hB2]; gcongr
      · rw [hB2]; positivity
    simp only [hF]
    linarith
  -- integrate
  have hv : ∫ ω, F ω ∂Q ≤ ∫ ω, max (F ω) 0 ∂Q :=
    integral_mono hInt hInt.pos_part fun ω => le_max_left _ _
  have hQP : Q ≪ S.P := withDensity_absolutelyContinuous _ _
  have hfin : ENNReal.ofReal (∫ ω, F ω ∂Q) ≤ ENNReal.ofReal B := by
    calc ENNReal.ofReal (∫ ω, F ω ∂Q) ≤ ENNReal.ofReal (∫ ω, max (F ω) 0 ∂Q) :=
          ENNReal.ofReal_le_ofReal hv
      _ ≤ ∫⁻ ω, ENNReal.ofReal (max (F ω) 0) ∂Q :=
          Conv.ofReal_int_le (Eventually.of_forall fun _ => le_max_right _ _)
      _ ≤ ∫⁻ ω, (∫⁻ r in Icc (t : ℝ) M.T, ENNReal.ofReal |f ω r|) + ENNReal.ofReal B2 ∂Q := by
          refine lintegral_mono_ae ?_
          filter_upwards [hQP.ae_le hpt, hQP.ae_le hint] with ω hω hiω
          try rw [← hcoe] at hiω
          have hab : 0 ≤ ∫ r in Icc (t : ℝ) M.T, |f ω r| :=
            setIntegral_nonneg measurableSet_Icc fun _ _ => abs_nonneg _
          have hB20 : 0 ≤ B2 := by rw [hB2]; positivity
          calc ENNReal.ofReal (max (F ω) 0)
              ≤ ENNReal.ofReal ((∫ r in Icc (t : ℝ) M.T, |f ω r|) + B2) :=
                ENNReal.ofReal_le_ofReal (max_le hω (by linarith))
            _ = ENNReal.ofReal (∫ r in Icc (t : ℝ) M.T, |f ω r|) + ENNReal.ofReal B2 :=
                ENNReal.ofReal_add hab hB20
            _ ≤ _ := by
                gcongr
                exact Conv.ofReal_int_le (Eventually.of_forall fun _ => abs_nonneg _)
      _ = (∫⁻ ω, ∫⁻ r in Icc (t : ℝ) M.T, ENNReal.ofReal |f ω r| ∂volume ∂Q) + ENNReal.ofReal B2 := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (C1 * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - x + ((M.T : ℝ) - t - x))))
            + ENNReal.ofReal B2 := by gcongr
      _ ≤ ENNReal.ofReal B := by
          rw [← ENNReal.ofReal_add (by positivity) (by rw [hB2]; positivity)]
          apply ENNReal.ofReal_le_ofReal
          rw [Real.sqrt_mul (by linarith), hB, hB2]
          ring_nf; rfl
  exact (ENNReal.ofReal_le_ofReal_iff hB0).1 hfin

end Q76f
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q44e

section Stoch
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma prog_det'' (𝓕 : Filtration ℝ≥0 mΩ) (g : ℝ → ℝ) (hg : Measurable g) :
    IsStronglyProgressive 𝓕 (fun s (_ : Ω) => g s) := by
  intro i
  exact ((hg.comp (measurable_coe_nnreal_real.comp measurable_subtype_coe)).comp
    measurable_fst).stronglyMeasurable

/-- The zero simple integrand on `[0, T]`. -/
noncomputable def zeroSI'' (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) :
    SimpleIntegrand 𝓕 P T where
  r := 1
  t := ![0, T]
  mono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  start := by simp
  finish := by simp
  ξ := fun _ _ => 0
  meas := fun _ => stronglyMeasurable_const
  sq := fun _ => by simp

lemma ito_zero'' (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (W : ℝ≥0 → Ω → ℝ) : IsItoIntegral 𝓕 P T W (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨⟨isStronglyProgressive_const 𝓕 (0:ℝ), by simp⟩, stronglyAdapted_const 𝓕 (0:ℝ),
    fun _ => zeroSI'' 𝓕 P T, ?_, ?_⟩
  · simp [SimpleIntegrand.eval, zeroSI'']
  · intro u _
    simp [SimpleIntegrand.integral, zeroSI'']

lemma ito_of_ae_zero'' {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {W H J : ℝ≥0 → Ω → ℝ} (hJ : IsItoIntegral 𝓕 P T W (fun _ _ => 0) J)
    (hH : L2F 𝓕 P T H)
    (h0 : ∀ᵐ ω ∂P, ∀ᵐ r ∂(volume.restrict (Icc (0:ℝ) T)), H r.toNNReal ω = 0) :
    IsItoIntegral 𝓕 P T W H J := by
  obtain ⟨_, hA, Hs, h1, h2⟩ := hJ
  refine ⟨hH, hA, Hs, ?_, h2⟩
  refine h1.congr fun m => ?_
  refine lintegral_congr_ae ?_
  filter_upwards [h0] with ω hω
  refine lintegral_congr_ae ?_
  filter_upwards [hω] with r hr
  simp [hr]

end Stoch

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

lemma eta36_le (t : ℝ≥0) (x : ℝ) (n : ℕ) (hC : 0 < M.C₀) (s : ℝ) : M.eta36 θ t x n s ≤ M.C₀ := by
  unfold Model.eta36
  split_ifs
  · unfold Model.If
    exact (Subtype.coe_prop _ : _ ∈ Iic M.C₀)
  · exact le_rfl
  · exact hC.le

/-- Proof of Proposition 4.4: with the contract `(η^{θ;t,x}, 0)` of Lemma 3.4 the agent never quits and
the principal's reward is `−∫_t^T η_s ds ≥ −C₀ (T − t)`; hence the value with quitting is at least
`−C₀ (T − t)` for every new-hire value `g`, as soon as the set of values is bounded above. -/
theorem uWith_ge (hM : M.Standing) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (g : ℝ → ℝ) (t : ℝ) (ht0 : 0 ≤ t)
    (htT : t < M.T) (x : ℝ) (hx1 : M.Lund θ t < x) (hx2 : x ≤ M.Lbar θ t)
    (hbdd : BddAbove (M.valSetWith S g θ t.toNNReal x)) :
    -M.C₀ * ((M.T : ℝ) - t) ≤ M.uWith S g θ t x := by
  have hA22 := hM.a22
  have h31 := hM.a31
  have := S.isProb
  set u : ℝ≥0 := t.toNNReal with hu
  have hut : (u : ℝ) = t := Real.coe_toNNReal t ht0
  have huT : u < M.T := by rw [← NNReal.coe_lt_coe, hut]; exact htT
  have hC0 := hA22.C₀_pos
  rw [← hut] at hx1 hx2
  obtain ⟨N, hN⟩ := (lemma_3_4 M hA22 S θ u huT 1 one_pos).2 h31 x hx1 hx2
  obtain ⟨_, _, _, ⟨J, hAJ⟩, hint, _, hrest⟩ := hN N le_rfl
  have hhit := hrest J hAJ.2.2.1
  set η : ℝ≥0 → Ω → ℝ := fun s _ => M.eta36 θ u x N s with hη
  -- the effort of the zero sensitivity vanishes on `[0, T]`
  have hα0 : ∀ r : ℝ, r ∈ Icc (0:ℝ) M.T → ∀ ω : Ω,
      startAt u (M.alpha (fun _ _ => θ) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ))) r.toNNReal ω = 0 := by
    intro r hr ω
    simp only [startAt, Model.alpha]
    split_ifs
    · exact L34.Ih_zero M hA22 θ (by rw [Real.coe_toNNReal _ hr.1]; exact hr)
    · rfl
  have hαform : startAt u (M.alpha (fun _ _ => θ) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ))) =
      fun (s : ℝ≥0) (_ : Ω) => (fun r : ℝ => if (u : ℝ) ≤ r then M.Ih θ r 0 else 0) (s : ℝ) := by
    funext s ω
    simp only [startAt, Model.alpha, NNReal.coe_le_coe]
  have hL2 : L2F (S.filt u) S.P M.T
      (startAt u (M.alpha (fun _ _ => θ) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)))) := by
    refine ⟨?_, ?_⟩
    · rw [hαform]
      exact prog_det'' _ _ (Measurable.ite measurableSet_Ici hIh measurable_const)
    · have : ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) M.T,
          ‖startAt u (M.alpha (fun _ _ => θ) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ))) s.toNNReal ω‖ₑ ^ 2
            ∂volume ∂S.P = 0 := by
        refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun ω => ?_)
        refine setLIntegral_eq_zero measurableSet_Icc ?_
        intro r hr
        simp [hα0 r hr ω]
      rw [this]; exact ENNReal.zero_lt_top
  have hI : IsItoIntegral (S.filt u) S.P M.T S.B
      (startAt u (M.alpha (fun _ _ => θ) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)))) (fun _ _ => 0) :=
    ito_of_ae_zero'' (ito_zero'' _ _ _ _) hL2
      (Eventually.of_forall fun ω => (ae_restrict_iff' measurableSet_Icc).2
        (Eventually.of_forall fun r hr => hα0 r hr ω))
  -- the Girsanov measure is `ℙ`
  have hQ : M.girsanov S u (M.alpha (fun _ _ => θ) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)))
      (fun _ _ => 0) = S.P := by
    unfold Model.girsanov
    conv_rhs => rw [← withDensity_one (μ := S.P)]
    congr 1
    funext ω
    have hsq : ∫ r in Icc (u : ℝ) M.T,
        (M.alpha (fun _ _ => θ) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) r.toNNReal ω) ^ 2 = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
      have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨(NNReal.coe_nonneg u).trans hr.1, hr.2⟩
      simp only [Model.alpha]
      rw [L34.Ih_zero M hA22 θ (by rw [Real.coe_toNNReal _ hr0.1]; exact hr0)]; simp
    simp [hsq]
  -- the running reward is deterministic
  set c : ℝ := ∫ r in Icc (u : ℝ) M.T,
    (M.Ih θ r 0 - M.eta36 θ u x N ((r.toNNReal : ℝ≥0) : ℝ)) with hc
  have hfint : IntegrableOn (fun r : ℝ => M.Ih θ r 0 - M.eta36 θ u x N ((r.toNNReal : ℝ≥0) : ℝ))
      (Icc (u : ℝ) M.T) := by
    refine (hint.sub (integrableOn_const measure_Icc_lt_top.ne (C := M.C₀))).congr_fun
      (fun r hr => ?_) measurableSet_Icc
    have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨(NNReal.coe_nonneg u).trans hr.1, hr.2⟩
    simp only [L34.Ih_zero M hA22 θ hr0, Real.coe_toNNReal r hr0.1, Pi.neg_apply, Pi.sub_apply]
    ring
  have hF : ∀ᵐ ω ∂S.P,
      ((∫ r in Icc (u : ℝ) (M.hitTime θ u x η (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) J ω),
          (M.Ih θ r ((fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) r.toNNReal ω) - η r.toNNReal ω))
        + (if M.hitTime θ u x η (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) J ω < M.T
          then g (M.hitTime θ u x η (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) J ω) else 0)) = c := by
    filter_upwards [hhit] with ω hω
    rw [hω.2, if_neg (lt_irrefl _), add_zero]
  have hmem : c ∈ M.valSetWith S g θ u x := by
    refine ⟨η, fun _ _ => 0, J, fun _ _ => 0, hAJ, hI, ?_, ?_, ?_⟩
    · exact Eventually.of_forall fun ω => hfint
    · rw [hQ]
      exact (integrable_const c).congr (hF.mono fun ω h => h.symm)
    · rw [hQ, integral_congr_ae hF]
      simp
  -- the reward is at least `−C₀ (T − t)`
  have hcge : -M.C₀ * ((M.T : ℝ) - u) ≤ c := by
    have hc' : c = ∫ r in Icc (u : ℝ) M.T,
        (M.Ih θ r 0 - M.eta36 θ u x N ((r.toNNReal : ℝ≥0) : ℝ)) := rfl
    rw [hc']
    have hmono := setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne (C := -M.C₀))
      hfint measurableSet_Icc fun r hr => by
        have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨(NNReal.coe_nonneg u).trans hr.1, hr.2⟩
        rw [L34.Ih_zero M hA22 θ hr0]
        have := eta36_le M θ u x N hC0 ((r.toNNReal : ℝ≥0) : ℝ)
        linarith
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by exact_mod_cast huT.le),
      smul_eq_mul] at hmono
    linarith
  show _ ≤ sSup (M.valSetWith S g θ t.toNNReal x)
  rw [← hu, ← hut]
  exact hcge.trans (le_csSup hbdd hmem)

/-- Proposition 4.4 (proof): `u₁(θ; t, x) ≥ −C₀ (T − t)` for `x ∈ (L̲^θ_t, L̄^θ_t]`. -/
theorem u1_ge (hM : M.Standing) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (t : ℝ) (ht0 : 0 ≤ t)
    (htT : t < M.T) (x : ℝ) (hx1 : M.Lund θ t < x) (hx2 : x ≤ M.Lbar θ t) :
    -M.C₀ * ((M.T : ℝ) - t) ≤ M.u1 S θ t x := by
  obtain ⟨Cu, hCu, hbu⟩ := Q36c.u0bar_bound M.T M.C₀ M.Λ₀
  have hg : ∀ s : ℝ, 0 ≤ s → s < M.T → M.u0bar S s ≤ Cu * Real.sqrt ((M.T : ℝ) - s) := by
    intro s hs0 hsT
    have h1 := hbu M rfl rfl rfl hM.a22 hM.a31.a27 S s hs0 hsT
    have h2 := hM.a31.cP_nonneg s ⟨hs0, hsT.le⟩
    have := (le_abs_self _).trans h1
    linarith
  obtain ⟨C1, _, hb1⟩ := Q76f.val_le M.T M.C₀ M.Λ₀
  have hut : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht0
  have huT : t.toNNReal < M.T := by rw [← NNReal.coe_lt_coe, hut]; exact htT
  have hx2' : x ≤ M.Lbar θ (t.toNNReal : ℝ≥0) := by rw [hut]; exact hx2
  have hbdd : BddAbove (M.valSetWith S (M.u0bar S) θ t.toNNReal x) :=
    ⟨_, fun w hw => hb1 M rfl rfl rfl hM.a22 S (M.u0bar S) Cu hCu.le hg θ t.toNNReal x huT hx2' w hw⟩
  exact uWith_ge M θ hM S hIh (M.u0bar S) t ht0 htT x hx1 hx2 hbdd

end Q44e
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q71b

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- Theorem 7.1 (7.5), lower growth bound: for every `x ≤ L̄^θ_t` there is an admissible committed
contract (the deterministic `η^{θ;t,x}` of Lemma 3.4 (i) with `Z = 0`) whose principal reward is at
least `−C₀ (T − t)`. -/
theorem lower (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (t : ℝ≥0) (ht : t < M.T) (x : ℝ)
    (hx : x ≤ M.Lbar θ t) :
    ∃ (η Z I : ℝ≥0 → Ω → ℝ), M.InA S θ t x η Z ∧
      IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
      -M.C₀ * ((M.T : ℝ) - t) ≤
        ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I) := by
  have := S.isProb
  set u : ℝ≥0 := t with hu
  have hC0 := hM.C₀_pos
  obtain ⟨N, hN⟩ := (lemma_3_4 M hM S θ u ht 1 one_pos).1 x hx
  obtain ⟨_, _, _, hAJ, hint, _⟩ := hN N le_rfl
  set η : ℝ≥0 → Ω → ℝ := fun s _ => M.eta36 θ u x N s with hη
  have hα0 : ∀ r : ℝ, r ∈ Icc (0:ℝ) M.T → ∀ ω : Ω,
      startAt u (M.alpha (fun _ _ => θ) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ))) r.toNNReal ω = 0 := by
    intro r hr ω
    simp only [startAt, Model.alpha]
    split_ifs
    · exact L34.Ih_zero M hM θ (by rw [Real.coe_toNNReal _ hr.1]; exact hr)
    · rfl
  have hαform : startAt u (M.alpha (fun _ _ => θ) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ))) =
      fun (s : ℝ≥0) (_ : Ω) => (fun r : ℝ => if (u : ℝ) ≤ r then M.Ih θ r 0 else 0) (s : ℝ) := by
    funext s ω
    simp only [startAt, Model.alpha, NNReal.coe_le_coe]
  have hL2 : L2F (S.filt u) S.P M.T
      (startAt u (M.alpha (fun _ _ => θ) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)))) := by
    refine ⟨?_, ?_⟩
    · rw [hαform]
      exact Q44e.prog_det'' _ _ (Measurable.ite measurableSet_Ici hIh measurable_const)
    · have : ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) M.T,
          ‖startAt u (M.alpha (fun _ _ => θ) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ))) s.toNNReal ω‖ₑ ^ 2
            ∂volume ∂S.P = 0 := by
        refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun ω => ?_)
        refine setLIntegral_eq_zero measurableSet_Icc ?_
        intro r hr
        simp [hα0 r hr ω]
      rw [this]; exact ENNReal.zero_lt_top
  have hI : IsItoIntegral (S.filt u) S.P M.T S.B
      (startAt u (M.alpha (fun _ _ => θ) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)))) (fun _ _ => 0) :=
    Q44e.ito_of_ae_zero'' (Q44e.ito_zero'' _ _ _ _) hL2
      (Eventually.of_forall fun ω => (ae_restrict_iff' measurableSet_Icc).2
        (Eventually.of_forall fun r hr => hα0 r hr ω))
  have hQ : M.girsanov S u (M.alpha (fun _ _ => θ) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)))
      (fun _ _ => 0) = S.P := by
    unfold Model.girsanov
    conv_rhs => rw [← withDensity_one (μ := S.P)]
    congr 1
    funext ω
    have hsq : ∫ r in Icc (u : ℝ) M.T,
        (M.alpha (fun _ _ => θ) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) r.toNNReal ω) ^ 2 = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
      have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨(NNReal.coe_nonneg u).trans hr.1, hr.2⟩
      simp only [Model.alpha]
      rw [L34.Ih_zero M hM θ (by rw [Real.coe_toNNReal _ hr0.1]; exact hr0)]; simp
    simp [hsq]
  set c : ℝ := ∫ r in Icc (u : ℝ) M.T,
    (M.Ih θ r 0 - M.eta36 θ u x N ((r.toNNReal : ℝ≥0) : ℝ)) with hc
  have hfint : IntegrableOn (fun r : ℝ => M.Ih θ r 0 - M.eta36 θ u x N ((r.toNNReal : ℝ≥0) : ℝ))
      (Icc (u : ℝ) M.T) := by
    refine (hint.sub (integrableOn_const measure_Icc_lt_top.ne (C := M.C₀))).congr_fun
      (fun r hr => ?_) measurableSet_Icc
    have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨(NNReal.coe_nonneg u).trans hr.1, hr.2⟩
    simp only [L34.Ih_zero M hM θ hr0, Real.coe_toNNReal r hr0.1, Pi.neg_apply, Pi.sub_apply]
    ring
  have hcge : -M.C₀ * ((M.T : ℝ) - u) ≤ c := by
    have hmono := setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne (C := -M.C₀))
      hfint measurableSet_Icc fun r hr => by
        have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨(NNReal.coe_nonneg u).trans hr.1, hr.2⟩
        rw [L34.Ih_zero M hM θ hr0]
        have := Q44e.eta36_le M θ u x N hC0 ((r.toNNReal : ℝ≥0) : ℝ)
        linarith
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by exact_mod_cast ht.le),
      smul_eq_mul] at hmono
    linarith
  refine ⟨η, fun _ _ => 0, fun _ _ => 0, hAJ, hI, ?_⟩
  rw [hQ]
  have hconst : ∀ ω : Ω, (∫ r in Icc (u : ℝ) M.T,
      (M.Ih θ r ((fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) r.toNNReal ω) - η r.toNNReal ω)) = c :=
    fun ω => rfl
  simp only [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact hcge

/-- Theorem 7.1 (7.5), upper growth bound: every admissible committed contract gives the principal
at most `C √((T − t)(L̄^θ_t − x + T − t − x))`, with `C` depending only on `T, C₀, Λ₀`. -/
theorem upper (T : ℝ≥0) (C₀ Λ₀ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ≥0) (x : ℝ),
      t < M.T → x ≤ M.Lbar θ t →
      ∀ η Z : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z →
      ∀ I : ℝ≥0 → Ω → ℝ,
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I →
        ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
            ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)
          ≤ C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - x + ((M.T : ℝ) - t - x))) := by
  obtain ⟨C, hC, hb⟩ := Q36.reward_bound T C₀ Λ₀
  refine ⟨C, hC, ?_⟩
  intro Θ _ M hT hC0 hΛ hM Ω _ S θ t x ht hx η Z hA I hI
  have hbd := hb M hT hC0 hΛ hM S θ t x ht hx η Z hA I hI
  set Q := M.girsanov S t (M.alpha (fun _ _ => θ) Z) I
  set F : Ω → ℝ := fun ω =>
    ∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω) with hF
  have hB0 : 0 ≤ C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - x + ((M.T : ℝ) - t - x))) := by
    positivity
  have h1 : ∀ ω, ‖F ω‖ₑ ≤ ∫⁻ r in Icc (t : ℝ) M.T,
      ENNReal.ofReal |M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω| := by
    intro ω
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    congr 1
    funext r
    exact Real.enorm_eq_ofReal_abs _
  have h2 : ∫⁻ ω, ‖F ω‖ₑ ∂Q ≤ ENNReal.ofReal
      (C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - x + ((M.T : ℝ) - t - x)))) :=
    (lintegral_mono h1).trans hbd
  have h3 : ‖∫ ω, F ω ∂Q‖ₑ ≤ ENNReal.ofReal
      (C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - x + ((M.T : ℝ) - t - x)))) :=
    (enorm_integral_le_lintegral_enorm _).trans h2
  rw [← ofReal_norm_eq_enorm] at h3
  exact (Real.le_norm_self _).trans ((ENNReal.ofReal_le_ofReal_iff hB0).1 h3)

end Q71b
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q71e

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- The modified payment of (4.11): on `[t, t + δ/n)` the payment is lowered so that the drift
`f(θ; s, η_s)` drops by `n`; afterwards it is unchanged. -/
noncomputable def shiftEta {Ω : Type} (t : ℝ≥0) (δ n : ℝ) (η : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun r ω => if t ≤ r ∧ (r : ℝ) < t + δ / n then M.If θ r (M.f θ r (η r ω) - n) else η r ω

/-- Measurability of `p ↦ I_f(θ; s(p), g(p))` on a measurable set where it is well defined. -/
lemma If_measSet' (hM : M.A22) {α : Type} [MeasurableSpace α] (A : Set α) (hA : MeasurableSet A)
    (s g : α → ℝ) (hs : Measurable s) (hg : Measurable g)
    (hAT : ∀ p ∈ A, s p ∈ Icc (0:ℝ) M.T) (hgle : ∀ p ∈ A, g p ≤ M.f θ (s p) M.C₀) (a : ℝ) :
    MeasurableSet (A ∩ {p | M.If θ (s p) (g p) ≤ a}) := by
  by_cases ha : M.C₀ ≤ a
  · have : A ∩ {p | M.If θ (s p) (g p) ≤ a} = A := by
      ext p; simp only [mem_inter_iff, mem_setOf_eq, and_iff_left_iff_imp]
      intro hp; exact le_trans (L34.If_spec M hM θ (hAT p hp) (hgle p hp)).1 ha
    rw [this]; exact hA
  · have : A ∩ {p | M.If θ (s p) (g p) ≤ a} = A ∩ {p | g p ≤ M.f θ (s p) a} := by
      ext p; simp only [mem_inter_iff, mem_setOf_eq, and_congr_right_iff]
      intro hp
      exact L34.If_le_iff M hM θ (hAT p hp) (hgle p hp) (le_of_lt (not_le.1 ha))
    rw [this]
    refine hA.inter (measurableSet_le hg ?_)
    exact hM.f_meas.comp (measurable_const.prodMk (hs.prodMk measurable_const))

/-- Proof of Proposition 4.1 / Theorem 7.1 (i): the contract (4.11) is admissible. If
`(η, Z) ∈ 𝒜^θ_{t,x+δ}` (with continuous Itô integral `J`), `δ > 0`, `n > 0` and `t + δ/n ≤ T`, then
`(ηⁿ, Z) ∈ 𝒜^θ_{t,x}` with the same `J`, and `ηⁿ ≤ η` on `[t, T]`. -/
theorem shift_admissible (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (t : ℝ≥0) (x δ n : ℝ) (hδ : 0 < δ) (hn : 0 < n) (hδn : (t : ℝ) + δ / n ≤ M.T)
    (η Z J : ℝ≥0 → Ω → ℝ) (hA : M.InAWith S θ t (x + δ) η Z J) :
    M.InAWith S θ t x (shiftEta M θ t δ n η) Z J ∧
      ∀ r : ℝ≥0, t ≤ r → r ≤ M.T → ∀ ω, shiftEta M θ t δ n η r ω ≤ η r ω := by
  obtain ⟨⟨hηp, K, hηb⟩, hZ, hJ, hae⟩ := hA
  have hΛ := L34.Λ₀_pos M hM
  have hC0 := hM.C₀_pos
  have hT0 : (0 : ℝ) ≤ M.T := NNReal.coe_nonneg _
  set ηn := shiftEta M θ t δ n η with hηn
  set K1 : ℝ := max K 0 with hK1
  -- the region where the payment is modified lies in `[t, T]`
  have hreg : ∀ r : ℝ≥0, t ≤ r → (r : ℝ) < t + δ / n →
      (r : ℝ) ∈ Icc (0:ℝ) M.T ∧ r ≤ M.T := by
    intro r h1 h2
    have : (r : ℝ) ≤ M.T := by linarith
    exact ⟨⟨r.2, this⟩, by exact_mod_cast this⟩
  have hy : ∀ r : ℝ≥0, t ≤ r → (r : ℝ) < t + δ / n → ∀ ω,
      M.f θ r (η r ω) - n ≤ M.f θ r M.C₀ := by
    intro r h1 h2 ω
    obtain ⟨hr, hrT⟩ := hreg r h1 h2
    have h3 := (hηb r h1 hrT ω).2
    have h4 : M.f θ r (η r ω) ≤ M.f θ r M.C₀ :=
      (L34.f_strictMonoOn M hM θ hr).monotoneOn (mem_Iic.2 h3) (mem_Iic.2 le_rfl) h3
    linarith
  -- uniform lower bound on the modified part
  set B : ℝ := 2 * M.Λ₀ * (-M.f θ 0 (-K1) + M.ρ M.T + n) with hB
  have hlow : ∀ r : ℝ≥0, t ≤ r → (r : ℝ) < t + δ / n → ∀ ω,
      M.C₀ - Real.sqrt B ≤ M.If θ r (M.f θ r (η r ω) - n) := by
    intro r h1 h2 ω
    obtain ⟨hr, hrT⟩ := hreg r h1 h2
    have hsq := L34.If_sq M hM θ hr (hy r h1 h2 ω)
    have hηr := hηb r h1 hrT ω
    have hK1η : -K1 ≤ η r ω := le_trans (neg_le_neg (le_max_left _ _)) hηr.1
    have hK1C : -K1 ≤ M.C₀ := by
      have : -K1 ≤ 0 := neg_nonpos.2 (le_max_right _ _); linarith
    have hfm : M.f θ r (-K1) ≤ M.f θ r (η r ω) :=
      (L34.f_strictMonoOn M hM θ hr).monotoneOn (mem_Iic.2 hK1C) (mem_Iic.2 hηr.2) hK1η
    have hfu := hM.f_unif θ r hr 0 ⟨le_rfl, hT0⟩ (-K1) hK1C
    have hρ : M.ρ |(r : ℝ) - 0| ≤ M.ρ M.T := by
      rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg r)]
      exact hM.modulus.mono (mem_Ici.2 r.2) (mem_Ici.2 hT0) hr.2
    have hfC := hM.f_le θ r hr M.C₀ le_rfl
    have h1' : -M.f θ r (-K1) ≤ -M.f θ 0 (-K1) + M.ρ M.T := by
      have := (abs_le.1 hfu).1; linarith
    have hle : M.f θ r M.C₀ - (M.f θ r (η r ω) - n) ≤ -M.f θ 0 (-K1) + M.ρ M.T + n := by
      have : -1 / M.Λ₀ < 0 := div_neg_of_neg_of_pos (by norm_num) hΛ
      linarith
    have hsq' : (M.C₀ - M.If θ r (M.f θ r (η r ω) - n)) ^ 2 ≤ B := by
      rw [hB]
      calc _ ≤ 2 * M.Λ₀ * (M.f θ r M.C₀ - (M.f θ r (η r ω) - n)) := hsq
        _ ≤ _ := by gcongr
    have := Real.le_sqrt_of_sq_le hsq'
    have h5 : M.C₀ - M.If θ r (M.f θ r (η r ω) - n) ≤ Real.sqrt B :=
      le_trans (le_abs_self _) (by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq')
    linarith
  -- `ηⁿ ≤ η` on `[t, T]`
  have hle : ∀ r : ℝ≥0, t ≤ r → r ≤ M.T → ∀ ω, ηn r ω ≤ η r ω := by
    intro r h1 h2 ω
    simp only [hηn, shiftEta]
    split_ifs with hc
    · obtain ⟨hr, _⟩ := hreg r hc.1 hc.2
      have hsp := L34.If_spec M hM θ hr (hy r hc.1 hc.2 ω)
      have hηr := hηb r h1 h2 ω
      by_contra hcon
      push_neg at hcon
      have := (L34.f_strictMonoOn M hM θ hr) (mem_Iic.2 hηr.2) (mem_Iic.2 hsp.1) hcon
      rw [hsp.2] at this
      linarith
    · exact le_rfl
  refine ⟨⟨⟨?_, ?_⟩, hZ, hJ, ?_⟩, hle⟩
  · -- progressive measurability
    intro i
    letI : MeasurableSpace Ω := S.filt t i
    have hηi := (hηp i).measurable
    refine Measurable.stronglyMeasurable ?_
    apply measurable_of_Iic
    intro a
    set A : Set (Set.Iic i × Ω) :=
      {p | t ≤ (p.1 : ℝ≥0) ∧ ((p.1 : ℝ≥0) : ℝ) < t + δ / n} with hAdef
    have hs : Measurable fun p : Set.Iic i × Ω => (((p.1 : ℝ≥0)) : ℝ) :=
      measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst)
    have hAm : MeasurableSet A := by
      refine MeasurableSet.inter ?_ ?_
      · exact measurableSet_le measurable_const (by fun_prop)
      · exact measurableSet_lt hs measurable_const
    have hg : Measurable fun p : Set.Iic i × Ω =>
        M.f θ ((p.1 : ℝ≥0) : ℝ) (η p.1 p.2) - n :=
      (hM.f_meas.comp (measurable_const.prodMk (hs.prodMk hηi))).sub measurable_const
    have key : (fun p : Set.Iic i × Ω => ηn p.1 p.2) ⁻¹' Iic a =
        (A ∩ {p | M.If θ ((p.1 : ℝ≥0) : ℝ) (M.f θ ((p.1 : ℝ≥0) : ℝ) (η p.1 p.2) - n) ≤ a}) ∪
          (Aᶜ ∩ {p | η p.1 p.2 ≤ a}) := by
      ext p
      simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff, mem_setOf_eq,
        hAdef, hηn, shiftEta]
      split_ifs with hc <;> tauto
    rw [key]
    refine MeasurableSet.union ?_ (hAm.compl.inter (measurableSet_le hηi measurable_const))
    refine If_measSet' M θ hM A hAm _ _ hs hg ?_ ?_ a
    · intro p hp; exact (hreg p.1 hp.1 hp.2).1
    · intro p hp; exact hy p.1 hp.1 hp.2 p.2
  · -- bounds
    refine ⟨max K1 (Real.sqrt B - M.C₀), fun r h1 h2 ω => ⟨?_, ?_⟩⟩
    · simp only [hηn, shiftEta]
      split_ifs with hc
      · have := hlow r hc.1 hc.2 ω
        have : -(max K1 (Real.sqrt B - M.C₀)) ≤ -(Real.sqrt B - M.C₀) :=
          neg_le_neg (le_max_right _ _)
        linarith
      · have := (hηb r h1 h2 ω).1
        have : -(max K1 (Real.sqrt B - M.C₀)) ≤ -K :=
          neg_le_neg ((le_max_left K 0).trans (le_max_left _ _))
        linarith
    · exact (hle r h1 h2 ω).trans (hηb r h1 h2 ω).2
  · -- integrability of the drift and the terminal condition
    filter_upwards [hae] with ω ⟨hint, hfin⟩
    set c : ℝ → ℝ := (Ico (t : ℝ) (t + δ / n)).indicator (fun _ => n) with hc
    have hdrift : ∀ r ∈ Icc (t : ℝ) M.T,
        M.drift θ ηn Z ω r = M.drift θ η Z ω r - c r := by
      intro r hr
      have hr0 : (0 : ℝ) ≤ r := le_trans (NNReal.coe_nonneg t) hr.1
      have htr : t ≤ r.toNNReal := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]; exact hr.1
      simp only [Model.drift, hηn, shiftEta, hc, Real.coe_toNNReal _ hr0]
      by_cases h2 : r < t + δ / n
      · have hcond : t ≤ r.toNNReal ∧ ((r.toNNReal : ℝ≥0) : ℝ) < t + δ / n := by
          rw [Real.coe_toNNReal _ hr0]; exact ⟨htr, h2⟩
        rw [if_pos ⟨htr, h2⟩, indicator_of_mem (show r ∈ Ico (t : ℝ) (t + δ / n) from ⟨hr.1, h2⟩)]
        have hcond' : t ≤ r.toNNReal ∧ ((r.toNNReal : ℝ≥0) : ℝ) < t + δ / n := hcond
        have hsp := L34.If_spec M hM θ (y := M.f θ r (η r.toNNReal ω) - n) ⟨hr0, hr.2⟩
          (by
            have := hy r.toNNReal hcond'.1 hcond'.2 ω
            rwa [Real.coe_toNNReal _ hr0] at this)
        rw [hsp.2]
        ring
      · have hcond : ¬ (t ≤ r.toNNReal ∧ ((r.toNNReal : ℝ≥0) : ℝ) < t + δ / n) := by
          rw [Real.coe_toNNReal _ hr0]; tauto
        rw [if_neg (fun h => h2 h.2), indicator_of_notMem (show r ∉ Ico (t : ℝ) (t + δ / n) from
          fun h => h2 h.2)]
        ring
    have hcint : IntegrableOn c (Icc (t : ℝ) M.T) :=
      ((integrableOn_const measure_Ico_lt_top.ne (C := n)).integrable_indicator
        measurableSet_Ico).integrableOn
    have hint' : IntegrableOn (M.drift θ ηn Z ω) (Icc (t : ℝ) M.T) :=
      (hint.sub hcint).congr_fun (fun r hr => (hdrift r hr).symm) measurableSet_Icc
    refine ⟨hint', ?_⟩
    have hci : ∫ r in Icc (t : ℝ) M.T, c r = δ := by
      rw [hc, integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
        setIntegral_const]
      have hsub : Ico (t : ℝ) (t + δ / n) ∩ Icc (t : ℝ) M.T = Ico (t : ℝ) (t + δ / n) :=
        inter_eq_left.2 (fun r hr => ⟨hr.1, by linarith [hr.2]⟩)
      rw [hsub, Real.volume_real_Ico_of_le (by
        have : 0 ≤ δ / n := by positivity
        linarith), smul_eq_mul]
      field_simp
      ring
    have hI : ∫ r in Icc (t : ℝ) M.T, M.drift θ ηn Z ω r =
        (∫ r in Icc (t : ℝ) M.T, M.drift θ η Z ω r) - δ := by
      rw [setIntegral_congr_fun measurableSet_Icc hdrift, integral_sub hint hcint, hci]
    simp only [Model.fwd] at hfin ⊢
    rw [hI]
    linarith

end Q71e
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q71f

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- A progressive process has measurable paths on `[a, T]`. -/
lemma path_aesm {Ω : Type} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyProgressive 𝓕 u)
    (T : ℝ≥0) (a : ℝ) (ω : Ω) :
    AEStronglyMeasurable (fun r : ℝ => u r.toNNReal ω) (volume.restrict (Icc a T)) := by
  have h1 : StronglyMeasurable (fun r : ℝ => u (min r.toNNReal T) ω) :=
    (Conv.prog_joint hu T).comp_measurable (measurable_id.prodMk measurable_const)
  refine h1.aestronglyMeasurable.congr ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall fun r hr => by simp only [Conv.min_toNNReal hr.2]

/-- The principal's committed reward `ω ↦ ∫_t^T (I^h(θ; r, Z_r) − η_r) dr` is measurable. -/
lemma reward_meas (hM : M.A22) {Ω : Type} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    (t : ℝ≥0) (η Z : ℝ≥0 → Ω → ℝ) (hη : IsStronglyProgressive 𝓕 η)
    (hZ : IsStronglyProgressive 𝓕 Z) :
    StronglyMeasurable (fun ω => ∫ r in Icc (t : ℝ) M.T,
      (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω)) := by
  have hIh := Q61h.Ih_meas M θ hM
  have hZj := (Conv.prog_joint hZ M.T).measurable
  have hηj := (Conv.prog_joint hη M.T).measurable
  have hj : StronglyMeasurable (fun p : ℝ × Ω =>
      M.Ih θ (Q61h.clampT M p.1) (Z (min p.1.toNNReal M.T) p.2) - η (min p.1.toNNReal M.T) p.2) :=
    ((hIh.comp (measurable_fst.prodMk hZj)).sub hηj).stronglyMeasurable
  have h2 := hj.integral_prod_left' (μ := volume.restrict (Icc (t : ℝ) M.T))
  convert h2 using 1
  funext ω
  refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨le_trans (NNReal.coe_nonneg t) hr.1, hr.2⟩
  simp only [Conv.min_toNNReal hr.2, Q61h.clampT_eq M hr0]

/-- The committed reward is integrable under `ℙ^{θ,Z}` (by the estimate behind (2.20)). -/
theorem reward_integrable (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (t : ℝ≥0) (ht : t < M.T) (x : ℝ) (hx : x ≤ M.Lbar θ t) (η Z : ℝ≥0 → Ω → ℝ)
    (hA : M.InA S θ t x η Z) (I : ℝ≥0 → Ω → ℝ)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I) :
    Integrable (fun ω => ∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
      (M.girsanov S t (M.alpha (fun _ _ => θ) Z) I) := by
  obtain ⟨C, _, hb⟩ := Q36.reward_bound M.T M.C₀ M.Λ₀
  have hbd := hb M rfl rfl rfl hM S θ t x ht hx η Z hA I hI
  obtain ⟨J, ⟨hηp, _⟩, ⟨hZp, _⟩, _⟩ := hA
  refine ⟨(reward_meas M θ hM t η Z hηp hZp).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt ?_ (lt_of_le_of_lt hbd ENNReal.ofReal_lt_top)
  refine lintegral_mono fun ω => ?_
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  congr 1
  funext r
  exact Real.enorm_eq_ofReal_abs _

/-- **Theorem 7.1 (i)**: `u^S_0(θ; t, ·)` is decreasing on `(−∞, L̄^θ_t]`. -/
theorem monotone (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (t : ℝ≥0) (ht : t < M.T) (x x' : ℝ)
    (hxx' : x ≤ x') (hx' : x' ≤ M.Lbar θ t) :
    sSup {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t x' η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} ≤
    sSup {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} := by
  rcases eq_or_lt_of_le hxx' with heq | hlt
  · rw [heq]
  have hx : x ≤ M.Lbar θ t := hxx'.trans hx'
  obtain ⟨C, _, hup⟩ := Q71b.upper M.T M.C₀ M.Λ₀
  have hbdd : BddAbove {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} := by
    refine ⟨C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - x + ((M.T : ℝ) - t - x))), ?_⟩
    rintro v ⟨η, Z, I, hA, hI, rfl⟩
    exact hup M rfl rfl rfl hM S θ t x ht hx η Z hA I hI
  have hne : Set.Nonempty {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t x' η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} := by
    obtain ⟨η, Z, I, hA, hI, _⟩ := Q71b.lower M θ hM S hIh t ht x' hx'
    exact ⟨_, η, Z, I, hA, hI, rfl⟩
  refine csSup_le hne ?_
  rintro v ⟨η, Z, I, ⟨J, hAJ⟩, hI, rfl⟩
  -- the shifted contract
  set δ : ℝ := x' - x with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hTt : 0 < (M.T : ℝ) - t := by
    have : (t : ℝ) < M.T := by exact_mod_cast ht
    linarith
  set n : ℝ := δ / ((M.T : ℝ) - t) with hn
  have hn0 : 0 < n := div_pos hδ0 hTt
  have hδn : (t : ℝ) + δ / n ≤ M.T := by
    rw [hn, div_div_cancel₀ hδ0.ne']; linarith
  have hx'eq : x' = x + δ := by rw [hδ]; ring
  rw [hx'eq] at hAJ
  obtain ⟨hAn, hle⟩ := Q71e.shift_admissible M θ hM S t x δ n hδ0 hn0 hδn η Z J hAJ
  set ηn := Q71e.shiftEta M θ t δ n η with hηn
  have hmem : (∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - ηn r.toNNReal ω))
      ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)) ∈ {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ,
        M.InA S θ t x η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} := ⟨ηn, Z, I, ⟨J, hAn⟩, hI, rfl⟩
  refine le_trans ?_ (le_csSup hbdd hmem)
  -- compare the rewards path by path
  have hint1 := reward_integrable M θ hM S t ht (x + δ) (by rw [← hx'eq]; exact hx') η Z ⟨J, hAJ⟩ I hI
  have hint2 := reward_integrable M θ hM S t ht x hx ηn Z ⟨J, hAn⟩ I hI
  refine integral_mono hint1 hint2 fun ω => ?_
  obtain ⟨⟨hηp, Kη, hηb⟩, _⟩ := hAJ
  obtain ⟨⟨hηnp, Kn, hηnb⟩, _⟩ := hAn
  -- `d = η − ηⁿ` is integrable on `[t, T]`
  set d : ℝ → ℝ := fun r => η r.toNNReal ω - ηn r.toNNReal ω with hd
  have hdm : AEStronglyMeasurable d (volume.restrict (Icc (t : ℝ) M.T)) :=
    (path_aesm hηp M.T t ω).sub (path_aesm hηnp M.T t ω)
  have hdb : ∀ r ∈ Icc (t : ℝ) M.T, ‖d r‖ ≤ Kn + M.C₀ := by
    intro r hr
    have hr0 : (0:ℝ) ≤ r := le_trans (NNReal.coe_nonneg t) hr.1
    have h1 : t ≤ r.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]; exact hr.1
    have h2 : r.toNNReal ≤ M.T := Real.toNNReal_le_iff_le_coe.2 hr.2
    have a1 := hle r.toNNReal h1 h2 ω
    have a2 := (hηnb r.toNNReal h1 h2 ω).1
    have a3 := (hηb r.toNNReal h1 h2 ω).2
    rw [Real.norm_eq_abs, abs_of_nonneg (by simp only [hd]; linarith)]
    simp only [hd]; linarith
  have hdint : IntegrableOn d (Icc (t : ℝ) M.T) :=
    Integrable.mono' (integrableOn_const measure_Icc_lt_top.ne (C := Kn + M.C₀)) hdm
      ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hdb))
  have hd0 : ∀ r ∈ Icc (t : ℝ) M.T, 0 ≤ d r := by
    intro r hr
    have hr0 : (0:ℝ) ≤ r := le_trans (NNReal.coe_nonneg t) hr.1
    have h1 : t ≤ r.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]; exact hr.1
    have h2 : r.toNNReal ≤ M.T := Real.toNNReal_le_iff_le_coe.2 hr.2
    simp only [hd]; linarith [hle r.toNNReal h1 h2 ω]
  set g : ℝ → ℝ := fun r => M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω with hg
  have hgn : ∀ r, M.Ih θ r (Z r.toNNReal ω) - ηn r.toNNReal ω = g r + d r := by
    intro r; simp only [hg, hd]; ring
  simp only [hgn]
  by_cases hgi : IntegrableOn g (Icc (t : ℝ) M.T)
  · rw [integral_add hgi hdint]
    have : 0 ≤ ∫ r in Icc (t : ℝ) M.T, d r := setIntegral_nonneg measurableSet_Icc hd0
    simp only [hg] at this ⊢
    linarith
  · have hgdi : ¬ IntegrableOn (fun r => g r + d r) (Icc (t : ℝ) M.T) := by
      intro h
      apply hgi
      have := h.sub hdint
      refine this.congr_fun (fun r _ => ?_) measurableSet_Icc
      simp
    rw [integral_undef hgdi, integral_undef hgi]

end Q71f
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace HitM

/-- For a path continuous on `[t, T]` and `t ≤ r < T`, the first entrance time of `(−∞, 0]` is at
most `r` iff the path is `≤ 0` somewhere on `[t, r]`. -/
lemma hit_le_iff {Ω : Type*} (u : ℝ≥0 → Ω → ℝ) (ω : Ω) {t T r : ℝ≥0}
    (hc : ContinuousOn (fun s => u s ω) (Icc t T)) (hrT : r < T) :
    hittingBtwn u (Iic 0) t T ω ≤ r ↔ ∃ s ∈ Icc t r, u s ω ≤ 0 := by
  constructor
  · intro h
    unfold hittingBtwn at h
    split_ifs at h with hex
    · have hcl : IsClosed (Icc t T ∩ (fun s => u s ω) ⁻¹' Iic 0) :=
        hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hne : (Icc t T ∩ (fun s => u s ω) ⁻¹' Iic 0).Nonempty := by
        obtain ⟨j, hj, hjs⟩ := hex; exact ⟨j, hj, hjs⟩
      have hmem := hcl.csInf_mem hne ⟨t, fun j hj => hj.1.1⟩
      exact ⟨_, ⟨hmem.1.1, h⟩, hmem.2⟩
    · exact absurd h (not_le.2 hrT)
  · rintro ⟨s, hs, hs0⟩
    exact (hittingBtwn_le_of_mem hs.1 (hs.2.trans hrT.le) (mem_Iic.2 hs0)).trans hs.2

/-- The countable set `{t, r} ∪ ℚ` (in `ℝ≥0`). -/
def Dset (t r : ℝ≥0) : Set ℝ≥0 := insert t (insert r (range fun q : ℚ => (q : ℝ).toNNReal))

lemma Dset_countable (t r : ℝ≥0) : (Dset t r).Countable :=
  ((countable_range _).insert _).insert _

/-- A continuous path on `[t, r]` is `≤ 0` somewhere iff it is `< 1/(k+1)` at some point of the
countable set `Dset t r ∩ [t, r]`, for every `k`. -/
lemma exists_le_iff {p : ℝ≥0 → ℝ} {t r : ℝ≥0} (htr : t ≤ r) (hc : ContinuousOn p (Icc t r)) :
    (∃ s ∈ Icc t r, p s ≤ 0) ↔
      ∀ k : ℕ, ∃ q ∈ Dset t r ∩ Icc t r, p q < 1 / ((k : ℝ) + 1) := by
  constructor
  · rintro ⟨s, hs, hps⟩ k
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.1 (hc s hs) _ hε
    rcases eq_or_lt_of_le htr with heq | hlt
    · refine ⟨t, ⟨mem_insert _ _, left_mem_Icc.2 htr⟩, ?_⟩
      have hst : s = t := le_antisymm (heq ▸ hs.2) hs.1
      rw [← hst]; linarith
    · set a : ℝ := max (t : ℝ) ((s : ℝ) - δ)
      set b : ℝ := min (r : ℝ) ((s : ℝ) + δ)
      have hab : a < b := by
        have h1 : (t : ℝ) < r := by exact_mod_cast hlt
        have h2 : (t : ℝ) ≤ s := by exact_mod_cast hs.1
        have h3 : (s : ℝ) ≤ r := by exact_mod_cast hs.2
        exact max_lt (lt_min h1 (by linarith)) (lt_min (by linarith) (by linarith))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab
      have hqt : (t : ℝ) < q := lt_of_le_of_lt (le_max_left _ _) hq1
      have hq0 : (0 : ℝ) ≤ q := (NNReal.coe_nonneg t).trans hqt.le
      have hqc : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq0
      have hqI : (q : ℝ).toNNReal ∈ Icc t r := by
        constructor
        · rw [← NNReal.coe_le_coe, hqc]; exact hqt.le
        · rw [← NNReal.coe_le_coe, hqc]; exact (lt_of_lt_of_le hq2 (min_le_left _ _)).le
      refine ⟨(q : ℝ).toNNReal, ⟨mem_insert_of_mem _ (mem_insert_of_mem _ ⟨q, rfl⟩), hqI⟩, ?_⟩
      have hd : dist ((q : ℝ).toNNReal) s < δ := by
        rw [NNReal.dist_eq, hqc, abs_lt]
        constructor
        · linarith [lt_of_le_of_lt (le_max_right _ _) hq1]
        · linarith [lt_of_lt_of_le hq2 (min_le_right _ _)]
      have := hcont hqI hd
      rw [Real.dist_eq, abs_lt] at this
      linarith [this.2]
  · intro h
    by_contra hne
    push Not at hne
    obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t, left_mem_Icc.2 htr⟩ hc
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (hne m hm)
    obtain ⟨q, hq, hpq⟩ := h k
    have := hmin hq.2
    simp only [mem_setOf_eq] at this
    linarith

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- The lower barrier is continuous in time on `[t, T]`. -/
lemma Lund_cont (h31 : M.A31) (t : ℝ≥0) :
    ContinuousOn (fun s : ℝ≥0 => M.Lund θ s) (Icc t M.T) := by
  intro s hs
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hΛ := h31.Λ₁_pos
  refine ⟨ε / M.Λ₁, div_pos hε hΛ, fun {y} hy hd => ?_⟩
  have hy0 : (y : ℝ) ∈ Icc (0 : ℝ) M.T := ⟨NNReal.coe_nonneg _, by exact_mod_cast hy.2⟩
  have hs0 : (s : ℝ) ∈ Icc (0 : ℝ) M.T := ⟨NNReal.coe_nonneg _, by exact_mod_cast hs.2⟩
  have hl := h31.Lund_lip θ y hy0 s hs0
  rw [NNReal.dist_eq] at hd
  rw [Real.dist_eq]
  calc |M.Lund θ y - M.Lund θ s| ≤ M.Λ₁ * |(y : ℝ) - s| := hl
    _ < M.Λ₁ * (ε / M.Λ₁) := mul_lt_mul_of_pos_left hd hΛ
    _ = ε := by field_simp

/-- The drift integral `ω ↦ ∫_t^s [f(θ; r, η_r) + H(θ; r, Z_r)] dr` is measurable for `s ≤ T`. -/
lemma drift_int_meas (hM : M.A22) {Ω : Type} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    (t : ℝ≥0) (η Z : ℝ≥0 → Ω → ℝ) (hη : IsStronglyProgressive 𝓕 η)
    (hZ : IsStronglyProgressive 𝓕 Z) (s : ℝ≥0) (hsT : s ≤ M.T) :
    StronglyMeasurable (fun ω => ∫ r in Icc (t : ℝ) s, M.drift θ η Z ω r) := by
  have hIh := Q61h.Ih_meas M θ hM
  have hZj := (Conv.prog_joint hZ M.T).measurable
  have hηj := (Conv.prog_joint hη M.T).measurable
  have hc : Measurable (fun p : ℝ × Ω => Q61h.clampT M p.1) :=
    (Q61h.measurable_clampT M).comp measurable_fst
  have hI : Measurable (fun p : ℝ × Ω =>
      M.Ih θ (Q61h.clampT M p.1) (Z (min p.1.toNNReal M.T) p.2)) :=
    hIh.comp (measurable_fst.prodMk hZj)
  have hf : Measurable (fun p : ℝ × Ω =>
      M.f θ (Q61h.clampT M p.1) (η (min p.1.toNNReal M.T) p.2)) :=
    hM.f_meas.comp (measurable_const.prodMk (hc.prodMk hηj))
  have hh : Measurable (fun p : ℝ × Ω =>
      M.h θ (Q61h.clampT M p.1) (M.Ih θ (Q61h.clampT M p.1) (Z (min p.1.toNNReal M.T) p.2))) :=
    hM.h_meas.comp (measurable_const.prodMk (hc.prodMk hI))
  have hj : StronglyMeasurable (fun p : ℝ × Ω =>
      M.f θ (Q61h.clampT M p.1) (η (min p.1.toNNReal M.T) p.2) +
      (Z (min p.1.toNNReal M.T) p.2 * M.Ih θ (Q61h.clampT M p.1) (Z (min p.1.toNNReal M.T) p.2)
        - M.h θ (Q61h.clampT M p.1)
            (M.Ih θ (Q61h.clampT M p.1) (Z (min p.1.toNNReal M.T) p.2)))) :=
    (hf.add ((hZj.mul hI).sub hh)).stronglyMeasurable
  have h2 := hj.integral_prod_left' (μ := volume.restrict (Icc (t : ℝ) s))
  convert h2 using 1
  funext ω
  refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  have hrT : r ≤ M.T := hr.2.trans (by exact_mod_cast hsT)
  have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨le_trans (NNReal.coe_nonneg t) hr.1, hrT⟩
  simp only [Model.drift, Model.H, Conv.min_toNNReal hrT, Q61h.clampT_eq M hr0]

/-- The forward utility minus the lower barrier, `ω ↦ 𝒳_s − L̲^θ_s`, is measurable for `s ≤ T`. -/
lemma gap_meas (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t : ℝ≥0) (x : ℝ)
    (η Z J : ℝ≥0 → Ω → ℝ) (hA : M.InAWith S θ t x η Z J) (s : ℝ≥0) (hsT : s ≤ M.T) :
    Measurable (fun ω => M.fwd θ t x η Z J s ω - M.Lund θ s) := by
  obtain ⟨⟨hηp, _⟩, ⟨hZp, _⟩, ⟨⟨_, hJad, _⟩, _⟩, _⟩ := hA
  have h1 := (drift_int_meas M θ hM t η Z hηp hZp s hsT).measurable
  have hJs : Measurable (J s) := ((hJad s).mono ((S.filt t).le s)).measurable
  have hJt : Measurable (J t) := ((hJad t).mono ((S.filt t).le t)).measurable
  simp only [Model.fwd]
  exact (((measurable_const.sub h1).add (hJs.sub hJt))).sub measurable_const

/-- Almost surely the path `s ↦ 𝒳_s − L̲^θ_s` is continuous on `[t, T]`. -/
lemma gap_cont (h31 : M.A31) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t : ℝ≥0) (x : ℝ)
    (η Z J : ℝ≥0 → Ω → ℝ) (hA : M.InAWith S θ t x η Z J) (htT : t ≤ M.T) :
    ∀ᵐ ω ∂S.P, ContinuousOn (fun s => M.fwd θ t x η Z J s ω - M.Lund θ s) (Icc t M.T) := by
  obtain ⟨_, _, ⟨_, hJc⟩, hdr⟩ := hA
  filter_upwards [hJc, hdr] with ω hJ hd
  have hint : IntegrableOn (M.drift θ η Z ω) (uIcc (t : ℝ) M.T) := by
    rw [uIcc_of_le (by exact_mod_cast htT)]; exact hd.1
  have hprim := intervalIntegral.continuousOn_primitive_interval hint
  rw [uIcc_of_le (by exact_mod_cast htT)] at hprim
  have hprim' : ContinuousOn (fun s : ℝ≥0 => ∫ r in (t : ℝ)..s, M.drift θ η Z ω r) (Icc t M.T) :=
    hprim.comp NNReal.continuous_coe.continuousOn fun s hs =>
      ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩
  have heq : EqOn (fun s : ℝ≥0 => ∫ r in (t : ℝ)..s, M.drift θ η Z ω r)
      (fun s : ℝ≥0 => ∫ r in Icc (t : ℝ) s, M.drift θ η Z ω r) (Icc t M.T) := by
    intro s hs
    simp only
    rw [intervalIntegral.integral_of_le (by exact_mod_cast hs.1), integral_Icc_eq_integral_Ioc]
  have hc2 := (hprim'.congr heq.symm)
  have : ContinuousOn (fun s : ℝ≥0 => (x - ∫ r in Icc (t : ℝ) s, M.drift θ η Z ω r) +
      (J s ω - J t ω) - M.Lund θ s) (Icc t M.T) :=
    ((continuousOn_const.sub hc2).add (hJ.sub continuousOn_const)).sub (Lund_cont M θ h31 t)
  exact this

/-- **The quitting time is a random variable**: `τ^{θ;t,x,η,Z}` is a.e.-measurable. -/
theorem hitTime_aemeas (hM : M.A22) (h31 : M.A31) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (t : ℝ≥0) (htT : t ≤ M.T) (x : ℝ) (η Z J : ℝ≥0 → Ω → ℝ) (hA : M.InAWith S θ t x η Z J) :
    AEMeasurable (M.hitTime θ t x η Z J) S.P := by
  have hG := gap_cont M θ h31 S t x η Z J hA htT
  refine NullMeasurable.aemeasurable ?_
  show @Measurable (NullMeasurableSpace Ω S.P) ℝ≥0 _ _ (M.hitTime θ t x η Z J)
  refine measurable_of_Iic (δ := NullMeasurableSpace Ω S.P) fun r => ?_
  change NullMeasurableSet (M.hitTime θ t x η Z J ⁻¹' Iic r) S.P
  by_cases hrT : M.T ≤ r
  · have : M.hitTime θ t x η Z J ⁻¹' Iic r = univ := by
      ext ω; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact (hittingBtwn_le ω).trans hrT
    rw [this]; exact MeasurableSet.univ.nullMeasurableSet
  push Not at hrT
  by_cases htr : r < t
  · have : M.hitTime θ t x η Z J ⁻¹' Iic r = ∅ := by
      ext ω; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le htr (le_hittingBtwn htT ω)
    rw [this]; exact MeasurableSet.empty.nullMeasurableSet
  push Not at htr
  set E : Set Ω := ⋂ k : ℕ, ⋃ q ∈ Dset t r ∩ Icc t r,
    {ω | M.fwd θ t x η Z J q ω - M.Lund θ q < 1 / ((k : ℝ) + 1)} with hE
  have hEm : MeasurableSet E := by
    refine MeasurableSet.iInter fun k => ?_
    refine MeasurableSet.biUnion ((Dset_countable t r).mono inter_subset_left) fun q hq => ?_
    exact measurableSet_lt (gap_meas M θ hM S t x η Z J hA q (hq.2.2.trans hrT.le))
      measurable_const
  refine hEm.nullMeasurableSet.congr ?_
  filter_upwards [hG] with ω hω
  have hω' : ContinuousOn (fun s => M.fwd θ t x η Z J s ω - M.Lund θ s) (Icc t r) :=
    hω.mono (Icc_subset_Icc le_rfl hrT.le)
  have h1 := hit_le_iff (fun s ω => M.fwd θ t x η Z J s ω - M.Lund θ s) ω hω hrT
  have h2 := exists_le_iff htr hω'
  show (ω ∈ E) = (ω ∈ M.hitTime θ t x η Z J ⁻¹' Iic r)
  apply propext
  rw [hE, mem_preimage, mem_Iic]
  simp only [mem_iInter, mem_iUnion, mem_setOf_eq, exists_prop]
  rw [← h2]
  exact h1.symm

end HitM
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace StopM

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Rational times in `[t, T]`. -/
def Qs (t T : ℝ≥0) : Set ℝ≥0 := Icc t T ∩ range (fun q : ℚ => (q : ℝ).toNNReal)

lemma Qs_countable (t T : ℝ≥0) : (Qs t T).Countable := (countable_range _).mono inter_subset_right

/-- The countable test "the path comes arbitrarily close to `(−∞, 0]` on `[t, r]`". -/
def Aset (Y : ℝ≥0 → Ω → ℝ) (t r : ℝ≥0) (ω : Ω) : Prop :=
  ∀ k : ℕ, ∃ q ∈ HitM.Dset t r ∩ Icc t r, Y q ω < 1 / ((k : ℝ) + 1)

/-- The dyadic/rational version of the first entrance time of `(−∞, 0]` in `[t, T]`. -/
noncomputable def optHit (Y : ℝ≥0 → Ω → ℝ) (t T : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  sInf ({r | r ∈ Qs t T ∧ Aset Y t r ω} ∪ {T})

lemma optHit_lt_iff {Y : ℝ≥0 → Ω → ℝ} {t T : ℝ≥0} {ω : Ω} {s : ℝ≥0} :
    optHit Y t T ω < s ↔ T < s ∨ ∃ r ∈ Qs t T, Aset Y t r ω ∧ r < s := by
  unfold optHit
  rw [csInf_lt_iff (OrderBot.bddBelow _) ⟨T, Or.inr rfl⟩]
  constructor
  · rintro ⟨b, hb | hb, hbs⟩
    · exact Or.inr ⟨b, hb.1, hb.2, hbs⟩
    · rw [mem_singleton_iff] at hb; subst hb; exact Or.inl hbs
  · rintro (h | ⟨r, hr, hA, hrs⟩)
    · exact ⟨T, Or.inr rfl, h⟩
    · exact ⟨r, Or.inl ⟨hr, hA⟩, hrs⟩

lemma optHit_optional {𝓕 : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ} (hY : StronglyAdapted 𝓕 Y)
    (t T s : ℝ≥0) : MeasurableSet[𝓕 s] {ω | optHit Y t T ω < s} := by
  have : {ω | optHit Y t T ω < s} =
      {_ω | T < s} ∪ ⋃ r ∈ Qs t T ∩ Iio s, {ω | Aset Y t r ω} := by
    ext ω
    simp only [mem_setOf_eq, mem_union, mem_iUnion, mem_inter_iff, mem_Iio, optHit_lt_iff,
      exists_prop]
    constructor
    · rintro (h | ⟨r, hr, hA, hrs⟩)
      · exact Or.inl h
      · exact Or.inr ⟨r, ⟨hr, hrs⟩, hA⟩
    · rintro (h | ⟨r, ⟨hr, hrs⟩, hA⟩)
      · exact Or.inl h
      · exact Or.inr ⟨r, hr, hA, hrs⟩
  rw [this]
  refine MeasurableSet.union (MeasurableSet.const _) ?_
  refine MeasurableSet.biUnion ((Qs_countable t T).mono inter_subset_left) fun r hr => ?_
  have : {ω | Aset Y t r ω} =
      ⋂ k : ℕ, ⋃ q ∈ HitM.Dset t r ∩ Icc t r, {ω | Y q ω < 1 / ((k : ℝ) + 1)} := by
    ext ω; simp only [Aset, mem_setOf_eq, mem_iInter, mem_iUnion, exists_prop]
  rw [this]
  refine MeasurableSet.iInter fun k => MeasurableSet.biUnion
    ((HitM.Dset_countable t r).mono inter_subset_left) fun q hq => ?_
  have hqs : q ≤ s := hq.2.2.trans (le_of_lt hr.2)
  have hm : Measurable[𝓕 s] (Y q) := ((hY q).measurable).mono (𝓕.mono hqs) le_rfl
  exact hm measurableSet_Iio

lemma optHit_ge {Y : ℝ≥0 → Ω → ℝ} {t T : ℝ≥0} (htT : t ≤ T) (ω : Ω) : t ≤ optHit Y t T ω := by
  apply le_csInf ⟨T, Or.inr rfl⟩
  rintro b (hb | hb)
  · exact hb.1.1.1
  · rw [mem_singleton_iff.1 hb]; exact htT

lemma optHit_le {Y : ℝ≥0 → Ω → ℝ} {t T : ℝ≥0} (ω : Ω) : optHit Y t T ω ≤ T :=
  csInf_le (OrderBot.bddBelow _) (Or.inr rfl)

lemma optHit_eq {Y : ℝ≥0 → Ω → ℝ} {t T : ℝ≥0} {ω : Ω} (htT : t ≤ T)
    (hc : ContinuousOn (fun s => Y s ω) (Icc t T)) :
    optHit Y t T ω = hittingBtwn Y (Iic 0) t T ω := by
  set h := hittingBtwn Y (Iic 0) t T ω with hh
  have hA : ∀ r ∈ Icc t T, Aset Y t r ω ↔ ∃ s ∈ Icc t r, Y s ω ≤ 0 := fun r hr =>
    (HitM.exists_le_iff hr.1 (hc.mono (Icc_subset_Icc_right hr.2))).symm
  apply le_antisymm
  · rcases eq_or_lt_of_le (hittingBtwn_le ω : h ≤ T) with hT | hT
    · rw [hh, hT]; exact optHit_le ω
    · refine le_of_forall_gt_imp_ge_of_dense fun c hc' => ?_
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
        (show (h : ℝ) < min (c : ℝ) T from lt_min (by exact_mod_cast hc') (by exact_mod_cast hT))
      have hq0 : (0 : ℝ) ≤ q := (NNReal.coe_nonneg h).trans hq1.le
      have hr : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq0
      have hrh : h < (q : ℝ).toNNReal := by rw [← NNReal.coe_lt_coe, hr]; exact hq1
      have hrT : (q : ℝ).toNNReal < T := by
        rw [← NNReal.coe_lt_coe, hr]; exact lt_of_lt_of_le hq2 (min_le_right _ _)
      have hrc : (q : ℝ).toNNReal < c := by
        rw [← NNReal.coe_lt_coe, hr]; exact lt_of_lt_of_le hq2 (min_le_left _ _)
      have htr : t ≤ (q : ℝ).toNNReal := (le_hittingBtwn htT ω).trans hrh.le
      have hmem : (q : ℝ).toNNReal ∈ {r | r ∈ Qs t T ∧ Aset Y t r ω} ∪ {T} :=
        Or.inl ⟨⟨⟨htr, hrT.le⟩, q, rfl⟩,
          (hA _ ⟨htr, hrT.le⟩).2 ((HitM.hit_le_iff Y ω hc hrT).1 hrh.le)⟩
      exact (csInf_le (OrderBot.bddBelow _) hmem).trans hrc.le
  · apply le_csInf ⟨T, Or.inr rfl⟩
    rintro b (⟨hbQ, hbA⟩ | hb)
    · rcases eq_or_lt_of_le hbQ.1.2 with hbT | hbT
      · rw [hbT]; exact hittingBtwn_le ω
      · exact (HitM.hit_le_iff Y ω hc hbT).2 ((hA b hbQ.1).1 hbA)
    · rw [mem_singleton_iff.1 hb]; exact hittingBtwn_le ω

/-- **Optional-time version of a hitting time.** For an adapted process `Y` and `t ≤ T` there is
an optional time `τ` (`{τ < s} ∈ 𝓕_s` for all `s`) with values in `[t, T]` that coincides with the
first entrance time `inf{s ∈ [t, T] : Y_s ≤ 0} ∧ T` on every path that is continuous on `[t, T]`. -/
theorem optional_hitting_version {𝓕 : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : StronglyAdapted 𝓕 Y) {t T : ℝ≥0} (htT : t ≤ T) :
    ∃ τ : Ω → ℝ≥0, (∀ s, MeasurableSet[𝓕 s] {ω | τ ω < s}) ∧ (∀ ω, t ≤ τ ω ∧ τ ω ≤ T) ∧
      ∀ ω, ContinuousOn (fun s => Y s ω) (Icc t T) → τ ω = hittingBtwn Y (Iic 0) t T ω :=
  ⟨optHit Y t T, optHit_optional hY t T, fun ω => ⟨optHit_ge htT ω, optHit_le ω⟩,
    fun _ hc => optHit_eq htT hc⟩

end StopM
end DynPrincipalAgent.HJB



open MeasureTheory Set Filter Topology
open scoped NNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q47a

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ)

/-- `H̃(θ; r, z) ≥ −Λ₀ z²`: from `H ≥ 0` and `|I^h(z)| ≤ Λ₀ |z|`. -/
lemma Htil_ge (hM : M.A22) (θ : Θ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    -(M.Λ₀ * z ^ 2) ≤ M.Htil θ r z := by
  have hH := (Q61e.H_bounds M θ hM hr z).1
  have hI := L25.Ih_bound M θ hM hr z
  unfold Model.H at hH
  unfold Model.Htil
  have h1 : z * M.Ih θ r z ≤ |z| * |M.Ih θ r z| := by
    rw [← abs_mul]; exact le_abs_self _
  have h2 : |z| * |M.Ih θ r z| ≤ |z| * (M.Λ₀ * |z|) := mul_le_mul_of_nonneg_left hI (abs_nonneg _)
  have h3 : |z| * (M.Λ₀ * |z|) = M.Λ₀ * z ^ 2 := by
    rw [mul_comm, mul_assoc, ← sq, sq_abs]
  linarith

/-- Lemma 4.7 (proof): for `t ≤ s ≤ t + δ` and `x ≤ L̲^θ_t + δ`, the state `X^{θ;t,x,C₀,1}` without its
martingale part stays within `C δ` of the lower barrier:
`x − ∫_t^s [f(θ; r, C₀) + H̃(θ; r, 1)] dr − L̲^θ_s ≤ (1 + Λ₁ + 2Λ₀) δ`. -/
theorem drift (hM : M.A22) (h31 : M.A31) (θ : Θ) {t s δ x : ℝ} (ht : 0 ≤ t) (hts : t ≤ s)
    (hsδ : s ≤ t + δ) (hsT : s ≤ M.T) (hx : x ≤ M.Lund θ t + δ) :
    x - (∫ r in t..s, (M.f θ r M.C₀ + M.Htil θ r 1)) - M.Lund θ s ≤
      (1 + M.Λ₁ + 2 * M.Λ₀) * δ := by
  have hΛ := LB.Λ_pos M hM
  have hδ : 0 ≤ δ := by linarith
  -- the integral is at least `−2Λ₀ (s − t)` (or vanishes if not integrable)
  have hint : -(2 * M.Λ₀ * (s - t)) ≤ ∫ r in t..s, (M.f θ r M.C₀ + M.Htil θ r 1) := by
    by_cases hi : IntervalIntegrable (fun r => M.f θ r M.C₀ + M.Htil θ r 1) volume t s
    · have lo : (∫ r in t..s, -(2 * M.Λ₀)) ≤ ∫ r in t..s, (M.f θ r M.C₀ + M.Htil θ r 1) :=
        intervalIntegral.integral_mono_on hts intervalIntegrable_const hi fun r hr => by
          have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨ht.trans hr.1, hr.2.trans hsT⟩
          have h1 := (LB.fC_bounds M hM θ hr0).1
          have h2 := Htil_ge M hM θ hr0 1
          simp only [one_pow, mul_one] at h2
          linarith
      simp only [intervalIntegral.integral_const, smul_eq_mul] at lo
      linarith
    · rw [intervalIntegral.integral_undef hi]
      have : 0 ≤ 2 * M.Λ₀ * (s - t) := by have := sub_nonneg.2 hts; positivity
      linarith
  have hL := h31.Lund_lip θ t ⟨ht, hts.trans hsT⟩ s ⟨ht.trans hts, hsT⟩
  rw [abs_sub_comm t s, abs_of_nonneg (sub_nonneg.2 hts)] at hL
  have hL' := (abs_le.1 hL).2
  have h1 : M.Λ₁ * (s - t) ≤ M.Λ₁ * δ := mul_le_mul_of_nonneg_left (by linarith) h31.Λ₁_pos.le
  have h2 : 2 * M.Λ₀ * (s - t) ≤ 2 * M.Λ₀ * δ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

end Q47a
end DynPrincipalAgent.HJB



open MeasureTheory Set Filter Topology
open scoped NNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q47b

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- `r ↦ I^h(θ; r, z)` is integrable on `[a, b] ⊆ [0, T]`. -/
lemma Ih_intOn (hM : M.A22) (z : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ M.T) :
    IntegrableOn (fun r => M.Ih θ r z) (Icc a b) := by
  have hm : Measurable fun r => M.Ih θ (Q61h.clampT M r) z :=
    (Q61h.Ih_meas M θ hM).comp (measurable_id.prodMk measurable_const)
  refine Integrable.mono' (g := fun _ => M.Λ₀ * |z|)
    (integrableOn_const measure_Icc_lt_top.ne) (hm.aestronglyMeasurable.congr ?_) ?_
  · rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun r hr => by
      rw [Q61h.clampT_eq M ⟨ha.trans hr.1, hr.2.trans hb⟩]
  · rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun r hr => by
      rw [Real.norm_eq_abs]
      exact L25.Ih_bound M θ hM ⟨ha.trans hr.1, hr.2.trans hb⟩ z

/-- `r ↦ H̃(θ; r, z) = −h(θ; r, I^h(θ; r, z))` is integrable on `[a, b] ⊆ [0, T]`. -/
lemma Htil_intOn (hM : M.A22) (z : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ M.T) :
    IntegrableOn (fun r => M.Htil θ r z) (Icc a b) := by
  have hm : Measurable fun r => -M.h θ (Q61h.clampT M r) (M.Ih θ (Q61h.clampT M r) z) := by
    have h1 : Measurable fun r => M.Ih θ (Q61h.clampT M r) z :=
      (Q61h.Ih_meas M θ hM).comp (measurable_id.prodMk measurable_const)
    exact (hM.h_meas.comp (measurable_const.prodMk ((Q61h.measurable_clampT M).prodMk h1))).neg
  have hb' : ∀ r ∈ Icc a b, ‖M.Htil θ r z‖ ≤ M.Λ₀ * z ^ 2 := by
    intro r hr
    have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨ha.trans hr.1, hr.2.trans hb⟩
    have h1 := Q47a.Htil_ge M hM θ hr0 z
    have h2 : M.Htil θ r z ≤ 0 := by
      unfold Model.Htil
      have := hM.h_nonneg θ r hr0 (M.Ih θ r z)
      linarith
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by nlinarith [sq_nonneg z, L34.Λ₀_pos M hM]⟩
  refine Integrable.mono' (g := fun _ => M.Λ₀ * z ^ 2)
    (integrableOn_const measure_Icc_lt_top.ne) (hm.aestronglyMeasurable.congr ?_) ?_
  · rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun r hr => by
      rw [Q61h.clampT_eq M ⟨ha.trans hr.1, hr.2.trans hb⟩]; rfl
  · rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall hb'

/-- **Lemma 4.7 (proof), event inclusion.** Let `x ≤ L̲^θ_t + δ` and `t + δ ≤ T`. For the contract
`(η, Z) ≡ (C₀, 1)` with stochastic integral `J`, if the agent's forward utility stays strictly above
the lower barrier on `[t, t + δ]`, then the Girsanov Brownian increment
`B^{θ,1}_s − B^{θ,1}_t = (J_s − J_t) − ∫_t^s I^h(θ; r, 1) dr` stays above `−C δ` on `[t, t + δ]`,
with `C = 1 + Λ₁ + 2Λ₀`. -/
theorem event_incl (hM : M.A22) (h31 : M.A31) {Ω : Type} (t : ℝ≥0) (δ x : ℝ)
    (hx : x ≤ M.Lund θ t + δ) (hδT : (t : ℝ) + δ ≤ M.T) (J : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hpos : ∀ s : ℝ≥0, t ≤ s → (s : ℝ) ≤ t + δ →
      0 < M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => 1) J s ω - M.Lund θ s) :
    ∀ s : ℝ≥0, t ≤ s → (s : ℝ) ≤ t + δ →
      -((1 + M.Λ₁ + 2 * M.Λ₀) * δ) <
        (J s ω - J t ω) - ∫ r in Icc (t : ℝ) s, M.Ih θ r 1 := by
  intro s hts hsδ
  have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
  have hts' : (t : ℝ) ≤ s := by exact_mod_cast hts
  have hsT : (s : ℝ) ≤ M.T := hsδ.trans hδT
  have hp := hpos s hts hsδ
  have hdr := Q47a.drift M hM h31 θ ht0 hts' hsδ hsT hx
  -- rewrite the drift integral
  have hf := (LB.fC_ii M hM θ ht0 hts' hsT)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hts'] at hf
  have hI := Ih_intOn M θ hM 1 ht0 hsT
  have hH := Htil_intOn M θ hM 1 ht0 hsT
  have hsplit : ∫ r in Icc (t : ℝ) s, M.drift θ (fun _ _ => M.C₀) (fun _ _ => 1) ω r =
      (∫ r in Icc (t : ℝ) s, (M.f θ r M.C₀ + M.Htil θ r 1)) +
        ∫ r in Icc (t : ℝ) s, M.Ih θ r 1 := by
    rw [← integral_add (f := fun r => M.f θ r M.C₀ + M.Htil θ r 1) (hf.add hH) hI]
    refine setIntegral_congr_fun measurableSet_Icc fun r _ => ?_
    simp only [Model.drift, Model.H, Model.Htil]
    ring
  have hii : ∫ r in (t : ℝ)..s, (M.f θ r M.C₀ + M.Htil θ r 1) =
      ∫ r in Icc (t : ℝ) s, (M.f θ r M.C₀ + M.Htil θ r 1) := by
    rw [intervalIntegral.integral_of_le hts', integral_Icc_eq_integral_Ioc]
  rw [hii] at hdr
  simp only [Model.fwd] at hp
  rw [hsplit] at hp
  linarith

end Q47b
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace StopN

open Grid StopG StopH StopI StopJ StopK StopL

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- For an optional time, `{u ≤ τ} ∈ 𝓕_u`. -/
lemma ge_meas_o (S : Setting Ω) {t : ℝ≥0} {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s}) (u : ℝ≥0) :
    MeasurableSet[S.filt t u] {ω | u ≤ τ ω} := by
  have h := (hτ u).compl
  have : {ω | τ ω < u}ᶜ = {ω | u ≤ τ ω} := by ext ω; simp
  rw [this] at h; exact h

/-- For an optional time, `τ ∧ i` is `𝓕_i`-measurable. -/
lemma min_meas_o {𝓕 : Filtration ℝ≥0 mΩ} {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[𝓕 s] {ω | τ ω < s}) (i : ℝ≥0) :
    Measurable[𝓕 i] (fun ω => min (τ ω) i) := by
  let _ : MeasurableSpace Ω := 𝓕 i
  apply measurable_of_Iio
  intro a
  by_cases hia : i < a
  · have : (fun ω => min (τ ω) i) ⁻¹' Iio a = univ := by
      ext ω; simp only [mem_preimage, mem_Iio, mem_univ, iff_true]
      exact lt_of_le_of_lt (min_le_right _ _) hia
    rw [this]; exact MeasurableSet.univ
  · have : (fun ω => min (τ ω) i) ⁻¹' Iio a = {ω | τ ω < a} := by
      ext ω; simp only [mem_preimage, mem_Iio, mem_setOf_eq, min_lt_iff]
      constructor
      · rintro (h | h)
        · exact h
        · exact absurd h hia
      · exact Or.inl
    rw [this]; exact 𝓕.mono (not_lt.1 hia) _ (hτ a)

/-- `τ ∧ c` is optional when `τ` is. -/
lemma min_opt {𝓕 : Filtration ℝ≥0 mΩ} {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[𝓕 s] {ω | τ ω < s}) (c : ℝ≥0) :
    ∀ s, MeasurableSet[𝓕 s] {ω | min (τ ω) c < s} := by
  intro s
  by_cases hcs : c < s
  · have : {ω | min (τ ω) c < s} = univ := by
      ext ω; simp only [mem_setOf_eq, mem_univ, iff_true]; exact lt_of_le_of_lt (min_le_right _ _) hcs
    rw [this]; exact @MeasurableSet.univ Ω (𝓕 s)
  · have : {ω | min (τ ω) c < s} = {ω | τ ω < s} := by
      ext ω; simp only [mem_setOf_eq, min_lt_iff]
      constructor
      · rintro (h | h)
        · exact h
        · exact absurd h hcs
      · exact Or.inl
    rw [this]; exact hτ s

/-- **Stopped Itô integrals.** Let `I = ∫ G dB` (for `𝔽^t`) have almost surely continuous paths on
`[t, T]`, and let `τ` be an `𝔽^t`-stopping time with values in `[t, T]`. If `J` is the Itô integral of
`G 1_{(t, τ]}`, then `J_T = I_τ − I_t` almost surely. -/
theorem ito_stopped_gen_o (S : Setting Ω) {t T : ℝ≥0} (htT : t < T) {G I J : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegral (S.filt t) S.P T S.B G I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t T))
    {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s})
    (hτt : ∀ ω, t ≤ τ ω) (hτT : ∀ ω, τ ω ≤ T)
    (hJ : IsItoIntegral (S.filt t) S.P T S.B (fun s ω => if t < s ∧ s ≤ τ ω then G s ω else 0) J) :
    J T =ᵐ[S.P] fun ω => I (τ ω) ω - I t ω := by
  have hPprob := S.isProb
  set q := qτ τ with hqdef
  set κ : ℕ → Ω → ℕ := fun m => cnt q 0 t T (m + 1) with hκ
  have hstrict : ∀ m : ℕ, StrictMono (gp t T (m + 1)) := fun m =>
    gp_strictMono htT (Nat.succ_ne_zero m)
  have hlast : ∀ m : ℕ, gp t T (m + 1) (m + 1) = T := fun m => gp_last (Nat.succ_ne_zero m) htT.le
  have hκm : ∀ m j, MeasurableSet[S.filt t (gp t T (m + 1) j)] {ω | j < κ m ω} := by
    intro m j
    by_cases hj : j < m + 1
    · have : {ω | j < κ m ω} = {ω | gp t T (m + 1) j ≤ τ ω} := by
        ext ω
        show j < cnt (qτ τ) 0 t T (m + 1) ω ↔ _
        rw [cnt_iff htT.le τ ω j]; simp [hj]
      rw [this]; exact ge_meas_o S hτ _
    · have : {ω | j < κ m ω} = ∅ := by
        ext ω
        show j < cnt (qτ τ) 0 t T (m + 1) ω ↔ _
        rw [cnt_iff htT.le τ ω j]; simp [hj]
      rw [this]; exact @MeasurableSet.empty Ω (S.filt t (gp t T (m + 1) j))
  choose Jm hJm using fun m : ℕ => GridIto.stopped_exists S (gp t T (m + 1)) (m + 1) (hstrict m)
    gp_zero (hlast m) (κ m) (fun ω => cnt_le ω) (hκm m) hI.1
  have hJmT : ∀ m, Jm m T =ᵐ[S.P] fun ω => I (gp t T (m + 1) (κ m ω)) ω - I t ω := fun m =>
    GridIto.ito_stopped S (gp t T (m + 1)) (m + 1) (hstrict m) gp_zero (hlast m) (κ m)
      (fun ω => cnt_le ω) (hκm m) hI (hJm m)
  -- `L²` convergence of the stopped integrals
  have hconvL2 := Conv.ito_L2_conv S
    (H := fun m s ω => if t < s ∧ s ≤ gp t T (m + 1) (κ m ω) then G s ω else 0)
    (H₀ := fun s ω => if t < s ∧ s ≤ τ ω then G s ω else 0) (G := G) hJm hJ hI.1
    (fun m s ω => by
      split_ifs <;> simp)
    (fun ω _ => Eventually.of_forall fun r => by
      set r' := r.toNNReal
      by_cases h1 : t < r'
      · by_cases h2 : r' ≤ T
        · have hlc : (0 : ℝ≥0∞) < q r' ω → ∃ s < r', (0 : ℝ≥0∞) < q s ω := by
            intro hq
            have hlt : τ ω < r' := by
              by_contra h; rw [not_lt] at h
              have := (qτ_le_zero τ r' ω).2 h
              exact absurd this (not_le.2 hq)
            obtain ⟨s, hs1, hs2⟩ := exists_between hlt
            refine ⟨s, hs2, ?_⟩
            simp only [hqdef, qτ, if_pos hs1]; exact ENNReal.zero_lt_top
          have hev := tau_conv (qτ_mono τ) htT ω h1 h2 hlc
          have hev' := (tendsto_add_atTop_nat 1).eventually hev
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev'] with m hm
          have hm' : r' ≤ gp t T (m + 1) (κ m ω) ↔ r' ≤ τ ω := by
            rw [qτ_le_zero] at hm; exact hm
          simp only [h1, true_and, hm']
        · have hτr : ¬ r' ≤ τ ω := fun h => h2 (h.trans (hτT ω))
          refine tendsto_const_nhds.congr' (Eventually.of_forall fun m => ?_)
          have : ¬ r' ≤ gp t T (m + 1) (κ m ω) := fun h => h2 (h.trans (gp_le htT.le (cnt_le ω)))
          simp only [h1, true_and, hτr, this, if_false]
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun m => ?_)
        simp only [h1, false_and, if_false])
  -- a subsequence converges almost surely
  have hmeasm : ∀ m, AEMeasurable (Jm m T) S.P := fun m =>
    (((hJm m).2.1 T).mono ((S.filt t).le T)).measurable.aemeasurable
  have hmeas : AEMeasurable (J T) S.P := ((hJ.2.1 T).mono ((S.filt t).le T)).measurable.aemeasurable
  obtain ⟨ns, hns, hsub⟩ := Conv.subseq_of_L2 hmeasm hmeas hconvL2
  filter_upwards [hsub, hIc, ae_all_iff.2 hJmT] with ω h1 h2 h3
  have hτlim := tau_tendsto htT.le τ ω (hτt ω) (hτT ω)
  have hIlim : Tendsto (fun m : ℕ => I (gp t T (m + 1) (κ m ω)) ω - I t ω) atTop
      (𝓝 (I (τ ω) ω - I t ω)) := by
    refine Tendsto.sub_const ?_ _
    have hw : Tendsto (fun m : ℕ => gp t T (m + 1) (κ m ω)) atTop (𝓝[Icc t T] (τ ω)) :=
      tendsto_nhdsWithin_iff.2 ⟨hτlim, Eventually.of_forall fun m =>
        ⟨le_gp _, gp_le htT.le (cnt_le ω)⟩⟩
    exact (h2 (τ ω) ⟨hτt ω, hτT ω⟩).tendsto.comp hw
  have h4 : Tendsto (fun k => Jm (ns k) T ω) atTop (𝓝 (I (τ ω) ω - I t ω)) := by
    refine (hIlim.comp hns.tendsto_atTop).congr fun k => ?_
    simp only [Function.comp_apply]; exact (h3 (ns k)).symm
  exact tendsto_nhds_unique h1 h4

/-- The integrand `G 1_{(t, τ]}` is progressive when `τ` is a stopping time. -/
lemma stop_prog_o {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (t : ℝ≥0) {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[𝓕 s] {ω | τ ω < s}) :
    IsStronglyProgressive 𝓕 (fun s ω => if t < s ∧ s ≤ τ ω then G s ω else 0) := by
  intro i
  have hm0 := min_meas_o hτ i
  let _ : MeasurableSpace Ω := 𝓕 i
  have hS : MeasurableSet {q : Iic i × Ω | t < (q.1 : ℝ≥0) ∧ (q.1 : ℝ≥0) ≤ τ q.2} := by
    have : {q : Iic i × Ω | t < (q.1 : ℝ≥0) ∧ (q.1 : ℝ≥0) ≤ τ q.2} =
        {q : Iic i × Ω | t < (q.1 : ℝ≥0)} ∩ {q : Iic i × Ω | (q.1 : ℝ≥0) ≤ min (τ q.2) i} := by
      ext q
      simp only [mem_setOf_eq, mem_inter_iff, le_min_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2, q.1.2⟩
      · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
    rw [this]
    have hm : Measurable (fun ω => min (τ ω) i) := hm0
    exact (measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_fst)).inter
      (measurableSet_le (measurable_subtype_coe.comp measurable_fst) (hm.comp measurable_snd))
  exact StronglyMeasurable.ite hS (hG i) stronglyMeasurable_const

lemma stop_L2F_o {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {G : ℝ≥0 → Ω → ℝ}
    (hG : L2F 𝓕 P T G) (t : ℝ≥0) {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[𝓕 s] {ω | τ ω < s}) :
    L2F 𝓕 P T (fun s ω => if t < s ∧ s ≤ τ ω then G s ω else 0) := by
  refine ⟨stop_prog_o hG.1 t hτ, lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun r => ?_)
    hG.2⟩
  show ‖(if t < r.toNNReal ∧ r.toNNReal ≤ τ ω then G r.toNNReal ω else 0)‖ₑ ^ 2 ≤ _
  split_ifs
  · exact le_rfl
  · simp

/-- **Existence of stopped Itô integrals.** -/
theorem stop_exists_o (S : Setting Ω) {t T : ℝ≥0} {G : ℝ≥0 → Ω → ℝ}
    (hG : L2F (S.filt t) S.P T G) {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s}) :
    ∃ J, IsItoIntegral (S.filt t) S.P T S.B
      (fun s ω => if t < s ∧ s ≤ τ ω then G s ω else 0) J :=
  ito_exists_filt S t T _ (stop_L2F_o hG t hτ) (fun s hs ω => by
    rw [if_neg]; exact fun h => absurd h.1 (not_lt.2 hs.le))

/-- **The stopped integral as a process.** With `I = ∫ G dB` a.s. continuous on `[t, T]`, `τ` a stopping
time in `[t, T]`, and `J = ∫ G 1_{(t, τ]} dB`, for every `s ∈ [0, T]`,
`J_s = I_{τ ∧ (s ∨ t)} − I_t` almost surely. -/
theorem stop_process_o (S : Setting Ω) {t T : ℝ≥0} (htT : t < T) {G I J : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegral (S.filt t) S.P T S.B G I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t T))
    {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s})
    (hτt : ∀ ω, t ≤ τ ω) (hτT : ∀ ω, τ ω ≤ T)
    (hJ : IsItoIntegral (S.filt t) S.P T S.B (fun s ω => if t < s ∧ s ≤ τ ω then G s ω else 0) J) :
    ∀ s ≤ T, J s =ᵐ[S.P] fun ω => I (min (τ ω) (max s t)) ω - I t ω := by
  intro s hsT
  have hJ0 := ito_zero_at_zero hJ
  by_cases hst : t ≤ s
  · set H : ℝ≥0 → Ω → ℝ := fun r ω => if t < r ∧ r ≤ τ ω then G r ω else 0 with hH
    obtain ⟨J', hJ'⟩ := ito_exists_filt S t T
      (fun r ω => if 0 < r ∧ r ≤ s then (univ : Set Ω).indicator (H r) ω else 0)
      (K2a.cut_L2F hJ.1 MeasurableSet.univ) (fun r hr ω => by
        have : ¬ (t < r ∧ r ≤ τ ω) := fun h => absurd h.1 (not_lt.2 hr.le)
        simp only [hH, indicator_univ, if_neg this, ite_self])
    have hp := ito_indicator_pullout S (zero_le (a := s)) hsT MeasurableSet.univ hJ hJ'
    have heq : (fun r ω => if 0 < r ∧ r ≤ s then (univ : Set Ω).indicator (H r) ω else 0) =
        fun r ω => if t < r ∧ r ≤ min (τ ω) s then G r ω else 0 := by
      funext r ω
      simp only [hH, indicator_univ, le_min_iff]
      by_cases h1 : t < r ∧ r ≤ τ ω ∧ r ≤ s
      · obtain ⟨a, b, c⟩ := h1
        rw [if_pos ⟨lt_of_le_of_lt (zero_le (a := t)) a, c⟩, if_pos ⟨a, b⟩, if_pos ⟨a, b, c⟩]
      · rw [if_neg h1]
        by_cases h2 : 0 < r ∧ r ≤ s
        · rw [if_pos h2, if_neg (fun h3 => h1 ⟨h3.1, h3.2, h2.2⟩)]
        · rw [if_neg h2]
    rw [heq] at hJ'
    have hst' := ito_stopped_gen_o S htT hI hIc (τ := fun ω => min (τ ω) s) (min_opt hτ s)
      (fun ω => le_min (hτt ω) hst) (fun ω => (min_le_right _ _).trans hsT) hJ'
    filter_upwards [hp, hst', hJ0] with ω h1 h2 h3
    simp only [indicator_univ, Pi.zero_apply] at h1 h3
    rw [max_eq_left hst]
    linarith
  · have hst' : s < t := not_le.1 hst
    have hflat := Q42g.ito_flat S (zero_le (a := s)) hsT hJ (fun r ω _ hr => by
      rw [if_neg]; exact fun h => absurd h.1 (not_lt.2 (hr.le.trans hst'.le)))
    filter_upwards [hflat, hJ0] with ω h1 h2
    simp only [Pi.zero_apply] at h2
    rw [max_eq_right hst'.le, min_eq_right (hτt ω), sub_self, h1, h2]

lemma stopV_adapted_o (S : Setting Ω) {t T : ℝ≥0} {I : ℝ≥0 → Ω → ℝ}
    (hIa : StronglyAdapted (S.filt t) I) {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s}) (hτt : ∀ ω, t ≤ τ ω) (htT : t ≤ T) :
    StronglyAdapted (S.filt t) (stopV t T I τ) := by
  intro s
  by_cases hts : t ≤ s
  · have hus : cap t T s ≤ s := (min_le_left _ _).trans (max_eq_left hts).le
    have hσ : Measurable[S.filt t s] (fun ω => min (τ ω) (cap t T s)) :=
      (min_meas_o hτ (cap t T s)).mono ((S.filt t).mono hus) le_rfl
    have hn : ∀ n, StronglyMeasurable[S.filt t s]
        (fun ω => I (dy n (cap t T s) (min (τ ω) (cap t T s))) ω) := by
      intro n
      have hk := @ceil_meas Ω (S.filt t s) _ hσ n
      have := @eval_meas Ω (S.filt t s) I _ hk
        (fun j => min (cap t T s) ((j : ℝ≥0) / 2 ^ n))
        (fun j => ((hIa _).mono ((S.filt t).mono ((min_le_left _ _).trans hus))))
      exact this
    exact (@lim_meas Ω (S.filt t s) _ hn).sub ((hIa t).mono ((S.filt t).mono hts))
  · have hst : s ≤ t := (not_le.1 hts).le
    have hcap : cap t T s = t := by
      unfold cap; rw [max_eq_right hst, min_eq_left htT]
    have h0 : stopV t T I τ s = fun _ => 0 := by
      funext ω
      unfold stopV
      rw [hcap, min_eq_right (hτt ω)]
      have : ∀ n, dy n t t = t := fun n => le_antisymm dy_le (dy_ge le_rfl)
      simp only [this, tendsto_const_nhds.limUnder_eq, sub_self]
    rw [h0]; exact stronglyMeasurable_const

/-- **Continuous adapted version of the stopped Itô integral.** With `I = ∫ G dB` a.s. continuous on
`[t, T]` and `τ` an `𝔽^t`-stopping time in `[t, T]`, the integrand `G 1_{(t, τ]}` has an Itô integral
`J` such that almost surely, for every `s`, `J_s = I_{τ ∧ ((s ∨ t) ∧ T)} − I_t`; in particular `J` has
a.s. continuous paths on `[t, T]`. -/
theorem stop_version_o (S : Setting Ω) {t T : ℝ≥0} (htT : t < T) {G I : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegral (S.filt t) S.P T S.B G I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t T))
    {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s})
    (hτt : ∀ ω, t ≤ τ ω) (hτT : ∀ ω, τ ω ≤ T) :
    ∃ J, IsItoIntegral (S.filt t) S.P T S.B (fun s ω => if t < s ∧ s ≤ τ ω then G s ω else 0) J ∧
      ∀ᵐ ω ∂S.P, ∀ s, J s ω = I (min (τ ω) (min (max s t) T)) ω - I t ω := by
  obtain ⟨J, hJ⟩ := stop_exists_o S hI.1 hτ
  have hp := stop_process_o S htT hI hIc hτ hτt hτT hJ
  refine ⟨stopV t T I τ, Q42h.ito_version hJ (stopV_adapted_o S hI.2.1 hτ hτt htT.le) ?_, ?_⟩
  · intro s hs
    filter_upwards [hp s hs, hIc] with ω h1 h2
    rw [stopV_eq htT.le (hτt ω) h2, h1]
    unfold cap
    rw [min_eq_left (max_le hs htT.le)]
  · filter_upwards [hIc] with ω h2 s
    exact stopV_eq htT.le (hτt ω) h2 s

lemma le_prog_o {𝓕 : Filtration ℝ≥0 mΩ} {G G' : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (hG' : IsStronglyProgressive 𝓕 G') {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[𝓕 s] {ω | τ ω < s}) :
    IsStronglyProgressive 𝓕 (fun s ω => if s ≤ τ ω then G s ω else G' s ω) := by
  intro i
  have hm0 := min_meas_o hτ i
  let _ : MeasurableSpace Ω := 𝓕 i
  have hS : MeasurableSet {q : Iic i × Ω | (q.1 : ℝ≥0) ≤ τ q.2} := by
    have : {q : Iic i × Ω | (q.1 : ℝ≥0) ≤ τ q.2} =
        {q : Iic i × Ω | (q.1 : ℝ≥0) ≤ min (τ q.2) i} := by
      ext q; simp only [mem_setOf_eq, le_min_iff]
      exact ⟨fun h => ⟨h, q.1.2⟩, fun h => h.1⟩
    rw [this]
    have hm : Measurable (fun ω => min (τ ω) i) := hm0
    exact measurableSet_le (measurable_subtype_coe.comp measurable_fst) (hm.comp measurable_snd)
  exact StronglyMeasurable.ite hS (hG i) (hG' i)

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- **Stopping a contract at the upper barrier** (proof of Proposition 4.2 (i), the branch
`1_{τ = τ̄}(C₀, 0)` of (4.15), p. 21). Let `(η, Z) ∈ 𝒜^θ_{t,x}` with continuous version `J` of
`∫ Z dB`, and let `τ ∈ [t, T]` be an `𝔽^t`-stopping time at which the agent's continuation value sits
on the upper barrier, `𝒳_τ = L̄^θ_τ` a.s. Then the contract `(η, Z)` on `[t, τ]`, `(C₀, 0)` after `τ`,
is again in `𝒜^θ_{t,x}`, with continuous version `J'_s = J_{τ ∧ ((s ∨ t) ∧ T)} − J_t` of its
stochastic integral. -/
theorem stop_upper_InA_o (hM : M.A22) (S : Setting Ω) {t : ℝ≥0} (htT : t < M.T) {x : ℝ}
    {η Z J : ℝ≥0 → Ω → ℝ} (hA : M.InAWith S θ t x η Z J) {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s}) (hτt : ∀ ω, t ≤ τ ω)
    (hτT : ∀ ω, τ ω ≤ M.T)
    (hhit : ∀ᵐ ω ∂S.P, M.fwd θ t x η Z J (τ ω) ω = M.Lbar θ (τ ω)) :
    ∃ J', M.InAWith S θ t x (fun s ω => if s ≤ τ ω then η s ω else M.C₀)
        (fun s ω => if s ≤ τ ω then Z s ω else 0) J' ∧
      ∀ᵐ ω ∂S.P, ∀ s, J' s ω = J (min (τ ω) (min (max s t) M.T)) ω - J t ω := by
  obtain ⟨⟨hpη, K, hK⟩, ⟨hpZ, KZ, hKZ⟩, ⟨hJI, hJc⟩, hae⟩ := hA
  obtain ⟨J', hJ', hJ'eq⟩ := stop_version_o S htT hJI hJc hτ hτt hτT
  have hC0 := hM.C₀_pos
  -- the integrand of the new stochastic integral
  have hst_eq : startAt t (fun s ω => if s ≤ τ ω then Z s ω else 0) =
      fun s ω => if s ≤ τ ω then startAt t Z s ω else 0 := by
    funext s ω; simp only [startAt]; split_ifs <;> rfl
  have hSI : IsItoIntegral (S.filt t) S.P M.T S.B
      (startAt t (fun s ω => if s ≤ τ ω then Z s ω else 0)) J' := by
    refine ito_congr hJ' ?_ fun ω => ?_
    · rw [hst_eq]; exact le_prog_o hJI.1.1 (fun _ => stronglyMeasurable_const) hτ
    · have h1 : ∀ᵐ r ∂(volume : Measure ℝ), r ∉ ({(t : ℝ)} : Set ℝ) :=
        measure_eq_zero_iff_ae_notMem.1 (measure_singleton _)
      filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_Icc] with r hr hr0
      have hne : r.toNNReal ≠ t := by
        intro h; apply hr; rw [mem_singleton_iff, ← h, Real.coe_toNNReal _ hr0.1]
      simp only [startAt]
      exact pt (Z r.toNNReal ω) hne
  refine ⟨J', ⟨⟨le_prog_o hpη (fun _ => stronglyMeasurable_const) hτ, max K 0,
      fun s hts hsT ω => ?_⟩, ⟨le_prog_o hpZ (fun _ => stronglyMeasurable_const) hτ, KZ,
      fun s hts hsT A hA => ?_⟩, ⟨hSI, ?_⟩, ?_⟩, hJ'eq⟩
  · -- bounds on the payment
    dsimp only
    split_ifs
    · obtain ⟨h1, h2⟩ := hK s hts hsT ω
      exact ⟨le_trans (neg_le_neg (le_max_left K 0)) h1, h2⟩
    · exact ⟨by linarith [le_max_right K 0], le_rfl⟩
  · -- energy bound
    refine le_trans (lintegral_mono fun ω => lintegral_mono fun r => ?_) (hKZ s hts hsT A hA)
    dsimp only
    split_ifs
    · exact le_rfl
    · simp
  · -- continuity
    filter_upwards [hJ'eq, hJc] with ω h1 h2
    have hmap : MapsTo (fun s : ℝ≥0 => min (τ ω) (min (max s t) M.T)) (Icc t M.T) (Icc t M.T) :=
      fun s _ => ⟨le_min (hτt ω) (le_min (le_max_right _ _) htT.le),
        (min_le_right _ _).trans (min_le_right _ _)⟩
    have hc : Continuous (fun s : ℝ≥0 => min (τ ω) (min (max s t) M.T)) :=
      continuous_const.min ((continuous_id.max continuous_const).min continuous_const)
    exact ((h2.comp hc.continuousOn hmap).sub continuousOn_const).congr fun s _ => h1 s
  · -- integrability of the drift and the terminal condition
    filter_upwards [hae, hhit, hJ'eq] with ω ⟨hint, hfwd⟩ hh hj
    set a : ℝ := (τ ω : ℝ) with ha_def
    have ht' : (t : ℝ) ≤ a := by exact_mod_cast hτt ω
    have ha' : a ≤ M.T := by exact_mod_cast hτT ω
    have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
    set dc := M.drift θ (fun s ω => if s ≤ τ ω then η s ω else M.C₀)
      (fun s ω => if s ≤ τ ω then Z s ω else 0) ω with hdc
    have e1 : ∀ r ∈ Icc (t : ℝ) a, dc r = M.drift θ η Z ω r := by
      intro r hr
      have hr0 : 0 ≤ r := ht0.trans hr.1
      have hle : r.toNNReal ≤ τ ω := (Real.toNNReal_le_iff_le_coe).2 hr.2
      simp only [hdc, Model.drift, if_pos hle]
    have e2 : ∀ r ∈ Ioc a M.T, dc r = M.f θ r M.C₀ := by
      intro r hr
      have hr0 : 0 ≤ r := (NNReal.coe_nonneg _).trans hr.1.le
      have hgt : ¬ r.toNNReal ≤ τ ω := by
        rw [Real.toNNReal_le_iff_le_coe]; exact not_le.2 hr.1
      simp only [hdc, Model.drift, if_neg hgt]
      rw [L34.H_zero M hM θ ⟨hr0, hr.2⟩, add_zero]
    have hi1 : IntegrableOn dc (Icc (t : ℝ) a) :=
      (hint.mono_set (Icc_subset_Icc_right ha')).congr_fun (fun r hr => (e1 r hr).symm)
        measurableSet_Icc
    have hi2 : IntegrableOn dc (Ioc a M.T) :=
      ((L34.intOn_fC₀ M θ hM (ht0.trans ht') le_rfl).mono_set Ioc_subset_Icc_self).congr_fun
        (fun r hr => (e2 r hr).symm) measurableSet_Ioc
    have hdisj : Disjoint (Icc (t : ℝ) a) (Ioc a M.T) :=
      (Set.Iic_disjoint_Ioi le_rfl).mono Icc_subset_Iic_self Ioc_subset_Ioi_self
    refine ⟨?_, ?_⟩
    · rw [← Icc_union_Ioc_eq_Icc ht' ha']; exact hi1.union hi2
    · have hsplit : ∫ r in Icc (t : ℝ) M.T, dc r =
          (∫ r in Icc (t : ℝ) a, M.drift θ η Z ω r) + ∫ r in Ioc a M.T, M.f θ r M.C₀ := by
        rw [← Icc_union_Ioc_eq_Icc ht' ha', setIntegral_union hdisj measurableSet_Ioc hi1 hi2,
          setIntegral_congr_fun measurableSet_Icc e1, setIntegral_congr_fun measurableSet_Ioc e2]
      have hL : M.Lbar θ a = ∫ r in Ioc a M.T, M.f θ r M.C₀ := by
        unfold Model.Lbar; rw [intervalIntegral.integral_of_le ha']
      have hjT := hj M.T
      have hjt := hj t
      rw [max_eq_left htT.le, min_self, min_eq_left (hτT ω)] at hjT
      rw [max_self, min_eq_left htT.le, min_eq_right (hτt ω), sub_self] at hjt
      unfold Model.fwd at hh ⊢
      rw [← hdc, hsplit, hjT, hjt]
      rw [← hL]
      linarith

/-- **Remark 3.5 (random version of Lemma 3.4), p. 14.** Let `(η, Z) ∈ 𝒜^θ_{t,x}` with continuous
version `J` of `∫ Z dB`, `τ ∈ [t, T]` an `𝔽^t`-stopping time, and `ξ` a version of `𝒳_τ` such that
`1_{τ < s} ξ` is progressive. If, almost surely, `ξ = 𝒳_τ ≤ L̄^θ_τ` and `ε_n = (L̄^θ_τ − ξ)/n` fits
before `T`, then the concatenation
`(η̃, Z̃) = (η, Z) 1_{[t, τ]} + (η^{θ; τ, 𝒳_τ}, 0) 1_{(τ, T]}`, with `η^{θ;τ,𝒳_τ}` the contract (3.6),
is in `𝒜^θ_{t,x}`. -/
theorem rem35_core_o (hM : M.A22) (S : Setting Ω) {t : ℝ≥0} (htT : t < M.T) {x : ℝ}
    {η Z J : ℝ≥0 → Ω → ℝ} (hA : M.InAWith S θ t x η Z J) {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s}) (hτt : ∀ ω, t ≤ τ ω)
    (hτT : ∀ ω, τ ω ≤ M.T) {ξ : Ω → ℝ}
    (hξ : ∀ i, StronglyMeasurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
      (fun q : Iic i × Ω => if τ q.2 < (q.1 : ℝ≥0) then ξ q.2 else 0))
    (n : ℕ) (hn : 0 < n)
    (hε : ∀ᵐ ω ∂S.P, M.fwd θ t x η Z J (τ ω) ω = ξ ω ∧ ξ ω ≤ M.Lbar θ (τ ω) ∧
      (τ ω : ℝ) + (M.Lbar θ (τ ω) - ξ ω) / n ≤ M.T) :
    ∃ J', M.InAWith S θ t x
        (fun s ω => if s ≤ τ ω then η s ω else
          if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
        (fun s ω => if s ≤ τ ω then Z s ω else 0) J' ∧
      ∀ᵐ ω ∂S.P, ∀ s, J' s ω = J (min (τ ω) (min (max s t) M.T)) ω - J t ω := by
  obtain ⟨⟨hpη, K, hK⟩, ⟨hpZ, KZ, hKZ⟩, ⟨hJI, hJc⟩, hae⟩ := hA
  obtain ⟨J', hJ', hJ'eq⟩ := stop_version_o S htT hJI hJc hτ hτt hτT
  have hC0 := hM.C₀_pos
  have hst_eq : startAt t (fun s ω => if s ≤ τ ω then Z s ω else 0) =
      fun s ω => if s ≤ τ ω then startAt t Z s ω else 0 := by
    funext s ω; simp only [startAt]; split_ifs <;> rfl
  have hSI : IsItoIntegral (S.filt t) S.P M.T S.B
      (startAt t (fun s ω => if s ≤ τ ω then Z s ω else 0)) J' := by
    refine StopJ.ito_congr hJ' ?_ fun ω => ?_
    · rw [hst_eq]; exact le_prog_o hJI.1.1 (fun _ => stronglyMeasurable_const) hτ
    · have h1 : ∀ᵐ r ∂(volume : Measure ℝ), r ∉ ({(t : ℝ)} : Set ℝ) :=
        measure_eq_zero_iff_ae_notMem.1 (measure_singleton _)
      filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_Icc] with r hr hr0
      have hne : r.toNNReal ≠ t := by
        intro h; apply hr; rw [mem_singleton_iff, ← h, Real.coe_toNNReal _ hr0.1]
      simp only [startAt]
      exact StopJ.pt (Z r.toNNReal ω) hne
  -- progressive measurability of the concatenated payment
  have hprog : IsStronglyProgressive (S.filt t) (fun s ω => if s ≤ τ ω then η s ω else
      if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀) := by
    intro i
    have hm0 := min_meas_o hτ i
    have hξi := hξ i
    have hηi := hpη i
    have hEm := E_meas M θ hM n
    let _ : MeasurableSpace Ω := S.filt t i
    have hS : MeasurableSet {q : Iic i × Ω | (q.1 : ℝ≥0) ≤ τ q.2} := by
      have : {q : Iic i × Ω | (q.1 : ℝ≥0) ≤ τ q.2} =
          {q : Iic i × Ω | (q.1 : ℝ≥0) ≤ min (τ q.2) i} := by
        ext q; simp only [mem_setOf_eq, le_min_iff]
        exact ⟨fun h => ⟨h, q.1.2⟩, fun h => h.1⟩
      rw [this]
      have hm : Measurable (fun ω => min (τ ω) i) := hm0
      exact measurableSet_le (measurable_subtype_coe.comp measurable_fst) (hm.comp measurable_snd)
    have hm : Measurable (fun ω => min (τ ω) i) := hm0
    have hξm : Measurable (fun q : Iic i × Ω => if τ q.2 < (q.1 : ℝ≥0) then ξ q.2 else 0) :=
      hξi.measurable
    have hE : StronglyMeasurable (fun q : Iic i × Ω =>
        E M θ n (min (τ q.2) i, (if τ q.2 < (q.1 : ℝ≥0) then ξ q.2 else 0), (q.1 : ℝ≥0))) :=
      (hEm.comp ((hm.comp measurable_snd).prodMk
        (hξm.prodMk (measurable_subtype_coe.comp measurable_fst)))).stronglyMeasurable
    have key : StronglyMeasurable (fun q : Iic i × Ω => if (q.1 : ℝ≥0) ≤ τ q.2 then η q.1 q.2
        else E M θ n (min (τ q.2) i, (if τ q.2 < (q.1 : ℝ≥0) then ξ q.2 else 0), (q.1 : ℝ≥0))) :=
      StronglyMeasurable.ite hS hηi hE
    have heq : (fun q : Iic i × Ω => if (q.1 : ℝ≥0) ≤ τ q.2 then η q.1 q.2
        else E M θ n (min (τ q.2) i, (if τ q.2 < (q.1 : ℝ≥0) then ξ q.2 else 0), (q.1 : ℝ≥0))) =
        (fun q : Iic i × Ω => if (q.1 : ℝ≥0) ≤ τ q.2 then η q.1 q.2 else
          if ((q.1 : ℝ≥0) : ℝ) ≤ M.T then M.eta36 θ (τ q.2) (ξ q.2) n (q.1 : ℝ≥0) else M.C₀) := by
      funext q
      by_cases h : (q.1 : ℝ≥0) ≤ τ q.2
      · simp only [if_pos h]
      · have hlt : τ q.2 < (q.1 : ℝ≥0) := not_le.1 h
        have hmin : min (τ q.2) i = τ q.2 := min_eq_left (hlt.le.trans q.1.2)
        simp only [if_neg h, hmin, if_pos hlt]
        by_cases hT : ((q.1 : ℝ≥0) : ℝ) ≤ M.T
        · rw [if_pos hT, E_eq M θ n (ξ q.2) hlt.le hT]
        · rw [if_neg hT]; unfold E; rw [if_neg hT]
    rw [heq] at key
    exact key
  refine ⟨J', ⟨⟨hprog, max K (Real.sqrt (2 * M.Λ₀ * n)), fun s hts hsT ω => ?_⟩,
      ⟨le_prog_o hpZ (fun _ => stronglyMeasurable_const) hτ, KZ,
      fun s hts hsT A hA => ?_⟩, ⟨hSI, ?_⟩, ?_⟩, hJ'eq⟩
  · -- bounds on the payment
    dsimp only
    have hsT' : (s : ℝ) ≤ M.T := by exact_mod_cast hsT
    by_cases h : s ≤ τ ω
    · rw [if_pos h]
      obtain ⟨h1, h2⟩ := hK s hts hsT ω
      exact ⟨le_trans (neg_le_neg (le_max_left _ _)) h1, h2⟩
    · rw [if_neg h, if_pos hsT']
      obtain ⟨h1, h2⟩ := eta36_bounds M θ hM n (τ ω) (ξ ω) ⟨NNReal.coe_nonneg s, hsT'⟩
      exact ⟨le_trans (neg_le_neg (le_max_right _ _)) h1, h2⟩
  · -- energy bound
    refine le_trans (lintegral_mono fun ω => lintegral_mono fun r => ?_) (hKZ s hts hsT A hA)
    dsimp only
    split_ifs
    · exact le_rfl
    · simp
  · -- continuity
    filter_upwards [hJ'eq, hJc] with ω h1 h2
    have hmap : MapsTo (fun s : ℝ≥0 => min (τ ω) (min (max s t) M.T)) (Icc t M.T) (Icc t M.T) :=
      fun s _ => ⟨le_min (hτt ω) (le_min (le_max_right _ _) htT.le),
        (min_le_right _ _).trans (min_le_right _ _)⟩
    have hc : Continuous (fun s : ℝ≥0 => min (τ ω) (min (max s t) M.T)) :=
      continuous_const.min ((continuous_id.max continuous_const).min continuous_const)
    exact ((h2.comp hc.continuousOn hmap).sub continuousOn_const).congr fun s _ => h1 s
  · -- integrability of the drift and the terminal condition
    filter_upwards [hae, hε, hJ'eq] with ω ⟨hint, hfwd⟩ ⟨hX, hξL, hfit⟩ hj
    set a : ℝ := (τ ω : ℝ) with ha_def
    have ht' : (t : ℝ) ≤ a := by exact_mod_cast hτt ω
    have ha' : a ≤ M.T := by exact_mod_cast hτT ω
    have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
    have hfit' : (τ ω : ℝ) + L34.eps M θ (τ ω) (ξ ω) n ≤ M.T := hfit
    set dc := M.drift θ (fun s ω => if s ≤ τ ω then η s ω else
          if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
      (fun s ω => if s ≤ τ ω then Z s ω else 0) ω with hdc
    have e1 : ∀ r ∈ Icc (t : ℝ) a, dc r = M.drift θ η Z ω r := by
      intro r hr
      have hle : r.toNNReal ≤ τ ω := (Real.toNNReal_le_iff_le_coe).2 hr.2
      simp only [hdc, Model.drift, if_pos hle]
    have e2 : ∀ r ∈ Ioc a M.T, dc r = M.f θ r (M.eta36 θ (τ ω) (ξ ω) n r) := by
      intro r hr
      have hr0 : 0 ≤ r := (NNReal.coe_nonneg _).trans hr.1.le
      have hgt : ¬ r.toNNReal ≤ τ ω := by
        rw [Real.toNNReal_le_iff_le_coe]; exact not_le.2 hr.1
      simp only [hdc, Model.drift, if_neg hgt, Real.coe_toNNReal _ hr0, if_pos hr.2]
      rw [L34.H_zero M hM θ ⟨hr0, hr.2⟩, add_zero]
    have hi1 : IntegrableOn dc (Icc (t : ℝ) a) :=
      (hint.mono_set (Icc_subset_Icc_right ha')).congr_fun (fun r hr => (e1 r hr).symm)
        measurableSet_Icc
    have hiE : IntegrableOn (fun r => M.f θ r (M.eta36 θ (τ ω) (ξ ω) n r)) (Icc a M.T) :=
      L34.intOn_feta M θ (τ ω) (ξ ω) n hM hfit' le_rfl le_rfl
    have hi2 : IntegrableOn dc (Ioc a M.T) :=
      (hiE.mono_set Ioc_subset_Icc_self).congr_fun (fun r hr => (e2 r hr).symm) measurableSet_Ioc
    have hdisj : Disjoint (Icc (t : ℝ) a) (Ioc a M.T) :=
      (Set.Iic_disjoint_Ioi le_rfl).mono Icc_subset_Iic_self Ioc_subset_Ioi_self
    refine ⟨?_, ?_⟩
    · rw [← Icc_union_Ioc_eq_Icc ht' ha']; exact hi1.union hi2
    · have hsplit : ∫ r in Icc (t : ℝ) M.T, dc r =
          (∫ r in Icc (t : ℝ) a, M.drift θ η Z ω r) +
            ∫ r in Ioc a M.T, M.f θ r (M.eta36 θ (τ ω) (ξ ω) n r) := by
        rw [← Icc_union_Ioc_eq_Icc ht' ha', setIntegral_union hdisj measurableSet_Ioc hi1 hi2,
          setIntegral_congr_fun measurableSet_Icc e1, setIntegral_congr_fun measurableSet_Ioc e2]
      have hE2 : ∫ r in Ioc a M.T, M.f θ r (M.eta36 θ (τ ω) (ξ ω) n r) = ξ ω := by
        have hτT' : ((τ ω : ℝ≥0) : ℝ) ≤ M.T := by exact_mod_cast hτT ω
        rw [← integral_Icc_eq_integral_Ioc, ha_def,
          L34.int_f_eta M θ (τ ω) (ξ ω) n hM hξL hfit' hτT' le_rfl, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hτT', min_eq_right hfit']
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        unfold L34.eps
        unfold Model.Lbar
        field_simp
        ring
      have hjT := hj M.T
      have hjt := hj t
      rw [max_eq_left htT.le, min_self, min_eq_left (hτT ω)] at hjT
      rw [max_self, min_eq_left htT.le, min_eq_right (hτt ω), sub_self] at hjt
      unfold Model.fwd at hX ⊢
      rw [← hdc, hsplit, hE2, hjT, hjt]
      linarith

/-- **A progressive version of `𝒳_τ`.** For `(η, Z) ∈ 𝒜^θ_{t,x}` and an `𝔽^t`-stopping time
`τ ∈ [t, T]`, there is `ξ` with `ξ = 𝒳_τ` a.s. such that `s ↦ 1_{τ < s} ξ` is progressive. -/
theorem xi_version_o (hM : M.A22) (S : Setting Ω) {t : ℝ≥0} {x : ℝ}
    {η Z J : ℝ≥0 → Ω → ℝ} (hA : M.InAWith S θ t x η Z J) {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s}) (hτt : ∀ ω, t ≤ τ ω)
    (hτT : ∀ ω, τ ω ≤ M.T) :
    ∃ ξ : Ω → ℝ,
      (∀ i, StronglyMeasurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
        (fun q : Iic i × Ω => if τ q.2 < (q.1 : ℝ≥0) then ξ q.2 else 0)) ∧
      ∀ᵐ ω ∂S.P, ξ ω = M.fwd θ t x η Z J (τ ω) ω := by
  obtain ⟨⟨hpη, -⟩, ⟨hpZ, -⟩, ⟨hJI, hJc⟩, -⟩ := hA
  have hJa : StronglyAdapted (S.filt t) J := hJI.2.1
  refine ⟨xiV M θ t x η Z J τ, fun i => ?_, ?_⟩
  swap
  · filter_upwards [hJc] with ω hc
    exact xiV_eq M θ (hτt ω) (hτT ω) hc
  by_cases hti : i < t
  · -- before `t` the indicator vanishes
    have h0 : (fun q : Iic i × Ω => if τ q.2 < (q.1 : ℝ≥0) then xiV M θ t x η Z J τ q.2 else 0) =
        fun _ => 0 := by
      funext q
      rw [if_neg]
      exact not_lt.2 ((q.1.2 : (q.1 : ℝ≥0) ≤ i).trans (hti.le.trans (hτt q.2)))
    rw [h0]; exact stronglyMeasurable_const
  have hti' : t ≤ i := not_lt.1 hti
  -- the dyadic terms
  set G : ℕ → ℕ → Iic i × Ω → ℝ := fun k j q =>
    if min M.T ((j : ℝ≥0) / 2 ^ k) < (q.1 : ℝ≥0) then J (min M.T ((j : ℝ≥0) / 2 ^ k)) q.2
    else J t q.2 with hG
  have hJt : StronglyMeasurable[S.filt t i] (J t) := (hJa t).mono ((S.filt t).mono hti')
  have hm0 := min_meas_o hτ i
  have hGm : ∀ k j, Measurable[Subtype.instMeasurableSpace.prod (S.filt t i)] (G k j) := by
    intro k j
    by_cases hv : min M.T ((j : ℝ≥0) / 2 ^ k) < i
    · have hJv : StronglyMeasurable[S.filt t i] (J (min M.T ((j : ℝ≥0) / 2 ^ k))) :=
        (hJa _).mono ((S.filt t).mono hv.le)
      let _ : MeasurableSpace Ω := S.filt t i
      have h1 : Measurable (J (min M.T ((j : ℝ≥0) / 2 ^ k))) := hJv.measurable
      have h2 : Measurable (J t) := hJt.measurable
      exact Measurable.ite (measurableSet_lt measurable_const
        (measurable_subtype_coe.comp measurable_fst)) (h1.comp measurable_snd)
        (h2.comp measurable_snd)
    · have : G k j = fun q => J t q.2 := by
        funext q
        simp only [hG]
        rw [if_neg]
        exact not_lt.2 ((q.1.2 : (q.1 : ℝ≥0) ≤ i).trans (not_lt.1 hv))
      rw [this]
      let _ : MeasurableSpace Ω := S.filt t i
      have h2 : Measurable (J t) := hJt.measurable
      exact h2.comp measurable_snd
  have hdc := dc_meas M θ hM hpη hpZ i
  clear_value G
  let _ : MeasurableSpace Ω := S.filt t i
  have hm : Measurable (fun ω => min (τ ω) i) := hm0
  have hJt' : Measurable (J t) := hJt.measurable
  -- the selected dyadic term
  have hsel : ∀ k, Measurable (fun q : Iic i × Ω =>
      G k (⌈(2:ℝ≥0) ^ k * min (τ q.2) i⌉₊) q) := by
    intro k
    have hF : Measurable (fun p : (Iic i × Ω) × ℕ => G k p.2 p.1) :=
      measurable_from_prod_countable_left (fun j => hGm k j)
    have hj : Measurable (fun q : Iic i × Ω => ⌈(2:ℝ≥0) ^ k * min (τ q.2) i⌉₊) :=
      ((hm.comp measurable_snd).const_mul _).nat_ceil
    exact hF.comp (measurable_id.prodMk hj)
  have hlim : StronglyMeasurable (fun q : Iic i × Ω => limUnder atTop
      (fun k => G k (⌈(2:ℝ≥0) ^ k * min (τ q.2) i⌉₊) q)) :=
    StronglyMeasurable.limUnder fun k => (hsel k).stronglyMeasurable
  -- the drift integral
  set m : Iic i × Ω → ℝ := fun q => ((min (min (τ q.2) i) (q.1 : ℝ≥0) : ℝ≥0) : ℝ) with hm_def
  have hmm : Measurable m :=
    NNReal.continuous_coe.measurable.comp ((hm.comp measurable_snd).min
      (measurable_subtype_coe.comp measurable_fst))
  clear_value m
  have hdc' : Measurable (fun p : ℝ × Ω =>
      M.f θ (Q61h.clampT M p.1) (η (min p.1.toNNReal i) p.2) +
      (Z (min p.1.toNNReal i) p.2 * M.Ih θ (Q61h.clampT M p.1) (Z (min p.1.toNNReal i) p.2)
        - M.h θ (Q61h.clampT M p.1)
            (M.Ih θ (Q61h.clampT M p.1) (Z (min p.1.toNNReal i) p.2)))) := hdc
  have hF : StronglyMeasurable (fun p : (Iic i × Ω) × ℝ =>
      if (t : ℝ) ≤ p.2 ∧ p.2 ≤ m p.1 then
        M.f θ (Q61h.clampT M p.2) (η (min p.2.toNNReal i) p.1.2) +
        (Z (min p.2.toNNReal i) p.1.2 * M.Ih θ (Q61h.clampT M p.2) (Z (min p.2.toNNReal i) p.1.2)
          - M.h θ (Q61h.clampT M p.2)
              (M.Ih θ (Q61h.clampT M p.2) (Z (min p.2.toNNReal i) p.1.2)))
      else 0) := by
    refine Measurable.stronglyMeasurable (Measurable.ite ?_ ?_ measurable_const)
    · exact (measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (hmm.comp measurable_fst))
    · exact hdc'.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hD := hF.integral_prod_right' (ν := (volume : Measure ℝ))
  -- assemble
  have hset : MeasurableSet {q : Iic i × Ω | min (τ q.2) i < (q.1 : ℝ≥0)} :=
    measurableSet_lt (hm.comp measurable_snd) (measurable_subtype_coe.comp measurable_fst)
  have key : StronglyMeasurable (fun q : Iic i × Ω => if min (τ q.2) i < (q.1 : ℝ≥0) then
      x - (∫ r, (if (t : ℝ) ≤ r ∧ r ≤ m q then
        M.f θ (Q61h.clampT M r) (η (min r.toNNReal i) q.2) +
        (Z (min r.toNNReal i) q.2 * M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal i) q.2)
          - M.h θ (Q61h.clampT M r)
              (M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal i) q.2)))
      else 0)) + (limUnder atTop (fun k => G k (⌈(2:ℝ≥0) ^ k * min (τ q.2) i⌉₊) q) - J t q.2)
      else 0) :=
    StronglyMeasurable.ite hset ((stronglyMeasurable_const.sub hD).add
      (hlim.sub (hJt'.comp measurable_snd).stronglyMeasurable)) stronglyMeasurable_const
  have heq : (fun q : Iic i × Ω => if min (τ q.2) i < (q.1 : ℝ≥0) then
      x - (∫ r, (if (t : ℝ) ≤ r ∧ r ≤ m q then
        M.f θ (Q61h.clampT M r) (η (min r.toNNReal i) q.2) +
        (Z (min r.toNNReal i) q.2 * M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal i) q.2)
          - M.h θ (Q61h.clampT M r)
              (M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal i) q.2)))
      else 0)) + (limUnder atTop (fun k => G k (⌈(2:ℝ≥0) ^ k * min (τ q.2) i⌉₊) q) - J t q.2)
      else 0) =
      (fun q : Iic i × Ω => if τ q.2 < (q.1 : ℝ≥0) then xiV M θ t x η Z J τ q.2 else 0) := by
    funext q
    have hqi : (q.1 : ℝ≥0) ≤ i := q.1.2
    by_cases h : τ q.2 < (q.1 : ℝ≥0)
    · have hmin : min (τ q.2) i = τ q.2 := min_eq_left (h.le.trans hqi)
      have hmq : m q = (τ q.2 : ℝ) := by
        simp only [hm_def, hmin, min_eq_left h.le]
      rw [if_pos (by rwa [hmin]), if_pos h]
      unfold xiV
      congr 2
      · -- the drift integrals agree
        have : (fun r : ℝ => if (t : ℝ) ≤ r ∧ r ≤ m q then
            M.f θ (Q61h.clampT M r) (η (min r.toNNReal i) q.2) +
            (Z (min r.toNNReal i) q.2 * M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal i) q.2)
              - M.h θ (Q61h.clampT M r)
                  (M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal i) q.2)))
            else 0) = (Icc (t : ℝ) (τ q.2)).indicator (M.drift θ η Z q.2) := by
          funext r
          simp only [indicator, mem_Icc, hmq]
          split_ifs with hr
          · have hr0 : r ∈ Icc (0:ℝ) M.T :=
              ⟨(NNReal.coe_nonneg t).trans hr.1, hr.2.trans (by exact_mod_cast hτT q.2)⟩
            have hri : r ≤ (i : ℝ) := hr.2.trans (by exact_mod_cast (h.le.trans hqi))
            simp only [Model.drift, Model.H, Conv.min_toNNReal hri, Q61h.clampT_eq M hr0]
          · rfl
        rw [this, integral_indicator measurableSet_Icc]
      · -- the dyadic limits agree
        rw [hmin]
        have hd := StopI.dy_tendsto (hτT q.2)
        have hev : (fun k => G k (⌈(2:ℝ≥0) ^ k * τ q.2⌉₊) q) =ᶠ[atTop]
            (fun k => J (StopI.dy k M.T (τ q.2)) q.2) := by
          filter_upwards [hd.eventually (gt_mem_nhds h)] with k hk
          simp only [hG]
          unfold StopI.dy at hk
          rw [if_pos hk]
          rfl
        unfold limUnder
        rw [Filter.map_congr hev]
    · have hn : ¬ min (τ q.2) i < (q.1 : ℝ≥0) := by
        intro h'
        rcases min_lt_iff.1 h' with h1 | h1
        · exact h h1
        · exact absurd hqi (not_le.2 h1)
      rw [if_neg hn, if_neg h]
  rw [heq] at key
  exact key

/-- **Remark 3.5, p. 14 (random version of Lemma 3.4).** Let `(η, Z) ∈ 𝒜^θ_{t,x}`, `τ ≥ t` an
`𝔽^t`-stopping time with `τ ≤ T − δ`, and suppose `L̄^θ_τ − D ≤ 𝒳_τ ≤ L̄^θ_τ` a.s. Then there is a
version `ξ` of `𝒳_τ` such that for every `n ≥ 1` with `D ≤ n δ` the concatenation
`(η, Z) 1_{[t, τ]} + (η^{θ; τ, ξ}, 0) 1_{(τ, T]}` with the contract (3.6) is in `𝒜^θ_{t,x}`. -/
theorem remark_3_5_o (hM : M.A22) (S : Setting Ω) {t : ℝ≥0} (htT : t < M.T) {x : ℝ}
    {η Z J : ℝ≥0 → Ω → ℝ} (hA : M.InAWith S θ t x η Z J) {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s}) (hτt : ∀ ω, t ≤ τ ω)
    {δ D : ℝ} (hδ : 0 ≤ δ) (hτδ : ∀ ω, (τ ω : ℝ) + δ ≤ M.T)
    (hX : ∀ᵐ ω ∂S.P, M.Lbar θ (τ ω) - D ≤ M.fwd θ t x η Z J (τ ω) ω ∧
      M.fwd θ t x η Z J (τ ω) ω ≤ M.Lbar θ (τ ω)) :
    ∃ ξ : Ω → ℝ, (∀ᵐ ω ∂S.P, ξ ω = M.fwd θ t x η Z J (τ ω) ω) ∧
      ∀ n : ℕ, 0 < n → D ≤ n * δ →
        ∃ J', M.InAWith S θ t x
            (fun s ω => if s ≤ τ ω then η s ω else
              if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
            (fun s ω => if s ≤ τ ω then Z s ω else 0) J' ∧
          ∀ᵐ ω ∂S.P, ∀ s, J' s ω = J (min (τ ω) (min (max s t) M.T)) ω - J t ω := by
  have hτT : ∀ ω, τ ω ≤ M.T := fun ω => by
    have := hτδ ω
    exact_mod_cast (show (τ ω : ℝ) ≤ M.T by linarith)
  obtain ⟨ξ, hξm, hξe⟩ := xi_version_o M θ hM S hA hτ hτt hτT
  refine ⟨ξ, hξe, fun n hn hDn => rem35_core_o M θ hM S htT hA hτ hτt hτT hξm n hn ?_⟩
  filter_upwards [hξe, hX] with ω h1 ⟨h2, h3⟩
  refine ⟨h1.symm, h1 ▸ h3, ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : (M.Lbar θ (τ ω) - ξ ω) / n ≤ δ := by
    rw [div_le_iff₀ hn']; rw [h1]; linarith
  linarith [hτδ ω]

end StopN
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace StopO

lemma hit_congr {Ω : Type*} {u v : ℝ≥0 → Ω → ℝ} {A : Set ℝ} {n m : ℝ≥0} {ω : Ω}
    (h : ∀ s ∈ Icc n m, u s ω = v s ω) : hittingBtwn u A n m ω = hittingBtwn v A n m ω := by
  unfold hittingBtwn
  have h1 : (∃ j ∈ Icc n m, u j ω ∈ A) ↔ (∃ j ∈ Icc n m, v j ω ∈ A) :=
    ⟨fun ⟨j, hj, hu⟩ => ⟨j, hj, h j hj ▸ hu⟩, fun ⟨j, hj, hv⟩ => ⟨j, hj, (h j hj).symm ▸ hv⟩⟩
  have h2 : Icc n m ∩ {i | u i ω ∈ A} = Icc n m ∩ {i | v i ω ∈ A} := by
    ext i
    simp only [mem_inter_iff, mem_setOf_eq]
    exact ⟨fun ⟨hi, hu⟩ => ⟨hi, h i hi ▸ hu⟩, fun ⟨hi, hv⟩ => ⟨hi, (h i hi).symm ▸ hv⟩⟩
  by_cases hu : ∃ j ∈ Icc n m, u j ω ∈ A
  · rw [if_pos hu, if_pos (h1.1 hu), h2]
  · rw [if_neg hu, if_neg (fun hv => hu (h1.2 hv))]

/-- Clamp a time into `[t, T]`. -/
noncomputable def clampS (t T s : ℝ≥0) : ℝ≥0 := max t (min s T)

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The drift integral `∫_t^u [f(θ;r,η_r) + H(θ;r,Z_r)] dr` is `𝓕_u`-measurable for `u ≤ T`. -/
lemma drift_int_meas_F (hM : M.A22) {𝓕 : Filtration ℝ≥0 mΩ} {η Z : ℝ≥0 → Ω → ℝ}
    (hη : IsStronglyProgressive 𝓕 η) (hZ : IsStronglyProgressive 𝓕 Z) (t u : ℝ≥0)
    (huT : u ≤ M.T) :
    StronglyMeasurable[𝓕 u] (fun ω => ∫ r in Icc (t : ℝ) u, M.drift θ η Z ω r) := by
  have hdc := StopL.dc_meas M θ hM hη hZ u
  let _ : MeasurableSpace Ω := 𝓕 u
  have hdc' : Measurable (fun p : ℝ × Ω =>
      M.f θ (Q61h.clampT M p.1) (η (min p.1.toNNReal u) p.2) +
      (Z (min p.1.toNNReal u) p.2 * M.Ih θ (Q61h.clampT M p.1) (Z (min p.1.toNNReal u) p.2)
        - M.h θ (Q61h.clampT M p.1)
            (M.Ih θ (Q61h.clampT M p.1) (Z (min p.1.toNNReal u) p.2)))) := hdc
  have h2 := hdc'.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Icc (t : ℝ) u))
  have heq : (fun ω => ∫ r in Icc (t : ℝ) u, M.drift θ η Z ω r) = fun ω =>
      ∫ r, (M.f θ (Q61h.clampT M r) (η (min r.toNNReal u) ω) +
      (Z (min r.toNNReal u) ω * M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal u) ω)
        - M.h θ (Q61h.clampT M r)
            (M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal u) ω)))) ∂(volume.restrict (Icc (t : ℝ) u)) := by
    funext ω
    refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    have hru : r ≤ (u : ℝ) := hr.2
    have hr0 : r ∈ Icc (0:ℝ) M.T :=
      ⟨(NNReal.coe_nonneg t).trans hr.1, hr.2.trans (by exact_mod_cast huT)⟩
    simp only [Model.drift, Model.H, Conv.min_toNNReal hru, Q61h.clampT_eq M hr0]
  rw [heq]
  exact h2

/-- The gap process `𝒳_s − L̲^θ_s`, frozen outside `[t, T]`, is adapted. -/
lemma gap_adapted (hM : M.A22) (S : Setting Ω) {t : ℝ≥0} (htT : t ≤ M.T) {x : ℝ}
    {η Z J : ℝ≥0 → Ω → ℝ} (hA : M.InAWith S θ t x η Z J) :
    StronglyAdapted (S.filt t) (fun s ω => M.fwd θ t x η Z J (clampS t M.T s) ω -
      M.Lund θ (clampS t M.T s)) := by
  obtain ⟨⟨hpη, -⟩, ⟨hpZ, -⟩, ⟨hJI, -⟩, -⟩ := hA
  have hJa : StronglyAdapted (S.filt t) J := hJI.2.1
  intro s
  by_cases hts : t ≤ s
  · have hus : max t (min s M.T) ≤ s := max_le hts (min_le_left _ _)
    have huT : max t (min s M.T) ≤ M.T := max_le htT (min_le_right _ _)
    have hD := (drift_int_meas_F M θ hM hpη hpZ t _ huT).mono ((S.filt t).mono hus)
    have hJu := (hJa (clampS t M.T s)).mono ((S.filt t).mono hus)
    have hJt := (hJa t).mono ((S.filt t).mono hts)
    unfold Model.fwd
    exact ((stronglyMeasurable_const.sub hD).add (hJu.sub hJt)).sub stronglyMeasurable_const
  · have hst : clampS t M.T s = t := max_eq_left ((min_le_left _ _).trans (not_le.1 hts).le)
    have h0 : (fun s ω => M.fwd θ t x η Z J (clampS t M.T s) ω - M.Lund θ (clampS t M.T s)) s =
        fun _ => x - M.Lund θ t := by
      funext ω
      show M.fwd θ t x η Z J (clampS t M.T s) ω - M.Lund θ (clampS t M.T s) = _
      rw [hst]
      unfold Model.fwd
      rw [Icc_self, setIntegral_measure_zero _ (Real.volume_singleton)]
      ring
    rw [h0]; exact stronglyMeasurable_const

/-- **The quitting time (3.9) has an optional-time version.** Under Assumptions 2.2 and 3.1, for
`(η, Z) ∈ 𝒜^θ_{t,x}` there is an `𝔽^t`-optional time `τ ∈ [t, T]` with
`τ = τ^{θ;t,x,η,Z}` almost surely. -/
theorem quit_optional (hM : M.A22) (h31 : M.A31) (S : Setting Ω) {t : ℝ≥0} (htT : t ≤ M.T)
    {x : ℝ} {η Z J : ℝ≥0 → Ω → ℝ} (hA : M.InAWith S θ t x η Z J) :
    ∃ τ : Ω → ℝ≥0, (∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s}) ∧
      (∀ ω, t ≤ τ ω ∧ τ ω ≤ M.T) ∧ τ =ᵐ[S.P] M.hitTime θ t x η Z J := by
  obtain ⟨τ, hτo, hτb, hτeq⟩ := StopM.optional_hitting_version (gap_adapted M θ hM S htT hA) htT
  refine ⟨τ, hτo, hτb, ?_⟩
  filter_upwards [HitM.gap_cont M θ h31 S t x η Z J hA htT] with ω hc
  have hY : ∀ s ∈ Icc t M.T, (M.fwd θ t x η Z J (clampS t M.T s) ω -
      M.Lund θ (clampS t M.T s)) = M.fwd θ t x η Z J s ω - M.Lund θ s := by
    intro s hs
    rw [clampS, min_eq_left hs.2, max_eq_right hs.1]
  have hcY : ContinuousOn (fun s => M.fwd θ t x η Z J (clampS t M.T s) ω -
      M.Lund θ (clampS t M.T s)) (Icc t M.T) := hc.congr fun s hs => hY s hs
  rw [hτeq ω hcY]
  unfold Model.hitTime
  exact hit_congr hY

end StopO
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace StopP

open StopN StopK StopL StopJ StopI StopH StopG Grid

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The simple integrand `1_{(t, T]}` (partition `0 ≤ t ≤ T`). -/
noncomputable def sI (S : Setting Ω) {t T : ℝ≥0} (htT : t ≤ T) :
    SimpleIntegrand (S.filt t) S.P T where
  r := 2
  t := ![0, t, T]
  mono := by
    refine Fin.monotone_iff_le_succ.2 fun i => ?_
    fin_cases i
    · simp
    · simpa using htT
  start := rfl
  finish := rfl
  ξ := ![fun _ => 0, fun _ => 1]
  meas := fun i => by fin_cases i <;> exact stronglyMeasurable_const
  sq := fun i => by
    have := S.isProb
    fin_cases i <;> simp

lemma sI_integral (S : Setting Ω) {t T : ℝ≥0} (htT : t ≤ T) {u : ℝ≥0} (hu : u ≤ T) (ω : Ω) :
    (sI S htT).integral S.B u ω = S.shiftB t u ω := by
  show ∑ i : Fin 2, (![fun _ => 0, fun _ => 1] : Fin 2 → Ω → ℝ) i ω *
      (S.B (min ((![0, t, T] : Fin 3 → ℝ≥0) i.succ) u) ω -
        S.B (min ((![0, t, T] : Fin 3 → ℝ≥0) i.castSucc) u) ω) = _
  simp only [Fin.sum_univ_two, Setting.shiftB]
  simp only [Fin.isValue, Matrix.cons_val_zero, zero_mul, Fin.succ_zero_eq_one,
    Matrix.cons_val_one, one_mul, zero_add, Fin.castSucc_one, Fin.succ_one_eq_two,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, min_eq_right hu]
  rcases le_total u t with h | h
  · rw [min_eq_right h, max_eq_right h]; ring
  · rw [min_eq_left h, max_eq_left h]

lemma sI_eval (S : Setting Ω) {t T : ℝ≥0} (htT : t ≤ T) {s : ℝ≥0} (hs : s ≤ T) (hst : s ≠ t)
    (ω : Ω) : (sI S htT).eval s ω = startAt t (fun _ _ => (1 : ℝ)) s ω := by
  show ∑ i : Fin 2, (if (![0, t, T] : Fin 3 → ℝ≥0) i.castSucc < s ∧
      s ≤ (![0, t, T] : Fin 3 → ℝ≥0) i.succ then
      (![fun _ => 0, fun _ => 1] : Fin 2 → Ω → ℝ) i ω else 0) = _
  simp only [Fin.sum_univ_two, startAt]
  simp only [Fin.isValue, Matrix.cons_val_zero, Fin.succ_zero_eq_one,
    Matrix.cons_val_one, Fin.castSucc_one, Fin.succ_one_eq_two,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.castSucc_zero]
  by_cases h : t ≤ s
  · have hlt : t < s := lt_of_le_of_ne h (Ne.symm hst)
    simp [h, hlt, hs, not_le.2 hlt]
  · simp [h, (not_le.1 h).le]

lemma one_prog (S : Setting Ω) (t : ℝ≥0) :
    IsStronglyProgressive (S.filt t) (startAt t (fun _ _ => (1 : ℝ))) := by
  intro i
  have hm : Measurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
      (fun q : Iic i × Ω => startAt t (fun _ _ => (1 : ℝ)) q.1 q.2) := by
    have : (fun q : Iic i × Ω => startAt t (fun _ _ => (1 : ℝ)) q.1 q.2) =
        fun q => (Ici t).indicator (fun _ => (1 : ℝ)) ((q.1 : ℝ≥0)) := by
      funext q; simp only [startAt, indicator, mem_Ici]
    rw [this]
    exact (measurable_const.indicator measurableSet_Ici).comp
      (measurable_subtype_coe.comp (@measurable_fst (Iic i) Ω Subtype.instMeasurableSpace (S.filt t i)))
  exact hm.stronglyMeasurable

/-- **The base contract has Itô integral `B^t`.** `J = B^t` (the shifted Brownian motion) is a
continuous version of `∫ 1_{[t,T]} dB` in `𝔽^t`. -/
theorem base_stochInt (S : Setting Ω) {t : ℝ≥0} (htT : t ≤ M.T) :
    M.IsStochInt S t (fun _ _ => (1 : ℝ)) (S.shiftB t) := by
  have := S.isProb
  refine ⟨⟨⟨one_prog S t, ?_⟩, Filtration.stronglyAdapted_natural _, fun _ => sI S htT, ?_, ?_⟩, ?_⟩
  · have hb : ∀ (s : ℝ) (ω : Ω), ‖startAt t (fun _ _ => (1 : ℝ)) s.toNNReal ω‖ₑ ^ 2 ≤ 1 := by
      intro s ω; unfold startAt; split_ifs <;> simp
    calc ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) M.T, ‖startAt t (fun _ _ => (1 : ℝ)) s.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) M.T, 1 ∂volume ∂S.P :=
          lintegral_mono fun ω => lintegral_mono fun s => hb s ω
      _ < ⊤ := by
          simp only [lintegral_const, measure_univ, mul_one, Measure.restrict_apply MeasurableSet.univ,
            univ_inter, one_mul]
          exact measure_Icc_lt_top
  · have h0 : ∀ ω, ∫⁻ s in Icc (0 : ℝ) M.T,
        ‖(sI S htT).eval s.toNNReal ω - startAt t (fun _ _ => (1 : ℝ)) s.toNNReal ω‖ₑ ^ 2 = 0 := by
      intro ω
      have h1 : ∀ᵐ r ∂(volume : Measure ℝ), r ∉ ({(t : ℝ)} : Set ℝ) :=
        measure_eq_zero_iff_ae_notMem.1 (measure_singleton _)
      rw [← lintegral_zero (μ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) M.T))]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_Icc] with r hr hr0
      have hne : r.toNNReal ≠ t := by
        intro h; apply hr; rw [mem_singleton_iff, ← h, Real.coe_toNNReal _ hr0.1]
      have hle : r.toNNReal ≤ M.T := by
        rw [Real.toNNReal_le_iff_le_coe]; exact hr0.2
      rw [sI_eval S htT hle hne, sub_self, enorm_zero]
      simp
    simp_rw [h0, lintegral_zero]
    exact tendsto_const_nhds
  · intro u hu
    simp_rw [sI_integral S htT hu, sub_self, enorm_zero]
    simp
  · filter_upwards [S.brownian.cont] with ω hω
    exact ((hω.comp (continuous_id.max continuous_const)).sub continuous_const).continuousOn

theorem base_AP (S : Setting Ω) (t : ℝ≥0) : M.IsAP S t (fun _ _ => M.C₀) :=
  ⟨fun _ => stronglyMeasurable_const, |M.C₀|, fun _ _ _ _ => ⟨neg_abs_le _, le_rfl⟩⟩

theorem base_AA (S : Setting Ω) (t : ℝ≥0) : M.IsAA S t (fun _ _ => (1 : ℝ)) := by
  refine ⟨fun _ => stronglyMeasurable_const, M.T, fun s hts hsT A hA => ?_⟩
  have h1 : ∀ ω, ∫⁻ r in Icc (s : ℝ) M.T, ‖(fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ)) r.toNNReal ω‖ₑ ^ 2 =
      ENNReal.ofReal ((M.T : ℝ) - s) := by
    intro ω
    rw [lintegral_congr (g := fun _ => 1) (fun r => by simp), setLIntegral_const, one_mul,
      Real.volume_Icc]
  rw [lintegral_congr h1, setLIntegral_const]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith [NNReal.coe_nonneg s])) _

lemma base_drift_int (hM : M.A22) (t : ℝ≥0) (ω : Ω) :
    IntegrableOn (M.drift θ (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) ω) (Icc (t : ℝ) M.T) := by
  have h1 := L34.intOn_fC₀ M θ hM (a := t) (b := M.T) (NNReal.coe_nonneg t) le_rfl
  have h2 := (Q47b.Ih_intOn M θ hM 1 (a := t) (b := M.T) (NNReal.coe_nonneg t) le_rfl).add
    (Q47b.Htil_intOn M θ hM 1 (a := t) (b := M.T) (NNReal.coe_nonneg t) le_rfl)
  refine (h1.add h2).congr_fun (fun r _ => ?_) measurableSet_Icc
  simp only [Model.drift, Model.H, Model.Htil, Pi.add_apply]
  ring

/-- **The base contract `(C₀, 1)` of (4.13) is pre-admissible** with `J = B^t`. -/
theorem base_pre (hM : M.A22) (S : Setting Ω) {t : ℝ≥0} (htT : t ≤ M.T) :
    M.IsAP S t (fun _ _ => M.C₀) ∧ M.IsAA S t (fun _ _ => (1 : ℝ)) ∧
      M.IsStochInt S t (fun _ _ => (1 : ℝ)) (S.shiftB t) ∧
      ∀ᵐ ω ∂S.P, IntegrableOn (M.drift θ (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) ω)
        (Icc (t : ℝ) M.T) :=
  ⟨base_AP M S t, base_AA M S t, base_stochInt M S htT,
    Eventually.of_forall fun ω => base_drift_int M θ hM t ω⟩

/-- A progressive version of `𝒳_τ` for a pre-admissible base. -/
theorem xi_pre (hM : M.A22) (S : Setting Ω) {t : ℝ≥0} {x : ℝ}
    {η Z J : ℝ≥0 → Ω → ℝ} (hA : M.IsAP S t η ∧ M.IsAA S t Z ∧ M.IsStochInt S t Z J ∧
      ∀ᵐ ω ∂S.P, IntegrableOn (M.drift θ η Z ω) (Icc (t : ℝ) M.T)) {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s}) (hτt : ∀ ω, t ≤ τ ω)
    (hτT : ∀ ω, τ ω ≤ M.T) :
    ∃ ξ : Ω → ℝ,
      (∀ i, StronglyMeasurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
        (fun q : Iic i × Ω => if τ q.2 < (q.1 : ℝ≥0) then ξ q.2 else 0)) ∧
      ∀ᵐ ω ∂S.P, ξ ω = M.fwd θ t x η Z J (τ ω) ω := by
  obtain ⟨⟨hpη, -⟩, ⟨hpZ, -⟩, ⟨hJI, hJc⟩, -⟩ := hA
  have hJa : StronglyAdapted (S.filt t) J := hJI.2.1
  refine ⟨xiV M θ t x η Z J τ, fun i => ?_, ?_⟩
  swap
  · filter_upwards [hJc] with ω hc
    exact xiV_eq M θ (hτt ω) (hτT ω) hc
  by_cases hti : i < t
  · -- before `t` the indicator vanishes
    have h0 : (fun q : Iic i × Ω => if τ q.2 < (q.1 : ℝ≥0) then xiV M θ t x η Z J τ q.2 else 0) =
        fun _ => 0 := by
      funext q
      rw [if_neg]
      exact not_lt.2 ((q.1.2 : (q.1 : ℝ≥0) ≤ i).trans (hti.le.trans (hτt q.2)))
    rw [h0]; exact stronglyMeasurable_const
  have hti' : t ≤ i := not_lt.1 hti
  -- the dyadic terms
  set G : ℕ → ℕ → Iic i × Ω → ℝ := fun k j q =>
    if min M.T ((j : ℝ≥0) / 2 ^ k) < (q.1 : ℝ≥0) then J (min M.T ((j : ℝ≥0) / 2 ^ k)) q.2
    else J t q.2 with hG
  have hJt : StronglyMeasurable[S.filt t i] (J t) := (hJa t).mono ((S.filt t).mono hti')
  have hm0 := min_meas_o hτ i
  have hGm : ∀ k j, Measurable[Subtype.instMeasurableSpace.prod (S.filt t i)] (G k j) := by
    intro k j
    by_cases hv : min M.T ((j : ℝ≥0) / 2 ^ k) < i
    · have hJv : StronglyMeasurable[S.filt t i] (J (min M.T ((j : ℝ≥0) / 2 ^ k))) :=
        (hJa _).mono ((S.filt t).mono hv.le)
      let _ : MeasurableSpace Ω := S.filt t i
      have h1 : Measurable (J (min M.T ((j : ℝ≥0) / 2 ^ k))) := hJv.measurable
      have h2 : Measurable (J t) := hJt.measurable
      exact Measurable.ite (measurableSet_lt measurable_const
        (measurable_subtype_coe.comp measurable_fst)) (h1.comp measurable_snd)
        (h2.comp measurable_snd)
    · have : G k j = fun q => J t q.2 := by
        funext q
        simp only [hG]
        rw [if_neg]
        exact not_lt.2 ((q.1.2 : (q.1 : ℝ≥0) ≤ i).trans (not_lt.1 hv))
      rw [this]
      let _ : MeasurableSpace Ω := S.filt t i
      have h2 : Measurable (J t) := hJt.measurable
      exact h2.comp measurable_snd
  have hdc := dc_meas M θ hM hpη hpZ i
  clear_value G
  let _ : MeasurableSpace Ω := S.filt t i
  have hm : Measurable (fun ω => min (τ ω) i) := hm0
  have hJt' : Measurable (J t) := hJt.measurable
  -- the selected dyadic term
  have hsel : ∀ k, Measurable (fun q : Iic i × Ω =>
      G k (⌈(2:ℝ≥0) ^ k * min (τ q.2) i⌉₊) q) := by
    intro k
    have hF : Measurable (fun p : (Iic i × Ω) × ℕ => G k p.2 p.1) :=
      measurable_from_prod_countable_left (fun j => hGm k j)
    have hj : Measurable (fun q : Iic i × Ω => ⌈(2:ℝ≥0) ^ k * min (τ q.2) i⌉₊) :=
      ((hm.comp measurable_snd).const_mul _).nat_ceil
    exact hF.comp (measurable_id.prodMk hj)
  have hlim : StronglyMeasurable (fun q : Iic i × Ω => limUnder atTop
      (fun k => G k (⌈(2:ℝ≥0) ^ k * min (τ q.2) i⌉₊) q)) :=
    StronglyMeasurable.limUnder fun k => (hsel k).stronglyMeasurable
  -- the drift integral
  set m : Iic i × Ω → ℝ := fun q => ((min (min (τ q.2) i) (q.1 : ℝ≥0) : ℝ≥0) : ℝ) with hm_def
  have hmm : Measurable m :=
    NNReal.continuous_coe.measurable.comp ((hm.comp measurable_snd).min
      (measurable_subtype_coe.comp measurable_fst))
  clear_value m
  have hdc' : Measurable (fun p : ℝ × Ω =>
      M.f θ (Q61h.clampT M p.1) (η (min p.1.toNNReal i) p.2) +
      (Z (min p.1.toNNReal i) p.2 * M.Ih θ (Q61h.clampT M p.1) (Z (min p.1.toNNReal i) p.2)
        - M.h θ (Q61h.clampT M p.1)
            (M.Ih θ (Q61h.clampT M p.1) (Z (min p.1.toNNReal i) p.2)))) := hdc
  have hF : StronglyMeasurable (fun p : (Iic i × Ω) × ℝ =>
      if (t : ℝ) ≤ p.2 ∧ p.2 ≤ m p.1 then
        M.f θ (Q61h.clampT M p.2) (η (min p.2.toNNReal i) p.1.2) +
        (Z (min p.2.toNNReal i) p.1.2 * M.Ih θ (Q61h.clampT M p.2) (Z (min p.2.toNNReal i) p.1.2)
          - M.h θ (Q61h.clampT M p.2)
              (M.Ih θ (Q61h.clampT M p.2) (Z (min p.2.toNNReal i) p.1.2)))
      else 0) := by
    refine Measurable.stronglyMeasurable (Measurable.ite ?_ ?_ measurable_const)
    · exact (measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (hmm.comp measurable_fst))
    · exact hdc'.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hD := hF.integral_prod_right' (ν := (volume : Measure ℝ))
  -- assemble
  have hset : MeasurableSet {q : Iic i × Ω | min (τ q.2) i < (q.1 : ℝ≥0)} :=
    measurableSet_lt (hm.comp measurable_snd) (measurable_subtype_coe.comp measurable_fst)
  have key : StronglyMeasurable (fun q : Iic i × Ω => if min (τ q.2) i < (q.1 : ℝ≥0) then
      x - (∫ r, (if (t : ℝ) ≤ r ∧ r ≤ m q then
        M.f θ (Q61h.clampT M r) (η (min r.toNNReal i) q.2) +
        (Z (min r.toNNReal i) q.2 * M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal i) q.2)
          - M.h θ (Q61h.clampT M r)
              (M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal i) q.2)))
      else 0)) + (limUnder atTop (fun k => G k (⌈(2:ℝ≥0) ^ k * min (τ q.2) i⌉₊) q) - J t q.2)
      else 0) :=
    StronglyMeasurable.ite hset ((stronglyMeasurable_const.sub hD).add
      (hlim.sub (hJt'.comp measurable_snd).stronglyMeasurable)) stronglyMeasurable_const
  have heq : (fun q : Iic i × Ω => if min (τ q.2) i < (q.1 : ℝ≥0) then
      x - (∫ r, (if (t : ℝ) ≤ r ∧ r ≤ m q then
        M.f θ (Q61h.clampT M r) (η (min r.toNNReal i) q.2) +
        (Z (min r.toNNReal i) q.2 * M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal i) q.2)
          - M.h θ (Q61h.clampT M r)
              (M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal i) q.2)))
      else 0)) + (limUnder atTop (fun k => G k (⌈(2:ℝ≥0) ^ k * min (τ q.2) i⌉₊) q) - J t q.2)
      else 0) =
      (fun q : Iic i × Ω => if τ q.2 < (q.1 : ℝ≥0) then xiV M θ t x η Z J τ q.2 else 0) := by
    funext q
    have hqi : (q.1 : ℝ≥0) ≤ i := q.1.2
    by_cases h : τ q.2 < (q.1 : ℝ≥0)
    · have hmin : min (τ q.2) i = τ q.2 := min_eq_left (h.le.trans hqi)
      have hmq : m q = (τ q.2 : ℝ) := by
        simp only [hm_def, hmin, min_eq_left h.le]
      rw [if_pos (by rwa [hmin]), if_pos h]
      unfold xiV
      congr 2
      · -- the drift integrals agree
        have : (fun r : ℝ => if (t : ℝ) ≤ r ∧ r ≤ m q then
            M.f θ (Q61h.clampT M r) (η (min r.toNNReal i) q.2) +
            (Z (min r.toNNReal i) q.2 * M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal i) q.2)
              - M.h θ (Q61h.clampT M r)
                  (M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal i) q.2)))
            else 0) = (Icc (t : ℝ) (τ q.2)).indicator (M.drift θ η Z q.2) := by
          funext r
          simp only [indicator, mem_Icc, hmq]
          split_ifs with hr
          · have hr0 : r ∈ Icc (0:ℝ) M.T :=
              ⟨(NNReal.coe_nonneg t).trans hr.1, hr.2.trans (by exact_mod_cast hτT q.2)⟩
            have hri : r ≤ (i : ℝ) := hr.2.trans (by exact_mod_cast (h.le.trans hqi))
            simp only [Model.drift, Model.H, Conv.min_toNNReal hri, Q61h.clampT_eq M hr0]
          · rfl
        rw [this, integral_indicator measurableSet_Icc]
      · -- the dyadic limits agree
        rw [hmin]
        have hd := StopI.dy_tendsto (hτT q.2)
        have hev : (fun k => G k (⌈(2:ℝ≥0) ^ k * τ q.2⌉₊) q) =ᶠ[atTop]
            (fun k => J (StopI.dy k M.T (τ q.2)) q.2) := by
          filter_upwards [hd.eventually (gt_mem_nhds h)] with k hk
          simp only [hG]
          unfold StopI.dy at hk
          rw [if_pos hk]
          rfl
        unfold limUnder
        rw [Filter.map_congr hev]
    · have hn : ¬ min (τ q.2) i < (q.1 : ℝ≥0) := by
        intro h'
        rcases min_lt_iff.1 h' with h1 | h1
        · exact h h1
        · exact absurd hqi (not_le.2 h1)
      rw [if_neg hn, if_neg h]
  rw [heq] at key
  exact key

/-- **Remark 3.5 with a pre-admissible base.** As `rem35_core_o`, but the base `(η, Z)` need only be
pre-admissible: `η ∈ 𝒜^P_t`, `Z ∈ 𝒜^A_t`, `J` a continuous version of `∫ Z dB`, and the drift integrable;
no terminal condition `𝒳_T = 0` is required, since after `τ` the contract (3.6) delivers it. -/
theorem rem35_pre (hM : M.A22) (S : Setting Ω) {t : ℝ≥0} (htT : t < M.T) {x : ℝ}
    {η Z J : ℝ≥0 → Ω → ℝ} (hA : M.IsAP S t η ∧ M.IsAA S t Z ∧ M.IsStochInt S t Z J ∧
      ∀ᵐ ω ∂S.P, IntegrableOn (M.drift θ η Z ω) (Icc (t : ℝ) M.T)) {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s}) (hτt : ∀ ω, t ≤ τ ω)
    (hτT : ∀ ω, τ ω ≤ M.T) {ξ : Ω → ℝ}
    (hξ : ∀ i, StronglyMeasurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
      (fun q : Iic i × Ω => if τ q.2 < (q.1 : ℝ≥0) then ξ q.2 else 0))
    (n : ℕ) (hn : 0 < n)
    (hε : ∀ᵐ ω ∂S.P, M.fwd θ t x η Z J (τ ω) ω = ξ ω ∧ ξ ω ≤ M.Lbar θ (τ ω) ∧
      (τ ω : ℝ) + (M.Lbar θ (τ ω) - ξ ω) / n ≤ M.T) :
    ∃ J', M.InAWith S θ t x
        (fun s ω => if s ≤ τ ω then η s ω else
          if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
        (fun s ω => if s ≤ τ ω then Z s ω else 0) J' ∧
      ∀ᵐ ω ∂S.P, ∀ s, J' s ω = J (min (τ ω) (min (max s t) M.T)) ω - J t ω := by
  obtain ⟨⟨hpη, K, hK⟩, ⟨hpZ, KZ, hKZ⟩, ⟨hJI, hJc⟩, hae⟩ := hA
  obtain ⟨J', hJ', hJ'eq⟩ := stop_version_o S htT hJI hJc hτ hτt hτT
  have hC0 := hM.C₀_pos
  have hst_eq : startAt t (fun s ω => if s ≤ τ ω then Z s ω else 0) =
      fun s ω => if s ≤ τ ω then startAt t Z s ω else 0 := by
    funext s ω; simp only [startAt]; split_ifs <;> rfl
  have hSI : IsItoIntegral (S.filt t) S.P M.T S.B
      (startAt t (fun s ω => if s ≤ τ ω then Z s ω else 0)) J' := by
    refine StopJ.ito_congr hJ' ?_ fun ω => ?_
    · rw [hst_eq]; exact le_prog_o hJI.1.1 (fun _ => stronglyMeasurable_const) hτ
    · have h1 : ∀ᵐ r ∂(volume : Measure ℝ), r ∉ ({(t : ℝ)} : Set ℝ) :=
        measure_eq_zero_iff_ae_notMem.1 (measure_singleton _)
      filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_Icc] with r hr hr0
      have hne : r.toNNReal ≠ t := by
        intro h; apply hr; rw [mem_singleton_iff, ← h, Real.coe_toNNReal _ hr0.1]
      simp only [startAt]
      exact StopJ.pt (Z r.toNNReal ω) hne
  -- progressive measurability of the concatenated payment
  have hprog : IsStronglyProgressive (S.filt t) (fun s ω => if s ≤ τ ω then η s ω else
      if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀) := by
    intro i
    have hm0 := min_meas_o hτ i
    have hξi := hξ i
    have hηi := hpη i
    have hEm := E_meas M θ hM n
    let _ : MeasurableSpace Ω := S.filt t i
    have hS : MeasurableSet {q : Iic i × Ω | (q.1 : ℝ≥0) ≤ τ q.2} := by
      have : {q : Iic i × Ω | (q.1 : ℝ≥0) ≤ τ q.2} =
          {q : Iic i × Ω | (q.1 : ℝ≥0) ≤ min (τ q.2) i} := by
        ext q; simp only [mem_setOf_eq, le_min_iff]
        exact ⟨fun h => ⟨h, q.1.2⟩, fun h => h.1⟩
      rw [this]
      have hm : Measurable (fun ω => min (τ ω) i) := hm0
      exact measurableSet_le (measurable_subtype_coe.comp measurable_fst) (hm.comp measurable_snd)
    have hm : Measurable (fun ω => min (τ ω) i) := hm0
    have hξm : Measurable (fun q : Iic i × Ω => if τ q.2 < (q.1 : ℝ≥0) then ξ q.2 else 0) :=
      hξi.measurable
    have hE : StronglyMeasurable (fun q : Iic i × Ω =>
        E M θ n (min (τ q.2) i, (if τ q.2 < (q.1 : ℝ≥0) then ξ q.2 else 0), (q.1 : ℝ≥0))) :=
      (hEm.comp ((hm.comp measurable_snd).prodMk
        (hξm.prodMk (measurable_subtype_coe.comp measurable_fst)))).stronglyMeasurable
    have key : StronglyMeasurable (fun q : Iic i × Ω => if (q.1 : ℝ≥0) ≤ τ q.2 then η q.1 q.2
        else E M θ n (min (τ q.2) i, (if τ q.2 < (q.1 : ℝ≥0) then ξ q.2 else 0), (q.1 : ℝ≥0))) :=
      StronglyMeasurable.ite hS hηi hE
    have heq : (fun q : Iic i × Ω => if (q.1 : ℝ≥0) ≤ τ q.2 then η q.1 q.2
        else E M θ n (min (τ q.2) i, (if τ q.2 < (q.1 : ℝ≥0) then ξ q.2 else 0), (q.1 : ℝ≥0))) =
        (fun q : Iic i × Ω => if (q.1 : ℝ≥0) ≤ τ q.2 then η q.1 q.2 else
          if ((q.1 : ℝ≥0) : ℝ) ≤ M.T then M.eta36 θ (τ q.2) (ξ q.2) n (q.1 : ℝ≥0) else M.C₀) := by
      funext q
      by_cases h : (q.1 : ℝ≥0) ≤ τ q.2
      · simp only [if_pos h]
      · have hlt : τ q.2 < (q.1 : ℝ≥0) := not_le.1 h
        have hmin : min (τ q.2) i = τ q.2 := min_eq_left (hlt.le.trans q.1.2)
        simp only [if_neg h, hmin, if_pos hlt]
        by_cases hT : ((q.1 : ℝ≥0) : ℝ) ≤ M.T
        · rw [if_pos hT, E_eq M θ n (ξ q.2) hlt.le hT]
        · rw [if_neg hT]; unfold E; rw [if_neg hT]
    rw [heq] at key
    exact key
  refine ⟨J', ⟨⟨hprog, max K (Real.sqrt (2 * M.Λ₀ * n)), fun s hts hsT ω => ?_⟩,
      ⟨le_prog_o hpZ (fun _ => stronglyMeasurable_const) hτ, KZ,
      fun s hts hsT A hA => ?_⟩, ⟨hSI, ?_⟩, ?_⟩, hJ'eq⟩
  · -- bounds on the payment
    dsimp only
    have hsT' : (s : ℝ) ≤ M.T := by exact_mod_cast hsT
    by_cases h : s ≤ τ ω
    · rw [if_pos h]
      obtain ⟨h1, h2⟩ := hK s hts hsT ω
      exact ⟨le_trans (neg_le_neg (le_max_left _ _)) h1, h2⟩
    · rw [if_neg h, if_pos hsT']
      obtain ⟨h1, h2⟩ := eta36_bounds M θ hM n (τ ω) (ξ ω) ⟨NNReal.coe_nonneg s, hsT'⟩
      exact ⟨le_trans (neg_le_neg (le_max_right _ _)) h1, h2⟩
  · -- energy bound
    refine le_trans (lintegral_mono fun ω => lintegral_mono fun r => ?_) (hKZ s hts hsT A hA)
    dsimp only
    split_ifs
    · exact le_rfl
    · simp
  · -- continuity
    filter_upwards [hJ'eq, hJc] with ω h1 h2
    have hmap : MapsTo (fun s : ℝ≥0 => min (τ ω) (min (max s t) M.T)) (Icc t M.T) (Icc t M.T) :=
      fun s _ => ⟨le_min (hτt ω) (le_min (le_max_right _ _) htT.le),
        (min_le_right _ _).trans (min_le_right _ _)⟩
    have hc : Continuous (fun s : ℝ≥0 => min (τ ω) (min (max s t) M.T)) :=
      continuous_const.min ((continuous_id.max continuous_const).min continuous_const)
    exact ((h2.comp hc.continuousOn hmap).sub continuousOn_const).congr fun s _ => h1 s
  · -- integrability of the drift and the terminal condition
    filter_upwards [hae, hε, hJ'eq] with ω hint ⟨hX, hξL, hfit⟩ hj
    set a : ℝ := (τ ω : ℝ) with ha_def
    have ht' : (t : ℝ) ≤ a := by exact_mod_cast hτt ω
    have ha' : a ≤ M.T := by exact_mod_cast hτT ω
    have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
    have hfit' : (τ ω : ℝ) + L34.eps M θ (τ ω) (ξ ω) n ≤ M.T := hfit
    set dc := M.drift θ (fun s ω => if s ≤ τ ω then η s ω else
          if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
      (fun s ω => if s ≤ τ ω then Z s ω else 0) ω with hdc
    have e1 : ∀ r ∈ Icc (t : ℝ) a, dc r = M.drift θ η Z ω r := by
      intro r hr
      have hle : r.toNNReal ≤ τ ω := (Real.toNNReal_le_iff_le_coe).2 hr.2
      simp only [hdc, Model.drift, if_pos hle]
    have e2 : ∀ r ∈ Ioc a M.T, dc r = M.f θ r (M.eta36 θ (τ ω) (ξ ω) n r) := by
      intro r hr
      have hr0 : 0 ≤ r := (NNReal.coe_nonneg _).trans hr.1.le
      have hgt : ¬ r.toNNReal ≤ τ ω := by
        rw [Real.toNNReal_le_iff_le_coe]; exact not_le.2 hr.1
      simp only [hdc, Model.drift, if_neg hgt, Real.coe_toNNReal _ hr0, if_pos hr.2]
      rw [L34.H_zero M hM θ ⟨hr0, hr.2⟩, add_zero]
    have hi1 : IntegrableOn dc (Icc (t : ℝ) a) :=
      (hint.mono_set (Icc_subset_Icc_right ha')).congr_fun (fun r hr => (e1 r hr).symm)
        measurableSet_Icc
    have hiE : IntegrableOn (fun r => M.f θ r (M.eta36 θ (τ ω) (ξ ω) n r)) (Icc a M.T) :=
      L34.intOn_feta M θ (τ ω) (ξ ω) n hM hfit' le_rfl le_rfl
    have hi2 : IntegrableOn dc (Ioc a M.T) :=
      (hiE.mono_set Ioc_subset_Icc_self).congr_fun (fun r hr => (e2 r hr).symm) measurableSet_Ioc
    have hdisj : Disjoint (Icc (t : ℝ) a) (Ioc a M.T) :=
      (Set.Iic_disjoint_Ioi le_rfl).mono Icc_subset_Iic_self Ioc_subset_Ioi_self
    refine ⟨?_, ?_⟩
    · rw [← Icc_union_Ioc_eq_Icc ht' ha']; exact hi1.union hi2
    · have hsplit : ∫ r in Icc (t : ℝ) M.T, dc r =
          (∫ r in Icc (t : ℝ) a, M.drift θ η Z ω r) +
            ∫ r in Ioc a M.T, M.f θ r (M.eta36 θ (τ ω) (ξ ω) n r) := by
        rw [← Icc_union_Ioc_eq_Icc ht' ha', setIntegral_union hdisj measurableSet_Ioc hi1 hi2,
          setIntegral_congr_fun measurableSet_Icc e1, setIntegral_congr_fun measurableSet_Ioc e2]
      have hE2 : ∫ r in Ioc a M.T, M.f θ r (M.eta36 θ (τ ω) (ξ ω) n r) = ξ ω := by
        have hτT' : ((τ ω : ℝ≥0) : ℝ) ≤ M.T := by exact_mod_cast hτT ω
        rw [← integral_Icc_eq_integral_Ioc, ha_def,
          L34.int_f_eta M θ (τ ω) (ξ ω) n hM hξL hfit' hτT' le_rfl, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hτT', min_eq_right hfit']
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        unfold L34.eps
        unfold Model.Lbar
        field_simp
        ring
      have hjT := hj M.T
      have hjt := hj t
      rw [max_eq_left htT.le, min_self, min_eq_left (hτT ω)] at hjT
      rw [max_self, min_eq_left htT.le, min_eq_right (hτt ω), sub_self] at hjt
      unfold Model.fwd at hX ⊢
      rw [← hdc, hsplit, hE2, hjT, hjt]
      linarith

/-- **Lemma 4.7, admissibility of the concatenated contract (4.13).** Let `t < T`, `x ∈ ℝ` and `τ ∈ [t, T]`
an `𝔽^t`-optional time. Run the base contract `(C₀, 1)` (with `∫ 1 dB = B^t`) up to `τ`. There is a
version `ξ` of the agent's value `𝒳^{θ;t,x,C₀,1}_τ` such that for every `n > 0` with, almost surely,
`ξ ≤ L̄^θ_τ` and `τ + (L̄^θ_τ − ξ)/n ≤ T`, switching at `τ` to the deterministic contract (3.6)
started from `(τ, ξ)` gives an admissible contract in `𝒜^θ_{t,x}`. -/
theorem concat_413 (hM : M.A22) (S : Setting Ω) {t : ℝ≥0} (htT : t < M.T) (x : ℝ)
    {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s}) (hτt : ∀ ω, t ≤ τ ω)
    (hτT : ∀ ω, τ ω ≤ M.T) :
    ∃ ξ : Ω → ℝ, (∀ᵐ ω ∂S.P,
        ξ ω = M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) (S.shiftB t) (τ ω) ω) ∧
      ∀ n : ℕ, 0 < n → (∀ᵐ ω ∂S.P, ξ ω ≤ M.Lbar θ (τ ω) ∧
          (τ ω : ℝ) + (M.Lbar θ (τ ω) - ξ ω) / n ≤ M.T) →
        M.InA S θ t x
          (fun s ω => if s ≤ τ ω then M.C₀ else
            if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
          (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) := by
  have hb := base_pre M θ hM S htT.le
  obtain ⟨ξ, hξm, hξe⟩ := xi_pre M θ hM S (x := x) hb hτ hτt hτT
  refine ⟨ξ, hξe, fun n hn hfit => ?_⟩
  obtain ⟨J', hJ', -⟩ := rem35_pre M θ hM S htT (x := x) hb hτ hτt hτT hξm n hn (by
    filter_upwards [hξe, hfit] with ω h1 h2
    exact ⟨h1.symm, h2⟩)
  exact ⟨J', hJ'⟩

end StopP
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace StopQ

open StopO StopP

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma gap_adapted_pre (hM : M.A22) (S : Setting Ω) {t : ℝ≥0} (htT : t ≤ M.T) {x : ℝ}
    {η Z J : ℝ≥0 → Ω → ℝ} (hA : M.IsAP S t η ∧ M.IsAA S t Z ∧ M.IsStochInt S t Z J ∧
      ∀ᵐ ω ∂S.P, IntegrableOn (M.drift θ η Z ω) (Icc (t : ℝ) M.T)) :
    StronglyAdapted (S.filt t) (fun s ω => M.fwd θ t x η Z J (clampS t M.T s) ω -
      M.Lund θ (clampS t M.T s)) := by
  obtain ⟨⟨hpη, -⟩, ⟨hpZ, -⟩, ⟨hJI, -⟩, -⟩ := hA
  have hJa : StronglyAdapted (S.filt t) J := hJI.2.1
  intro s
  by_cases hts : t ≤ s
  · have hus : max t (min s M.T) ≤ s := max_le hts (min_le_left _ _)
    have huT : max t (min s M.T) ≤ M.T := max_le htT (min_le_right _ _)
    have hD := (drift_int_meas_F M θ hM hpη hpZ t _ huT).mono ((S.filt t).mono hus)
    have hJu := (hJa (clampS t M.T s)).mono ((S.filt t).mono hus)
    have hJt := (hJa t).mono ((S.filt t).mono hts)
    unfold Model.fwd
    exact ((stronglyMeasurable_const.sub hD).add (hJu.sub hJt)).sub stronglyMeasurable_const
  · have hst : clampS t M.T s = t := max_eq_left ((min_le_left _ _).trans (not_le.1 hts).le)
    have h0 : (fun s ω => M.fwd θ t x η Z J (clampS t M.T s) ω - M.Lund θ (clampS t M.T s)) s =
        fun _ => x - M.Lund θ t := by
      funext ω
      show M.fwd θ t x η Z J (clampS t M.T s) ω - M.Lund θ (clampS t M.T s) = _
      rw [hst]
      unfold Model.fwd
      rw [Icc_self, setIntegral_measure_zero _ (Real.volume_singleton)]
      ring
    rw [h0]; exact stronglyMeasurable_const

lemma gap_cont_pre (h31 : M.A31) (S : Setting Ω) (t : ℝ≥0) (x : ℝ)
    (η Z J : ℝ≥0 → Ω → ℝ) (hA : M.IsAP S t η ∧ M.IsAA S t Z ∧ M.IsStochInt S t Z J ∧
      ∀ᵐ ω ∂S.P, IntegrableOn (M.drift θ η Z ω) (Icc (t : ℝ) M.T)) (htT : t ≤ M.T) :
    ∀ᵐ ω ∂S.P, ContinuousOn (fun s => M.fwd θ t x η Z J s ω - M.Lund θ s) (Icc t M.T) := by
  obtain ⟨_, _, ⟨_, hJc⟩, hdr⟩ := hA
  filter_upwards [hJc, hdr] with ω hJ hd
  have hint : IntegrableOn (M.drift θ η Z ω) (uIcc (t : ℝ) M.T) := by
    rw [uIcc_of_le (by exact_mod_cast htT)]; exact hd
  have hprim := intervalIntegral.continuousOn_primitive_interval hint
  rw [uIcc_of_le (by exact_mod_cast htT)] at hprim
  have hprim' : ContinuousOn (fun s : ℝ≥0 => ∫ r in (t : ℝ)..s, M.drift θ η Z ω r) (Icc t M.T) :=
    hprim.comp NNReal.continuous_coe.continuousOn fun s hs =>
      ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩
  have heq : EqOn (fun s : ℝ≥0 => ∫ r in (t : ℝ)..s, M.drift θ η Z ω r)
      (fun s : ℝ≥0 => ∫ r in Icc (t : ℝ) s, M.drift θ η Z ω r) (Icc t M.T) := by
    intro s hs
    simp only
    rw [intervalIntegral.integral_of_le (by exact_mod_cast hs.1), integral_Icc_eq_integral_Ioc]
  have hc2 := (hprim'.congr heq.symm)
  have : ContinuousOn (fun s : ℝ≥0 => (x - ∫ r in Icc (t : ℝ) s, M.drift θ η Z ω r) +
      (J s ω - J t ω) - M.Lund θ s) (Icc t M.T) :=
    ((continuousOn_const.sub hc2).add (hJ.sub continuousOn_const)).sub (HitM.Lund_cont M θ h31 t)
  exact this

/-- At the first entrance time into `(-∞, 0]` of a path that is continuous on `[t, T']` and starts
nonnegative, the path is still nonnegative. -/
lemma hit_nonneg {Y : ℝ≥0 → Ω → ℝ} {t T' : ℝ≥0} (htT : t ≤ T') {ω : Ω}
    (hc : ContinuousOn (fun s => Y s ω) (Icc t T')) (h0 : 0 ≤ Y t ω) :
    0 ≤ Y (hittingBtwn Y (Iic 0) t T' ω) ω := by
  set τ := hittingBtwn Y (Iic 0) t T' ω with hτ
  have hτt : t ≤ τ := le_hittingBtwn htT ω
  have hτT : τ ≤ T' := hittingBtwn_le ω
  rcases eq_or_lt_of_le hτt with h | h
  · rw [← h]; exact h0
  · have hcl : IsClosed (Icc t τ ∩ (fun s => Y s ω) ⁻¹' Ici 0) :=
      (hc.mono (Icc_subset_Icc_right hτT)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hsub : Ico t τ ⊆ Icc t τ ∩ (fun s => Y s ω) ⁻¹' Ici 0 := by
      intro s hs
      refine ⟨Ico_subset_Icc_self hs, ?_⟩
      have := notMem_of_lt_hittingBtwn hs.2 hs.1
      simp only [mem_Iic, not_le] at this
      exact le_of_lt this
    have hmem : τ ∈ closure (Ico t τ) := by
      rw [closure_Ico h.ne]; exact right_mem_Icc.2 hτt
    exact (hcl.closure_subset_iff.2 hsub hmem).2

lemma fwd_self (t : ℝ≥0) (x : ℝ) (η Z J : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    M.fwd θ t x η Z J t ω = x := by
  unfold Model.fwd
  rw [Icc_self, setIntegral_measure_zero _ (Real.volume_singleton)]
  ring

lemma two_gap_adapted (hM : M.A22) (S : Setting Ω) {t : ℝ≥0} (htT : t ≤ M.T) {x : ℝ}
    {η Z J : ℝ≥0 → Ω → ℝ} (hA : M.IsAP S t η ∧ M.IsAA S t Z ∧ M.IsStochInt S t Z J ∧
      ∀ᵐ ω ∂S.P, IntegrableOn (M.drift θ η Z ω) (Icc (t : ℝ) M.T)) :
    StronglyAdapted (S.filt t) (fun s ω => min
      (M.fwd θ t x η Z J (clampS t M.T s) ω - M.Lund θ (clampS t M.T s))
      (M.Lbar θ (clampS t M.T s) - M.fwd θ t x η Z J (clampS t M.T s) ω)) := by
  have hg := gap_adapted_pre M θ hM S htT (x := x) hA
  intro s
  have h1 : Measurable[S.filt t s]
      (fun ω => M.fwd θ t x η Z J (clampS t M.T s) ω - M.Lund θ (clampS t M.T s)) :=
    (hg s).measurable
  have h2 : Measurable[S.filt t s]
      (fun ω => M.Lbar θ (clampS t M.T s) - M.fwd θ t x η Z J (clampS t M.T s) ω) := by
    have : (fun ω => M.Lbar θ (clampS t M.T s) - M.fwd θ t x η Z J (clampS t M.T s) ω) =
        fun ω => (M.Lbar θ (clampS t M.T s) - M.Lund θ (clampS t M.T s)) -
          (M.fwd θ t x η Z J (clampS t M.T s) ω - M.Lund θ (clampS t M.T s)) := by
      funext ω; ring
    rw [this]; exact measurable_const.sub h1
  exact (h1.min h2).stronglyMeasurable

lemma Lbar_contOn' (hM : M.A22) (t : ℝ≥0) :
    ContinuousOn (fun s : ℝ≥0 => M.Lbar θ s) (Icc t M.T) :=
  (StopK.Lbar_contOn M θ hM).comp NNReal.continuous_coe.continuousOn fun s hs =>
    ⟨NNReal.coe_nonneg s, by exact_mod_cast hs.2⟩

lemma two_gap_cont (hM : M.A22) (h31 : M.A31) (S : Setting Ω) {t : ℝ≥0} (htT : t ≤ M.T) {x : ℝ}
    {η Z J : ℝ≥0 → Ω → ℝ} (hA : M.IsAP S t η ∧ M.IsAA S t Z ∧ M.IsStochInt S t Z J ∧
      ∀ᵐ ω ∂S.P, IntegrableOn (M.drift θ η Z ω) (Icc (t : ℝ) M.T)) :
    ∀ᵐ ω ∂S.P, ContinuousOn (fun s => min (M.fwd θ t x η Z J s ω - M.Lund θ s)
      (M.Lbar θ s - M.fwd θ t x η Z J s ω)) (Icc t M.T) := by
  filter_upwards [gap_cont_pre M θ h31 S t x η Z J hA htT] with ω hc
  have h2 : ContinuousOn (fun s : ℝ≥0 => M.Lbar θ s - M.fwd θ t x η Z J s ω) (Icc t M.T) :=
    by
      have h3 := ((Lbar_contOn' M θ hM t).sub (HitM.Lund_cont M θ h31 t)).sub hc
      refine h3.congr fun s _ => ?_
      simp only [Pi.sub_apply]; ring
  exact ContinuousOn.inf hc h2

/-- **Lemma 4.7: the stopping time `τ^δ` and admissibility of (4.13), corrected.** Let `δ > 0`,
`t + δ ≤ T` and `L̲^θ_t ≤ x ≤ L̄^θ_t`. Let `𝒳 = 𝒳^{θ;t,x,C₀,1}` and let `τ^δ` be the first time in
`[t, T − δ]` at which `𝒳` reaches `L̲^θ` or `L̄^θ` (`T − δ` if none). Then `τ^δ` has an
`𝔽^t`-optional version `τ`, `L̲^θ_τ ≤ 𝒳_τ ≤ L̄^θ_τ` a.s., and for all large `n` the contract (4.13)
(base `(C₀, 1)` up to `τ`, then (3.6) from `(τ, 𝒳_τ)`) is in `𝒜^θ_{t,x}`. -/
theorem tau_delta (hM : M.A22) (h31 : M.A31) (S : Setting Ω) {t δ : ℝ≥0} (hδ : 0 < δ)
    (htδ : t + δ ≤ M.T) {x : ℝ} (hx1 : M.Lund θ t ≤ x) (hx2 : x ≤ M.Lbar θ t) :
    ∃ τ : Ω → ℝ≥0, (∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s}) ∧
      (∀ ω, t ≤ τ ω ∧ τ ω ≤ M.T - δ) ∧
      (τ =ᵐ[S.P] hittingBtwn (fun s ω => min
          (M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) (S.shiftB t) s ω - M.Lund θ s)
          (M.Lbar θ s - M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) (S.shiftB t) s ω))
          (Iic 0) t (M.T - δ)) ∧
      ∃ ξ : Ω → ℝ, (∀ᵐ ω ∂S.P,
          ξ ω = M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) (S.shiftB t) (τ ω) ω ∧
          M.Lund θ (τ ω) ≤ ξ ω ∧ ξ ω ≤ M.Lbar θ (τ ω)) ∧
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          M.InA S θ t x
            (fun s ω => if s ≤ τ ω then M.C₀ else
              if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
            (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) := by
  have htT : t < M.T := lt_of_lt_of_le (lt_add_of_pos_right t hδ) htδ
  have hT' : t ≤ M.T - δ := le_tsub_of_add_le_right htδ
  have hT'T : M.T - δ ≤ M.T := tsub_le_self
  have hb := base_pre M θ hM S htT.le
  set X := M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) (S.shiftB t) with hX
  obtain ⟨τ, hτo, hτb, hτeq⟩ :=
    StopM.optional_hitting_version (two_gap_adapted M θ hM S htT.le (x := x) hb) hT'
  have hcont := two_gap_cont M θ hM h31 S htT.le (x := x) hb
  -- the clamped and unclamped two-sided gaps agree on `[t, T − δ]`
  have hagree : ∀ ω, ∀ s ∈ Icc t (M.T - δ),
      min (X (clampS t M.T s) ω - M.Lund θ (clampS t M.T s))
        (M.Lbar θ (clampS t M.T s) - X (clampS t M.T s) ω) =
      min (X s ω - M.Lund θ s) (M.Lbar θ s - X s ω) := by
    intro ω s hs
    rw [clampS, min_eq_left (hs.2.trans hT'T), max_eq_right hs.1]
  have hτh : ∀ᵐ ω ∂S.P, τ ω = hittingBtwn (fun s ω => min (X s ω - M.Lund θ s)
      (M.Lbar θ s - X s ω)) (Iic 0) t (M.T - δ) ω := by
    filter_upwards [hcont] with ω hc
    have hc' := (hc.mono (Icc_subset_Icc_right hT'T)).congr fun s hs => hagree ω s hs
    rw [hτeq ω hc']
    exact hit_congr (hagree ω)
  have hnn : ∀ᵐ ω ∂S.P, M.Lund θ (τ ω) ≤ X (τ ω) ω ∧ X (τ ω) ω ≤ M.Lbar θ (τ ω) := by
    filter_upwards [hcont, hτh] with ω hc hτω
    have h0 : 0 ≤ min (X t ω - M.Lund θ t) (M.Lbar θ t - X t ω) := by
      rw [hX, fwd_self]; exact le_min (by linarith) (by linarith)
    have := hit_nonneg (Y := fun s ω => min (X s ω - M.Lund θ s) (M.Lbar θ s - X s ω)) hT'
      (hc.mono (Icc_subset_Icc_right hT'T)) h0
    rw [← hτω] at this
    exact ⟨by linarith [min_le_left (X (τ ω) ω - M.Lund θ (τ ω)) (M.Lbar θ (τ ω) - X (τ ω) ω)],
      by linarith [min_le_right (X (τ ω) ω - M.Lund θ (τ ω)) (M.Lbar θ (τ ω) - X (τ ω) ω)]⟩
  obtain ⟨ξ, hξe, hcon⟩ := concat_413 M θ hM S htT x hτo (fun ω => (hτb ω).1)
    (fun ω => (hτb ω).2.trans hT'T)
  refine ⟨τ, hτo, hτb, hτh, ξ, ?_, ?_⟩
  · filter_upwards [hξe, hnn] with ω h1 h2
    refine ⟨h1, ?_⟩
    rw [h1]; exact h2
  -- a bound on the width of the corridor
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := M.T)).exists_bound_of_continuousOn
    ((Lbar_contOn' M θ hM 0).sub (HitM.Lund_cont M θ h31 0))
  have hδr : (0 : ℝ) < δ := by exact_mod_cast hδ
  refine ⟨⌈C / δ⌉₊ + 1, fun n hn => hcon n (by omega) ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hCn : C ≤ n * δ := by
    have h1 : C / δ ≤ n := by
      have := Nat.le_ceil (C / δ)
      have h2 : ((⌈C / δ⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (show ⌈C / δ⌉₊ ≤ n by omega)
      linarith
    rwa [div_le_iff₀ hδr] at h1
  filter_upwards [hξe, hnn] with ω h1 h2'
  have h2 : M.Lund θ (τ ω) ≤ ξ ω ∧ ξ ω ≤ M.Lbar θ (τ ω) := by rw [h1]; exact h2'
  refine ⟨h2.2, ?_⟩
  have hτT : (τ ω : ℝ) ≤ M.T - δ := by
    have := (hτb ω).2
    have h' : ((M.T - δ : ℝ≥0) : ℝ) = M.T - δ := NNReal.coe_sub (le_of_add_le_right htδ)
    rw [← h']; exact_mod_cast this
  have hw : M.Lbar θ (τ ω) - ξ ω ≤ C := by
    have := hC (τ ω) ⟨zero_le (a := τ ω), (hτb ω).2.trans hT'T⟩
    rw [Real.norm_eq_abs] at this
    have h3 := (abs_le.1 this).2
    simp only [Pi.sub_apply] at h3
    linarith [h2.1]
  have : (M.Lbar θ (τ ω) - ξ ω) / n ≤ δ := by
    rw [div_le_iff₀ hnpos]; linarith
  linarith

end StopQ
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace DynPrincipalAgent.HJB
namespace L34

section Stoch
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma prog_det (𝓕 : Filtration ℝ≥0 mΩ) (g : ℝ → ℝ) (hg : Measurable g) :
    IsStronglyProgressive 𝓕 (fun s (_ : Ω) => g s) := by
  intro i
  exact ((hg.comp (measurable_coe_nnreal_real.comp measurable_subtype_coe)).comp
    measurable_fst).stronglyMeasurable

/-- The zero simple integrand on `[0, T]`. -/
noncomputable def zeroSI (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) :
    SimpleIntegrand 𝓕 P T where
  r := 1
  t := ![0, T]
  mono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  start := by simp
  finish := by simp
  ξ := fun _ _ => 0
  meas := fun _ => stronglyMeasurable_const
  sq := fun _ => by simp

lemma zeroSI_eval (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    (zeroSI 𝓕 P T).eval s ω = 0 := by
  simp [SimpleIntegrand.eval, zeroSI]

lemma zeroSI_integral (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ)
    (u : ℝ≥0) (ω : Ω) : (zeroSI 𝓕 P T).integral W u ω = 0 := by
  simp [SimpleIntegrand.integral, zeroSI]

lemma isItoIntegral_zero (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (W : ℝ≥0 → Ω → ℝ) : IsItoIntegral 𝓕 P T W (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨⟨isStronglyProgressive_const 𝓕 (0:ℝ), by simp⟩, stronglyAdapted_const 𝓕 (0:ℝ),
    fun _ => zeroSI 𝓕 P T, ?_, ?_⟩
  · simp [zeroSI_eval]
  · intro u _
    simp [zeroSI_integral]

lemma startAt_zero (t : ℝ≥0) : startAt t (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) = fun _ _ => 0 := by
  funext s ω; simp [startAt]


/-- The continuous version of the Itô integral of the zero process is a.s. constant. -/
lemma zero_J (S : Setting Ω) (t T : ℝ≥0) (J : ℝ≥0 → Ω → ℝ)
    (hJ : IsItoIntegral (S.filt t) S.P T S.B (fun _ _ => 0) J)
    (hc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => J s ω) (Icc t T)) :
    ∀ᵐ ω ∂S.P, ∀ s : ℝ≥0, t ≤ s → s ≤ T → J s ω = J t ω := by
  filter_upwards [ZeroJ.itoIntegral_zero_ae S t T J hJ hc] with ω h s hts hsT
  rw [h s hts hsT, h t le_rfl (hts.trans hsT)]

end Stoch

section Assembly
variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (t : ℝ≥0) (x : ℝ) (n : ℕ)

lemma Lbar_eq_int (hM : M.A22) {a : ℝ} (ha : 0 ≤ a) (haT : a ≤ M.T) :
    M.Lbar θ a = ∫ r in Icc a M.T, M.f θ r M.C₀ := by
  unfold Model.Lbar
  rw [intervalIntegral.integral_of_le haT, integral_Icc_eq_integral_Ioc]

lemma Lbar_split (hM : M.A22) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ M.T) :
    M.Lbar θ a = (∫ r in Icc a b, M.f θ r M.C₀) + M.Lbar θ b := by
  unfold Model.Lbar
  have h1 : IntervalIntegrable (fun r => M.f θ r M.C₀) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 (intOn_fC₀ M θ hM ha hb)
  have h2 : IntervalIntegrable (fun r => M.f θ r M.C₀) volume b M.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb).2 (intOn_fC₀ M θ hM (le_trans ha hab) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

lemma n_eps (hn : 0 < n) : (n:ℝ) * eps M θ t x n = M.Lbar θ t - x := by
  unfold eps; field_simp

variable {Ω : Type} [mΩ : MeasurableSpace Ω] (S : Setting Ω)

lemma isAP_eta (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) :
    M.IsAP S t (fun s _ => M.eta36 θ t x n s) := by
  refine ⟨prog_det _ _ (eta_measurable M θ t x n hM hε), |M.C₀| + Real.sqrt (2 * M.Λ₀ * n), ?_⟩
  intro s hts hsT ω
  have h1 : (t:ℝ) ≤ s := by exact_mod_cast hts
  have h2 : (s:ℝ) ≤ M.T := by exact_mod_cast hsT
  refine ⟨?_, eta_le M θ t x n hM hε h1 h2⟩
  have := eta_ge M θ t x n hM hε h1 h2
  linarith [neg_abs_le M.C₀]

lemma isAA_zero : M.IsAA S t (fun _ _ => 0) := by
  refine ⟨isStronglyProgressive_const _ (0:ℝ), 0, ?_⟩
  intro s _ _ A _
  simp

lemma isStochInt_zero : M.IsStochInt S t (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨?_, Filter.Eventually.of_forall fun ω => continuousOn_const⟩
  rw [startAt_zero]
  exact isItoIntegral_zero _ _ _ _

lemma drift_eq (hM : M.A22) {r : ℝ} (hr : r ∈ Icc (0:ℝ) M.T) (ω : Ω) :
    M.drift θ (fun s _ => M.eta36 θ t x n s) (fun _ _ => 0) ω r = M.f θ r (M.eta36 θ t x n r) := by
  unfold Model.drift
  simp only
  rw [Real.coe_toNNReal r hr.1, H_zero M hM θ hr, add_zero]

/-- The forward process of the deterministic contract, when the stochastic integral is constant. -/
lemma fwd_eq (hM : M.A22) (hx : x ≤ M.Lbar θ t) (hε : (t:ℝ) + eps M θ t x n ≤ M.T)
    (J : ℝ≥0 → Ω → ℝ) (ω : Ω) (s : ℝ≥0) (hts : t ≤ s) (hsT : s ≤ M.T) (hJ : J s ω = J t ω) :
    M.fwd θ t x (fun s _ => M.eta36 θ t x n s) (fun _ _ => 0) J s ω =
      x - (∫ r in Icc (t:ℝ) s, M.f θ r M.C₀) + n * (min (s:ℝ) (t + eps M θ t x n) - t) := by
  have h1 : (t:ℝ) ≤ s := by exact_mod_cast hts
  have h2 : (s:ℝ) ≤ M.T := by exact_mod_cast hsT
  unfold Model.fwd
  rw [hJ, sub_self, add_zero]
  have : ∫ r in Icc (t:ℝ) s, M.drift θ (fun s _ => M.eta36 θ t x n s) (fun _ _ => 0) ω r =
      ∫ r in Icc (t:ℝ) s, M.f θ r (M.eta36 θ t x n r) :=
    setIntegral_congr_fun measurableSet_Icc fun r hr =>
      drift_eq M θ t x n hM ⟨le_trans (NNReal.coe_nonneg t) hr.1, le_trans hr.2 h2⟩ ω
  rw [this, int_f_eta M θ t x n hM hx hε h1 h2]
  ring

lemma inAWith_eta (hM : M.A22) (hx : x ≤ M.Lbar θ t) (hn : 0 < n)
    (hε : (t:ℝ) + eps M θ t x n ≤ M.T) :
    M.InAWith S θ t x (fun s _ => M.eta36 θ t x n s) (fun _ _ => 0) (fun _ _ => 0) := by
  have htT : (t:ℝ) ≤ M.T := by linarith [eps_nonneg M θ t x n hx]
  refine ⟨isAP_eta M θ t x n S hM hε, isAA_zero M t S, isStochInt_zero M t S,
    Filter.Eventually.of_forall fun ω => ⟨?_, ?_⟩⟩
  · refine (intOn_feta M θ t x n hM hε le_rfl le_rfl).congr_fun (fun r hr => ?_) measurableSet_Icc
    exact (drift_eq M θ t x n hM ⟨le_trans (NNReal.coe_nonneg t) hr.1, hr.2⟩ ω).symm
  · rw [fwd_eq M θ t x n hM hx hε (fun _ _ => (0:ℝ)) ω M.T (by exact_mod_cast htT) le_rfl rfl,
      min_eq_right (by simpa using hε), ← Lbar_eq_int M θ hM (NNReal.coe_nonneg t) htT]
    have := n_eps M θ t x n hn
    simp only [add_sub_cancel_left]
    linarith


lemma intOn_C₀_sub_eta (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) :
    IntegrableOn (fun s => M.C₀ - M.eta36 θ t x n s) (Icc (t:ℝ) M.T) := by
  refine Measure.integrableOn_of_bounded (M := Real.sqrt (2 * M.Λ₀ * n)) (by simp)
    (measurable_const.sub (eta_measurable M θ t x n hM hε)).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun r hr => ?_
  have h1 := eta_le M θ t x n hM hε hr.1 hr.2
  have h2 := eta_ge M θ t x n hM hε hr.1 hr.2
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [Real.sqrt_nonneg (2 * M.Λ₀ * n)]

lemma int_C₀_sub_eta_le (hM : M.A22) (hx : x ≤ M.Lbar θ t) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) :
    ∫ s in Icc (t:ℝ) M.T, (M.C₀ - M.eta36 θ t x n s) ≤
      Real.sqrt (2 * M.Λ₀ * n) * eps M θ t x n := by
  set e := eps M θ t x n with he
  have he0 : 0 ≤ e := eps_nonneg M θ t x n hx
  have hU : Ico (t:ℝ) (t + e) ∪ Icc (t + e) M.T = Icc (t:ℝ) M.T :=
    Set.Ico_union_Icc_eq_Icc (by linarith) hε
  have hD : Disjoint (Ico (t:ℝ) (t + e)) (Icc (t + e) M.T) :=
    Set.disjoint_left.2 fun r h1 h2 => by linarith [h1.2, h2.1]
  have hI := intOn_C₀_sub_eta M θ t x n hM hε
  have hI1 : IntegrableOn (fun s => M.C₀ - M.eta36 θ t x n s) (Ico (t:ℝ) (t + e)) :=
    hI.mono_set (fun r hr => ⟨hr.1, by have := (mem_Ico.1 hr).2; linarith⟩)
  have hI2 : IntegrableOn (fun s => M.C₀ - M.eta36 θ t x n s) (Icc (t + e) M.T) :=
    hI.mono_set (fun r hr => ⟨by have := (mem_Icc.1 hr).1; linarith, (mem_Icc.1 hr).2⟩)
  rw [← hU, setIntegral_union hD measurableSet_Icc hI1 hI2]
  have e2 : ∫ s in Icc (t + e) M.T, (M.C₀ - M.eta36 θ t x n s) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0:ℝ)) fun r hr => by
      simp only; rw [eta_b2 M θ t x n hr.1 hr.2, sub_self]]
    simp
  have e1 : ∫ s in Ico (t:ℝ) (t + e), (M.C₀ - M.eta36 θ t x n s) ≤
      ∫ s in Ico (t:ℝ) (t + e), Real.sqrt (2 * M.Λ₀ * n) := by
    refine setIntegral_mono_on hI1 (integrableOn_const (by simp)) measurableSet_Ico
      fun r hr => ?_
    have := eta_ge M θ t x n hM hε hr.1 (by have := (mem_Ico.1 hr).2; linarith)
    linarith
  rw [setIntegral_const, Real.volume_real_Ico_of_le (by linarith), smul_eq_mul] at e1
  rw [e2, add_zero]
  linarith [e1]

lemma sqrt_bound {Λ a δ : ℝ} (hΛ : 0 < Λ) (ha : 0 ≤ a) (hδ : 0 < δ) {n : ℕ}
    (hn : 2 * Λ * a ^ 2 / δ ^ 2 ≤ n) (hn0 : 0 < n) :
    Real.sqrt (2 * Λ * n) * (a / n) ≤ δ := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn0
  have hx0 : 0 ≤ Real.sqrt (2 * Λ * n) * (a / n) := by positivity
  have hsq : (Real.sqrt (2 * Λ * n) * (a / n)) ^ 2 ≤ δ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), div_pow]
    rw [div_le_iff₀ (by positivity)] at hn
    rw [show 2 * Λ * (n:ℝ) * (a ^ 2 / (n:ℝ) ^ 2) = 2 * Λ * a ^ 2 / n by field_simp]
    rw [div_le_iff₀ hnr]; linarith
  nlinarith

end Assembly

section Final
variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) {Ω : Type} [MeasurableSpace Ω]
  (S : Setting Ω) (θ : Θ) (t : ℝ≥0)

lemma choose_N (hM : M.A22) (ht : t < M.T) (δ : ℝ) (hδ : 0 < δ) (x : ℝ) (hx : x ≤ M.Lbar θ t)
    (L : ℝ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      0 < n ∧ (M.Lbar θ t - x) / n < (M.T : ℝ) - t ∧ (t:ℝ) + eps M θ t x n ≤ M.T ∧
      Real.sqrt (2 * M.Λ₀ * n) * eps M θ t x n ≤ δ ∧ L ≤ n := by
  have hΛ := Λ₀_pos M hM
  have htT' : (t:ℝ) < M.T := by exact_mod_cast ht
  have htT : (0:ℝ) < (M.T:ℝ) - t := by linarith
  set a := M.Lbar θ t - x with ha
  have ha0 : 0 ≤ a := by linarith
  refine ⟨⌈a / ((M.T:ℝ) - t)⌉₊ + ⌈2 * M.Λ₀ * a ^ 2 / δ ^ 2⌉₊ + ⌈L⌉₊ + 1, fun n hn => ?_⟩
  have hn' : ((⌈a / ((M.T:ℝ) - t)⌉₊ + ⌈2 * M.Λ₀ * a ^ 2 / δ ^ 2⌉₊ + ⌈L⌉₊ + 1 : ℕ) : ℝ) ≤ n := by
    exact_mod_cast hn
  push_cast at hn'
  have c1 := Nat.le_ceil (a / ((M.T:ℝ) - t))
  have c2 := Nat.le_ceil (2 * M.Λ₀ * a ^ 2 / δ ^ 2)
  have c3 := Nat.le_ceil L
  have z1 : (0:ℝ) ≤ ⌈a / ((M.T:ℝ) - t)⌉₊ := Nat.cast_nonneg _
  have z2 : (0:ℝ) ≤ ⌈2 * M.Λ₀ * a ^ 2 / δ ^ 2⌉₊ := Nat.cast_nonneg _
  have z3 : (0:ℝ) ≤ ⌈L⌉₊ := Nat.cast_nonneg _
  have hn0 : 0 < n := by
    have : (0:ℝ) < n := by linarith
    exact_mod_cast this
  have hnr : (0:ℝ) < n := by exact_mod_cast hn0
  have hlt : a / n < (M.T : ℝ) - t := by
    rw [div_lt_iff₀ hnr]
    have : a / ((M.T:ℝ) - t) < n := by linarith
    rw [div_lt_iff₀ htT] at this
    linarith
  refine ⟨hn0, hlt, ?_, ?_, by linarith⟩
  · unfold eps; linarith
  · unfold eps; exact sqrt_bound hΛ ha0 hδ (by linarith) hn0

end Final


end L34
end DynPrincipalAgent.HJB

namespace DynPrincipalAgent.HJB
namespace L34

theorem part_ii_pos {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (hM : M.A22) (hA : M.A31)
    (θ : Θ) (t : ℝ≥0) (x : ℝ) (n : ℕ) (hLx : M.Lund θ t < x) (hx : x ≤ M.Lbar θ t)
    (hε : (t:ℝ) + eps M θ t x n ≤ M.T) (hΛn : M.Λ₁ ≤ n) (s : ℝ≥0) (hts : t ≤ s) (hsT : s ≤ M.T)
    {Ω : Type} [MeasurableSpace Ω] (J : ℝ≥0 → Ω → ℝ) (ω : Ω) (hJ : J s ω = J t ω) :
    M.Lund θ s < M.fwd θ t x (fun r _ => M.eta36 θ t x n r) (fun _ _ => 0) J s ω := by
  have hΛ := Λ₀_pos M hM
  have h1 : (t:ℝ) ≤ s := by exact_mod_cast hts
  have h2 : (s:ℝ) ≤ M.T := by exact_mod_cast hsT
  have ht0 : (0:ℝ) ≤ t := NNReal.coe_nonneg t
  rw [fwd_eq M θ t x n hM hx hε J ω s hts hsT hJ]
  rcases lt_or_ge (s:ℝ) (t + eps M θ t x n) with hs | hs
  · rw [min_eq_left hs.le]
    have hneg : ∫ r in Icc (t:ℝ) s, M.f θ r M.C₀ ≤ 0 := by
      refine setIntegral_nonpos measurableSet_Icc fun r hr => ?_
      have := hM.f_le θ r ⟨le_trans ht0 hr.1, le_trans hr.2 h2⟩ M.C₀ le_rfl
      have : 0 < 1 / M.Λ₀ := by positivity
      have : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
      linarith
    have hlip := hA.Lund_lip θ s ⟨le_trans ht0 h1, h2⟩ t ⟨ht0, le_trans h1 h2⟩
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ (s:ℝ) - t)] at hlip
    have hl2 := (abs_le.1 hlip).2
    have : M.Λ₁ * ((s:ℝ) - t) ≤ n * ((s:ℝ) - t) :=
      mul_le_mul_of_nonneg_right hΛn (by linarith)
    linarith
  · rw [min_eq_right hs]
    have hsplit := Lbar_split M θ hM ht0 h1 h2
    have hne := n_eps M θ t x n (by
      rcases Nat.eq_zero_or_pos n with h | h
      · exfalso; subst h; simp at hΛn; linarith [hA.Λ₁_pos]
      · exact h)
    have hR := (hA.a27.R_bounds θ s ⟨le_trans ht0 h1, h2⟩).2
    have hc := hA.c_ge θ s ⟨le_trans ht0 h1, h2⟩
    have : 0 < 1 / M.Λ₀ := by positivity
    unfold Model.Lund
    have : (n:ℝ) * (t + eps M θ t x n - t) = n * eps M θ t x n := by ring
    linarith

theorem lemma34 {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (hM : M.A22)
    {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ≥0) (ht : t < M.T)
    (δ : ℝ) (hδ : 0 < δ) :
    (∀ x : ℝ, x ≤ M.Lbar θ t → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      0 < n ∧ (M.Lbar θ t - x) / n < (M.T : ℝ) - t ∧
      M.IsAP S t (fun s _ => M.eta36 θ t x n s) ∧
      M.InA S θ t x (fun s _ => M.eta36 θ t x n s) (fun _ _ => 0) ∧
      IntegrableOn (fun s => M.C₀ - M.eta36 θ t x n s) (Icc (t : ℝ) M.T) ∧
      ∫ s in Icc (t : ℝ) M.T, (M.C₀ - M.eta36 θ t x n s) ≤ δ) ∧
    (M.A31 → ∀ x : ℝ, M.Lund θ t < x → x ≤ M.Lbar θ t → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      0 < n ∧ (M.Lbar θ t - x) / n < (M.T : ℝ) - t ∧
      M.IsAP S t (fun s _ => M.eta36 θ t x n s) ∧
      M.InA S θ t x (fun s _ => M.eta36 θ t x n s) (fun _ _ => 0) ∧
      IntegrableOn (fun s => M.C₀ - M.eta36 θ t x n s) (Icc (t : ℝ) M.T) ∧
      ∫ s in Icc (t : ℝ) M.T, (M.C₀ - M.eta36 θ t x n s) ≤ δ ∧
      ∀ J : ℝ≥0 → Ω → ℝ, M.IsStochInt S t (fun _ _ => 0) J →
        ∀ᵐ ω ∂S.P,
          (∀ s : ℝ≥0, t ≤ s → s ≤ M.T →
            M.Lund θ s < M.fwd θ t x (fun r _ => M.eta36 θ t x n r) (fun _ _ => 0) J s ω) ∧
          M.hitTime θ t x (fun r _ => M.eta36 θ t x n r) (fun _ _ => 0) J ω = M.T) := by
  have common : ∀ x : ℝ, x ≤ M.Lbar θ t → ∀ n : ℕ, 0 < n → (t:ℝ) + eps M θ t x n ≤ M.T →
      Real.sqrt (2 * M.Λ₀ * n) * eps M θ t x n ≤ δ →
      M.IsAP S t (fun s _ => M.eta36 θ t x n s) ∧
      M.InA S θ t x (fun s _ => M.eta36 θ t x n s) (fun _ _ => 0) ∧
      IntegrableOn (fun s => M.C₀ - M.eta36 θ t x n s) (Icc (t : ℝ) M.T) ∧
      ∫ s in Icc (t : ℝ) M.T, (M.C₀ - M.eta36 θ t x n s) ≤ δ := by
    intro x hx n hn hε hsq
    exact ⟨isAP_eta M θ t x n S hM hε, ⟨_, inAWith_eta M θ t x n S hM hx hn hε⟩,
      intOn_C₀_sub_eta M θ t x n hM hε,
      le_trans (int_C₀_sub_eta_le M θ t x n hM hx hε) hsq⟩
  refine ⟨fun x hx => ?_, fun hA x hLx hx => ?_⟩
  · obtain ⟨N, hN⟩ := choose_N M θ t hM ht δ hδ x hx 0
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2, h3, h4, -⟩ := hN n hn
    exact ⟨h1, h2, common x hx n h1 h3 h4⟩
  · obtain ⟨N, hN⟩ := choose_N M θ t hM ht δ hδ x hx M.Λ₁
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hN n hn
    obtain ⟨c1, c2, c3, c4⟩ := common x hx n h1 h3 h4
    refine ⟨h1, h2, c1, c2, c3, c4, fun J hJ => ?_⟩
    have hz := zero_J S t M.T J (by rw [← startAt_zero]; exact hJ.1) hJ.2
    filter_upwards [hz] with ω hω
    have key : ∀ s : ℝ≥0, t ≤ s → s ≤ M.T →
        M.Lund θ s < M.fwd θ t x (fun r _ => M.eta36 θ t x n r) (fun _ _ => 0) J s ω :=
      fun s hts hsT => part_ii_pos M hM hA θ t x n hLx hx h3 h5 s hts hsT J ω (hω s hts hsT)
    refine ⟨key, ?_⟩
    unfold Model.hitTime hittingBtwn
    rw [if_neg]
    push_neg
    intro j hj
    have := key j hj.1 hj.2
    simp only [mem_Iic, not_le]
    linarith

end L34
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace StopR

open StopO StopP StopQ

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- **Continuous versions of an Itô integral are indistinguishable on `[t, T]`.** -/
theorem ito_cont_unique (S : Setting Ω) {t T : ℝ≥0} {H J J' : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral (S.filt t) S.P T S.B H J) (hJ' : IsItoIntegral (S.filt t) S.P T S.B H J')
    (hc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => J s ω) (Icc t T))
    (hc' : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => J' s ω) (Icc t T)) :
    ∀ᵐ ω ∂S.P, ∀ s : ℝ≥0, t ≤ s → s ≤ T → J s ω = J' s ω := by
  have := S.isProb
  have hd := ito_add (fun s => S.meas s) hJ (ito_smul hJ' (-1))
  have h0 : (fun s ω => H s ω + -1 * H s ω) = fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ) := by
    funext s ω; ring
  rw [h0] at hd
  have hcd : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => J s ω + -1 * J' s ω) (Icc t T) := by
    filter_upwards [hc, hc'] with ω h1 h2
    exact h1.add (continuousOn_const.mul h2)
  filter_upwards [ZeroJ.itoIntegral_zero_ae S t T _ hd hcd] with ω h s hts hsT
  have := h s hts hsT
  linarith

/-- `concat_413` keeping the formula for the Itô integral of the concatenated sensitivity. -/
theorem concat_413' (hM : M.A22) (S : Setting Ω) {t : ℝ≥0} (htT : t < M.T) (x : ℝ)
    {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s}) (hτt : ∀ ω, t ≤ τ ω)
    (hτT : ∀ ω, τ ω ≤ M.T) :
    ∃ ξ : Ω → ℝ, (∀ᵐ ω ∂S.P,
        ξ ω = M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) (S.shiftB t) (τ ω) ω) ∧
      ∀ n : ℕ, 0 < n → (∀ᵐ ω ∂S.P, ξ ω ≤ M.Lbar θ (τ ω) ∧
          (τ ω : ℝ) + (M.Lbar θ (τ ω) - ξ ω) / n ≤ M.T) →
        ∃ J', M.InAWith S θ t x
          (fun s ω => if s ≤ τ ω then M.C₀ else
            if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
          (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) J' ∧
          ∀ᵐ ω ∂S.P, ∀ s, J' s ω =
            S.shiftB t (min (τ ω) (min (max s t) M.T)) ω - S.shiftB t t ω := by
  have hb := base_pre M θ hM S htT.le
  obtain ⟨ξ, hξm, hξe⟩ := xi_pre M θ hM S (x := x) hb hτ hτt hτT
  refine ⟨ξ, hξe, fun n hn hfit => ?_⟩
  exact rem35_pre M θ hM S htT (x := x) hb hτ hτt hτT hξm n hn (by
    filter_upwards [hξe, hfit] with ω h1 h2
    exact ⟨h1.symm, h2⟩)

/-- Before the switch, the concatenated contract has the same forward value as `(C₀, 1)`. -/
lemma fwd_before (S : Setting Ω) {t : ℝ≥0} (x : ℝ) (τ : Ω → ℝ≥0) (ξ : Ω → ℝ) (n : ℕ)
    (J' : ℝ≥0 → Ω → ℝ) (ω : Ω) (hτT : τ ω ≤ M.T)
    (hJ' : ∀ s, J' s ω = S.shiftB t (min (τ ω) (min (max s t) M.T)) ω - S.shiftB t t ω)
    {s : ℝ≥0} (hts : t ≤ s) (hsτ : s ≤ τ ω) :
    M.fwd θ t x (fun s ω => if s ≤ τ ω then M.C₀ else
        if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
      (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) J' s ω =
    M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) (S.shiftB t) s ω := by
  have hs1 : min (τ ω) (min (max s t) M.T) = s := by
    rw [max_eq_left hts, min_eq_left (hsτ.trans hτT), min_eq_right hsτ]
  have ht1 : min (τ ω) (min (max t t) M.T) = t := by
    rw [max_self, min_eq_left ((hts.trans hsτ).trans hτT), min_eq_right (hts.trans hsτ)]
  unfold Model.fwd
  rw [hJ' s, hJ' t, hs1, ht1]
  have hint : ∫ r in Icc (t : ℝ) s, M.drift θ (fun s ω => if s ≤ τ ω then M.C₀ else
        if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
      (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) ω r =
      ∫ r in Icc (t : ℝ) s, M.drift θ (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) ω r := by
    refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    have hle : r.toNNReal ≤ τ ω := by
      rw [Real.toNNReal_le_iff_le_coe]; exact hr.2.trans (by exact_mod_cast hsτ)
    simp only [Model.drift, if_pos hle]
  rw [hint]
  ring

/-- After the switch, the concatenated contract follows the deterministic contract (3.6) started at
`(τ, ξ)`, provided `ξ = 𝒳_τ`. -/
lemma fwd_after (hM : M.A22) (S : Setting Ω) {t : ℝ≥0} (x : ℝ) (τ : Ω → ℝ≥0) (ξ : Ω → ℝ) (n : ℕ)
    (J' : ℝ≥0 → Ω → ℝ) (ω : Ω) (htτ : t ≤ τ ω) (hτT : τ ω ≤ M.T)
    (hJ' : ∀ s, J' s ω = S.shiftB t (min (τ ω) (min (max s t) M.T)) ω - S.shiftB t t ω)
    (hX : ξ ω = M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) (S.shiftB t) (τ ω) ω)
    (hfit : (τ ω : ℝ) + L34.eps M θ (τ ω) (ξ ω) n ≤ M.T)
    {s : ℝ≥0} (hτs : τ ω ≤ s) (hsT : s ≤ M.T) :
    M.fwd θ t x (fun s ω => if s ≤ τ ω then M.C₀ else
        if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
      (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) J' s ω =
    M.fwd θ (τ ω) (ξ ω) (fun r _ => M.eta36 θ (τ ω) (ξ ω) n r) (fun _ _ => (0 : ℝ))
      (fun _ _ => (0 : ℝ)) s ω := by
  set a : ℝ := (τ ω : ℝ) with ha
  have hta : (t : ℝ) ≤ a := by exact_mod_cast htτ
  have has : a ≤ s := by exact_mod_cast hτs
  have hsT' : (s : ℝ) ≤ M.T := by exact_mod_cast hsT
  have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
  have hs1 : min (τ ω) (min (max s t) M.T) = τ ω := by
    rw [max_eq_left (htτ.trans hτs), min_eq_left hsT, min_eq_left hτs]
  have ht1 : min (τ ω) (min (max t t) M.T) = t := by
    rw [max_self, min_eq_left (htτ.trans hτT), min_eq_right htτ]
  set dc := M.drift θ (fun s ω => if s ≤ τ ω then M.C₀ else
        if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
      (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) ω with hdc
  have e1 : ∀ r ∈ Icc (t : ℝ) a, dc r = M.drift θ (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) ω r := by
    intro r hr
    have hle : r.toNNReal ≤ τ ω := (Real.toNNReal_le_iff_le_coe).2 hr.2
    simp only [hdc, Model.drift, if_pos hle]
  have e2 : ∀ r ∈ Ioc a s, dc r = M.f θ r (M.eta36 θ (τ ω) (ξ ω) n r) := by
    intro r hr
    have hr0 : 0 ≤ r := (NNReal.coe_nonneg _).trans hr.1.le
    have hgt : ¬ r.toNNReal ≤ τ ω := by
      rw [Real.toNNReal_le_iff_le_coe]; exact not_le.2 hr.1
    simp only [hdc, Model.drift, if_neg hgt, Real.coe_toNNReal _ hr0, if_pos (hr.2.trans hsT')]
    rw [L34.H_zero M hM θ ⟨hr0, hr.2.trans hsT'⟩, add_zero]
  have hi1 : IntegrableOn dc (Icc (t : ℝ) a) :=
    ((base_drift_int M θ hM t ω).mono_set (Icc_subset_Icc_right (by exact_mod_cast hτT))).congr_fun
      (fun r hr => (e1 r hr).symm) measurableSet_Icc
  have hiE : IntegrableOn (fun r => M.f θ r (M.eta36 θ (τ ω) (ξ ω) n r)) (Icc a s) :=
    L34.intOn_feta M θ (τ ω) (ξ ω) n hM hfit le_rfl hsT'
  have hi2 : IntegrableOn dc (Ioc a s) :=
    (hiE.mono_set Ioc_subset_Icc_self).congr_fun (fun r hr => (e2 r hr).symm) measurableSet_Ioc
  have hdisj : Disjoint (Icc (t : ℝ) a) (Ioc a s) :=
    (Set.Iic_disjoint_Ioi le_rfl).mono Icc_subset_Iic_self Ioc_subset_Ioi_self
  have hsplit : ∫ r in Icc (t : ℝ) s, dc r =
      (∫ r in Icc (t : ℝ) a, M.drift θ (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) ω r) +
        ∫ r in Ioc a s, M.f θ r (M.eta36 θ (τ ω) (ξ ω) n r) := by
    rw [← Icc_union_Ioc_eq_Icc hta has, setIntegral_union hdisj measurableSet_Ioc hi1 hi2,
      setIntegral_congr_fun measurableSet_Icc e1, setIntegral_congr_fun measurableSet_Ioc e2]
  have hright : ∫ r in Icc a s, M.drift θ (fun r _ => M.eta36 θ (τ ω) (ξ ω) n r)
      (fun _ _ => (0 : ℝ)) ω r = ∫ r in Ioc a s, M.f θ r (M.eta36 θ (τ ω) (ξ ω) n r) := by
    rw [integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have hr0 : 0 ≤ r := (NNReal.coe_nonneg _).trans hr.1.le
    simp only [Model.drift, Real.coe_toNNReal _ hr0]
    rw [L34.H_zero M hM θ ⟨hr0, hr.2.trans hsT'⟩, add_zero]
  unfold Model.fwd at hX ⊢
  rw [← hdc, hsplit, hJ' s, hJ' t, hs1, ht1, hright, hX]
  ring

/-- **Pathwise quitting time of the concatenated contract.** If `𝒳 > L̲^θ` on `[t, τ)`,
`L̲^θ_τ ≤ ξ = 𝒳_τ ≤ L̄^θ_τ`, the contract (3.6) fits before `T` and `n ≥ Λ₁`, then the quitting
time of the concatenated contract is `τ` if `ξ ≤ L̲^θ_τ` and `T` otherwise. -/
lemma quit_path (hM : M.A22) (h31 : M.A31) (S : Setting Ω) {t : ℝ≥0} (x : ℝ) (τ : Ω → ℝ≥0)
    (ξ : Ω → ℝ) (n : ℕ) (J' : ℝ≥0 → Ω → ℝ) (ω : Ω) (htτ : t ≤ τ ω) (hτT : τ ω ≤ M.T)
    (hJ' : ∀ s, J' s ω = S.shiftB t (min (τ ω) (min (max s t) M.T)) ω - S.shiftB t t ω)
    (hX : ξ ω = M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) (S.shiftB t) (τ ω) ω)
    (hξL : ξ ω ≤ M.Lbar θ (τ ω))
    (hfit : (τ ω : ℝ) + L34.eps M θ (τ ω) (ξ ω) n ≤ M.T) (hΛn : M.Λ₁ ≤ n)
    (hpos : ∀ s : ℝ≥0, t ≤ s → s < τ ω →
      M.Lund θ s < M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) (S.shiftB t) s ω) :
    M.hitTime θ t x (fun s ω => if s ≤ τ ω then M.C₀ else
        if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
      (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) J' ω =
    if ξ ω ≤ M.Lund θ (τ ω) then τ ω else M.T := by
  unfold Model.hitTime
  have hbefore : ∀ j : ℝ≥0, t ≤ j → j < τ ω →
      ¬ (M.fwd θ t x (fun s ω => if s ≤ τ ω then M.C₀ else
        if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
      (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) J' j ω - M.Lund θ j ∈ Iic 0) := by
    intro j hj1 hj2
    rw [fwd_before M θ S x τ ξ n J' ω hτT hJ' hj1 hj2.le, mem_Iic, not_le]
    linarith [hpos j hj1 hj2]
  split_ifs with hlow
  · refine le_antisymm (hittingBtwn_le_of_mem htτ hτT ?_) ?_
    · rw [fwd_before M θ S x τ ξ n J' ω hτT hJ' htτ le_rfl, ← hX, mem_Iic]; linarith
    · by_contra hlt
      obtain ⟨j, hj, hjs⟩ := (hittingBtwn_lt_iff (τ ω) hτT).1 (not_le.1 hlt)
      exact hbefore j hj.1 hj.2 hjs
  · refine le_antisymm (hittingBtwn_le ω) ?_
    by_contra hlt
    obtain ⟨j, hj, hjs⟩ := (hittingBtwn_lt_iff M.T le_rfl).1 (not_le.1 hlt)
    rcases lt_or_ge j (τ ω) with hjτ | hjτ
    · exact hbefore j hj.1 hjτ hjs
    · rw [fwd_after M θ hM S x τ ξ n J' ω htτ hτT hJ' hX hfit hjτ hj.2.le, mem_Iic] at hjs
      have := L34.part_ii_pos M hM h31 θ (τ ω) (ξ ω) n (not_le.1 hlow) hξL hfit hΛn j hjτ hj.2.le
        (fun _ _ => (0 : ℝ)) ω rfl
      linarith

/-- **Lemma 4.7: quitting time of the corrected contract (4.13).** In the setting of
`StopQ.tau_delta`, for all large `n` the contract (4.13) is admissible, and for every continuous
version `J` of its stochastic integral the agent's quitting time is, almost surely, `τ` on
`{𝒳_τ ≤ L̲^θ_τ}` (the lower barrier was hit) and `T` otherwise. -/
theorem tau_delta_quit (hM : M.A22) (h31 : M.A31) (S : Setting Ω) {t δ : ℝ≥0} (hδ : 0 < δ)
    (htδ : t + δ ≤ M.T) {x : ℝ} (hx1 : M.Lund θ t ≤ x) (hx2 : x ≤ M.Lbar θ t) :
    ∃ τ : Ω → ℝ≥0, (∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s}) ∧
      (∀ ω, t ≤ τ ω ∧ τ ω ≤ M.T - δ) ∧
      (τ =ᵐ[S.P] hittingBtwn (fun s ω => min
          (M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) (S.shiftB t) s ω - M.Lund θ s)
          (M.Lbar θ s - M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) (S.shiftB t) s ω))
          (Iic 0) t (M.T - δ)) ∧
      ∃ ξ : Ω → ℝ, (∀ᵐ ω ∂S.P,
          ξ ω = M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) (S.shiftB t) (τ ω) ω ∧
          M.Lund θ (τ ω) ≤ ξ ω ∧ ξ ω ≤ M.Lbar θ (τ ω)) ∧
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          M.InA S θ t x
            (fun s ω => if s ≤ τ ω then M.C₀ else
              if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
            (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) ∧
          ∀ J : ℝ≥0 → Ω → ℝ, M.InAWith S θ t x
            (fun s ω => if s ≤ τ ω then M.C₀ else
              if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
            (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) J →
          ∀ᵐ ω ∂S.P, M.hitTime θ t x
            (fun s ω => if s ≤ τ ω then M.C₀ else
              if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
            (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) J ω =
            if ξ ω ≤ M.Lund θ (τ ω) then τ ω else M.T := by
  have htT : t < M.T := lt_of_lt_of_le (lt_add_of_pos_right t hδ) htδ
  have hT' : t ≤ M.T - δ := le_tsub_of_add_le_right htδ
  have hT'T : M.T - δ ≤ M.T := tsub_le_self
  have hb := base_pre M θ hM S htT.le
  set X := M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) (S.shiftB t) with hX
  obtain ⟨τ, hτo, hτb, hτeq⟩ :=
    StopM.optional_hitting_version (two_gap_adapted M θ hM S htT.le (x := x) hb) hT'
  have hcont := two_gap_cont M θ hM h31 S htT.le (x := x) hb
  have hagree : ∀ ω, ∀ s ∈ Icc t (M.T - δ),
      min (X (clampS t M.T s) ω - M.Lund θ (clampS t M.T s))
        (M.Lbar θ (clampS t M.T s) - X (clampS t M.T s) ω) =
      min (X s ω - M.Lund θ s) (M.Lbar θ s - X s ω) := by
    intro ω s hs
    rw [clampS, min_eq_left (hs.2.trans hT'T), max_eq_right hs.1]
  have hτh : ∀ᵐ ω ∂S.P, τ ω = hittingBtwn (fun s ω => min (X s ω - M.Lund θ s)
      (M.Lbar θ s - X s ω)) (Iic 0) t (M.T - δ) ω := by
    filter_upwards [hcont] with ω hc
    have hc' := (hc.mono (Icc_subset_Icc_right hT'T)).congr fun s hs => hagree ω s hs
    rw [hτeq ω hc']
    exact hit_congr (hagree ω)
  have hnn : ∀ᵐ ω ∂S.P, M.Lund θ (τ ω) ≤ X (τ ω) ω ∧ X (τ ω) ω ≤ M.Lbar θ (τ ω) := by
    filter_upwards [hcont, hτh] with ω hc hτω
    have h0 : 0 ≤ min (X t ω - M.Lund θ t) (M.Lbar θ t - X t ω) := by
      rw [hX, fwd_self]; exact le_min (by linarith) (by linarith)
    have := hit_nonneg (Y := fun s ω => min (X s ω - M.Lund θ s) (M.Lbar θ s - X s ω)) hT'
      (hc.mono (Icc_subset_Icc_right hT'T)) h0
    rw [← hτω] at this
    exact ⟨by linarith [min_le_left (X (τ ω) ω - M.Lund θ (τ ω)) (M.Lbar θ (τ ω) - X (τ ω) ω)],
      by linarith [min_le_right (X (τ ω) ω - M.Lund θ (τ ω)) (M.Lbar θ (τ ω) - X (τ ω) ω)]⟩
  have hposae : ∀ᵐ ω ∂S.P, ∀ s : ℝ≥0, t ≤ s → s < τ ω → M.Lund θ s < X s ω := by
    filter_upwards [hτh] with ω hτω s hts hsτ
    rw [hτω] at hsτ
    have := notMem_of_lt_hittingBtwn hsτ hts
    simp only [mem_Iic, not_le, lt_min_iff] at this
    linarith [this.1]
  obtain ⟨ξ, hξe, hcon⟩ := concat_413' M θ hM S htT x hτo (fun ω => (hτb ω).1)
    (fun ω => (hτb ω).2.trans hT'T)
  refine ⟨τ, hτo, hτb, hτh, ξ, ?_, ?_⟩
  · filter_upwards [hξe, hnn] with ω h1 h2
    refine ⟨h1, ?_⟩
    rw [h1]; exact h2
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := M.T)).exists_bound_of_continuousOn
    ((Lbar_contOn' M θ hM 0).sub (HitM.Lund_cont M θ h31 0))
  have hδr : (0 : ℝ) < δ := by exact_mod_cast hδ
  refine ⟨max (⌈C / δ⌉₊ + 1) ⌈M.Λ₁⌉₊, fun n hn => ?_⟩
  have hn1 : ⌈C / δ⌉₊ + 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : M.Λ₁ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hCn : C ≤ n * δ := by
    have h1 : C / δ ≤ n := by
      have := Nat.le_ceil (C / δ)
      have h2 : ((⌈C / δ⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (show ⌈C / δ⌉₊ ≤ n by omega)
      linarith
    rwa [div_le_iff₀ hδr] at h1
  have hgood : ∀ᵐ ω ∂S.P, ξ ω ≤ M.Lbar θ (τ ω) ∧
      (τ ω : ℝ) + (M.Lbar θ (τ ω) - ξ ω) / n ≤ M.T := by
    filter_upwards [hξe, hnn] with ω h1 h2'
    have h2 : M.Lund θ (τ ω) ≤ ξ ω ∧ ξ ω ≤ M.Lbar θ (τ ω) := by rw [h1]; exact h2'
    refine ⟨h2.2, ?_⟩
    have hτT : (τ ω : ℝ) ≤ M.T - δ := by
      have := (hτb ω).2
      have h' : ((M.T - δ : ℝ≥0) : ℝ) = M.T - δ := NNReal.coe_sub (le_of_add_le_right htδ)
      rw [← h']; exact_mod_cast this
    have hw : M.Lbar θ (τ ω) - ξ ω ≤ C := by
      have := hC (τ ω) ⟨zero_le (a := τ ω), (hτb ω).2.trans hT'T⟩
      rw [Real.norm_eq_abs] at this
      have h3 := (abs_le.1 this).2
      simp only [Pi.sub_apply] at h3
      linarith [h2.1]
    have : (M.Lbar θ (τ ω) - ξ ω) / n ≤ δ := by
      rw [div_le_iff₀ hnpos]; linarith
    linarith
  obtain ⟨J', hJ', hJ'eq⟩ := hcon n (by omega) hgood
  refine ⟨⟨J', hJ'⟩, fun J hJ => ?_⟩
  have huniq := ito_cont_unique S hJ.2.2.1.1 hJ'.2.2.1.1 hJ.2.2.1.2 hJ'.2.2.1.2
  filter_upwards [huniq, hJ'eq, hξe, hgood, hposae, hnn] with ω hu hj hx' hg hp hnn'
  have hfit : (τ ω : ℝ) + L34.eps M θ (τ ω) (ξ ω) n ≤ M.T := hg.2
  rw [← quit_path M θ hM h31 S x τ ξ n J' ω (hτb ω).1 ((hτb ω).2.trans hT'T) hj hx' hg.1 hfit hn2
    hp]
  unfold Model.hitTime
  refine hit_congr fun s hs => ?_
  simp only [Model.fwd]
  rw [hu s hs.1 hs.2, hu t le_rfl htT.le]

end StopR
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace K2h

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- A bound on `∫_A Y` for all `A ∈ m` gives the same bound against every `m`-measurable weight. -/
lemma mult_of_set {P : Measure Ω} {Y : Ω → ℝ≥0∞} (hY : Measurable Y)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {c : ℝ≥0∞}
    (h : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, Y ω ∂P ≤ c * P A) {g : Ω → ℝ≥0∞}
    (hg : Measurable[m] g) : ∫⁻ ω, g ω * Y ω ∂P ≤ c * ∫⁻ ω, g ω ∂P := by
  have hle : (P.withDensity Y).trim hm ≤ (c • P).trim hm := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, withDensity_apply _ (hm _ hA),
      Measure.smul_apply, smul_eq_mul]
    exact h A hA
  calc ∫⁻ ω, g ω * Y ω ∂P = ∫⁻ ω, g ω ∂(P.withDensity Y) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hY (hg.mono hm le_rfl)]
        simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ ω, g ω ∂((P.withDensity Y).trim hm) := (lintegral_trim hm hg).symm
    _ ≤ ∫⁻ ω, g ω ∂((c • P).trim hm) := lintegral_mono' hle le_rfl
    _ = ∫⁻ ω, g ω ∂(c • P) := lintegral_trim hm hg
    _ = c * ∫⁻ ω, g ω ∂P := lintegral_smul_measure c g

/-- An equality `∫_A Y = P(A)` for all `A ∈ m` gives `∫ g Y = ∫ g` for every `m`-measurable `g`. -/
lemma mult_eq_of_set {P : Measure Ω} {Y : Ω → ℝ≥0∞} (hY : Measurable Y)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (h : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, Y ω ∂P = P A) {g : Ω → ℝ≥0∞}
    (hg : Measurable[m] g) : ∫⁻ ω, g ω * Y ω ∂P = ∫⁻ ω, g ω ∂P := by
  have heq : (P.withDensity Y).trim hm = P.trim hm := by
    refine Measure.ext fun A hA => ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, withDensity_apply _ (hm _ hA)]
    exact h A hA
  calc ∫⁻ ω, g ω * Y ω ∂P = ∫⁻ ω, g ω ∂(P.withDensity Y) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hY (hg.mono hm le_rfl)]
        simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ ω, g ω ∂((P.withDensity Y).trim hm) := (lintegral_trim hm hg).symm
    _ = ∫⁻ ω, g ω ∂(P.trim hm) := by rw [heq]
    _ = ∫⁻ ω, g ω ∂P := lintegral_trim hm hg

lemma ofReal_int_le {P : Measure Ω} {f : Ω → ℝ} (hf : Integrable f P) :
    ENNReal.ofReal (∫ ω, f ω ∂P) ≤ ∫⁻ ω, ENNReal.ofReal (f ω) ∂P := by
  calc ENNReal.ofReal (∫ ω, f ω ∂P) ≤ ENNReal.ofReal (∫ ω, max (f ω) 0 ∂P) :=
        ENNReal.ofReal_le_ofReal (integral_mono hf hf.pos_part fun ω => le_max_left _ _)
    _ = ∫⁻ ω, ENNReal.ofReal (max (f ω) 0) ∂P :=
        ofReal_integral_eq_lintegral_ofReal hf.pos_part (ae_of_all _ fun ω => le_max_right _ _)
    _ = ∫⁻ ω, ENNReal.ofReal (f ω) ∂P := by
        congr 1; funext ω
        rw [ENNReal.ofReal_max, ENNReal.ofReal_zero]; exact max_eq_left (by positivity)

/-- The remaining energy `∫ₐᵀ |β|²` as a function of `ω`, for `a ≥ t`. -/
lemma rem_meas {𝓕 : Filtration ℝ≥0 mΩ} {t T : ℝ≥0} {β : ℝ≥0 → Ω → ℝ}
    (hG : IsStronglyProgressive 𝓕 (startAt t β)) {a : ℝ} (ha : (t : ℝ) ≤ a) :
    Measurable (fun ω => ∫⁻ r in Icc a T, ‖β r.toNNReal ω‖ₑ ^ 2) := by
  have hj : Measurable (fun p : ℝ × Ω => ‖startAt t β (min p.1.toNNReal T) p.2‖ₑ ^ 2) :=
    (Conv.prog_joint hG T).measurable.enorm.pow_const 2
  have := hj.lintegral_prod_left' (μ := volume.restrict (Icc a T))
  convert this using 1
  funext ω
  refine setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  have htr : t ≤ r.toNNReal :=
    (Real.le_toNNReal_iff_coe_le (le_trans t.2 (le_trans ha hr.1))).2 (le_trans ha hr.1)
  simp only [Conv.min_toNNReal hr.2, startAt, htr, if_true]

lemma path_aesm {𝓕 : Filtration ℝ≥0 mΩ} {t T : ℝ≥0} {β : ℝ≥0 → Ω → ℝ}
    (hG : IsStronglyProgressive 𝓕 (startAt t β)) {a : ℝ} (ha : (t : ℝ) ≤ a) (ω : Ω) :
    AEStronglyMeasurable (fun r : ℝ => (β r.toNNReal ω) ^ 2) (volume.restrict (Icc a T)) := by
  have h0 : Measurable (fun r : ℝ => (startAt t β (min r.toNNReal T) ω) ^ 2) :=
    (Measurable.of_uncurry_right (f := fun (r : ℝ) (ω : Ω) => startAt t β (min r.toNNReal T) ω)
      (Conv.prog_joint hG T).measurable).pow_const 2
  refine h0.aestronglyMeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
    (Eventually.of_forall fun r hr => ?_))
  have htr : t ≤ r.toNNReal :=
    (Real.le_toNNReal_iff_coe_le (le_trans t.2 (le_trans ha hr.1))).2 (le_trans ha hr.1)
  simp only [Conv.min_toNNReal hr.2, startAt, htr, if_true]

lemma int_eq_toReal {𝓕 : Filtration ℝ≥0 mΩ} {t T : ℝ≥0} {β : ℝ≥0 → Ω → ℝ}
    (hG : IsStronglyProgressive 𝓕 (startAt t β)) {a : ℝ} (ha : (t : ℝ) ≤ a) (ω : Ω) :
    ∫ r in Icc a T, (β r.toNNReal ω) ^ 2 = (∫⁻ r in Icc a T, ‖β r.toNNReal ω‖ₑ ^ 2).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun r => sq_nonneg _) (path_aesm hG ha ω)]
  congr 1
  refine lintegral_congr fun r => ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

end K2h
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q61a

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma mult_eq_two {P : Measure Ω} {Y1 Y2 : Ω → ℝ≥0∞} (h1 : Measurable Y1) (h2 : Measurable Y2)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (h : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, Y1 ω ∂P = ∫⁻ ω in A, Y2 ω ∂P) {g : Ω → ℝ≥0∞}
    (hg : Measurable[m] g) : ∫⁻ ω, g ω * Y1 ω ∂P = ∫⁻ ω, g ω * Y2 ω ∂P := by
  have heq : (P.withDensity Y1).trim hm = (P.withDensity Y2).trim hm := by
    refine Measure.ext fun A hA => ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, withDensity_apply _ (hm _ hA),
      withDensity_apply _ (hm _ hA)]
    exact h A hA
  calc ∫⁻ ω, g ω * Y1 ω ∂P = ∫⁻ ω, g ω ∂(P.withDensity Y1) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ h1 (hg.mono hm le_rfl)]
        simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ ω, g ω ∂((P.withDensity Y1).trim hm) := (lintegral_trim hm hg).symm
    _ = ∫⁻ ω, g ω ∂((P.withDensity Y2).trim hm) := by rw [heq]
    _ = ∫⁻ ω, g ω ∂(P.withDensity Y2) := lintegral_trim hm hg
    _ = ∫⁻ ω, g ω * Y2 ω ∂P := by
        rw [lintegral_withDensity_eq_lintegral_mul _ h2 (hg.mono hm le_rfl)]
        simp only [Pi.mul_apply, mul_comm]

lemma en_meas {𝓕 : Filtration ℝ≥0 mΩ} {t : ℝ≥0} {γ : ℝ≥0 → Ω → ℝ}
    (hGp : IsStronglyProgressive 𝓕 (startAt t γ)) (s : ℝ≥0) :
    StronglyMeasurable[𝓕 s] (fun ω => ∫ r in Icc (t : ℝ) s, (γ r.toNNReal ω) ^ 2) := by
  have hE := Conv.energy_meas hGp t s
  have heq : (fun ω => ∫ r in Icc (t : ℝ) s, (startAt t γ r.toNNReal ω) ^ 2) =
      fun ω => ∫ r in Icc (t : ℝ) s, (γ r.toNNReal ω) ^ 2 := by
    funext ω
    refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    have : t ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le (le_trans t.2 hr.1)).2 hr.1
    simp [startAt, this]
  rwa [heq] at hE

lemma rem_real_meas {𝓕 : Filtration ℝ≥0 mΩ} {t T : ℝ≥0} {γ : ℝ≥0 → Ω → ℝ}
    (hGp : IsStronglyProgressive 𝓕 (startAt t γ)) {a : ℝ} (ha : (t : ℝ) ≤ a) :
    Measurable (fun ω => ∫ r in Icc a T, (γ r.toNNReal ω) ^ 2) := by
  rw [show (fun ω => ∫ r in Icc a T, (γ r.toNNReal ω) ^ 2) =
    fun ω => (∫⁻ r in Icc a T, ‖γ r.toNNReal ω‖ₑ ^ 2).toReal from
    funext fun ω => K2h.int_eq_toReal hGp ha ω]
  exact (K2h.rem_meas hGp ha).ennreal_toReal

lemma split_Icc {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : IntegrableOn f (Icc a c)) :
    ∫ r in Icc a c, f r = (∫ r in Icc a b, f r) + ∫ r in Icc b c, f r := by
  have hdisj : AEDisjoint volume (Icc a b) (Icc b c) := by
    refine measure_mono_null (fun x hx => ?_) (measure_singleton b)
    exact mem_singleton_iff.2 (le_antisymm hx.1.2 hx.2.1)
  rw [← Icc_union_Icc_eq_Icc hab hbc, integral_union_ae hdisj
    measurableSet_Icc.nullMeasurableSet (hf.mono_set (Icc_subset_Icc le_rfl hbc))
    (hf.mono_set (Icc_subset_Icc hab le_rfl))]

lemma sq_int_ae {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {t T : ℝ≥0} {γ : ℝ≥0 → Ω → ℝ}
    (hγ : L2F 𝓕 P T (startAt t γ)) :
    ∀ᵐ ω ∂P, IntegrableOn (fun r : ℝ => (γ r.toNNReal ω) ^ 2) (Icc (t : ℝ) T) := by
  filter_upwards [Conv.energy_ae_fin hγ] with ω hω
  have hint0 := Conv.integrableOn_sq hγ.1 T (a := (t : ℝ)) t.2 ω hω
  refine hint0.congr_fun (fun r hr => ?_) measurableSet_Icc
  have : t ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le (le_trans t.2 hr.1)).2 hr.1
  simp [startAt, this]

lemma path_aem {𝓕 : Filtration ℝ≥0 mΩ} {t T : ℝ≥0} {γ : ℝ≥0 → Ω → ℝ}
    (hGp : IsStronglyProgressive 𝓕 (startAt t γ)) {a : ℝ} (ha : (t : ℝ) ≤ a) (ω : Ω) :
    AEMeasurable (fun r : ℝ => ‖γ r.toNNReal ω‖ₑ ^ 2) (volume.restrict (Icc a T)) := by
  have h0 : Measurable (fun r : ℝ => ‖startAt t γ (min r.toNNReal T) ω‖ₑ ^ 2) :=
    (Measurable.of_uncurry_right (f := fun (r : ℝ) (ω : Ω) => startAt t γ (min r.toNNReal T) ω)
      (Conv.prog_joint hGp T).measurable).enorm.pow_const 2
  refine h0.aemeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
    (Eventually.of_forall fun r hr => ?_))
  have htr : t ≤ r.toNNReal :=
    (Real.le_toNNReal_iff_coe_le (le_trans t.2 (le_trans ha hr.1))).2 (le_trans ha hr.1)
  show ‖startAt t γ (min r.toNNReal T) ω‖ₑ ^ 2 = ‖γ r.toNNReal ω‖ₑ ^ 2
  rw [Conv.min_toNNReal hr.2]
  simp only [startAt, htr, if_true]

/-- Energy bound for `α - l Z` from those of `α` and `Z`. -/
lemma bmo_comb (S : Setting Ω) (t T : ℝ≥0) (α Z : ℝ≥0 → Ω → ℝ) (Ka Kz l : ℝ)
    (hKa : 0 ≤ Ka) (hKz : 0 ≤ Kz)
    (hαp : IsStronglyProgressive (S.filt t) (startAt t α))
    (hZp : IsStronglyProgressive (S.filt t) (startAt t Z))
    (hα : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Ka * S.P A)
    (hZ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Kz * S.P A) :
    ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω - l * Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal (2 * Ka + 2 * l ^ 2 * Kz) * S.P A := by
  intro s hts hsT A hA
  have hts' : (t : ℝ) ≤ s := by exact_mod_cast hts
  set a2 : ℝ≥0∞ := ENNReal.ofReal 2 with ha2
  set b2 : ℝ≥0∞ := ENNReal.ofReal (2 * l ^ 2) with hb2
  have hpt : ∀ ω, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω - l * Z r.toNNReal ω‖ₑ ^ 2 ≤
      a2 * (∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω‖ₑ ^ 2) +
        b2 * ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 := by
    intro ω
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left' ((path_aem hαp hts' ω).const_mul _)]
    refine lintegral_mono fun r => ?_
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow (abs_nonneg _),
      ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [sq_abs]
    nlinarith [sq_nonneg (α r.toNNReal ω + l * Z r.toNNReal ω)]
  have hmα : Measurable (fun ω => ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω‖ₑ ^ 2) :=
    K2h.rem_meas hαp hts'
  calc ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω - l * Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
      ≤ ∫⁻ ω in A, (a2 * (∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω‖ₑ ^ 2) +
          b2 * ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2) ∂S.P := lintegral_mono hpt
    _ = a2 * (∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P) +
          b2 * ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P := by
        rw [lintegral_add_left (hmα.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ a2 * (ENNReal.ofReal Ka * S.P A) + b2 * (ENNReal.ofReal Kz * S.P A) := by
        gcongr
        · exact hα s hts hsT A hA
        · exact hZ s hts hsT A hA
    _ = ENNReal.ofReal (2 * Ka + 2 * l ^ 2 * Kz) * S.P A := by
        rw [← mul_assoc, ← mul_assoc, ← add_mul, ha2, hb2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Supermartingale property, under the Girsanov measure `dQ = 𝓔^α_T dP`, of
`exp(-l(J_u - J_s) + l ∫ₛᵘ g)` when `l g ≤ ½α² - ½(α - l Z)²`:
`E^Q[1_B exp(-l(J_u-J_s) + l∫ₛᵘ g)] ≤ Q(B)` for `B ∈ 𝓕ᵗₛ`. -/
theorem super (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T) (α Z g I J : ℝ≥0 → Ω → ℝ)
    (Ka Kz l : ℝ) (hKa : 0 ≤ Ka) (hKz : 0 ≤ Kz)
    (hα : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Ka * S.P A)
    (hZ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Kz * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t α) I)
    (hJ : IsItoIntegral (S.filt t) S.P T S.B (startAt t Z) J)
    (hg : ∀ r : ℝ≥0, t ≤ r → r ≤ T → ∀ ω,
      l * g r ω ≤ (1 / 2) * (α r ω) ^ 2 - (1 / 2) * (α r ω - l * Z r ω) ^ 2)
    (hgi : ∀ᵐ ω ∂S.P, IntegrableOn (fun r : ℝ => g r.toNNReal ω) (Icc (t : ℝ) T))
    (s u : ℝ≥0) (hts : t ≤ s) (hsu : s ≤ u) (huT : u ≤ T)
    (B : Set Ω) (hB : MeasurableSet[S.filt t s] B) :
    ∫⁻ ω in B, ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)) *
      ENNReal.ofReal (Real.exp (-l * (J u ω - J s ω) + l * ∫ r in Icc (s : ℝ) u, g r.toNNReal ω))
        ∂S.P ≤
    ∫⁻ ω in B, ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)) ∂S.P := by
  classical
  have := S.isProb
  set P := S.P with hP
  set 𝓕 := S.filt t with h𝓕
  set β : ℝ≥0 → Ω → ℝ := fun r ω => α r ω - l * Z r ω with hβdef
  set K : ℝ≥0 → Ω → ℝ := fun r ω => I r ω + (-l) * J r ω with hKdef
  have hK : IsItoIntegral 𝓕 P T S.B (startAt t β) K := by
    have h := Peng1990.SMP.ito_add (fun r => S.meas r) hI (Peng1990.SMP.ito_smul hJ (-l))
    have heq : startAt t β = fun r ω => startAt t α r ω + (-l) * startAt t Z r ω := by
      funext r ω; simp only [startAt, hβdef]; split_ifs <;> ring
    rw [heq]; exact h
  have hαp : IsStronglyProgressive 𝓕 (startAt t α) := hI.1.1
  have hβp : IsStronglyProgressive 𝓕 (startAt t β) := hK.1.1
  have hβ := bmo_comb S t T α Z Ka Kz l hKa hKz hαp hJ.1.1 hα hZ
  have hts' : (t : ℝ) ≤ s := by exact_mod_cast hts
  have hsu' : (s : ℝ) ≤ u := by exact_mod_cast hsu
  have huT' : (u : ℝ) ≤ T := by exact_mod_cast huT
  have htu : t ≤ u := hts.trans hsu
  have htu' : (t : ℝ) ≤ u := by exact_mod_cast htu
  have hIm : ∀ v, Measurable[𝓕 v] (I v) := fun v => (hI.2.1 v).measurable
  have hJm : ∀ v, Measurable[𝓕 v] (J v) := fun v => (hJ.2.1 v).measurable
  have hBm : MeasurableSet B := (𝓕.le s) _ hB
  -- the pieces
  set Aa : ℝ → ℝ → Ω → ℝ := fun x y ω => ∫ r in Icc x y, (α r.toNNReal ω) ^ 2 with hAa
  set Bb : ℝ → ℝ → Ω → ℝ := fun x y ω => ∫ r in Icc x y, (β r.toNNReal ω) ^ 2 with hBb
  set ex2 : Ω → ℝ := fun ω => I s ω - I t ω - (1 / 2) * Aa t s ω -
      (K s ω - K t ω - (1 / 2) * Bb t s ω) with hex2
  set w2 : Ω → ℝ≥0∞ := B.indicator (fun ω => ENNReal.ofReal (Real.exp (ex2 ω))) with hw2
  set Dβu : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (K u ω - K t ω - (1 / 2) * Bb t u ω))
    with hDβu
  set Dβs : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (K s ω - K t ω - (1 / 2) * Bb t s ω))
    with hDβs
  set Yu : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (I T ω - I u ω - (1 / 2) * Aa u T ω))
    with hYu
  set Dαs : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (I s ω - I t ω - (1 / 2) * Aa t s ω))
    with hDαs
  -- measurability
  have hAs : Measurable[𝓕 s] (Aa t s) := (en_meas hαp s).measurable
  have hBs : Measurable[𝓕 s] (Bb t s) := (en_meas hβp s).measurable
  have hBu : Measurable[𝓕 u] (Bb t u) := (en_meas hβp u).measurable
  have hKm : ∀ v, Measurable[𝓕 v] (K v) := fun v => (hK.2.1 v).measurable
  have hex2m : Measurable[𝓕 s] ex2 :=
    (((hIm s).sub ((hIm t).mono (𝓕.mono hts) le_rfl)).sub (measurable_const.mul hAs)).sub
      (((hKm s).sub ((hKm t).mono (𝓕.mono hts) le_rfl)).sub (measurable_const.mul hBs))
  have hw2m : Measurable[𝓕 s] w2 :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hex2m)).indicator hB
  have hDβum : Measurable[𝓕 u] Dβu := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (((hKm u).sub ((hKm t).mono (𝓕.mono htu) le_rfl)).sub (measurable_const.mul hBu)))
  have hDβsm : Measurable[𝓕 s] Dβs := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (((hKm s).sub ((hKm t).mono (𝓕.mono hts) le_rfl)).sub (measurable_const.mul hBs)))
  have hYum : Measurable Yu := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((((hIm T).mono (𝓕.le T) le_rfl).sub ((hIm u).mono (𝓕.le u) le_rfl)).sub
      (measurable_const.mul (rem_real_meas hαp htu'))))
  have hw1m : Measurable[𝓕 u] (fun ω => w2 ω * Dβu ω) :=
    (hw2m.mono (𝓕.mono hsu) le_rfl).mul hDβum
  -- step 1: pathwise bound
  have hpath : ∀ᵐ ω ∂P, B.indicator (fun ω => ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)) *
      ENNReal.ofReal (Real.exp (-l * (J u ω - J s ω) + l * ∫ r in Icc (s : ℝ) u, g r.toNNReal ω)))
        ω ≤ w2 ω * Dβu ω * Yu ω := by
    filter_upwards [sq_int_ae hI.1, sq_int_ae hK.1, hgi] with ω hαi hβi hgω
    by_cases hω : ω ∈ B
    · rw [indicator_of_mem hω, hw2, indicator_of_mem hω]
      have h1 := split_Icc hts' (hsu'.trans huT') hαi
      have h2 := split_Icc hsu' huT' (hαi.mono_set (Icc_subset_Icc hts' le_rfl))
      have h3 := split_Icc hts' hsu' (hβi.mono_set (Icc_subset_Icc le_rfl huT'))
      have hsub : Icc (s : ℝ) u ⊆ Icc (t : ℝ) T := Icc_subset_Icc hts' huT'
      have h4 : ∫ r in Icc (s : ℝ) u, l * g r.toNNReal ω ≤
          ∫ r in Icc (s : ℝ) u, ((1 / 2) * (α r.toNNReal ω) ^ 2 -
            (1 / 2) * (β r.toNNReal ω) ^ 2) := by
        refine setIntegral_mono_on ((hgω.mono_set hsub).const_mul l)
          (((hαi.mono_set hsub).const_mul _).sub ((hβi.mono_set hsub).const_mul _))
          measurableSet_Icc fun r hr => ?_
        have hr0 : (0 : ℝ) ≤ r := le_trans s.2 hr.1
        have h1r : t ≤ r.toNNReal :=
          (Real.le_toNNReal_iff_coe_le hr0).2 (le_trans hts' hr.1)
        have h2r : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 (le_trans hr.2 huT')
        exact hg _ h1r h2r ω
      rw [integral_const_mul, integral_sub ((hαi.mono_set hsub).const_mul _)
        ((hβi.mono_set hsub).const_mul _), integral_const_mul, integral_const_mul] at h4
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      simp only [hex2, hKdef, hAa, hBb] at h1 h2 h3 ⊢
      linarith
    · rw [indicator_of_notMem hω]; exact bot_le
  -- step 2: remove the factor on `[u, T]`
  have hstep2 : ∫⁻ ω, (w2 ω * Dβu ω) * Yu ω ∂P = ∫⁻ ω, w2 ω * Dβu ω ∂P :=
    K2h.mult_eq_of_set hYum (𝓕.le u) (fun A hA =>
      DynPrincipalAgent.HJB.exp_bmo_cond_unit_mean S t T ht α I Ka hα hI u htu huT A hA) hw1m
  -- step 3: the martingale property of the `β`-exponential between `s` and `u`
  have hstep3 : ∫⁻ ω, w2 ω * Dβu ω ∂P = ∫⁻ ω, w2 ω * Dβs ω ∂P := by
    refine mult_eq_two (hDβum.mono (𝓕.le u) le_rfl) (hDβsm.mono (𝓕.le s) le_rfl) (𝓕.le s)
      (fun A hA => ?_) hw2m
    have hu := DynPrincipalAgent.HJB.exp_bmo_mart S t T ht β K _ hβ hK u htu huT A
      ((𝓕.mono hsu) _ hA)
    have hs := DynPrincipalAgent.HJB.exp_bmo_mart S t T ht β K _ hβ hK s hts (hsu.trans huT) A hA
    exact hu.symm.trans hs
  -- step 4: back to `Q(B)`
  have hstep4 : ∫⁻ ω, w2 ω * Dβs ω ∂P = ∫⁻ ω in B, Dαs ω ∂P := by
    rw [← lintegral_indicator hBm]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ B
    · rw [hw2, indicator_of_mem hω, indicator_of_mem hω, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add]
      simp only [hex2, hDαs]; congr 2; ring
    · rw [hw2, indicator_of_notMem hω, indicator_of_notMem hω, zero_mul]
  have hstep5 := DynPrincipalAgent.HJB.exp_bmo_mart S t T ht α I Ka hα hI s hts (hsu.trans huT) B hB
  rw [← lintegral_indicator hBm]
  calc _ ≤ ∫⁻ ω, w2 ω * Dβu ω * Yu ω ∂P := lintegral_mono_ae hpath
    _ = ∫⁻ ω in B, Dαs ω ∂P := by rw [hstep2, hstep3, hstep4]
    _ = _ := hstep5.symm

end Q61a
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace DynPrincipalAgent.HJB
namespace Gir

section Paths
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Joint measurability of a progressive process, read on real times in `[0, T]`. -/
lemma prog_joint {𝓕 : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyProgressive 𝓕 u)
    (T : ℝ≥0) :
    StronglyMeasurable (fun p : ℝ × Ω => u (min p.1.toNNReal T) p.2) := by
  have he : Measurable[borel ℝ |>.prod mΩ, Subtype.instMeasurableSpace.prod (𝓕 T)]
      (fun p : ℝ × Ω => ((⟨min p.1.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic T), p.2)) := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_real_toNNReal.comp measurable_fst).min measurable_const |>.subtype_mk
    · exact measurable_snd.mono le_rfl (𝓕.le T)
  exact (hu T).comp_measurable he

lemma min_toNNReal {T : ℝ≥0} {r : ℝ} (hr : r ≤ T) : min r.toNNReal T = r.toNNReal :=
  min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr)

lemma path_aesm {𝓕 : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyProgressive 𝓕 u)
    (T : ℝ≥0) (a : ℝ) (ω : Ω) :
    AEStronglyMeasurable (fun r : ℝ => u r.toNNReal ω) (volume.restrict (Icc a T)) := by
  have h1 : StronglyMeasurable (fun r : ℝ => u (min r.toNNReal T) ω) :=
    (prog_joint hu T).comp_measurable (measurable_id.prodMk measurable_const)
  refine h1.aestronglyMeasurable.congr ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall fun r hr => by simp only [min_toNNReal hr.2]

/-- A progressive process with `E ∫ₐᵀ |u|² < ∞` has a.s. square-integrable paths on `[a, T]`. -/
lemma ae_lintegral_lt_top {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ}
    (hu : IsStronglyProgressive 𝓕 u) (T : ℝ≥0) (a : ℝ)
    (hfin : ∫⁻ ω, ∫⁻ r in Icc a T, ‖u r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P ≠ ⊤) :
    ∀ᵐ ω ∂P, ∫⁻ r in Icc a T, ‖u r.toNNReal ω‖ₑ ^ 2 ∂volume < ⊤ := by
  have hm : Measurable (fun ω => ∫⁻ r in Icc a T, ‖u (min r.toNNReal T) ω‖ₑ ^ 2 ∂volume) := by
    have := ((prog_joint hu T).measurable.enorm.pow_const 2)
    exact (this.comp measurable_swap).lintegral_prod_right'
  have heq : ∀ ω, ∫⁻ r in Icc a T, ‖u r.toNNReal ω‖ₑ ^ 2 ∂volume =
      ∫⁻ r in Icc a T, ‖u (min r.toNNReal T) ω‖ₑ ^ 2 ∂volume := fun ω =>
    setLIntegral_congr_fun measurableSet_Icc fun r hr => by simp only [min_toNNReal hr.2]
  simp_rw [heq] at hfin ⊢
  exact ae_lt_top hm hfin

lemma memLp_path {u : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {a : ℝ} {ω : Ω}
    (hm : AEStronglyMeasurable (fun r : ℝ => u r.toNNReal ω) (volume.restrict (Icc a T)))
    (hfin : ∫⁻ r in Icc a T, ‖u r.toNNReal ω‖ₑ ^ 2 ∂volume < ⊤) :
    MemLp (fun r : ℝ => u r.toNNReal ω) 2 (volume.restrict (Icc a T)) := by
  refine ⟨hm, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  simpa using hfin

end Paths

section Aux
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma startAt_eq {t : ℝ≥0} (u : ℝ≥0 → Ω → ℝ) {r : ℝ} (hr : (t:ℝ) ≤ r) (ω : Ω) :
    startAt t u r.toNNReal ω = u r.toNNReal ω := by
  have : t ≤ r.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal r (le_trans (NNReal.coe_nonneg t) hr)]; exact hr
  simp [startAt, this]

lemma meas_pathInt {𝓕 : Filtration ℝ≥0 mΩ} {u v : ℝ≥0 → Ω → ℝ}
    (hu : IsStronglyProgressive 𝓕 u) (hv : IsStronglyProgressive 𝓕 v) (T : ℝ≥0) (a : ℝ)
    (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
    StronglyMeasurable (fun ω => ∫ r in Icc a T, F (u r.toNNReal ω, v r.toNNReal ω)) := by
  have hj : StronglyMeasurable (fun p : ℝ × Ω =>
      F (u (min p.1.toNNReal T) p.2, v (min p.1.toNNReal T) p.2)) :=
    hF.comp_stronglyMeasurable ((prog_joint hu T).prodMk (prog_joint hv T))
  have h2 := hj.integral_prod_left' (μ := volume.restrict (Icc a T))
  convert h2 using 1
  funext ω
  refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  simp only [min_toNNReal hr.2]

lemma int_of_lint {P : Measure Ω} {f : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≠ ⊤) : Integrable f P :=
  ⟨hf, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)).2 (lt_top_iff_ne_top.2 h1)⟩

lemma int_eq_one {P : Measure Ω} {f : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P = 1) :
    Integrable f P ∧ ∫ ω, f ω ∂P = 1 := by
  refine ⟨int_of_lint hf h0 (by rw [h1]; exact ENNReal.one_ne_top), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0) hf, h1]
  simp

lemma zero_of_quad {E D : ℝ} (h : ∀ l : ℝ, l * E ≤ l ^ 2 * D) : E = 0 := by
  set L := |D| + 1 with hL
  have hLpos : 0 < L := by positivity
  have hDL : D ≤ L := by rw [hL]; linarith [le_abs_self D]
  have := h (E / (2 * L))
  have h1 : (E / (2 * L)) ^ 2 * D ≤ (E / (2 * L)) ^ 2 * L :=
    mul_le_mul_of_nonneg_left hDL (sq_nonneg _)
  have h2 : E / (2 * L) * E = 2 * ((E / (2 * L)) ^ 2 * L) := by field_simp
  have h3 : 0 ≤ (E / (2 * L)) ^ 2 * L := by positivity
  have h4 : (E / (2 * L)) ^ 2 * L = 0 := by linarith
  have h5 : (E / (2 * L)) ^ 2 = 0 := by
    rcases mul_eq_zero.1 h4 with h | h
    · exact h
    · linarith
  have : E / (2 * L) = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h5
  rcases div_eq_zero_iff.1 this with h | h
  · exact h
  · linarith

lemma enorm_sq_le {x y K l : ℝ} (h : |x| ≤ K * |y|) :
    ‖x + l * y‖ₑ ^ 2 ≤ ENNReal.ofReal ((|K| + |l|) ^ 2) * ‖y‖ₑ ^ 2 := by
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
    ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : |x + l * y| ≤ (|K| + |l|) * |y| := by
    calc |x + l * y| ≤ |x| + |l * y| := abs_add_le _ _
      _ ≤ K * |y| + |l| * |y| := by rw [abs_mul]; linarith
      _ ≤ (|K| + |l|) * |y| := by nlinarith [le_abs_self K, abs_nonneg y]
  calc |x + l * y| ^ 2 ≤ ((|K| + |l|) * |y|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = (|K| + |l|) ^ 2 * |y| ^ 2 := by ring

end Aux

theorem girsanov {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t T : ℝ≥0)
    (ht : t ≤ T) (Z α J I : ℝ≥0 → Ω → ℝ) (K : ℝ)
    (hZ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A)
    (hαZ : ∀ r : ℝ≥0, t ≤ r → r ≤ T → ∀ ω, |α r ω| ≤ K * |Z r ω|)
    (hJ : IsItoIntegral (S.filt t) S.P T S.B (startAt t Z) J)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t α) I) :
    IsProbabilityMeasure (S.P.withDensity fun ω => ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2))) ∧
    Integrable (fun ω => J T ω - J t ω - ∫ r in Icc (t : ℝ) T, Z r.toNNReal ω * α r.toNNReal ω)
      (S.P.withDensity fun ω => ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2))) ∧
    ∫ ω, (J T ω - J t ω - ∫ r in Icc (t : ℝ) T, Z r.toNNReal ω * α r.toNNReal ω)
      ∂(S.P.withDensity fun ω => ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2))) = 0 := by
  have := S.isProb
  set P := S.P
  have ht0 : (0:ℝ) ≤ t := NNReal.coe_nonneg t
  -- the three path functionals
  set a : Ω → ℝ := fun ω => I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2
    with ha
  set b : Ω → ℝ := fun ω => J T ω - J t ω - ∫ r in Icc (t : ℝ) T, Z r.toNNReal ω * α r.toNNReal ω
    with hb
  set c : Ω → ℝ := fun ω => (1 / 2) * ∫ r in Icc (t : ℝ) T, (Z r.toNNReal ω) ^ 2 with hc
  have hc0 : ∀ ω, 0 ≤ c ω := fun ω => mul_nonneg (by norm_num)
    (setIntegral_nonneg measurableSet_Icc fun r _ => sq_nonneg _)
  -- measurability
  have hZp := hJ.1.1
  have hαp := hI.1.1
  have hIm : ∀ s, StronglyMeasurable (I s) := fun s => (hI.2.1 s).mono ((S.filt t).le s)
  have hJm : ∀ s, StronglyMeasurable (J s) := fun s => (hJ.2.1 s).mono ((S.filt t).le s)
  have hαα : StronglyMeasurable (fun ω => ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2) := by
    have := meas_pathInt hαp hαp T t (fun p => p.1 ^ 2) (by fun_prop)
    convert this using 1; funext ω
    exact setIntegral_congr_fun measurableSet_Icc fun r hr => by simp only [startAt_eq α hr.1]
  have hZα : StronglyMeasurable (fun ω => ∫ r in Icc (t : ℝ) T, Z r.toNNReal ω * α r.toNNReal ω) := by
    have := meas_pathInt hZp hαp T t (fun p => p.1 * p.2) (by fun_prop)
    convert this using 1; funext ω
    exact setIntegral_congr_fun measurableSet_Icc fun r hr => by
      simp only [startAt_eq α hr.1, startAt_eq Z hr.1]
  have hZZ : StronglyMeasurable (fun ω => ∫ r in Icc (t : ℝ) T, (Z r.toNNReal ω) ^ 2) := by
    have := meas_pathInt hZp hZp T t (fun p => p.1 ^ 2) (by fun_prop)
    convert this using 1; funext ω
    exact setIntegral_congr_fun measurableSet_Icc fun r hr => by simp only [startAt_eq Z hr.1]
  have ham : StronglyMeasurable a := ((hIm T).sub (hIm t)).sub (hαα.const_mul _)
  have hbm : StronglyMeasurable b := ((hJm T).sub (hJm t)).sub hZα
  have hcm : StronglyMeasurable c := hZZ.const_mul _
  -- a.s. square integrability of the paths
  have hZfin : ∀ᵐ ω ∂P, ∫⁻ r in Icc (t:ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume < ⊤ := by
    have h1 := hZ t le_rfl ht Set.univ MeasurableSet.univ
    rw [Measure.restrict_univ] at h1
    have h2 : ∫⁻ ω, ∫⁻ r in Icc (t:ℝ) T, ‖startAt t Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _))
        (le_trans (le_of_eq ?_) h1)
      refine lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      rw [startAt_eq Z hr.1]
    filter_upwards [ae_lintegral_lt_top hZp T t h2] with ω hω
    refine lt_of_le_of_lt (le_of_eq ?_) hω
    refine setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    rw [startAt_eq Z hr.1]
  have hpath : ∀ᵐ ω ∂P, MemLp (fun r : ℝ => Z r.toNNReal ω) 2 (volume.restrict (Icc (t:ℝ) T)) ∧
      MemLp (fun r : ℝ => α r.toNNReal ω) 2 (volume.restrict (Icc (t:ℝ) T)) := by
    filter_upwards [hZfin] with ω hω
    have hZm : AEStronglyMeasurable (fun r : ℝ => Z r.toNNReal ω) (volume.restrict (Icc (t:ℝ) T)) :=
      (path_aesm hZp T t ω).congr ((ae_restrict_iff' measurableSet_Icc).2
        (Filter.Eventually.of_forall fun r hr => startAt_eq Z hr.1 ω))
    have hαm : AEStronglyMeasurable (fun r : ℝ => α r.toNNReal ω) (volume.restrict (Icc (t:ℝ) T)) :=
      (path_aesm hαp T t ω).congr ((ae_restrict_iff' measurableSet_Icc).2
        (Filter.Eventually.of_forall fun r hr => startAt_eq α hr.1 ω))
    have hZL := memLp_path hZm hω
    refine ⟨hZL, ?_⟩
    refine (hZL.const_mul K).of_le hαm ((ae_restrict_iff' measurableSet_Icc).2
      (Filter.Eventually.of_forall fun r hr => ?_))
    have hr0 : (0:ℝ) ≤ r := le_trans ht0 hr.1
    have h1 : t ≤ r.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr0]; exact hr.1
    have h2 : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hr.2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact le_trans (hαZ _ h1 h2 ω) (mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg _))
  -- the perturbed exponents
  have hfam : ∀ l : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (a ω + l * b ω - l ^ 2 * c ω)) ∂P = 1 := by
    intro l
    have hβ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
        ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω + l * Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P
          ≤ ENNReal.ofReal ((|K| + |l|) ^ 2 * K) * P A := by
      intro s h1 h2 A hA
      calc ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω + l * Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P
          ≤ ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T,
              ENNReal.ofReal ((|K| + |l|) ^ 2) * ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P := by
            refine lintegral_mono fun ω => setLIntegral_mono' measurableSet_Icc fun r hr => ?_
            have hr0 : (0:ℝ) ≤ r := le_trans (NNReal.coe_nonneg s) hr.1
            have hs1 : t ≤ r.toNNReal := by
              rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr0]
              exact le_trans (by exact_mod_cast h1) hr.1
            exact enorm_sq_le (hαZ _ hs1 (Real.toNNReal_le_iff_le_coe.2 hr.2) ω)
        _ = ENNReal.ofReal ((|K| + |l|) ^ 2) *
              ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P := by
            simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal ((|K| + |l|) ^ 2) * (ENNReal.ofReal K * P A) := by
            gcongr; exact hZ s h1 h2 A hA
        _ = ENNReal.ofReal ((|K| + |l|) ^ 2 * K) * P A := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have hIl : IsItoIntegral (S.filt t) P T S.B
        (startAt t (fun s ω => α s ω + l * Z s ω)) (fun s ω => I s ω + l * J s ω) := by
      have h := Peng1990.SMP.ito_add S.meas hI (Peng1990.SMP.ito_smul hJ l)
      convert h using 1
      funext s ω
      simp only [startAt]
      split_ifs <;> simp
    have h1 := exp_bmo_unit_mean S t T ht (fun s ω => α s ω + l * Z s ω)
      (fun s ω => I s ω + l * J s ω) ((|K| + |l|) ^ 2 * K) hβ hIl
    rw [← h1]
    refine lintegral_congr_ae ?_
    filter_upwards [hpath] with ω ⟨hZL, hαL⟩
    have i1 := hαL.integrable_sq
    have i2 : Integrable (fun r : ℝ => Z r.toNNReal ω * α r.toNNReal ω)
        (volume.restrict (Icc (t:ℝ) T)) := hZL.integrable_mul hαL
    have i3 := hZL.integrable_sq
    have e1 : ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω + l * Z r.toNNReal ω) ^ 2 =
        (∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2) +
          2 * l * (∫ r in Icc (t : ℝ) T, Z r.toNNReal ω * α r.toNNReal ω) +
          l ^ 2 * ∫ r in Icc (t : ℝ) T, (Z r.toNNReal ω) ^ 2 := by
      have hf : (fun r : ℝ => (α r.toNNReal ω + l * Z r.toNNReal ω) ^ 2) = fun r =>
          ((α r.toNNReal ω) ^ 2 + (2 * l) * (Z r.toNNReal ω * α r.toNNReal ω)) +
            l ^ 2 * (Z r.toNNReal ω) ^ 2 := by funext r; ring
      have j1 : Integrable (fun r : ℝ => (α r.toNNReal ω) ^ 2 + (2 * l) *
          (Z r.toNNReal ω * α r.toNNReal ω)) (volume.restrict (Icc (t:ℝ) T)) := i1.add (i2.const_mul _)
      have j2 : Integrable (fun r : ℝ => (2 * l) * (Z r.toNNReal ω * α r.toNNReal ω))
          (volume.restrict (Icc (t:ℝ) T)) := i2.const_mul _
      have j3 : Integrable (fun r : ℝ => l ^ 2 * (Z r.toNNReal ω) ^ 2)
          (volume.restrict (Icc (t:ℝ) T)) := i3.const_mul _
      rw [hf, integral_add j1 j3, integral_add i1 j2, integral_const_mul, integral_const_mul]
    have key : a ω + l * b ω - l ^ 2 * c ω = I T ω + l * J T ω - (I t ω + l * J t ω) -
        1 / 2 * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω + l * Z r.toNNReal ω) ^ 2 := by
      rw [e1]; simp only [ha, hb, hc]; ring
    rw [key]
  -- K2: finiteness of E[e^a c]
  have hK2 := exp_bmo_energy S t T ht Z α I K hZ hJ.1 hαZ hI
  have hac_fin : ∫⁻ ω, ENNReal.ofReal (Real.exp (a ω) * c ω) ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top hK2.ne (lintegral_mono_ae ?_)
    filter_upwards [hpath] with ω ⟨hZL, _⟩
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    gcongr
    have : ∫⁻ r in Icc (t : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume =
        ENNReal.ofReal (∫ r in Icc (t : ℝ) T, (Z r.toNNReal ω) ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hZL.integrable_sq
        (Filter.Eventually.of_forall fun r => sq_nonneg _)]
      refine lintegral_congr fun r => ?_
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [this]
    apply ENNReal.ofReal_le_ofReal
    simp only [hc]
    have := setIntegral_nonneg (μ := volume) measurableSet_Icc
      (fun r (_ : r ∈ Icc (t:ℝ) T) => sq_nonneg (Z r.toNNReal ω))
    linarith
  -- integrability facts under P
  have hexpm : ∀ l : ℝ, StronglyMeasurable (fun ω => Real.exp (a ω + l * b ω - l ^ 2 * c ω)) :=
    fun l => (ham.add (hbm.const_mul l) |>.sub (hcm.const_mul _)).comp_measurable
      measurable_id |> fun h => Real.continuous_exp.comp_stronglyMeasurable h
  have hexp : ∀ l : ℝ, Integrable (fun ω => Real.exp (a ω + l * b ω - l ^ 2 * c ω)) P ∧
      ∫ ω, Real.exp (a ω + l * b ω - l ^ 2 * c ω) ∂P = 1 :=
    fun l => int_eq_one (hexpm l).aestronglyMeasurable (fun _ => (Real.exp_pos _).le) (hfam l)
  have hea : Integrable (fun ω => Real.exp (a ω)) P := by
    have := (hexp 0).1; simpa using this
  have hec : Integrable (fun ω => Real.exp (a ω) * c ω) P :=
    int_of_lint ((Real.continuous_exp.comp_stronglyMeasurable ham).mul hcm).aestronglyMeasurable
      (fun ω => mul_nonneg (Real.exp_pos _).le (hc0 ω)) hac_fin
  have heb : Integrable (fun ω => Real.exp (a ω) * b ω) P := by
    refine Integrable.mono' (((hexp 1).1.add (hexp (-1)).1).add hec)
      ((Real.continuous_exp.comp_stronglyMeasurable ham).mul hbm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    have e1 := Real.add_one_le_exp (b ω - c ω)
    have e2 := Real.add_one_le_exp (-b ω - c ω)
    have ea := Real.exp_pos (a ω)
    have q1 : Real.exp (a ω + 1 * b ω - 1 ^ 2 * c ω) = Real.exp (a ω) * Real.exp (b ω - c ω) := by
      rw [← Real.exp_add]; ring_nf
    have q2 : Real.exp (a ω + (-1) * b ω - (-1) ^ 2 * c ω) =
        Real.exp (a ω) * Real.exp (-b ω - c ω) := by
      rw [← Real.exp_add]; ring_nf
    simp only [Pi.add_apply, q1, q2, Real.norm_eq_abs, abs_mul, abs_of_pos ea]
    have hc' := hc0 ω
    rcases le_total 0 (b ω) with hb0 | hb0
    · rw [abs_of_nonneg hb0]; nlinarith [mul_le_mul_of_nonneg_left e1 ea.le,
        mul_nonneg ea.le (Real.exp_pos (-b ω - c ω)).le]
    · rw [abs_of_nonpos hb0]; nlinarith [mul_le_mul_of_nonneg_left e2 ea.le,
        mul_nonneg ea.le (Real.exp_pos (b ω - c ω)).le]
  -- the measure change
  set ρ : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (a ω)) with hρ
  have hρm : Measurable ρ := (Real.continuous_exp.comp_stronglyMeasurable ham).measurable.ennreal_ofReal
  have hρlt : ∀ᵐ ω ∂P, ρ ω < ⊤ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hρr : ∀ ω, (ρ ω).toReal = Real.exp (a ω) := fun ω => ENNReal.toReal_ofReal (Real.exp_pos _).le
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have := hfam 0; simpa using this
  · rw [integrable_withDensity_iff hρm hρlt]
    simp only [hρr]
    exact heb.congr (Filter.Eventually.of_forall fun ω => mul_comm _ _)
  · rw [integral_withDensity_eq_integral_toReal_smul hρm hρlt]
    simp only [hρr, smul_eq_mul]
    apply zero_of_quad (D := ∫ ω, Real.exp (a ω) * c ω ∂P)
    intro l
    have hle : ∫ ω, Real.exp (a ω) * (1 + l * b ω - l ^ 2 * c ω) ∂P ≤ 1 := by
      refine le_trans (integral_mono ((hea.add (heb.const_mul l)).sub (hec.const_mul (l ^ 2)) |>.congr
        (Filter.Eventually.of_forall fun ω => by simp only [Pi.add_apply, Pi.sub_apply]; ring))
        (hexp l).1 fun ω => ?_) (le_of_eq (hexp l).2)
      have := Real.add_one_le_exp (l * b ω - l ^ 2 * c ω)
      have ea := Real.exp_pos (a ω)
      calc Real.exp (a ω) * (1 + l * b ω - l ^ 2 * c ω)
          ≤ Real.exp (a ω) * Real.exp (l * b ω - l ^ 2 * c ω) := by
            apply mul_le_mul_of_nonneg_left _ ea.le; linarith
        _ = Real.exp (a ω + l * b ω - l ^ 2 * c ω) := by rw [← Real.exp_add]; ring_nf
    have h0 : ∫ ω, Real.exp (a ω) ∂P = 1 := by have := (hexp 0).2; simpa using this
    have heq : ∫ ω, Real.exp (a ω) * (1 + l * b ω - l ^ 2 * c ω) ∂P =
        ∫ ω, Real.exp (a ω) ∂P + l * ∫ ω, Real.exp (a ω) * b ω ∂P -
          l ^ 2 * ∫ ω, Real.exp (a ω) * c ω ∂P := by
      have j1 : Integrable (fun ω => Real.exp (a ω) + l * (Real.exp (a ω) * b ω)) P :=
        hea.add (heb.const_mul l)
      have j2 : Integrable (fun ω => l * (Real.exp (a ω) * b ω)) P := heb.const_mul l
      have j3 : Integrable (fun ω => l ^ 2 * (Real.exp (a ω) * c ω)) P := hec.const_mul _
      rw [show (fun ω => Real.exp (a ω) * (1 + l * b ω - l ^ 2 * c ω)) = fun ω =>
          (Real.exp (a ω) + l * (Real.exp (a ω) * b ω)) - l ^ 2 * (Real.exp (a ω) * c ω) from by
            funext ω; ring,
        integral_sub j1 j3, integral_add hea j2, integral_const_mul, integral_const_mul]
    rw [h0] at heq
    have h2 : ∫ ω, b ω * Real.exp (a ω) ∂P = ∫ ω, Real.exp (a ω) * b ω ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)
    simp only [hb] at h2 ⊢
    rw [show (fun ω => Real.exp (a ω) * (J T ω - J t ω -
        ∫ r in Icc (t : ℝ) T, Z r.toNNReal ω * α r.toNNReal ω)) = fun ω => Real.exp (a ω) * b ω from rfl]
    linarith

end Gir
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace StopS

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma tsub_le_sq_div {x c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤) : x - c ≤ x ^ 2 / c := by
  rcases le_total x c with h | h
  · rw [tsub_eq_zero_of_le h]; exact bot_le
  · refine tsub_le_self.trans ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hct), sq]
    exact mul_le_mul' le_rfl h

/-- **Convergence of integrals under an `L²` bound.** If `X_k → Y` a.e., `∫ X_k = a` for all `k`,
and `∫ X_k² ≤ C < ∞`, then `∫ Y = a` (finite measure). -/
lemma lint_lim_of_L2 {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ≥0∞} {Y : Ω → ℝ≥0∞}
    (hX : ∀ k, Measurable (X k))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Y ω))) {a C : ℝ≥0∞}
    (h1 : ∀ k, ∫⁻ ω, X k ω ∂μ = a) (h2 : ∀ k, ∫⁻ ω, X k ω ^ 2 ∂μ ≤ C) (hC : C ≠ ⊤) :
    ∫⁻ ω, Y ω ∂μ = a := by
  apply le_antisymm
  · calc ∫⁻ ω, Y ω ∂μ = ∫⁻ ω, liminf (fun k => X k ω) atTop ∂μ :=
          lintegral_congr_ae (hlim.mono fun ω h => h.liminf_eq.symm)
      _ ≤ liminf (fun k => ∫⁻ ω, X k ω ∂μ) atTop := lintegral_liminf_le hX
      _ = a := by simp only [h1, liminf_const]
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    set c : ℝ≥0∞ := C / ε + 1 with hcdef
    have hc0 : c ≠ 0 := by simp [hcdef]
    have hct : c ≠ ⊤ := by
      simp only [hcdef, ne_eq, ENNReal.add_eq_top, ENNReal.one_ne_top, or_false]
      exact ENNReal.div_ne_top hC (by exact_mod_cast hε.ne')
    have hCc : C / c ≤ ε := by
      rw [ENNReal.div_le_iff hc0 hct]
      calc C = (ε : ℝ≥0∞) * (C / ε) := by
              rw [ENNReal.mul_div_cancel (by exact_mod_cast hε.ne') ENNReal.coe_ne_top]
        _ ≤ ε * c := mul_le_mul' le_rfl le_self_add
    -- truncation
    have hk : ∀ k, a ≤ ∫⁻ ω, min (X k ω) c ∂μ + C / c := by
      intro k
      calc a = ∫⁻ ω, X k ω ∂μ := (h1 k).symm
        _ = ∫⁻ ω, (min (X k ω) c + (X k ω - c)) ∂μ := by
            congr 1; funext ω
            rcases le_total (X k ω) c with h | h
            · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
            · rw [min_eq_right h, add_tsub_cancel_of_le h]
        _ = ∫⁻ ω, min (X k ω) c ∂μ + ∫⁻ ω, (X k ω - c) ∂μ :=
            lintegral_add_left ((hX k).min measurable_const) _
        _ ≤ ∫⁻ ω, min (X k ω) c ∂μ + ∫⁻ ω, X k ω ^ 2 / c ∂μ :=
            add_le_add le_rfl (lintegral_mono fun ω => tsub_le_sq_div hc0 hct)
        _ ≤ ∫⁻ ω, min (X k ω) c ∂μ + C / c := by
            refine add_le_add le_rfl ?_
            simp_rw [div_eq_mul_inv]
            rw [lintegral_mul_const _ ((hX k).pow_const 2)]
            exact mul_le_mul' (h2 k) le_rfl
    have hdc : Tendsto (fun k => ∫⁻ ω, min (X k ω) c ∂μ) atTop (𝓝 (∫⁻ ω, min (Y ω) c ∂μ)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun _ => c)
        (fun k => (hX k).min measurable_const) (fun k => Eventually.of_forall fun ω => min_le_right _ _)
        ?_ (hlim.mono fun ω h => h.min tendsto_const_nhds)
      rw [lintegral_const]; exact ENNReal.mul_ne_top hct (measure_ne_top _ _)
    have hlimit : a ≤ ∫⁻ ω, min (Y ω) c ∂μ + C / c :=
      ge_of_tendsto' (hdc.add tendsto_const_nhds) hk
    calc a ≤ ∫⁻ ω, min (Y ω) c ∂μ + C / c := hlimit
      _ ≤ ∫⁻ ω, Y ω ∂μ + ε := add_le_add (lintegral_mono fun ω => min_le_left _ _) hCc

/-- **Martingale property of the exponential density at a finite-valued time.** Let `σ ∈ [t, T]`
take finitely many values and `A` be such that `A ∩ {σ = s} ∈ 𝓕^t_s` for `s < T`. Then
`∫_A Z_T = ∫_A Z_σ` for the exponential density `Z_u = exp(I_u − I_t − ½∫_t^u β²)`. -/
theorem grid_mart (S : Setting Ω) {t T : ℝ≥0} (ht : t ≤ T) (β I : ℝ≥0 → Ω → ℝ) (K : ℝ)
    (hβ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I)
    {σ : Ω → ℝ≥0} (hσm : Measurable σ) (hσ : ∀ ω, t ≤ σ ω ∧ σ ω ≤ T) (hfin : (range σ).Finite)
    {A : Set Ω} (hA : MeasurableSet A)
    (hAs : ∀ s : ℝ≥0, s < T → MeasurableSet[S.filt t s] (A ∩ {ω | σ ω = s})) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂S.P =
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp
      (I (σ ω) ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) (σ ω), (β r.toNNReal ω) ^ 2)) ∂S.P := by
  have hU : A = ⋃ s ∈ hfin.toFinset, A ∩ {ω | σ ω = s} := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq, Finite.mem_toFinset, mem_range,
      exists_prop]
    exact ⟨fun h => ⟨σ ω, ⟨ω, rfl⟩, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
  have hd : (↑hfin.toFinset : Set ℝ≥0).PairwiseDisjoint fun s => A ∩ {ω | σ ω = s} := by
    intro a _ b _ hab
    refine Set.disjoint_left.2 fun ω h1 h2 => hab ?_
    exact h1.2.symm.trans h2.2
  have hm : ∀ s ∈ hfin.toFinset, MeasurableSet (A ∩ {ω | σ ω = s}) := fun s _ =>
    hA.inter (hσm (measurableSet_singleton s))
  rw [hU, lintegral_biUnion_finset hd hm, lintegral_biUnion_finset hd hm]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨ω0, hω0⟩ := (Finite.mem_toFinset _).1 hs
  have hts : t ≤ s := hω0 ▸ (hσ ω0).1
  have hsT : s ≤ T := hω0 ▸ (hσ ω0).2
  rcases eq_or_lt_of_le hsT with h | h
  · refine setLIntegral_congr_fun (hm s hs) fun ω hω => ?_
    rw [hω.2, h]
  · rw [exp_bmo_mart S t T ht β I K hβ hI s hts hsT _ (hAs s h)]
    refine setLIntegral_congr_fun (hm s hs) fun ω hω => ?_
    rw [hω.2]

/-- Dyadic approximation from strictly above, capped at `T`: `min T ((⌊2^k u⌋ + 1)/2^k)`. -/
noncomputable def up (k : ℕ) (T u : ℝ≥0) : ℝ≥0 :=
  min T (((⌊(2 : ℝ≥0) ^ k * u⌋₊ : ℝ≥0) + 1) / 2 ^ k)

lemma up_gt (k : ℕ) (u : ℝ≥0) : u < (((⌊(2 : ℝ≥0) ^ k * u⌋₊ : ℝ≥0) + 1) / 2 ^ k) := by
  have h2 : (0 : ℝ≥0) < 2 ^ k := pow_pos two_pos k
  rw [lt_div_iff₀ h2, mul_comm]
  exact Nat.lt_floor_add_one _

lemma up_ge {k : ℕ} {T u : ℝ≥0} (huT : u ≤ T) : u ≤ up k T u :=
  le_min huT (up_gt k u).le

lemma up_le (k : ℕ) (T u : ℝ≥0) : up k T u ≤ T := min_le_left _ _

lemma up_le_add (k : ℕ) (T u : ℝ≥0) : up k T u ≤ u + 1 / 2 ^ k := by
  have h2 : (0 : ℝ≥0) < 2 ^ k := pow_pos two_pos k
  refine (min_le_right _ _).trans ?_
  rw [div_le_iff₀ h2, add_mul, one_div, inv_mul_cancel₀ h2.ne', mul_comm u]
  exact add_le_add (Nat.floor_le bot_le) le_rfl

lemma up_tendsto {T u : ℝ≥0} (huT : u ≤ T) : Tendsto (fun k => up k T u) atTop (𝓝 u) := by
  have h1 : Tendsto (fun k : ℕ => u + 1 / (2 : ℝ≥0) ^ k) atTop (𝓝 u) := by
    have : Tendsto (fun k : ℕ => (1 / 2 : ℝ≥0) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one bot_le (by norm_num)
    simpa [one_div, inv_pow] using tendsto_const_nhds.add this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
    (fun k => up_ge huT) (fun k => up_le_add k T u)

lemma up_meas (k : ℕ) (T : ℝ≥0) : Measurable (up k T) := by
  unfold up
  refine measurable_const.min ?_
  exact (((measurable_from_nat (f := fun n : ℕ => (n : ℝ≥0))).comp
    (measurable_const.mul measurable_id).nat_floor).add measurable_const).div_const _

lemma up_range {k : ℕ} {T u : ℝ≥0} (huT : u ≤ T) :
    up k T u ∈ (fun m : ℕ => min T (((m : ℝ≥0) + 1) / 2 ^ k)) '' Iic ⌊(2 : ℝ≥0) ^ k * T⌋₊ :=
  ⟨⌊(2 : ℝ≥0) ^ k * u⌋₊, Nat.floor_mono (mul_le_mul' le_rfl huT), rfl⟩

lemma up_eq_iff {k : ℕ} {T u s : ℝ≥0} (hs : s < T) :
    up k T u = s ↔ u < s ∧ up k T (min u s) = s := by
  constructor
  · intro h
    have hlt : up k T u < T := h ▸ hs
    have hx : up k T u = ((⌊(2 : ℝ≥0) ^ k * u⌋₊ : ℝ≥0) + 1) / 2 ^ k := by
      unfold up at hlt ⊢
      exact min_eq_right (le_of_lt (lt_of_not_ge fun h' => by rw [min_eq_left h'] at hlt; exact lt_irrefl _ hlt))
    have hus : u < s := by rw [← h, hx]; exact up_gt k u
    exact ⟨hus, by rw [min_eq_left hus.le]; exact h⟩
  · rintro ⟨h1, h2⟩
    rwa [min_eq_left h1.le] at h2

/-- The exponential density `Z_u = exp(I_u − I_t − ½∫_t^u β²)`. -/
noncomputable def Zd (β I : ℝ≥0 → Ω → ℝ) (t u : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (I u ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) u, (β r.toNNReal ω) ^ 2))

lemma Zd_meas (S : Setting Ω) {t T : ℝ≥0} {β I : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I) (s : ℝ≥0) :
    Measurable (Zd β I t s) := by
  have h1 : Measurable (I s) := ((hI.2.1 s).mono ((S.filt t).le s)).measurable
  have h2 : Measurable (I t) := ((hI.2.1 t).mono ((S.filt t).le t)).measurable
  have h3 : Measurable (fun ω => ∫ r in Icc (t : ℝ) s, (β r.toNNReal ω) ^ 2) :=
    ((Q61a.en_meas hI.1.1 s).mono ((S.filt t).le s)).measurable
  exact ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp ((h1.sub h2).sub (measurable_const.mul h3)))

lemma Zd_meas_comp (S : Setting Ω) {t T : ℝ≥0} {β I : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I) {σ : Ω → ℝ≥0}
    (hσm : Measurable σ) (hfin : (range σ).Finite) :
    Measurable (fun ω => Zd β I t (σ ω) ω) := by
  have heq : (fun ω => Zd β I t (σ ω) ω) =
      fun ω => ∑ s ∈ hfin.toFinset, ({ω | σ ω = s}).indicator (Zd β I t s) ω := by
    funext ω
    rw [Finset.sum_eq_single (σ ω)]
    · rw [indicator_of_mem (show ω ∈ {ω' | σ ω' = σ ω} from rfl)]
    · intro b _ hb
      exact indicator_of_notMem (fun h => hb h.symm) _
    · intro h; exact absurd ((Finite.mem_toFinset hfin).2 (mem_range_self ω)) h
  rw [heq]
  exact Finset.measurable_sum _ fun s _ =>
    (Zd_meas S hI s).indicator (hσm (measurableSet_singleton s))

lemma energy_le {β : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {Λ : ℝ} (hb : ∀ s ≤ T, ∀ ω, |β s ω| ≤ Λ)
    {t u : ℝ≥0} (huT : u ≤ T) (ω : Ω) :
    ∫ r in Icc (t : ℝ) u, (β r.toNNReal ω) ^ 2 ≤ Λ ^ 2 * T := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (t : ℝ) u)
    (f := fun r => (β r.toNNReal ω) ^ 2) (C := Λ ^ 2) measure_Icc_lt_top (fun r hr => by
      have hr' : r.toNNReal ≤ T := by
        rw [Real.toNNReal_le_iff_le_coe]; exact hr.2.trans (by exact_mod_cast huT)
      have := hb _ hr' ω
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2)
  have hv : volume.real (Icc (t : ℝ) u) ≤ T := by
    rw [Real.volume_real_Icc]
    have : (u : ℝ) ≤ T := by exact_mod_cast huT
    have : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
    exact max_le (by linarith) (NNReal.coe_nonneg T)
  have hΛ : 0 ≤ Λ ^ 2 := sq_nonneg Λ
  calc ∫ r in Icc (t : ℝ) u, (β r.toNNReal ω) ^ 2
      ≤ ‖∫ r in Icc (t : ℝ) u, (β r.toNNReal ω) ^ 2‖ := Real.le_norm_self _
    _ ≤ Λ ^ 2 * volume.real (Icc (t : ℝ) u) := h
    _ ≤ Λ ^ 2 * T := mul_le_mul_of_nonneg_left hv hΛ

lemma Zd_sq_le {β I : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {Λ : ℝ} (hb : ∀ s ≤ T, ∀ ω, |β s ω| ≤ Λ)
    {t u : ℝ≥0} (huT : u ≤ T) (ω : Ω) :
    Zd β I t u ω ^ 2 ≤ ENNReal.ofReal (Real.exp (Λ ^ 2 * T)) *
      Zd (fun s ω => 2 * β s ω) (fun s ω => 2 * I s ω) t u ω := by
  unfold Zd
  set E := ∫ r in Icc (t : ℝ) u, (β r.toNNReal ω) ^ 2 with hE
  have h4 : ∫ r in Icc (t : ℝ) u, (2 * β r.toNNReal ω) ^ 2 = 4 * E := by
    rw [hE, ← integral_const_mul]; congr 1; funext r; ring
  rw [h4, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, ← Real.exp_nat_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.exp_le_exp]
  have := energy_le (t := t) hb huT ω
  rw [← hE] at this
  push_cast
  nlinarith

lemma Zd_cont (S : Setting Ω) {t T : ℝ≥0} (htT : t ≤ T) {β I : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I) {Λ : ℝ}
    (hb : ∀ s ≤ T, ∀ ω, |β s ω| ≤ Λ) (ω : Ω)
    (hc : ContinuousOn (fun s => I s ω) (Icc t T)) :
    ContinuousOn (fun u => Zd β I t u ω) (Icc t T) := by
  have haesm : AEStronglyMeasurable (fun r : ℝ => (β r.toNNReal ω) ^ 2)
      (volume.restrict (Icc (t : ℝ) T)) := by
    have h0 := Gir.path_aesm hI.1.1 T t ω
    refine (h0.congr ?_).pow 2
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun r hr => by
      simp only [startAt]
      rw [if_pos ((Real.le_toNNReal_iff_coe_le ((NNReal.coe_nonneg t).trans hr.1)).2 hr.1)]
  have hint : IntegrableOn (fun r : ℝ => (β r.toNNReal ω) ^ 2) (Icc (t : ℝ) T) := by
    refine Integrable.of_bound haesm (Λ ^ 2) ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun r hr => ?_
    have hr' : r.toNNReal ≤ T := by rw [Real.toNNReal_le_iff_le_coe]; exact hr.2
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb _ hr' ω) 2
  have hint' : IntegrableOn (fun r : ℝ => (β r.toNNReal ω) ^ 2) (uIcc (t : ℝ) T) := by
    rw [uIcc_of_le (by exact_mod_cast htT)]; exact hint
  have hprim := intervalIntegral.continuousOn_primitive_interval hint'
  rw [uIcc_of_le (by exact_mod_cast htT)] at hprim
  have hprim' : ContinuousOn (fun s : ℝ≥0 => ∫ r in (t : ℝ)..s, (β r.toNNReal ω) ^ 2) (Icc t T) :=
    hprim.comp NNReal.continuous_coe.continuousOn fun s hs =>
      ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩
  have heq : EqOn (fun s : ℝ≥0 => ∫ r in (t : ℝ)..s, (β r.toNNReal ω) ^ 2)
      (fun s : ℝ≥0 => ∫ r in Icc (t : ℝ) s, (β r.toNNReal ω) ^ 2) (Icc t T) := by
    intro s hs
    simp only
    rw [intervalIntegral.integral_of_le (by exact_mod_cast hs.1), integral_Icc_eq_integral_Ioc]
  have hc2 := hprim'.congr heq.symm
  have h3 : ContinuousOn (fun u : ℝ≥0 => I u ω - I t ω -
      (1 / 2) * ∫ r in Icc (t : ℝ) u, (β r.toNNReal ω) ^ 2) (Icc t T) :=
    (hc.sub continuousOn_const).sub (continuousOn_const.mul hc2)
  exact ENNReal.continuous_ofReal.comp_continuousOn h3.rexp

lemma lenergy_le {γ : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {L : ℝ} (hb : ∀ s ≤ T, ∀ ω, |γ s ω| ≤ L)
    {a : ℝ} (ha : 0 ≤ a) (ω : Ω) :
    ∫⁻ r in Icc a T, ‖γ r.toNNReal ω‖ₑ ^ 2 ≤ ENNReal.ofReal (L ^ 2 * T) := by
  calc ∫⁻ r in Icc a T, ‖γ r.toNNReal ω‖ₑ ^ 2 ≤ ∫⁻ r in Icc a T, ENNReal.ofReal (L ^ 2) :=
        setLIntegral_mono measurable_const fun r hr => by
          have hr' : r.toNNReal ≤ T := by rw [Real.toNNReal_le_iff_le_coe]; exact hr.2
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hb _ hr' ω) 2)
    _ = ENNReal.ofReal (L ^ 2) * ENNReal.ofReal (T - a) := by
        rw [setLIntegral_const, Real.volume_Icc]
    _ ≤ ENNReal.ofReal (L ^ 2) * ENNReal.ofReal T :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
    _ = ENNReal.ofReal (L ^ 2 * T) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg L)]

lemma bmo_of_bound (S : Setting Ω) {t T : ℝ≥0} {γ : ℝ≥0 → Ω → ℝ} {L : ℝ}
    (hb : ∀ s ≤ T, ∀ ω, |γ s ω| ≤ L) :
    ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ B : Set Ω, MeasurableSet[S.filt t s] B →
      ∫⁻ ω in B, ∫⁻ r in Icc (s : ℝ) T, ‖γ r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal (L ^ 2 * T) * S.P B := by
  intro s _ _ B _
  calc ∫⁻ ω in B, ∫⁻ r in Icc (s : ℝ) T, ‖γ r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
      ≤ ∫⁻ ω in B, ENNReal.ofReal (L ^ 2 * T) ∂S.P :=
        lintegral_mono fun ω => lenergy_le hb (NNReal.coe_nonneg s) ω
    _ = ENNReal.ofReal (L ^ 2 * T) * S.P B := by rw [setLIntegral_const]

/-- **Optional stopping for the exponential density at an optional time.** Let `|β| ≤ Λ` on
`[0, T]`, `I = ∫ β 1_{[t,T]} dB` with a.s. continuous paths on `[t, T]`, and let `τ ∈ [t, T]` be an
`𝔽^t`-optional time. Then for every `A ∈ 𝓕^t_{τ+}` (i.e. `A ∩ {τ < s} ∈ 𝓕^t_s` for all `s`),
`∫_A Z_T dℙ = ∫_A Z_τ dℙ`, where `Z_u = exp(I_u − I_t − ½ ∫_t^u β²)`. -/
theorem optional_mart (S : Setting Ω) {t T : ℝ≥0} (ht : t ≤ T) (β I : ℝ≥0 → Ω → ℝ) {Λ : ℝ}
    (hb : ∀ s ≤ T, ∀ ω, |β s ω| ≤ Λ)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t T))
    {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s})
    (hτb : ∀ ω, t ≤ τ ω ∧ τ ω ≤ T)
    {A : Set Ω} (hA : ∀ s, MeasurableSet[S.filt t s] (A ∩ {ω | τ ω < s})) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂S.P =
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp
      (I (τ ω) ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) (τ ω), (β r.toNNReal ω) ^ 2)) ∂S.P := by
  have := S.isProb
  change ∫⁻ ω in A, Zd β I t T ω ∂S.P = ∫⁻ ω in A, Zd β I t (τ ω) ω ∂S.P
  have hτm : Measurable τ := measurable_of_Iio fun s => (S.filt t).le s _ (hτ s)
  have hAm : MeasurableSet A := by
    have : A = A ∩ {ω | τ ω < T + 1} := by
      ext ω
      simp only [mem_inter_iff, mem_setOf_eq, iff_self_and]
      intro _; exact lt_of_le_of_lt (hτb ω).2 (lt_add_one T)
    rw [this]; exact (S.filt t).le (T + 1) _ (hA (T + 1))
  set σ : ℕ → Ω → ℝ≥0 := fun k ω => up k T (τ ω) with hσ
  have hσm : ∀ k, Measurable (σ k) := fun k => (up_meas k T).comp hτm
  have hσb : ∀ k ω, t ≤ σ k ω ∧ σ k ω ≤ T := fun k ω =>
    ⟨(hτb ω).1.trans (up_ge (hτb ω).2), up_le k T _⟩
  have hfin : ∀ k, (range (σ k)).Finite := fun k =>
    ((finite_Iic _).image _).subset (by rintro _ ⟨ω, rfl⟩; exact up_range (hτb ω).2)
  have hAs : ∀ k (B : Set Ω), (∀ s, MeasurableSet[S.filt t s] (B ∩ {ω | τ ω < s})) →
      ∀ s : ℝ≥0, s < T → MeasurableSet[S.filt t s] (B ∩ {ω | σ k ω = s}) := by
    intro k B hB s hs
    have heq : B ∩ {ω | σ k ω = s} =
        (B ∩ {ω | τ ω < s}) ∩ ((fun ω => up k T (min (τ ω) s)) ⁻¹' {s}) := by
      ext ω
      constructor
      · rintro ⟨hB, h⟩
        have h' := (up_eq_iff hs).1 h
        exact ⟨⟨hB, h'.1⟩, h'.2⟩
      · rintro ⟨⟨hB, h1⟩, h2⟩
        exact ⟨hB, (up_eq_iff hs).2 ⟨h1, h2⟩⟩
    rw [heq]
    exact (hB s).inter (((up_meas k T).comp (StopN.min_meas_o hτ s)) (measurableSet_singleton s))
  have hgrid : ∀ k, ∫⁻ ω in A, Zd β I t T ω ∂S.P = ∫⁻ ω in A, Zd β I t (σ k ω) ω ∂S.P :=
    fun k => grid_mart S ht β I (Λ ^ 2 * T) (bmo_of_bound S hb) hI (hσm k) (hσb k) (hfin k) hAm
      (hAs k A hA)
  -- the density of `2β`
  have hst2 : (fun s ω => 2 * startAt t β s ω) = startAt t (fun s ω => 2 * β s ω) := by
    funext s ω; simp only [startAt]; split_ifs <;> ring
  have hI2 : IsItoIntegral (S.filt t) S.P T S.B (startAt t (fun s ω => 2 * β s ω))
      (fun s ω => 2 * I s ω) := by
    have := ito_smul hI 2
    rwa [hst2] at this
  have hb2 : ∀ s ≤ T, ∀ ω, |2 * β s ω| ≤ 2 * Λ := fun s hs ω => by
    rw [abs_mul, abs_two]; linarith [hb s hs ω]
  have hunit2 : ∫⁻ ω, Zd (fun s ω => 2 * β s ω) (fun s ω => 2 * I s ω) t T ω ∂S.P = 1 :=
    exp_qv_bounded_unit_mean S t T ht _ _ ((2 * Λ) ^ 2 * T)
      (fun ω => lenergy_le hb2 (NNReal.coe_nonneg t) ω) hI2
  have hL2 : ∀ k, ∫⁻ ω in A, Zd β I t (σ k ω) ω ^ 2 ∂S.P ≤
      ENNReal.ofReal (Real.exp (Λ ^ 2 * T)) := by
    intro k
    have hg2 := grid_mart S ht _ _ ((2 * Λ) ^ 2 * T) (bmo_of_bound S hb2) hI2 (hσm k) (hσb k)
      (hfin k) MeasurableSet.univ (hAs k univ fun s => by rw [univ_inter]; exact hτ s)
    rw [setLIntegral_univ, setLIntegral_univ] at hg2
    have hg2' : ∫⁻ ω, Zd (fun s ω => 2 * β s ω) (fun s ω => 2 * I s ω) t T ω ∂S.P =
        ∫⁻ ω, Zd (fun s ω => 2 * β s ω) (fun s ω => 2 * I s ω) t (σ k ω) ω ∂S.P := hg2
    calc ∫⁻ ω in A, Zd β I t (σ k ω) ω ^ 2 ∂S.P ≤ ∫⁻ ω, Zd β I t (σ k ω) ω ^ 2 ∂S.P :=
          setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (Λ ^ 2 * T)) *
            Zd (fun s ω => 2 * β s ω) (fun s ω => 2 * I s ω) t (σ k ω) ω ∂S.P :=
          lintegral_mono fun ω => Zd_sq_le hb (hσb k ω).2 ω
      _ = ENNReal.ofReal (Real.exp (Λ ^ 2 * T)) *
            ∫⁻ ω, Zd (fun s ω => 2 * β s ω) (fun s ω => 2 * I s ω) t (σ k ω) ω ∂S.P :=
          lintegral_const_mul _ (Zd_meas_comp S hI2 (hσm k) (hfin k))
      _ = ENNReal.ofReal (Real.exp (Λ ^ 2 * T)) := by
          rw [← hg2', hunit2, mul_one]
  have hlim : ∀ᵐ ω ∂S.P, Tendsto (fun k => Zd β I t (σ k ω) ω) atTop
      (𝓝 (Zd β I t (τ ω) ω)) := by
    filter_upwards [hIc] with ω hc
    have hcw := Zd_cont S ht hI hb ω hc (τ ω) ⟨(hτb ω).1, (hτb ω).2⟩
    refine hcw.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨up_tendsto (hτb ω).2, ?_⟩)
    exact Eventually.of_forall fun k => hσb k ω
  exact (lint_lim_of_L2 (μ := S.P.restrict A) (fun k => Zd_meas_comp S hI (hσm k) (hfin k))
    (ae_restrict_of_ae hlim) (fun k => (hgrid k).symm) hL2 ENNReal.ofReal_ne_top).symm

end StopS
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace StopT

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- **Uniqueness of the Itô integral at each time.** Itô integrals (in `𝔽^t`) of `ds ⊗ dℙ`-a.e.
equal integrands agree almost surely at every fixed time `u ≤ T`. -/
theorem ito_unique_time (S : Setting Ω) {t T : ℝ≥0} {H H' J J' : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral (S.filt t) S.P T S.B H J) (hJ' : IsItoIntegral (S.filt t) S.P T S.B H' J')
    (h : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).prod S.P,
      H q.1.toNNReal q.2 = H' q.1.toNNReal q.2) :
    ∀ u ≤ T, J u =ᵐ[S.P] J' u := by
  have := S.isProb
  have hB := ZeroJ.stdBrownian S
  have h1 : IsItoIntegral (brownianFiltration hB) S.P T
      (fun s ω => (fun s ω (_ : Fin 1) => S.B s ω) s ω 0) H J :=
    ZeroJ.isItoIntegral_mono (fun s => ZeroJ.filt_le S t s) hJ
  have h2 : IsItoIntegral (brownianFiltration hB) S.P T
      (fun s ω => (fun s ω (_ : Fin 1) => S.B s ω) s ω 0) H' J' :=
    ZeroJ.isItoIntegral_mono (fun s => ZeroJ.filt_le S t s) hJ'
  exact ito_unique_ae (j := 0) hB h1 h2 h

/-- Almost every `(r, ω)` in `[0, T] × Ω` has `r ∈ [0, T]` and `r ≠ t`. -/
lemma ae_prod_ne (S : Setting Ω) (t T : ℝ≥0) :
    ∀ᵐ q ∂((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).prod S.P,
      q.1 ∈ Icc 0 (T : ℝ) ∧ q.1 ≠ (t : ℝ) := by
  have := S.isProb
  have h1 : ((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).prod S.P
      ((Icc 0 (T : ℝ))ᶜ ×ˢ univ) = 0 := by
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self,
      measure_empty, zero_mul]
  have h2 : ((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).prod S.P
      ({(t : ℝ)} ×ˢ univ) = 0 := by
    rw [Measure.prod_prod]
    have : (volume : Measure ℝ).restrict (Icc 0 (T : ℝ)) {(t : ℝ)} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton _)]
      exact measure_mono_null inter_subset_left Real.volume_singleton
    rw [this, zero_mul]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, measure_eq_zero_iff_ae_notMem.1 h2]
    with q hq1 hq2
  refine ⟨?_, ?_⟩
  · by_contra h; exact hq1 ⟨h, mem_univ _⟩
  · intro h; exact hq2 ⟨mem_singleton_iff.2 h, mem_univ _⟩

/-- **The stopped Itô integral at the terminal time.** Let `I = ∫ β 1_{[t,T]} dB` have a.s.
continuous paths, `τ ∈ [t, T]` be optional, and `Ĩ` be an Itô integral of `H̃ 1_{[t, T]}` where
`H̃ = β 1_{s ≤ τ}` on `[0, T]`. Then `Ĩ_T − Ĩ_t = I_τ − I_t` almost surely. -/
theorem stopped_ito_T (S : Setting Ω) {t T : ℝ≥0} (htT : t < T) {β I Ĩ H : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t T))
    {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s})
    (hτt : ∀ ω, t ≤ τ ω) (hτT : ∀ ω, τ ω ≤ T)
    (hH : ∀ s ≤ T, ∀ ω, H s ω = if s ≤ τ ω then β s ω else 0)
    (hĨ : IsItoIntegral (S.filt t) S.P T S.B (startAt t H) Ĩ) :
    ∀ᵐ ω ∂S.P, Ĩ T ω - Ĩ t ω = I (τ ω) ω - I t ω := by
  obtain ⟨J, hJ, hJeq⟩ := StopN.stop_version_o S htT hI hIc hτ hτt hτT
  have hae : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).prod S.P,
      startAt t H q.1.toNNReal q.2 = (fun s ω => if t < s ∧ s ≤ τ ω then startAt t β s ω else 0)
        q.1.toNNReal q.2 := by
    filter_upwards [ae_prod_ne S t T] with q ⟨hq1, hq2⟩
    have hsT : q.1.toNNReal ≤ T := by rw [Real.toNNReal_le_iff_le_coe]; exact hq1.2
    have hne : q.1.toNNReal ≠ t := by
      intro h; apply hq2; rw [← h, Real.coe_toNNReal _ hq1.1]
    simp only [startAt]
    by_cases hts : t ≤ q.1.toNNReal
    · have hlt : t < q.1.toNNReal := lt_of_le_of_ne hts (Ne.symm hne)
      rw [if_pos hts, hH _ hsT]
      by_cases hτq : q.1.toNNReal ≤ τ q.2
      · rw [if_pos hτq, if_pos ⟨hlt, hτq⟩, if_pos hts]
      · rw [if_neg hτq, if_neg (fun h => hτq h.2)]
    · rw [if_neg hts, if_neg (fun h => hts h.1.le)]
  have huniq := ito_unique_time S hĨ hJ hae
  filter_upwards [huniq T le_rfl, huniq t htT.le, hJeq] with ω h1 h2 h3
  rw [h1, h2, h3 T, h3 t, max_eq_left htT.le, min_self, min_eq_left (hτT ω), max_self,
    min_eq_left htT.le, min_eq_right (hτt ω)]
  ring

set_option warn.classDefReducibility false in
/-- The σ-algebra `𝓕_{τ+} = {A : A ∩ {τ < s} ∈ 𝓕_s ∀ s}` of an optional time. -/
def tauPlus (𝓕 : Filtration ℝ≥0 mΩ) (τ : Ω → ℝ≥0)
    (hτ : ∀ s, MeasurableSet[𝓕 s] {ω | τ ω < s}) : MeasurableSpace Ω where
  MeasurableSet' A := ∀ s, MeasurableSet[𝓕 s] (A ∩ {ω | τ ω < s})
  measurableSet_empty s := by rw [empty_inter]; exact @MeasurableSet.empty _ (𝓕 s)
  measurableSet_compl A hA s := by
    have : Aᶜ ∩ {ω | τ ω < s} = {ω | τ ω < s} \ (A ∩ {ω | τ ω < s}) := by
      ext ω; simp only [mem_inter_iff, mem_compl_iff, mem_setOf_eq, mem_diff]; tauto
    rw [this]; exact (hτ s).diff (hA s)
  measurableSet_iUnion f hf s := by
    rw [iUnion_inter]; exact MeasurableSet.iUnion fun i => hf i s

lemma tauPlus_le {𝓕 : Filtration ℝ≥0 mΩ} {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[𝓕 s] {ω | τ ω < s}) : tauPlus 𝓕 τ hτ ≤ mΩ := by
  intro A hA
  have : A = ⋃ n : ℕ, A ∩ {ω | τ ω < n} := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq]
    exact ⟨fun h => ⟨_, h, (exists_nat_gt (τ ω)).choose_spec⟩, fun ⟨_, h, _⟩ => h⟩
  rw [this]; exact MeasurableSet.iUnion fun n => 𝓕.le n _ (hA n)

open StopS in
lemma Zd_tau_aemeas (S : Setting Ω) {t T : ℝ≥0} (ht : t ≤ T) {β I : ℝ≥0 → Ω → ℝ} {Λ : ℝ}
    (hb : ∀ s ≤ T, ∀ ω, |β s ω| ≤ Λ)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t T))
    {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s})
    (hτb : ∀ ω, t ≤ τ ω ∧ τ ω ≤ T) :
    AEMeasurable (fun ω => Zd β I t (τ ω) ω) S.P := by
  have hτm : Measurable τ := measurable_of_Iio fun s => (S.filt t).le s _ (hτ s)
  have hσm : ∀ k, Measurable (fun ω => up k T (τ ω)) := fun k => (up_meas k T).comp hτm
  have hσb : ∀ k ω, t ≤ up k T (τ ω) ∧ up k T (τ ω) ≤ T := fun k ω =>
    ⟨(hτb ω).1.trans (up_ge (hτb ω).2), up_le k T _⟩
  have hfin : ∀ k, (range (fun ω => up k T (τ ω))).Finite := fun k =>
    ((finite_Iic _).image _).subset (by rintro _ ⟨ω, rfl⟩; exact up_range (hτb ω).2)
  have hlim : ∀ᵐ ω ∂S.P, Tendsto (fun k => Zd β I t (up k T (τ ω)) ω) atTop
      (𝓝 (Zd β I t (τ ω) ω)) := by
    filter_upwards [hIc] with ω hc
    have hcw := Zd_cont S ht hI hb ω hc (τ ω) ⟨(hτb ω).1, (hτb ω).2⟩
    refine hcw.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨up_tendsto (hτb ω).2, ?_⟩)
    exact Eventually.of_forall fun k => hσb k ω
  exact aemeasurable_of_tendsto_metrizable_ae' (fun k =>
    (Zd_meas_comp S hI (hσm k) (hfin k)).aemeasurable) hlim

open StopS in
/-- Optional stopping for `𝓕_{τ+}`-measurable nonnegative functions. -/
theorem optional_mart_fun (S : Setting Ω) {t T : ℝ≥0} (ht : t ≤ T) (β I : ℝ≥0 → Ω → ℝ) {Λ : ℝ}
    (hb : ∀ s ≤ T, ∀ ω, |β s ω| ≤ Λ)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t T))
    {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s})
    (hτb : ∀ ω, t ≤ τ ω ∧ τ ω ≤ T) {f : Ω → ℝ≥0∞}
    (hf : Measurable[tauPlus (S.filt t) τ hτ] f) :
    ∫⁻ ω, Zd β I t T ω * f ω ∂S.P = ∫⁻ ω, Zd β I t (τ ω) ω * f ω ∂S.P := by
  have hle := tauPlus_le hτ
  have h1 : Measurable (Zd β I t T) := Zd_meas S hI T
  have h2 := Zd_tau_aemeas S ht hb hI hIc hτ hτb
  have hfm : Measurable f := hf.mono hle le_rfl
  have heq : (S.P.withDensity (Zd β I t T)).trim hle =
      (S.P.withDensity (fun ω => Zd β I t (τ ω) ω)).trim hle := by
    refine @Measure.ext Ω (tauPlus (S.filt t) τ hτ) _ _
      fun A (hA : MeasurableSet[tauPlus (S.filt t) τ hτ] A) => ?_
    have hA' : ∀ s, MeasurableSet[S.filt t s] (A ∩ {ω | τ ω < s}) := hA
    have hAm : MeasurableSet A := hle _ hA
    rw [trim_measurableSet_eq hle hA, trim_measurableSet_eq hle hA, withDensity_apply _ hAm,
      withDensity_apply₀ _ hAm.nullMeasurableSet]
    exact optional_mart S ht β I hb hI hIc hτ hτb hA'
  calc ∫⁻ ω, Zd β I t T ω * f ω ∂S.P = ∫⁻ ω, f ω ∂(S.P.withDensity (Zd β I t T)) :=
        (lintegral_withDensity_eq_lintegral_mul₀ h1.aemeasurable hfm.aemeasurable).symm
    _ = ∫⁻ ω, f ω ∂((S.P.withDensity (Zd β I t T)).trim hle) := (lintegral_trim hle hf).symm
    _ = ∫⁻ ω, f ω ∂((S.P.withDensity (fun ω => Zd β I t (τ ω) ω)).trim hle) := by rw [heq]
    _ = ∫⁻ ω, f ω ∂(S.P.withDensity (fun ω => Zd β I t (τ ω) ω)) := lintegral_trim hle hf
    _ = ∫⁻ ω, Zd β I t (τ ω) ω * f ω ∂S.P :=
        lintegral_withDensity_eq_lintegral_mul₀ h2 hfm.aemeasurable

open StopS in
/-- **The Girsanov measure of a contract stopped at an optional time.** Let `|β| ≤ Λ` on `[0,T]`,
`I = ∫ β 1_{[t,T]} dB` with a.s. continuous paths, `τ ∈ [t, T]` optional, and let `H = β 1_{s ≤ τ}`
on `[0, T]` with Itô integral `Ĩ`. Then `ℙ^H` and `ℙ^β` agree on `𝓕_{τ+}`: every nonnegative
`f` with `f⁻¹(B) ∩ {τ < s} ∈ 𝓕^t_s` for all Borel `B` and all `s` has the same integral. -/
theorem girsanov_stopped {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (S : Setting Ω) {t : ℝ≥0}
    (htT : t < M.T) {β I Ĩ H : ℝ≥0 → Ω → ℝ} {Λ : ℝ}
    (hb : ∀ s ≤ M.T, ∀ ω, |β s ω| ≤ Λ)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t β) I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t M.T))
    {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s})
    (hτb : ∀ ω, t ≤ τ ω ∧ τ ω ≤ M.T)
    (hH : ∀ s ≤ M.T, ∀ ω, H s ω = if s ≤ τ ω then β s ω else 0)
    (hĨ : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t H) Ĩ)
    {f : Ω → ℝ≥0∞}
    (hf : ∀ B : Set ℝ≥0∞, MeasurableSet B → ∀ s, MeasurableSet[S.filt t s] (f ⁻¹' B ∩ {ω | τ ω < s})) :
    ∫⁻ ω, f ω ∂(M.girsanov S t H Ĩ) = ∫⁻ ω, f ω ∂(M.girsanov S t β I) := by
  have hf' : Measurable[tauPlus (S.filt t) τ hτ] f := fun B hB => hf B hB
  have hfm : Measurable f := hf'.mono (tauPlus_le hτ) le_rfl
  have hZ1 : Measurable (Zd β I t M.T) := Zd_meas S hI M.T
  have hZH : Measurable (Zd H Ĩ t M.T) := Zd_meas S hĨ M.T
  have hst := stopped_ito_T S htT hI hIc hτ (fun ω => (hτb ω).1) (fun ω => (hτb ω).2) hH hĨ
  have hden : Zd H Ĩ t M.T =ᵐ[S.P] fun ω => Zd β I t (τ ω) ω := by
    filter_upwards [hst] with ω hω
    unfold Zd
    have hE : ∫ r in Icc (t : ℝ) M.T, (H r.toNNReal ω) ^ 2 =
        ∫ r in Icc (t : ℝ) (τ ω), (β r.toNNReal ω) ^ 2 := by
      have hpt : ∀ r ∈ Icc (t : ℝ) M.T, (H r.toNNReal ω) ^ 2 =
          (Icc (t : ℝ) (τ ω)).indicator (fun r => (β r.toNNReal ω) ^ 2) r := by
        intro r hr
        have hr0 : (0 : ℝ) ≤ r := (NNReal.coe_nonneg t).trans hr.1
        have hrT : r.toNNReal ≤ M.T := by rw [Real.toNNReal_le_iff_le_coe]; exact hr.2
        rw [hH _ hrT]
        by_cases hτr : r.toNNReal ≤ τ ω
        · have : r ∈ Icc (t : ℝ) (τ ω) := ⟨hr.1, (Real.toNNReal_le_iff_le_coe).1 hτr⟩
          rw [if_pos hτr, indicator_of_mem this]
        · have : r ∉ Icc (t : ℝ) (τ ω) := fun h => hτr ((Real.toNNReal_le_iff_le_coe).2 h.2)
          rw [if_neg hτr, indicator_of_notMem this]; ring
      rw [setIntegral_congr_fun measurableSet_Icc hpt, setIntegral_indicator measurableSet_Icc,
        Icc_inter_Icc, max_self, min_eq_right (by exact_mod_cast (hτb ω).2)]
    rw [hE, hω]
  unfold Model.girsanov
  change ∫⁻ ω, f ω ∂(S.P.withDensity (Zd H Ĩ t M.T)) = ∫⁻ ω, f ω ∂(S.P.withDensity (Zd β I t M.T))
  rw [lintegral_withDensity_eq_lintegral_mul₀ hZH.aemeasurable hfm.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀ hZ1.aemeasurable hfm.aemeasurable]
  simp only [Pi.mul_apply]
  rw [lintegral_congr_ae (hden.mono fun ω h => by rw [h]),
    optional_mart_fun S htT.le β I hb hI hIc hτ hτb hf']

end StopT
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (S : Setting Ω) {t : ℝ≥0}
    (htT : t < M.T) {β I Ĩ H : ℝ≥0 → Ω → ℝ} {Λ : ℝ}
    (hb : ∀ s ≤ M.T, ∀ ω, |β s ω| ≤ Λ)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t β) I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t M.T))
    {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s})
    (hτb : ∀ ω, t ≤ τ ω ∧ τ ω ≤ M.T)
    (hH : ∀ s ≤ M.T, ∀ ω, H s ω = if s ≤ τ ω then β s ω else 0)
    (hĨ : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t H) Ĩ)
    {f : Ω → ℝ≥0∞}
    (hf : ∀ B : Set ℝ≥0∞, MeasurableSet B → ∀ s, MeasurableSet[S.filt t s] (f ⁻¹' B ∩ {ω | τ ω < s})) :
    ∫⁻ ω, f ω ∂(M.girsanov S t H Ĩ) = ∫⁻ ω, f ω ∂(M.girsanov S t β I) :=
  DynPrincipalAgent.HJB.StopT.girsanov_stopped M S htT hb hI hIc hτ hτb hH hĨ hf
