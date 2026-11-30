-- Prove2me | solution 1 for PeskirShiryaev.AmericanPut.boundary_uniqueness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:26:19.128869+00:00
-- url     : https://prove2.me/submissions/7be8e212-dde2-448c-ae04-4b09bfea8e86

import Theorems.hex_56.hex_f9.Thm_PeskirShiryaev_AmericanPut_U_sampling
import Theorems.hex_8c.hex_f9.Thm_PeskirShiryaev_AmericanPut_exp_sampling
import Theorems.hex_1f.hex_a6.Thm_PeskirShiryaev_AmericanPut_U_eq_kernels
import Theorems.hex_a7.hex_e0.Thm_PeskirShiryaev_AmericanPut_value_basic
import Theorems.hex_ff.hex_3f.Thm_PeskirShiryaev_AmericanPut_stopping_structure
import Theorems.hex_94.hex_d7.Thm_PeskirShiryaev_AmericanPut_optimal_entry
import Theorems.hex_c2.hex_dc.Thm_PeskirShiryaev_AmericanPut_candidate_boundary
import Theorems.hex_d8.hex_a4.Thm_PeskirShiryaev_AmericanPut_solves_boundary

open MeasureTheory ProbabilityTheory PeskirShiryaev.AmericanPut
open scoped NNReal ENNReal

namespace UniqAux

variable {Ω : Type*} [MeasurableSpace Ω]

theorem B_meas (M : Model Ω) (u : ℝ≥0) : Measurable[M.filtration u] (M.B u) := by
  intro s hs
  exact (le_iSup₂ (f := fun j (_ : j ≤ u) => MeasurableSpace.comap (M.B j) inferInstance) u le_rfl)
    _ ⟨s, hs, rfl⟩

theorem stock_meas (M : Model Ω) (x : ℝ) (u : ℝ≥0) : Measurable[M.filtration u] (M.stock x u) := by
  unfold Model.stock
  exact measurable_const.mul (((B_meas M u).const_mul _).add_const _).exp

theorem stock_cont (M : Model Ω) (x : ℝ) (ω : Ω) : Continuous (fun u : ℝ≥0 => M.stock x u ω) := by
  unfold Model.stock
  have := M.continuous ω
  fun_prop

noncomputable def hitLe (Z : ℝ≥0 → Ω → ℝ) (h : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  sInf (insert h {u | u ≤ h ∧ Z u ω ≤ 0})

noncomputable def hitPos (Z : ℝ≥0 → Ω → ℝ) (h : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  sInf (insert h {u | u ≤ h ∧ 0 < Z u ω})

variable (Z : ℝ≥0 → Ω → ℝ) (h : ℝ≥0)

theorem hitLe_le (ω : Ω) : hitLe Z h ω ≤ h :=
  csInf_le (OrderBot.bddBelow _) (Set.mem_insert _ _)

theorem hitPos_le (ω : Ω) : hitPos Z h ω ≤ h :=
  csInf_le (OrderBot.bddBelow _) (Set.mem_insert _ _)

theorem hitLe_before (ω : Ω) (u : ℝ≥0) (hu : u < hitLe Z h ω) : 0 < Z u ω := by
  by_contra hc
  push Not at hc
  have : hitLe Z h ω ≤ u :=
    csInf_le (OrderBot.bddBelow _) (Set.mem_insert_of_mem _ ⟨(hu.trans_le (hitLe_le Z h ω)).le, hc⟩)
  exact absurd hu (not_lt.2 this)

theorem hitPos_before (ω : Ω) (u : ℝ≥0) (hu : u < hitPos Z h ω) : Z u ω ≤ 0 := by
  by_contra hc
  push Not at hc
  have : hitPos Z h ω ≤ u :=
    csInf_le (OrderBot.bddBelow _) (Set.mem_insert_of_mem _ ⟨(hu.trans_le (hitPos_le Z h ω)).le, hc⟩)
  exact absurd hu (not_lt.2 this)

theorem hitLe_spec (hZc : ∀ ω, Continuous (fun u => Z u ω)) (ω : Ω) (hlt : hitLe Z h ω < h) :
    Z (hitLe Z h ω) ω ≤ 0 := by
  set A := {u | u ≤ h ∧ Z u ω ≤ 0}
  have hne : A.Nonempty := by
    obtain ⟨b, hb, hbh⟩ := (csInf_lt_iff (OrderBot.bddBelow _) (Set.insert_nonempty _ _)).1 hlt
    rcases hb with rfl | hb
    · exact absurd hbh (lt_irrefl _)
    · exact ⟨b, hb⟩
  have hcl : IsClosed A := (isClosed_le continuous_id continuous_const).inter
    (isClosed_le (hZc ω) continuous_const)
  have hmem := hcl.csInf_mem hne (OrderBot.bddBelow _)
  have heq : hitLe Z h ω = h ⊓ sInf A := csInf_insert (OrderBot.bddBelow _) hne
  have : sInf A ≤ h := hmem.1
  rw [heq, inf_eq_right.2 this]
  exact hmem.2

theorem hitPos_spec (hZc : ∀ ω, Continuous (fun u => Z u ω)) (ω : Ω) (hlt : hitPos Z h ω < h) :
    0 ≤ Z (hitPos Z h ω) ω := by
  set A := {u | u ≤ h ∧ 0 < Z u ω}
  have hne : A.Nonempty := by
    obtain ⟨b, hb, hbh⟩ := (csInf_lt_iff (OrderBot.bddBelow _) (Set.insert_nonempty _ _)).1 hlt
    rcases hb with rfl | hb
    · exact absurd hbh (lt_irrefl _)
    · exact ⟨b, hb⟩
  have hmem := csInf_mem_closure hne (OrderBot.bddBelow A)
  have hsub : closure A ⊆ {u | 0 ≤ Z u ω} :=
    closure_minimal (fun u hu => hu.2.le) (isClosed_le continuous_const (hZc ω))
  have heq : hitPos Z h ω = h ⊓ sInf A := csInf_insert (OrderBot.bddBelow _) hne
  have : sInf A ≤ h := by
    obtain ⟨b, hb⟩ := hne
    exact (csInf_le (OrderBot.bddBelow _) hb).trans hb.1
  rw [heq, inf_eq_right.2 this]
  exact hsub hmem

theorem le_of_before_le (hZc : ∀ ω, Continuous (fun u => Z u ω)) (ω : Ω) (s : ℝ≥0) (hs : 0 < s)
    (hb : ∀ u < s, Z u ω ≤ 0) : Z s ω ≤ 0 := by
  have hsub : closure (Set.Iio s) ⊆ {u | Z u ω ≤ 0} :=
    closure_minimal (fun u hu => hb u hu) (isClosed_le (hZc ω) continuous_const)
  rw [closure_Iio' (a := s) ⟨0, hs⟩] at hsub
  exact hsub (Set.mem_Iic.2 le_rfl)

theorem ge_of_before_ge (hZc : ∀ ω, Continuous (fun u => Z u ω)) (ω : Ω) (s : ℝ≥0) (hs : 0 < s)
    (hb : ∀ u < s, 0 ≤ Z u ω) : 0 ≤ Z s ω := by
  have hsub : closure (Set.Iio s) ⊆ {u | 0 ≤ Z u ω} :=
    closure_minimal (fun u hu => hb u hu) (isClosed_le continuous_const (hZc ω))
  rw [closure_Iio' (a := s) ⟨0, hs⟩] at hsub
  exact hsub (Set.mem_Iic.2 le_rfl)

theorem exists_rat_near (g : ℝ≥0 → ℝ) (hg : Continuous g) (y : ℝ≥0) (P : ℝ → Prop)
    (hP : ∀ᶠ v in nhds (g y), P v) :
    ∃ q : ℚ, ((q : ℝ).toNNReal ≤ y) ∧ P (g (q : ℝ).toNNReal) := by
  rcases eq_or_lt_of_le (zero_le : (0:ℝ≥0) ≤ y) with hy | hy
  · refine ⟨0, by simp, ?_⟩
    subst hy
    simpa using hP.self_of_nhds
  · have hev : ∀ᶠ u in nhds y, P (g u) := hg.continuousAt.eventually hP
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt (sub_lt_self (y : ℝ) hε) (hy : (0:ℝ) < y))
    have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (le_max_right _ _) hq1
    have hq1' : (y : ℝ) - ε < q := lt_of_le_of_lt (le_max_left _ _) hq1
    refine ⟨q, ?_, hball ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0.le]; exact hq2.le
    · rw [NNReal.dist_eq, Real.coe_toNNReal _ hq0.le, abs_sub_lt_iff]
      constructor <;> linarith

theorem hitPos_optional (M : Model Ω) (hZc : ∀ ω, Continuous (fun u => Z u ω))
    (hZm : ∀ u, Measurable[M.filtration u] (Z u)) (s : ℝ≥0) :
    MeasurableSet[M.filtration s] {ω | hitPos Z h ω < s} := by
  have heq : {ω | hitPos Z h ω < s} = {_ω | h < s} ∪
      ⋃ q : ℚ, {ω | ((q : ℝ).toNNReal < s ∧ (q : ℝ).toNNReal ≤ h) ∧ 0 < Z (q : ℝ).toNNReal ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_iUnion]
    constructor
    · intro hlt
      obtain ⟨b, hb, hbs⟩ := (csInf_lt_iff (OrderBot.bddBelow _) (Set.insert_nonempty _ _)).1 hlt
      rcases hb with rfl | ⟨hbh, hbZ⟩
      · exact Or.inl hbs
      · right
        obtain ⟨q, hq, hqZ⟩ := exists_rat_near (fun u => Z u ω) (hZc ω) b (fun v => 0 < v)
          (lt_mem_nhds hbZ)
        exact ⟨q, ⟨hq.trans_lt hbs, hq.trans hbh⟩, hqZ⟩
    · rintro (h1 | ⟨q, ⟨hq1, hq2⟩, hq3⟩)
      · exact (hitPos_le Z h ω).trans_lt h1
      · exact lt_of_le_of_lt (csInf_le (OrderBot.bddBelow _)
          (Set.mem_insert_of_mem _ ⟨hq2, hq3⟩)) hq1
  rw [heq]
  refine (MeasurableSet.const _).union (MeasurableSet.iUnion fun q => ?_)
  by_cases hc : ((q : ℝ).toNNReal < s ∧ (q : ℝ).toNNReal ≤ h)
  · simp only [hc, true_and]
    exact (M.filtration.mono hc.1.le) _ (measurableSet_lt measurable_const (hZm _))
  · simp only [hc, false_and, Set.ofPred_false, MeasurableSet.empty]

theorem hitLe_stopping (M : Model Ω) (hZc : ∀ ω, Continuous (fun u => Z u ω))
    (hZm : ∀ u, Measurable[M.filtration u] (Z u)) :
    IsStoppingTime M.filtration (fun ω => ((hitLe Z h ω : ℝ≥0) : WithTop ℝ≥0)) := by
  intro s
  have heq : {ω | ((hitLe Z h ω : ℝ≥0) : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} = {_ω | h ≤ s} ∪
      ({_ω | s < h} ∩ ⋂ n : ℕ, ⋃ q : ℚ,
        {ω | (q : ℝ).toNNReal ≤ s ∧ Z (q : ℝ).toNNReal ω < 1 / ((n : ℝ) + 1)}) := by
    ext ω
    simp only [WithTop.coe_le_coe, Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro hle
      rcases le_or_gt h s with hhs | hsh
      · exact Or.inl hhs
      · right
        refine ⟨hsh, fun n => ?_⟩
        have hZ := hitLe_spec Z h hZc ω (hle.trans_lt hsh)
        obtain ⟨q, hq, hqZ⟩ := exists_rat_near (fun u => Z u ω) (hZc ω) (hitLe Z h ω)
          (fun v => v < 1 / ((n : ℝ) + 1))
          (gt_mem_nhds (lt_of_le_of_lt hZ (by positivity)))
        exact ⟨q, hq.trans hle, hqZ⟩
    · rintro (h1 | ⟨hsh, hall⟩)
      · exact (hitLe_le Z h ω).trans h1
      ·
        obtain ⟨u, hu, humin⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := s)).exists_isMinOn
          ⟨0, Set.left_mem_Icc.2 zero_le⟩ (hZc ω).continuousOn
        have hZu : Z u ω ≤ 0 := by
          refine le_of_forall_pos_lt_add fun ε hε => ?_
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
          obtain ⟨q, hq, hqZ⟩ := hall n
          have : Z u ω ≤ Z (q : ℝ).toNNReal ω :=
            humin (show (q : ℝ).toNNReal ∈ Set.Icc 0 s from ⟨zero_le, hq⟩)
          linarith
        have hmem : u ∈ insert h {u | u ≤ h ∧ Z u ω ≤ 0} :=
          Set.mem_insert_of_mem _ ⟨hu.2.trans hsh.le, hZu⟩
        exact (csInf_le (OrderBot.bddBelow _) hmem).trans hu.2
  rw [heq]
  refine (MeasurableSet.const _).union ((MeasurableSet.const _).inter
    (MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => ?_))
  by_cases hc : (q : ℝ).toNNReal ≤ s
  · simp only [hc, true_and]
    exact (M.filtration.mono hc) _ (measurableSet_lt (hZm _) measurable_const)
  · simp only [hc, false_and, Set.ofPred_false, MeasurableSet.empty]

theorem B0 (M : Model Ω) : ∀ᵐ ω ∂M.P, M.B 0 ω = 0 :=
  M.brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero

theorem stock_zero (M : Model Ω) (x : ℝ) (ω : Ω) (h : M.B 0 ω = 0) : M.stock x 0 ω = x := by
  simp [Model.stock, h]

theorem stock_pos (M : Model Ω) {x : ℝ} (hx : 0 < x) (u : ℝ≥0) (ω : Ω) : 0 < M.stock x u ω :=
  mul_pos hx (Real.exp_pos _)

theorem U_T (M : Model Ω) (c : ℝ → ℝ) (y : ℝ) : M.U c M.T y = M.payoff y := by
  haveI := M.probability
  unfold Model.U
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same,
    add_zero, Real.toNNReal_zero]
  rw [integral_congr_ae (g := fun _ => M.payoff y) ?_]
  · simp
  filter_upwards [B0 M] with ω hω
  simp [stock_zero M y ω hω]

theorem exp_int (r a : ℝ) (hr : r ≠ 0) :
    ∫ u in (0:ℝ)..a, Real.exp (-r * u) = (1 - Real.exp (-r * a)) / r := by
  rw [intervalIntegral.integral_comp_mul_left (fun u => Real.exp u) (neg_ne_zero.2 hr),
    integral_exp]
  simp only [mul_zero, Real.exp_zero, smul_eq_mul]
  field_simp
  ring

theorem ii_congr (f g : ℝ → ℝ) (a : ℝ) (ha : 0 ≤ a) (h : ∀ v ∈ Set.Ioo 0 a, f v = g v) :
    ∫ u in (0:ℝ)..a, f u = ∫ u in (0:ℝ)..a, g u := by
  rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le ha,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

theorem toNN_lt {v : ℝ} (hv : 0 < v) {s : ℝ≥0} (h : v < s) : v.toNNReal < s :=
  (Real.toNNReal_lt_iff_lt_coe hv.le).2 h

theorem coe_toNN {v : ℝ} (hv : 0 < v) : ((v.toNNReal : ℝ≥0) : ℝ) = v := Real.coe_toNNReal _ hv.le

theorem Q2 (M : Model Ω) (c : ℝ → ℝ) (hc : Continuous c)
    (hEQ : ∀ s ∈ Set.Icc 0 M.T, 0 < c s → M.U c s (c s) = M.K - c s)
    (hcK : ∀ s ∈ Set.Icc 0 M.T, c s ≤ M.K)
    (t x : ℝ) (ht : t ∈ Set.Ico 0 M.T) (hx : 0 < x) (hxc : x ≤ c t) :
    M.U c t x = M.K - x := by
  haveI := M.probability
  set h : ℝ≥0 := (M.T - t).toNNReal with hh
  have hhT : (h : ℝ) = M.T - t := Real.coe_toNNReal _ (by linarith [ht.2])
  have hhpos : 0 < h := by rw [← NNReal.coe_pos, hhT]; linarith [ht.2]
  set Z : ℝ≥0 → Ω → ℝ := fun u ω => M.stock x u ω - c (t + u) with hZ
  have hZc : ∀ ω, Continuous (fun u => Z u ω) := fun ω =>
    (stock_cont M x ω).sub (hc.comp (continuous_const.add NNReal.continuous_coe))
  have hZm : ∀ u, Measurable[M.filtration u] (Z u) := fun u =>
    (stock_meas M x u).sub measurable_const
  set σ := hitPos Z h with hσ
  have hσh := hitPos_le Z h
  have hopt := hitPos_optional Z h M hZc hZm
  have hcc : Set.Countable {s | ¬ ContinuousAt c s} := by
    simp [hc.continuousAt]
  have hsamp := U_sampling M c hc.measurable hcc t x ⟨ht.1, ht.2.le⟩ hx σ hσh hopt
  have hr : M.r ≠ 0 := M.r_pos.ne'
  have hinner : ∀ ω, (∫ u in (0 : ℝ)..(σ ω : ℝ), Real.exp (-M.r * u) *
      Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ c (t + v)} (fun _ => (1 : ℝ)) u) =
      (1 - Real.exp (-M.r * σ ω)) / M.r := by
    intro ω
    rw [← exp_int M.r (σ ω) hr]
    refine ii_congr _ _ _ (σ ω).2 fun v hv => ?_
    have hle : Z v.toNNReal ω ≤ 0 := hitPos_before Z h ω _ (toNN_lt hv.1 hv.2)
    simp only [hZ, coe_toNN hv.1] at hle
    rw [Set.indicator_of_mem (show v ∈ {v : ℝ | M.stock x v.toNNReal ω ≤ c (t + v)} by
      simp only [Set.mem_setOf_eq]; linarith), mul_one]
  simp_rw [hinner] at hsamp
  have hW := exp_sampling M x h σ hσh hopt
  have hWi : Integrable (fun ω => Real.exp (-M.r * σ ω) * M.stock x (σ ω) ω) M.P :=
    Integrable.of_integral_ne_zero (by rw [hW]; exact hx.ne')
  rw [hsamp, integral_congr_ae (g := fun ω => M.K - Real.exp (-M.r * σ ω) * M.stock x (σ ω) ω),
    integral_sub (integrable_const _) hWi, hW]
  · simp
  filter_upwards [B0 M] with ω hω0
  have hUσ : M.U c (t + σ ω) (M.stock x (σ ω) ω) = M.K - M.stock x (σ ω) ω := by
    rcases lt_or_eq_of_le (hσh ω) with hlt | heq
    · have h1 := hitPos_spec Z h hZc ω hlt
      have h2 : Z (σ ω) ω ≤ 0 := by
        rcases eq_or_lt_of_le (zero_le : (0:ℝ≥0) ≤ σ ω) with h0 | h0
        · rw [← h0]; simp only [hZ, stock_zero M x ω hω0, NNReal.coe_zero, add_zero]; linarith
        · exact le_of_before_le Z hZc ω _ h0 (hitPos_before Z h ω)
      have hXe : M.stock x (σ ω) ω = c (t + σ ω) := by simp only [hZ] at h1 h2; linarith
      have hmem : t + (σ ω : ℝ) ∈ Set.Icc 0 M.T := by
        have : (σ ω : ℝ) ≤ h := hσh ω
        exact ⟨add_nonneg ht.1 (σ ω).2, by linarith [ht.1]⟩
      rw [hXe]
      exact hEQ _ hmem (hXe ▸ stock_pos M hx _ ω)
    · have heq' : σ ω = h := heq
      have htT : t + (σ ω : ℝ) = M.T := by rw [heq', hhT]; ring
      have h2 : Z (σ ω) ω ≤ 0 := le_of_before_le Z hZc ω _ (heq' ▸ hhpos) (hitPos_before Z h ω)
      simp only [hZ, htT] at h2
      rw [htT, U_T, Model.payoff, max_eq_left (by linarith [hcK M.T ⟨M.T_pos.le, le_rfl⟩])]
  simp only [hUσ]
  field_simp
  ring

theorem opt_of_stop (M : Model Ω) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime M.filtration (fun ω => (τ ω : WithTop ℝ≥0))) (s : ℝ≥0) :
    MeasurableSet[M.filtration s] {ω | τ ω < s} := by
  have := hτ.measurableSet_lt s
  simpa only [WithTop.coe_lt_coe] using this

theorem reward_le_K (M : Model Ω) (x : ℝ) (hx : 0 < x) (τ : Ω → ℝ≥0) : M.reward x τ ≤ M.K := by
  haveI := M.probability
  have h := norm_integral_le_of_norm_le_const (μ := M.P) (C := M.K)
    (f := fun ω => Real.exp (-M.r * (τ ω : ℝ)) * M.payoff (M.stock x (τ ω) ω))
    (Filter.Eventually.of_forall fun ω => by
      have hp0 : 0 ≤ M.payoff (M.stock x (τ ω) ω) := le_max_right _ _
      have hpK : M.payoff (M.stock x (τ ω) ω) ≤ M.K :=
        max_le (by linarith [stock_pos M hx (τ ω) ω]) M.K_pos.le
      have he1 : Real.exp (-M.r * (τ ω : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [M.r_pos, (τ ω).2])
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hp0)]
      calc _ ≤ 1 * M.payoff (M.stock x (τ ω) ω) :=
            mul_le_mul_of_nonneg_right he1 hp0
        _ ≤ M.K := by linarith)
  simp only [probReal_univ, mul_one] at h
  exact (le_abs_self _).trans (by simpa [Model.reward] using h)

theorem reward_le_value (M : Model Ω) (t x : ℝ) (hx : 0 < x) (τ : Ω → ℝ≥0)
    (hadm : M.Admissible t τ) : M.reward x τ ≤ M.value t x :=
  le_csSup ⟨M.K, by rintro v ⟨τ', -, rfl⟩; exact reward_le_K M x hx τ'⟩ ⟨τ, hadm, rfl⟩

theorem Q5 (M : Model Ω) (c : ℝ → ℝ) (hc : Continuous c)
    (hEQ : ∀ s ∈ Set.Icc 0 M.T, 0 < c s → M.U c s (c s) = M.K - c s)
    (hcK : ∀ s ∈ Set.Icc 0 M.T, c s ≤ M.K)
    (t x : ℝ) (ht : t ∈ Set.Ico 0 M.T) (hx : 0 < x) :
    M.U c t x ≤ M.value t x := by
  have hVB := value_basic M
  rcases le_or_gt x (c t) with hxc | hxc
  · rw [Q2 M c hc hEQ hcK t x ht hx hxc]
    exact (le_max_left _ _).trans (hVB.1 t x hx)
  haveI := M.probability
  set h : ℝ≥0 := (M.T - t).toNNReal with hh
  have hhT : (h : ℝ) = M.T - t := Real.coe_toNNReal _ (by linarith [ht.2])
  set Z : ℝ≥0 → Ω → ℝ := fun u ω => M.stock x u ω - c (t + u) with hZ
  have hZc : ∀ ω, Continuous (fun u => Z u ω) := fun ω =>
    (stock_cont M x ω).sub (hc.comp (continuous_const.add NNReal.continuous_coe))
  have hZm : ∀ u, Measurable[M.filtration u] (Z u) := fun u =>
    (stock_meas M x u).sub measurable_const
  set τ := hitLe Z h with hτ
  have hτh := hitLe_le Z h
  have hstop := hitLe_stopping Z h M hZc hZm
  have hadm : M.Admissible t τ := ⟨hstop, hτh⟩
  have hcc : Set.Countable {s | ¬ ContinuousAt c s} := by
    simp [hc.continuousAt]
  have hsamp := U_sampling M c hc.measurable hcc t x ⟨ht.1, ht.2.le⟩ hx τ hτh (opt_of_stop M τ hstop)
  have hinner : ∀ ω, (∫ u in (0 : ℝ)..(τ ω : ℝ), Real.exp (-M.r * u) *
      Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ c (t + v)} (fun _ => (1 : ℝ)) u) = 0 := by
    intro ω
    have hz : (∫ u in (0 : ℝ)..(τ ω : ℝ), Real.exp (-M.r * u) *
      Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ c (t + v)} (fun _ => (1 : ℝ)) u) =
        ∫ u in (0 : ℝ)..(τ ω : ℝ), (0:ℝ) := ?_
    · rw [hz, intervalIntegral.integral_zero]
    refine ii_congr _ _ _ (τ ω).2 fun v hv => ?_
    have hle : 0 < Z v.toNNReal ω := hitLe_before Z h ω _ (toNN_lt hv.1 hv.2)
    simp only [hZ, coe_toNN hv.1] at hle
    rw [Set.indicator_of_notMem (show v ∉ {v : ℝ | M.stock x v.toNNReal ω ≤ c (t + v)} by
      simp only [Set.mem_setOf_eq, not_le]; linarith), mul_zero]
  simp_rw [hinner, mul_zero, add_zero] at hsamp
  have hU : ∀ ω, M.U c (t + τ ω) (M.stock x (τ ω) ω) = M.payoff (M.stock x (τ ω) ω) := by
    intro ω
    rcases lt_or_eq_of_le (hτh ω) with hlt | heq
    · have h1 := hitLe_spec Z h hZc ω hlt
      simp only [hZ] at h1
      have hlt' : (τ ω : ℝ) < h := hlt
      have hmem : t + (τ ω : ℝ) ∈ Set.Ico 0 M.T := ⟨add_nonneg ht.1 (τ ω).2, by linarith⟩
      have hcK' := hcK _ ⟨hmem.1, hmem.2.le⟩
      rw [Q2 M c hc hEQ hcK _ _ hmem (stock_pos M hx _ ω) (by linarith), Model.payoff,
        max_eq_left (by linarith)]
    · have heq' : τ ω = h := heq
      have htT : t + (τ ω : ℝ) = M.T := by rw [heq', hhT]; ring
      rw [htT, U_T]
  simp_rw [hU] at hsamp
  rw [hsamp]
  exact reward_le_value M t x hx τ hadm

theorem step9 (M : Model Ω) (c : ℝ → ℝ) (hc : Continuous c)
    (hEQ : ∀ s ∈ Set.Icc 0 M.T, 0 < c s → M.U c s (c s) = M.K - c s)
    (hcK : ∀ s ∈ Set.Icc 0 M.T, c s ≤ M.K)
    (hpos : ∀ s ∈ Set.Ioo 0 M.T, 0 < c s)
    (hbc : ∀ s ∈ Set.Ioo 0 M.T, M.boundary s ≤ c s)
    (t : ℝ) (ht : t ∈ Set.Ioo 0 M.T) : c t ≤ M.boundary t := by
  haveI := M.probability
  by_contra hcon
  push Not at hcon
  have hSS := stopping_structure M
  have hVB := value_basic M
  have hb0 : 0 ≤ M.boundary t := (hSS.2.2.1 t ⟨ht.1.le, ht.2⟩).1
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = (M.boundary t + c t) / 2 := ⟨_, rfl⟩
  have hx : 0 < x := by have := hpos t ht; rw [hxdef]; linarith
  have hxc : x < c t := by rw [hxdef]; linarith
  have hxb : M.boundary t < x := by rw [hxdef]; linarith
  have hcKt := hcK t ⟨ht.1.le, ht.2.le⟩
  obtain ⟨τ, hadm, hrew, hst⟩ := optimal_entry M t x ⟨ht.1.le, ht.2.le⟩ hx
  have hsamp := U_sampling M c hc.measurable (by simp [hc.continuousAt]) t x ⟨ht.1.le, ht.2.le⟩
    hx τ hadm.2 (opt_of_stop M τ hadm.1)
  have hT0 : (0:ℝ) ≤ M.T - t := by linarith [ht.2]
  have hU : ∀ ω, M.U c (t + τ ω) (M.stock x (τ ω) ω) = M.payoff (M.stock x (τ ω) ω) := by
    intro ω
    have hτle : (τ ω : ℝ) ≤ M.T - t := by
      have := hadm.2 ω
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hT0] at this
      exact this
    rcases lt_or_eq_of_le (show t + (τ ω : ℝ) ≤ M.T by linarith) with hlt | heq
    · have hmem : t + (τ ω : ℝ) ∈ Set.Ico 0 M.T := ⟨add_nonneg ht.1.le (τ ω).2, hlt⟩
      have hXb := ((hSS.2.2.2.1 _ hmem _ (stock_pos M hx _ ω)).1 (hst ω).1)
      have hbc' : M.boundary (t + (τ ω : ℝ)) ≤ c (t + (τ ω : ℝ)) :=
        hbc _ ⟨add_pos_of_pos_of_nonneg ht.1 (τ ω).2, hlt⟩
      have hcK' := hcK _ ⟨hmem.1, hmem.2.le⟩
      rw [Q2 M c hc hEQ hcK _ _ hmem (stock_pos M hx _ ω) (by linarith), Model.payoff,
        max_eq_left (by linarith)]
    · rw [heq, U_T]
  simp_rw [hU] at hsamp
  rw [Q2 M c hc hEQ hcK t x ⟨ht.1.le, ht.2⟩ hx hxc.le] at hsamp
  have hVpos := hVB.2.2.2.2.2.2.2 t x ht.2 hx
  set f := fun ω => Real.exp (-M.r * (τ ω : ℝ)) * M.payoff (M.stock x (τ ω) ω) with hf
  set g := fun ω => M.r * M.K * ∫ u in (0 : ℝ)..(τ ω : ℝ), Real.exp (-M.r * u) *
        Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ c (t + v)} (fun _ => (1 : ℝ)) u with hg
  have hreweq : ∫ ω, f ω ∂M.P = M.value t x := hrew
  have hfi : Integrable f M.P := Integrable.of_integral_ne_zero (by rw [hreweq]; exact hVpos.ne')
  have hFi : Integrable (fun ω => f ω + g ω) M.P :=
    Integrable.of_integral_ne_zero (by rw [← hsamp]; linarith)
  have hgi : Integrable g M.P := by
    have := hFi.sub hfi
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp
  have hg0 : 0 ≤ ∫ ω, g ω ∂M.P := by
    refine integral_nonneg fun ω => mul_nonneg (by nlinarith [M.r_pos, M.K_pos]) ?_
    refine intervalIntegral.integral_nonneg (τ ω).2 fun u _ => mul_nonneg (Real.exp_pos _).le ?_
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hsum : M.K - x = M.value t x + ∫ ω, g ω ∂M.P := by
    rw [hsamp, integral_add hfi hgi, hreweq]
  have hGV : M.value t x = M.payoff x := by
    refine le_antisymm ?_ (hVB.1 t x hx)
    rw [Model.payoff, max_eq_left (by linarith)]
    linarith
  have := (hSS.2.2.2.1 t ⟨ht.1.le, ht.2⟩ x hx).1 hGV
  linarith

theorem ii_ind (r a b : ℝ) (S : Set ℝ) (hS : MeasurableSet S) :
    IntervalIntegrable (fun u => Real.exp (-r * u) * S.indicator (fun _ => (1:ℝ)) u) volume a b := by
  have hc : Continuous (fun u : ℝ => Real.exp (-r * u)) := by fun_prop
  refine (hc.intervalIntegrable a b).mono_fun' ?_ ?_
  · exact (hc.measurable.mul (measurable_const.indicator hS)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun u => ?_
    by_cases hu : u ∈ S
    · simp [hu, Real.abs_exp]
    · simp [hu, (Real.exp_pos _).le]

theorem gauss_pos (M : Model Ω) (δ : ℝ≥0) (hδ : δ ≠ 0) (a : ℝ) :
    M.P ((M.B δ) ⁻¹' Set.Ioi a) ≠ 0 := by
  have hlaw := M.brownian.toIsPreBrownianReal.hasLaw_eval δ
  rw [← Measure.map_apply (M.measurable δ).measurable measurableSet_Ioi, hlaw.map_eq]
  intro h0
  have := gaussianReal_absolutelyContinuous' 0 hδ h0
  simp at this

theorem step8 (M : Model Ω) (c : ℝ → ℝ) (hc : Continuous c)
    (hmono : MonotoneOn c (Set.Icc 0 M.T))
    (hEQ : ∀ s ∈ Set.Icc 0 M.T, 0 < c s → M.U c s (c s) = M.K - c s)
    (hcK : ∀ s ∈ Set.Icc 0 M.T, c s ≤ M.K)
    (hpos : ∀ s ∈ Set.Ioo 0 M.T, 0 < c s)
    (t0 : ℝ) (ht0 : t0 ∈ Set.Ioo 0 M.T) : M.boundary t0 ≤ c t0 := by
  haveI := M.probability
  by_contra hcon
  push Not at hcon
  have hSS := stopping_structure M
  have hcand := candidate_boundary M
  have hT := M.T_pos.le
  have hr := M.r_pos
  have hK := M.K_pos
  obtain ⟨b', hb'⟩ : ∃ b' : ℝ → ℝ, b' = fun s => M.boundary (Set.projIcc 0 M.T hT s) := ⟨_, rfl⟩
  have hb'c : Continuous b' := by
    rw [hb']
    exact hcand.1.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun s => (Set.projIcc 0 M.T hT s).2)
  have hb'eq : ∀ s ∈ Set.Icc 0 M.T, b' s = M.boundary s := fun s hs => by
    simp [hb', Set.projIcc_of_mem hT hs]
  obtain ⟨x0, hx0def⟩ : ∃ x0 : ℝ, x0 = c t0 := ⟨_, rfl⟩
  have hx0 : 0 < x0 := hx0def ▸ hpos t0 ht0
  have hbK : M.boundary t0 < M.K := (hSS.2.2.1 t0 ⟨ht0.1.le, ht0.2⟩).2
  obtain ⟨δ, hδ0, hδT, hcδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < M.T - t0 ∧ c (t0 + δ) < M.boundary t0 := by
    have hev : ∀ᶠ s in nhds t0, c s < M.boundary t0 :=
      hc.continuousAt.eventually (gt_mem_nhds hcon)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hm : 0 < min (ε/2) ((M.T - t0)/2) := lt_min (by linarith) (by linarith [ht0.2])
    refine ⟨min (ε/2) ((M.T - t0)/2), hm, (min_le_right _ _).trans_lt (by linarith [ht0.2]),
      hball ?_⟩
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hm]
    exact (min_le_left _ _).trans_lt (by linarith)

  obtain ⟨h, hh⟩ : ∃ h : ℝ≥0, h = (M.T - t0).toNNReal := ⟨_, rfl⟩
  have hhT : (h : ℝ) = M.T - t0 := by rw [hh]; exact Real.coe_toNNReal _ (by linarith [ht0.2])
  have hhpos : 0 < h := by rw [← NNReal.coe_pos, hhT]; linarith [ht0.2]
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ≥0 → Ω → ℝ, Z = fun u ω => M.stock x0 u ω - b' (t0 + u) := ⟨_, rfl⟩
  have hZc : ∀ ω, Continuous (fun u => Z u ω) := fun ω => by
    rw [hZ]; exact (stock_cont M x0 ω).sub (hb'c.comp (continuous_const.add NNReal.continuous_coe))
  have hZm : ∀ u, Measurable[M.filtration u] (Z u) := fun u => by
    rw [hZ]; exact (stock_meas M x0 u).sub measurable_const
  have hZ0 : ∀ ω, M.B 0 ω = 0 → Z 0 ω < 0 := fun ω hω => by
    rw [hZ]
    simp only [stock_zero M x0 ω hω, NNReal.coe_zero, add_zero]
    rw [hb'eq t0 ⟨ht0.1.le, ht0.2.le⟩, hx0def]; exact sub_neg.2 hcon
  obtain ⟨σ, hσ⟩ : ∃ σ : Ω → ℝ≥0, σ = hitPos Z h := ⟨_, rfl⟩
  have hσh : ∀ ω, σ ω ≤ h := fun ω => hσ ▸ hitPos_le Z h ω
  have hopt : ∀ s : ℝ≥0, MeasurableSet[M.filtration s] {ω | σ ω < s} := fun s =>
    hσ ▸ hitPos_optional Z h M hZc hZm s
  have hσb : ∀ ω u, u < σ ω → Z u ω ≤ 0 := fun ω u hu => hitPos_before Z h ω u (hσ ▸ hu)
  have hσspec : ∀ ω, σ ω < h → 0 ≤ Z (σ ω) ω := fun ω hlt => by
    have := hitPos_spec Z h hZc ω (hσ ▸ hlt); rw [hσ]; exact this
  have hZσ : ∀ ω, M.B 0 ω = 0 → Z (σ ω) ω ≤ 0 := fun ω hω => by
    rcases eq_or_lt_of_le (zero_le : (0:ℝ≥0) ≤ σ ω) with h0 | h0
    · rw [← h0]; exact (hZ0 ω hω).le
    · exact le_of_before_le Z hZc ω _ h0 (hσb ω)
  have hcc : Set.Countable {s | ¬ ContinuousAt c s} := by simp [hc.continuousAt]
  have hsamp := U_sampling M c hc.measurable hcc t0 x0 ⟨ht0.1.le, ht0.2.le⟩ hx0 σ
    (fun ω => by rw [← hh]; exact hσh ω) hopt
  rw [Q2 M c hc hEQ hcK t0 x0 ⟨ht0.1.le, ht0.2⟩ hx0 hx0def.le] at hsamp
  have hW := exp_sampling M x0 h σ hσh hopt
  have hWi : Integrable (fun ω => Real.exp (-M.r * σ ω) * M.stock x0 (σ ω) ω) M.P :=
    Integrable.of_integral_ne_zero (by rw [hW]; exact hx0.ne')
  have hx0K : x0 < M.K := by rw [hx0def]; linarith
  set F := fun ω => Real.exp (-M.r * σ ω) * M.U c (t0 + σ ω) (M.stock x0 (σ ω) ω) +
      M.r * M.K * ∫ u in (0 : ℝ)..(σ ω : ℝ), Real.exp (-M.r * u) *
        Set.indicator {v : ℝ | M.stock x0 v.toNNReal ω ≤ c (t0 + v)} (fun _ => (1 : ℝ)) u with hF
  have hFi : Integrable F M.P := Integrable.of_integral_ne_zero (by rw [← hsamp]; linarith)
  set J := fun ω => ∫ u in (0 : ℝ)..(σ ω : ℝ), Real.exp (-M.r * u) *
        Set.indicator {v : ℝ | c (t0 + v) < M.stock x0 v.toNNReal ω} (fun _ => (1 : ℝ)) u with hJ
  have hSm : ∀ ω, MeasurableSet {v : ℝ | c (t0 + v) < M.stock x0 v.toNNReal ω} := fun ω =>
    (isOpen_lt (hc.comp (continuous_const.add continuous_id))
      ((stock_cont M x0 ω).comp continuous_real_toNNReal)).measurableSet
  have hJ0 : ∀ ω, 0 ≤ J ω := fun ω =>
    intervalIntegral.integral_nonneg (σ ω).2 fun u _ => mul_nonneg (Real.exp_pos _).le
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

  have hFle : ∀ ω, M.B 0 ω = 0 →
      F ω ≤ M.K - Real.exp (-M.r * σ ω) * M.stock x0 (σ ω) ω - M.r * M.K * J ω := by
    intro ω hω
    have hXpos := stock_pos M hx0 (σ ω) ω
    have hZs := hZσ ω hω
    rw [hZ] at hZs
    simp only at hZs
    have hUle : M.U c (t0 + σ ω) (M.stock x0 (σ ω) ω) ≤ M.K - M.stock x0 (σ ω) ω := by
      rcases lt_or_eq_of_le (hσh ω) with hlt | heq
      · have hlt' : (σ ω : ℝ) < h := hlt
        have hmem : t0 + (σ ω : ℝ) ∈ Set.Ico 0 M.T := ⟨add_nonneg ht0.1.le (σ ω).2, by linarith⟩
        rw [hb'eq _ ⟨hmem.1, hmem.2.le⟩] at hZs
        have hbK' := (hSS.2.2.1 _ hmem).2
        refine (Q5 M c hc hEQ hcK _ _ hmem hXpos).trans (le_of_eq ?_)
        rw [(hSS.2.2.2.1 _ hmem _ hXpos).2 (by linarith), Model.payoff, max_eq_left (by linarith)]
      · have heq' : σ ω = h := heq
        have htT : t0 + (σ ω : ℝ) = M.T := by rw [heq', hhT]; ring
        rw [htT, hb'eq _ ⟨hT, le_rfl⟩, hSS.2.1] at hZs
        rw [htT, U_T, Model.payoff, max_eq_left (by linarith)]
    have hinner : (∫ u in (0 : ℝ)..(σ ω : ℝ), Real.exp (-M.r * u) *
        Set.indicator {v : ℝ | M.stock x0 v.toNNReal ω ≤ c (t0 + v)} (fun _ => (1 : ℝ)) u) =
        (1 - Real.exp (-M.r * σ ω)) / M.r - J ω := by
      have hfun : (fun u => Real.exp (-M.r * u) *
          Set.indicator {v : ℝ | M.stock x0 v.toNNReal ω ≤ c (t0 + v)} (fun _ => (1 : ℝ)) u) =
          fun u => Real.exp (-M.r * u) - Real.exp (-M.r * u) *
            Set.indicator {v : ℝ | c (t0 + v) < M.stock x0 v.toNNReal ω} (fun _ => (1 : ℝ)) u := by
        funext u
        by_cases h1 : M.stock x0 u.toNNReal ω ≤ c (t0 + u)
        · rw [Set.indicator_of_mem (show u ∈ {v : ℝ | M.stock x0 v.toNNReal ω ≤ c (t0 + v)} from h1),
            Set.indicator_of_notMem (show u ∉ {v : ℝ | c (t0 + v) < M.stock x0 v.toNNReal ω} from
              not_lt.2 h1)]
          ring
        · rw [Set.indicator_of_notMem (show u ∉ {v : ℝ | M.stock x0 v.toNNReal ω ≤ c (t0 + v)} from h1),
            Set.indicator_of_mem (show u ∈ {v : ℝ | c (t0 + v) < M.stock x0 v.toNNReal ω} from
              lt_of_not_ge h1)]
          ring
      rw [hfun, intervalIntegral.integral_sub
        ((show Continuous (fun u : ℝ => Real.exp (-M.r * u)) by fun_prop).intervalIntegrable _ _)
        (ii_ind _ _ _ _ (hSm ω)), exp_int _ _ hr.ne']
    simp only [hF]
    rw [hinner]
    have he := (Real.exp_pos (-M.r * σ ω)).le
    have := mul_le_mul_of_nonneg_left hUle he
    have hmul : M.r * M.K * ((1 - Real.exp (-M.r * σ ω)) / M.r - J ω) =
        M.K - M.K * Real.exp (-M.r * σ ω) - M.r * M.K * J ω := by
      field_simp
    rw [hmul]
    nlinarith

  set H := fun ω => M.K - Real.exp (-M.r * σ ω) * M.stock x0 (σ ω) ω - F ω with hH
  have hKW : Integrable (fun ω => M.K - Real.exp (-M.r * σ ω) * M.stock x0 (σ ω) ω) M.P :=
    (integrable_const _).sub hWi
  have hHi : Integrable H M.P := hKW.sub hFi
  have hHint : ∫ ω, H ω ∂M.P = 0 := by
    simp only [hH]
    rw [integral_sub hKW hFi, integral_sub (integrable_const _) hWi, hW, ← hsamp]
    simp
  have hH0 : 0 ≤ᵐ[M.P] H := by
    filter_upwards [B0 M] with ω hω
    have := hFle ω hω
    have := mul_nonneg (mul_pos hr hK).le (hJ0 ω)
    simp only [hH, Pi.zero_apply]
    linarith
  have hHz := (integral_eq_zero_iff_of_nonneg_ae hH0 hHi).1 hHint

  obtain ⟨δ', hδ'⟩ : ∃ δ' : ℝ≥0, δ' = δ.toNNReal := ⟨_, rfl⟩
  have hδ'c : (δ' : ℝ) = δ := by rw [hδ']; exact Real.coe_toNNReal _ hδ0.le
  have hδ'ne : δ' ≠ 0 := by intro h0; rw [h0] at hδ'c; simp at hδ'c; linarith
  set y := c (t0 + δ) with hy
  set μd := (M.r - M.sigma ^ 2 / 2) * δ with hμd
  set a0 := (|y / x0| + |μd|) / M.sigma with ha0
  apply gauss_pos M δ' hδ'ne a0
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [B0 M, hHz] with ω hω0 hHω
  intro hmem
  simp only [Set.mem_preimage, Set.mem_Ioi] at hmem

  have hJz : J ω ≤ 0 := by
    have := hFle ω hω0
    simp only [hH, Pi.zero_apply] at hHω
    have hrK : 0 < M.r * M.K := mul_pos hr hK
    by_contra hJp
    push Not at hJp
    have := mul_pos hrK hJp
    linarith

  have hE : y < M.stock x0 δ' ω := by
    have h1 : M.sigma * a0 = |y / x0| + |μd| := by
      rw [ha0]; field_simp [M.sigma_pos.ne']
    have h2 : M.sigma * a0 < M.sigma * M.B δ' ω := mul_lt_mul_of_pos_left hmem M.sigma_pos
    have h3 : y / x0 < Real.exp (M.sigma * M.B δ' ω + μd) := by
      have := Real.add_one_le_exp (M.sigma * M.B δ' ω + μd)
      have := le_abs_self (y / x0)
      have := neg_abs_le μd
      linarith
    simp only [Model.stock, hδ'c]
    rw [hμd] at h3
    exact (div_lt_iff₀' hx0).1 h3

  obtain ⟨p, hp0, hpσ, hgp⟩ : ∃ p : ℝ, 0 < p ∧ p ≤ σ ω ∧
      c (t0 + p) < M.stock x0 p.toNNReal ω := by
    by_cases hδσ : δ < σ ω
    · exact ⟨δ, hδ0, hδσ.le, by rw [← hδ']; exact hE⟩
    · push Not at hδσ
      have hlt : σ ω < h := by
        rw [← NNReal.coe_lt_coe, hhT]; linarith
      have hsp := hσspec ω hlt
      rw [hZ] at hsp
      simp only at hsp
      have hmem1 : t0 + (σ ω : ℝ) ∈ Set.Icc 0 M.T :=
        ⟨add_nonneg ht0.1.le (σ ω).2, by linarith [ht0.2]⟩
      rw [hb'eq _ hmem1] at hsp
      have hbm : M.boundary t0 ≤ M.boundary (t0 + σ ω) := hSS.1 (by linarith [(σ ω).2])
      have hcm : c (t0 + σ ω) ≤ c (t0 + δ) :=
        hmono hmem1 ⟨by linarith [ht0.1], by linarith⟩ (by linarith)
      have hσpos : 0 < σ ω := by
        rcases eq_or_lt_of_le (zero_le : (0:ℝ≥0) ≤ σ ω) with h0 | h0
        · exfalso
          have := hσspec ω hlt
          rw [← h0] at this
          linarith [hZ0 ω hω0]
        · exact h0
      refine ⟨σ ω, hσpos, le_rfl, ?_⟩
      rw [Real.toNNReal_coe]
      linarith

  have hgc : Continuous (fun u : ℝ => M.stock x0 u.toNNReal ω - c (t0 + u)) :=
    ((stock_cont M x0 ω).comp continuous_real_toNNReal).sub
      (hc.comp (continuous_const.add continuous_id))
  have hev : ∀ᶠ u in nhds p, 0 < M.stock x0 u.toNNReal ω - c (t0 + u) :=
    hgc.continuousAt.eventually (lt_mem_nhds (by linarith))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set a := p - min ε p / 2 with ha
  have hm : 0 < min ε p := lt_min hε hp0
  have hap : a < p := by rw [ha]; linarith
  have ha0' : 0 ≤ a := by rw [ha]; linarith [min_le_right ε p]
  have hpos' : 0 < ∫ u in a..p, Real.exp (-M.r * u) *
      Set.indicator {v : ℝ | c (t0 + v) < M.stock x0 v.toNNReal ω} (fun _ => (1 : ℝ)) u := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (ii_ind _ _ _ _ (hSm ω)) ?_ hap
    intro u hu
    have hd : dist u p < ε := by
      rw [Real.dist_eq, abs_of_neg (by linarith [hu.2])]
      linarith [hu.1, min_le_left ε p]
    have := hball hd
    rw [Set.indicator_of_mem (show u ∈ {v : ℝ | c (t0 + v) < M.stock x0 v.toNNReal ω} by
      simp only [Set.mem_setOf_eq]; linarith), mul_one]
    exact Real.exp_pos _
  have hmono' := intervalIntegral.integral_mono_interval (μ := volume) ha0' hap.le hpσ
    (f := fun u => Real.exp (-M.r * u) *
      Set.indicator {v : ℝ | c (t0 + v) < M.stock x0 v.toNNReal ω} (fun _ => (1 : ℝ)) u)
    (Filter.Eventually.of_forall fun u => mul_nonneg (Real.exp_pos _).le
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
    (ii_ind _ _ _ _ (hSm ω))
  have : 0 < J ω := lt_of_lt_of_le hpos' hmono'
  linarith

theorem main (M : Model Ω) (c : ℝ → ℝ) (hc : Continuous c) (hcand : M.Candidate c)
    (hsol : M.Solves c) : Set.EqOn c M.boundary (Set.Icc 0 M.T) := by
  have hT := M.T_pos
  have hcl : closure (Set.Ioo 0 M.T) = Set.Icc 0 M.T := closure_Ioo hT.ne
  have hcK : ∀ s ∈ Set.Icc 0 M.T, c s ≤ M.K := by
    have : closure (Set.Ioo 0 M.T) ⊆ {s | c s ≤ M.K} :=
      closure_minimal (fun s hs => (hcand.2.2 s hs).2.le) (isClosed_le hc continuous_const)
    rw [hcl] at this
    exact this
  have hEQ : ∀ s ∈ Set.Icc 0 M.T, 0 < c s → M.U c s (c s) = M.K - c s := fun s hs hp => by
    rw [U_eq_kernels M c s (c s) hs.2 hp.le]
    exact (hsol s hs).symm
  have hpos : ∀ s ∈ Set.Ioo 0 M.T, 0 < c s := fun s hs => (hcand.2.2 s hs).1
  have h8 : ∀ s ∈ Set.Ioo 0 M.T, M.boundary s ≤ c s := fun s hs =>
    step8 M c hc hcand.2.1 hEQ hcK hpos s hs
  have h9 : ∀ s ∈ Set.Ioo 0 M.T, c s ≤ M.boundary s := fun s hs =>
    step9 M c hc hEQ hcK hpos h8 s hs
  have hIoo : Set.EqOn c M.boundary (Set.Ioo 0 M.T) := fun s hs =>
    le_antisymm (h9 s hs) (h8 s hs)
  exact hIoo.of_subset_closure hc.continuousOn (candidate_boundary M).1 Set.Ioo_subset_Icc_self
    hcl.ge

end UniqAux

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) :
    ∀ c : ℝ → ℝ, M.Candidate c → M.Solves c → Set.EqOn c M.boundary (Set.Icc 0 M.T) := by
  intro c hcand hsol
  have hT := M.T_pos.le
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ → ℝ, c' = fun s => c (Set.projIcc 0 M.T hT s) := ⟨_, rfl⟩
  have hc'c : Continuous c' := by
    rw [hc']
    exact hcand.1.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun s => (Set.projIcc 0 M.T hT s).2)
  have hc'eq : ∀ s ∈ Set.Icc 0 M.T, c' s = c s := fun s hs => by
    simp [hc', Set.projIcc_of_mem hT hs]
  have hcand' : M.Candidate c' := by
    refine ⟨hc'c.continuousOn, fun s hs u hu hsu => ?_, fun s hs => ?_⟩
    · rw [hc'eq s hs, hc'eq u hu]; exact hcand.2.1 hs hu hsu
    · rw [hc'eq s (Set.Ioo_subset_Icc_self hs)]; exact hcand.2.2 s hs
  have hsol' : M.Solves c' := by
    intro s hs
    have hprem : M.premium c' s (c' s) = M.premium c s (c s) := by
      rw [hc'eq s hs]
      unfold Model.premium
      congr 1
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by linarith [hs.2])] at hu
      rw [hc'eq (s + u) ⟨by linarith [hs.1, hu.1], by linarith [hu.2]⟩]
    rw [hprem, hc'eq s hs]
    exact hsol s hs
  have hmain := UniqAux.main M c' hc'c hcand' hsol'
  intro s hs
  rw [← hc'eq s hs]
  exact hmain hs
