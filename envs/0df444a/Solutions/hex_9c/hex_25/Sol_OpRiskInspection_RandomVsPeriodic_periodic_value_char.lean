-- Prove2me | solution 1 for OpRiskInspection.RandomVsPeriodic.periodic_value_char
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:06:16.950225+00:00
-- url     : https://prove2.me/submissions/1be6b030-8b7e-4589-9a71-ccabe65b26a7

import Mathlib
import Definitions.hex_df.hex_e3.Def_OpRiskInspection_RandomVsPeriodic_ClosedForms
import Definitions.hex_dd.hex_1d.Def_OpRiskInspection_RandomVsPeriodic_Normalized
import Theorems.hex_78.hex_b8.Thm_OpRiskInspection_RandomVsPeriodic_lemma_4
import Theorems.hex_6d.hex_ff.Thm_OpRiskInspection_RandomVsPeriodic_periodic_regimes

open Real

namespace PVAux
open OpRiskInspection.RandomVsPeriodic

lemma psiR_le (z y : ℝ) (hy : 0 < y) (hy1 : y ≤ 1) : psiR z ≤ z * y - Real.log y := by
  unfold psiR
  have hl := Real.log_le_sub_one_of_pos hy
  split_ifs with h
  · nlinarith
  · have hz : 0 < z := by linarith
    have := Real.log_le_sub_one_of_pos (mul_pos hz hy)
    rw [Real.log_mul hz.ne' hy.ne'] at this
    linarith

lemma psiR_le_self (z : ℝ) : psiR z ≤ z := by
  unfold psiR
  split_ifs with h
  · exact le_rfl
  · have := Real.log_le_sub_one_of_pos (show 0 < z by linarith); linarith

lemma psiR_of_le (z : ℝ) (h : z ≤ 1) : psiR z = z := by unfold psiR; simp [h]

lemma psiR_of_gt (z : ℝ) (h : 1 < z) : psiR z = 1 + Real.log z := by
  unfold psiR; simp [not_le.mpr h]

/-- the unimodal function in the partial-effort branch, as a function of `z = e^m` -/
noncomputable def Afun (β t : ℝ) : ℝ := (1 - β/2) * t + (β - 1) * Real.log t + β/2 * t⁻¹

lemma Afun_deriv (β t : ℝ) (ht : 0 < t) :
    HasDerivAt (Afun β) ((1 - β/2) + (β - 1) * t⁻¹ + β/2 * (-(t^2)⁻¹)) t := by
  unfold Afun
  exact ((((hasDerivAt_id' t).const_mul (1 - β/2)).add
    ((Real.hasDerivAt_log ht.ne').const_mul (β - 1))).add
    ((hasDerivAt_inv ht.ne').const_mul (β/2))).congr_deriv (by ring)

lemma Afun_cont (β : ℝ) (a b : ℝ) (ha : 0 < a) : ContinuousOn (Afun β) (Set.Icc a b) := by
  intro t ht
  exact (Afun_deriv β t (by linarith [ht.1])).continuousAt.continuousWithinAt

lemma deriv_form (β t : ℝ) (ht : 0 < t) :
    (1 - β/2) + (β - 1) * t⁻¹ + β/2 * (-(t^2)⁻¹) = (t - 1) * ((1 - β/2) * t + β/2) / t^2 := by
  field_simp; ring

lemma Afun_ge (β E z : ℝ) (h1z : 1 ≤ z) (hzE : z ≤ E) :
    min (Afun β 1) (Afun β E) ≤ Afun β z := by
  by_cases hL : 0 ≤ (1 - β/2) * z + β/2
  · have hm : MonotoneOn (Afun β) (Set.Icc 1 z) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => (1 - β/2) + (β - 1) * t⁻¹ + β/2 * (-(t^2)⁻¹)) (convex_Icc 1 z) (Afun_cont β 1 z one_pos)
        (fun t ht => ?_) (fun t ht => ?_)
      · rw [interior_Icc] at ht
        exact (Afun_deriv β t (by linarith [ht.1])).hasDerivWithinAt
      · rw [interior_Icc] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        show 0 ≤ _ + _ + _
        rw [deriv_form β t ht0]
        apply div_nonneg _ (by positivity)
        apply mul_nonneg (by linarith [ht.1])
        -- linear function nonneg between 1 and z
        nlinarith [ht.1, ht.2]
    exact min_le_of_left_le (hm ⟨le_rfl, h1z⟩ ⟨h1z, le_rfl⟩ h1z)
  · push Not at hL
    have hslope : 1 - β/2 < 0 := by nlinarith
    have hm : AntitoneOn (Afun β) (Set.Icc z E) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => (1 - β/2) + (β - 1) * t⁻¹ + β/2 * (-(t^2)⁻¹)) (convex_Icc z E)
        (Afun_cont β z E (by linarith)) (fun t ht => ?_) (fun t ht => ?_)
      · rw [interior_Icc] at ht
        exact (Afun_deriv β t (by linarith [ht.1])).hasDerivWithinAt
      · rw [interior_Icc] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        rw [deriv_form β t ht0]
        apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
        apply mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.1])
        nlinarith [ht.1, ht.2]
    exact min_le_of_right_le (hm ⟨le_rfl, hzE⟩ ⟨hzE, le_rfl⟩ hzE)

end PVAux

namespace PVAux
open OpRiskInspection.RandomVsPeriodic

noncomputable def T (p : Params) (K ε C : ℝ) : ℝ :=
  (mubar p - p.c * (C + (K * p.r / p.c) * hInsp ε)) / p.r

lemma T_anti (p : Params) (hp : Standing p) (K ε C₁ C₂ : ℝ) (h : C₁ ≤ C₂) :
    T p K ε C₂ ≤ T p K ε C₁ := by
  unfold T
  apply div_le_div_of_nonneg_right _ hp.hr.le
  nlinarith [hp.hc]

lemma agent_w (p : Params) (F : MeasureTheory.Measure ℝ) (a : Effort) (P w : ℝ) :
    agentPayoff p F a P w = w / p.r + agentPayoff p F a P 0 := by
  unfold agentPayoff; ring

lemma princ_eq (p : Params) (hp : Standing p) (K v : ℝ) (F : MeasureTheory.Measure ℝ)
    (a : Effort) (P w : ℝ) :
    principalPayoff p K v F a P w =
      reducedPayoff p K v F a + p.pibar - agentPayoff p F a P w := by
  have hr : p.r ≠ 0 := hp.hr.ne'
  unfold agentPayoff principalPayoff reducedPayoff mubar
  have h1 : (p.mu - p.r * p.pibar) / p.r = p.mu / p.r - p.pibar := by field_simp
  have h2 : (p.mu - w) / p.r = p.mu / p.r - w / p.r := sub_div _ _ _
  rw [h1, h2]; ring

lemma agent0_nonpos (p : Params) (hp : Standing p) (v P : ℝ) (hv : 0 < v) (hP : 0 ≤ P)
    (a : Effort) (ha : Admissible a) : agentPayoff p (periodicLaw v) a P 0 ≤ 0 := by
  obtain ⟨_, ha0, _⟩ := ha
  unfold agentPayoff discF effortInt penaltyInt periodicLaw
  simp only [MeasureTheory.integral_dirac]
  have hv' : 0 ≤ 1 / v := by positivity
  have I1 : 0 ≤ ∫ t in (0:ℝ)..(1/v), a t * exp (-(p.r * t)) :=
    intervalIntegral.integral_nonneg hv' (fun t _ => mul_nonneg (ha0 t) (exp_pos _).le)
  have I2 : 0 ≤ expCount p a (1 / v) := by
    unfold expCount
    exact mul_nonneg hp.hlam.le
      (intervalIntegral.integral_nonneg hv' (fun t _ => (exp_pos _).le))
  have hd : 0 < 1 - exp (-(p.r * (1 / v))) := by
    have : exp (-(p.r * (1 / v))) < 1 := by
      rw [Real.exp_lt_one_iff]; have := mul_pos hp.hr (one_div_pos.mpr hv); linarith
    linarith
  have t1 : 0 ≤ p.c * (∫ t in (0:ℝ)..(1/v), a t * exp (-(p.r * t))) / (1 - exp (-(p.r * (1 / v)))) :=
    div_nonneg (mul_nonneg hp.hc.le I1) hd.le
  have t2 : 0 ≤ P * (expCount p a (1 / v) * exp (-(p.r * (1 / v)))) /
      (1 - exp (-(p.r * (1 / v)))) :=
    div_nonneg (mul_nonneg hP (mul_nonneg I2 (exp_pos _).le)) hd.le
  simp only [zero_div]
  linarith

/-- every best response with nonnegative penalty yields an achievable reduced payoff -/
lemma achievable_of_opt (p : Params) (hp : Standing p) (K v P : ℝ) (hv : 0 < v) (hP : 0 ≤ P)
    (a : Effort) (ha : AgentOptimal p (periodicLaw v) P a) :
    Achievable p K periodicLaw (reducedPayoff p K v (periodicLaw v) a) := by
  have hA := agent0_nonpos p hp v P hv hP a ha.1
  refine ⟨v, P, p.r * (p.pibar - agentPayoff p (periodicLaw v) a P 0), a, hv, hP,
    mul_nonneg hp.hr.le (by linarith [hp.hpibar]), ha, ?_, ?_⟩
  · rw [agent_w]; field_simp [hp.hr.ne']; linarith
  · rw [princ_eq p hp, agent_w]
    field_simp [hp.hr.ne']
    ring

lemma achievable_le (p : Params) (hp : Standing p) (K x : ℝ)
    (hx : Achievable p K periodicLaw x) :
    ∃ v P a, 0 < v ∧ 0 ≤ P ∧ AgentOptimal p (periodicLaw v) P a ∧
      x ≤ reducedPayoff p K v (periodicLaw v) a := by
  obtain ⟨v, P, w, a, hv, hP, _, ha, hpart, rfl⟩ := hx
  refine ⟨v, P, a, hv, hP, ha, ?_⟩
  rw [princ_eq p hp]; linarith

end PVAux

namespace PVAux
open OpRiskInspection.RandomVsPeriodic


lemma E1_pos (p : Params) (hp : Standing p) (v : ℝ) (hv : 0 < v) : 0 < exp (p.r / v) - 1 := by
  have : 1 < exp (p.r / v) := Real.one_lt_exp_iff.mpr (div_pos hp.hr hv)
  linarith

lemma V0D_eq (p : Params) (hp : Standing p) (K v : ℝ) (hv : 0 < v) :
    V0D p K v = T p K (p.r / v) (cost0D (betaN p) (p.r / v)) := by
  have hE := (E1_pos p hp v hv).ne'
  have hc := hp.hc.ne'; have hr := hp.hr.ne'
  unfold V0D T cost0D hInsp betaN
  field_simp
  ring

lemma VbarD_eq (p : Params) (hp : Standing p) (K v P : ℝ) (hv : 0 < v) (hP : 0 < P) :
    VbarD p K v P = T p K (p.r / v)
      (1 - (p.r / v) / (exp (p.r / v) - 1) +
        (betaN p * (1 - exp (-(p.r / v))) / 2) * (exp (p.r / v) * (p.c / (P * p.lam))) -
        Real.log (exp (p.r / v) * (p.c / (P * p.lam)))) := by
  have hE := (E1_pos p hp v hv).ne'
  have hc := hp.hc.ne'; have hr := hp.hr.ne'; have hl := hp.hlam.ne'
  have hPl : P * p.lam / p.c ≠ 0 := by have := hp.hlam; have := hp.hc; positivity
  have hlog : Real.log (exp (p.r / v) * (p.c / (P * p.lam))) =
      p.r / v - Real.log (P * p.lam / p.c) := by
    rw [Real.log_mul (exp_pos _).ne' (by have := hp.hlam; have := hp.hc; positivity),
      Real.log_exp, Real.log_div hc (mul_ne_zero hP.ne' hl), Real.log_div (mul_ne_zero hP.ne' hl) hc]
    ring
  rw [hlog]
  unfold VbarD T hInsp betaN
  generalize Real.log (P * p.lam / p.c) = m
  rw [Real.exp_neg]
  have hE0 : exp (p.r / v) ≠ 0 := (exp_pos _).ne'
  have h1 : 1 - (exp (p.r / v))⁻¹ ≠ 0 := by
    rw [sub_ne_zero]; intro h
    have : exp (p.r / v) = 1 := by
      have := congrArg (·⁻¹) h; simpa using this.symm
    exact hE (by rw [this]; ring)
  have hv' := hv.ne'
  field_simp
  ring

noncomputable def numU (β E ε z : ℝ) : ℝ :=
  (z - 1 - Real.log z) + β * ((E - ε) - (z - Real.log z)) + β * (z - 1) ^ 2 / (2 * z)

lemma VunderD_eq (p : Params) (hp : Standing p) (K v P : ℝ) (hv : 0 < v)
    (hz : 1 < P * p.lam / p.c) :
    VunderD p K v P = T p K (p.r / v)
      (numU (betaN p) (exp (p.r / v)) (p.r / v) (P * p.lam / p.c) / (exp (p.r / v) - 1)) := by
  have hE := (E1_pos p hp v hv).ne'
  have hc := hp.hc.ne'; have hr := hp.hr.ne'; have hl := hp.hlam.ne'
  have hlogpos : 0 < Real.log (P * p.lam / p.c) := Real.log_pos hz
  have hvD : p.r / vD p P = Real.log (P * p.lam / p.c) := by
    unfold vD; field_simp
  have hP : P ≠ 0 := by
    intro h; rw [h] at hz; simp at hz; linarith
  unfold VunderD
  rw [hvD, Real.exp_log (by linarith)]
  unfold T hInsp betaN numU
  have hz0 : P * p.lam / p.c ≠ 0 := by linarith
  generalize Real.log (P * p.lam / p.c) = m
  field_simp
  ring

end PVAux


namespace PVAux
open OpRiskInspection.RandomVsPeriodic

lemma numU_afun (β E ε z : ℝ) (hz : 0 < z) :
    numU β E ε z = Afun β z - 1 - β + β * (E - ε) := by
  unfold numU Afun; field_simp; ring

lemma numU_one (β ε : ℝ) (hε : 0 < ε) :
    numU β (exp ε) ε 1 = (exp ε - 1) * cost0D β ε := by
  have hE : exp ε - 1 ≠ 0 := by have := Real.one_lt_exp_iff.mpr hε; linarith
  unfold numU cost0D; simp only [Real.log_one]; field_simp; ring

lemma numU_E (β ε : ℝ) (hε : 0 < ε) :
    numU β (exp ε) ε (exp ε) =
      (exp ε - 1) * (1 - ε / (exp ε - 1) + β * (1 - exp (-ε)) / 2) := by
  have hE : exp ε - 1 ≠ 0 := by have := Real.one_lt_exp_iff.mpr hε; linarith
  unfold numU; rw [Real.log_exp, Real.exp_neg]
  have := (exp_pos ε).ne'
  field_simp; ring

lemma numU_ge (β ε z : ℝ) (hε : 0 < ε) (h1 : 1 ≤ z) (hzE : z ≤ exp ε) :
    (exp ε - 1) * costD β ε ≤ numU β (exp ε) ε z := by
  have hE : 0 < exp ε - 1 := by have := Real.one_lt_exp_iff.mpr hε; linarith
  have key := Afun_ge β (exp ε) z h1 hzE
  rw [numU_afun β _ ε z (by linarith)]
  have e1 := numU_afun β (exp ε) ε 1 one_pos
  have e2 := numU_afun β (exp ε) ε (exp ε) (exp_pos ε)
  rw [numU_one β ε hε] at e1
  rw [numU_E β ε hε] at e2
  have hAD : costAD β ε ≤ 1 - ε / (exp ε - 1) + β * (1 - exp (-ε)) / 2 := by
    unfold costAD; linarith [psiR_le_self (β * (1 - exp (-ε)) / 2)]
  have hD0 : costD β ε ≤ cost0D β ε := min_le_left _ _
  have hDA : costD β ε ≤ costAD β ε := min_le_right _ _
  rcases min_choice (Afun β 1) (Afun β (exp ε)) with h | h
  · rw [h] at key; nlinarith
  · rw [h] at key; nlinarith

lemma one_lt_beta (p : Params) (hp : Standing p) : 1 < betaN p := by
  have h1 := hp.asm1a
  unfold betaN
  rw [lt_div_iff₀ (mul_pos hp.hc hp.hr)]
  rw [lt_div_iff₀ hp.hr] at h1
  linarith

end PVAux

open OpRiskInspection.RandomVsPeriodic PVAux

theorem solution (p : Params) (hp : Standing p) (K : ℝ) (hK : 0 < K) :
    (∀ x, Achievable p K periodicLaw x → ∃ ε, 0 < ε ∧
      x ≤ (mubar p - p.c * (costD (betaN p) ε + (K * p.r / p.c) * hInsp ε)) / p.r) ∧
    (∀ ε, 0 < ε → Achievable p K periodicLaw
      ((mubar p - p.c * (costD (betaN p) ε + (K * p.r / p.c) * hInsp ε)) / p.r)) := by
  have hc := hp.hc; have hr := hp.hr; have hl := hp.hlam
  have hβ := one_lt_beta p hp
  constructor
  · intro x hx
    obtain ⟨v, P, a, hv, hP, ha, hxle⟩ := achievable_le p hp K x hx
    have hε : 0 < p.r / v := div_pos hr hv
    refine ⟨p.r / v, hε, le_trans hxle ?_⟩
    change _ ≤ T p K (p.r / v) (costD (betaN p) (p.r / v))
    obtain ⟨hi, hii, hiii⟩ := periodic_regimes p hp K v P hK hv hP a ha
    by_cases hPc : P ≤ p.c / p.lam
    · rw [hiii hPc, V0D_eq p hp K v hv]
      exact T_anti p hp K _ _ _ (min_le_left _ _)
    push Not at hPc
    have hz : 1 < P * p.lam / p.c := by
      rw [lt_div_iff₀ hc]; rw [div_lt_iff₀ hl] at hPc; linarith
    have hPpos : 0 < P := lt_trans (by positivity) hPc
    have hlogpos : 0 < Real.log (P * p.lam / p.c) := Real.log_pos hz
    by_cases hvv : vD p P < v
    · rw [hi hPc hvv, VbarD_eq p hp K v P hv hPpos]
      apply T_anti p hp K
      have hεm : p.r / v < Real.log (P * p.lam / p.c) := by
        unfold vD at hvv
        rw [div_lt_iff₀ hlogpos] at hvv
        rw [div_lt_iff₀ hv]; linarith
      have hEle : exp (p.r / v) ≤ P * p.lam / p.c := by
        rw [← Real.exp_log (by linarith : 0 < P * p.lam / p.c)]
        exact Real.exp_le_exp.mpr hεm.le
      have hy0 : 0 < exp (p.r / v) * (p.c / (P * p.lam)) := by positivity
      have hy1 : exp (p.r / v) * (p.c / (P * p.lam)) ≤ 1 := by
        have : p.c / (P * p.lam) = (P * p.lam / p.c)⁻¹ := (inv_div _ _).symm
        rw [this, ← div_eq_mul_inv, div_le_one (by linarith)]; exact hEle
      have := psiR_le (betaN p * (1 - exp (-(p.r / v))) / 2) _ hy0 hy1
      refine le_trans (min_le_right _ _) ?_
      unfold costAD; linarith
    · push Not at hvv
      rw [hii hPc hvv, VunderD_eq p hp K v P hv hz]
      apply T_anti p hp K
      have hzE : P * p.lam / p.c ≤ exp (p.r / v) := by
        unfold vD at hvv
        rw [le_div_iff₀ hlogpos] at hvv
        have : Real.log (P * p.lam / p.c) ≤ p.r / v := by
          rw [le_div_iff₀ hv]; linarith
        calc P * p.lam / p.c = exp (Real.log (P * p.lam / p.c)) :=
              (Real.exp_log (by linarith)).symm
          _ ≤ exp (p.r / v) := Real.exp_le_exp.mpr this
      have hE : 0 < exp (p.r / v) - 1 := by
        have := Real.one_lt_exp_iff.mpr hε; linarith
      rw [le_div_iff₀ hE, mul_comm]
      exact numU_ge _ _ _ hε hz.le hzE
  · intro ε hε
    have hv : 0 < p.r / ε := div_pos hr hε
    have hεv : p.r / (p.r / ε) = ε := by field_simp
    have hE1 : 1 < exp ε := Real.one_lt_exp_iff.mpr hε
    change Achievable p K periodicLaw (T p K ε (costD (betaN p) ε))
    by_cases h0 : cost0D (betaN p) ε ≤ costAD (betaN p) ε
    · have hP0 : (0:ℝ) ≤ p.c / p.lam := by positivity
      have ha := ((lemma_4 p hp).2 (p.r / ε) 0 hv le_rfl hP0).1
      have hach := achievable_of_opt p hp K (p.r / ε) 0 hv le_rfl _ ha
      rw [((periodic_regimes p hp K (p.r / ε) 0 hK hv le_rfl _ ha).2.2 hP0),
        V0D_eq p hp K _ hv, hεv] at hach
      unfold costD; rw [min_eq_left h0]; exact hach
    push Not at h0
    set β := betaN p with hβdef
    set q := 1 - exp (-ε) with hq
    have hq0 : 0 < q := by
      rw [hq]; have : exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
    by_cases hbig : 1 < β * q / 2
    · set P := p.c / p.lam * (exp ε * (β * q / 2)) with hPdef
      have hPz : P * p.lam / p.c = exp ε * (β * q / 2) := by
        rw [hPdef]; field_simp
      have hzE : exp ε < P * p.lam / p.c := by
        rw [hPz]; nlinarith [exp_pos ε]
      have hPc : p.c / p.lam < P := by
        have : 1 < P * p.lam / p.c := by linarith
        rw [lt_div_iff₀ hc] at this
        rw [div_lt_iff₀ hl]; linarith
      have hPpos : 0 < P := lt_trans (by positivity) hPc
      obtain ⟨a, ha, -⟩ := (lemma_4 p hp).1 (p.r / ε) P hv hPc
      have hvD : vD p P < p.r / ε := by
        unfold vD
        have hlog : ε < Real.log (P * p.lam / p.c) := by
          rw [Real.lt_log_iff_exp_lt (by linarith)]; exact hzE
        exact div_lt_div_of_pos_left hr hε hlog
      have hach := achievable_of_opt p hp K (p.r / ε) P hv hPpos.le _ ha
      rw [(periodic_regimes p hp K (p.r / ε) P hK hv hPpos.le _ ha).1 hPc hvD,
        VbarD_eq p hp K _ P hv hPpos, hεv] at hach
      convert hach using 2
      unfold costD; rw [min_eq_right h0.le]
      have hy : exp ε * (p.c / (P * p.lam)) = (β * q / 2)⁻¹ := by
        have : p.c / (P * p.lam) = (P * p.lam / p.c)⁻¹ := (inv_div _ _).symm
        rw [this, hPz]; field_simp
      rw [hy, Real.log_inv]
      unfold costAD; rw [psiR_of_gt _ hbig, ← hq, ← hβdef]
      field_simp; ring
    · push Not at hbig
      set P := p.c / p.lam * exp ε with hPdef
      have hPz : P * p.lam / p.c = exp ε := by rw [hPdef]; field_simp
      have hPc : p.c / p.lam < P := by
        have : 1 < P * p.lam / p.c := by linarith
        rw [lt_div_iff₀ hc] at this
        rw [div_lt_iff₀ hl]; linarith
      have hPpos : 0 < P := lt_trans (by positivity) hPc
      obtain ⟨a, ha, -⟩ := (lemma_4 p hp).1 (p.r / ε) P hv hPc
      have hvD : p.r / ε ≤ vD p P := by
        unfold vD; rw [hPz, Real.log_exp]
      have hach := achievable_of_opt p hp K (p.r / ε) P hv hPpos.le _ ha
      rw [(periodic_regimes p hp K (p.r / ε) P hK hv hPpos.le _ ha).2.1 hPc hvD,
        VunderD_eq p hp K _ P hv (by rw [hPz]; exact hE1), hεv, hPz, numU_E _ ε hε] at hach
      convert hach using 2
      unfold costD; rw [min_eq_right h0.le]
      have hE : exp ε - 1 ≠ 0 := by linarith
      unfold costAD; rw [psiR_of_le _ hbig, ← hq, ← hβdef]
      field_simp
