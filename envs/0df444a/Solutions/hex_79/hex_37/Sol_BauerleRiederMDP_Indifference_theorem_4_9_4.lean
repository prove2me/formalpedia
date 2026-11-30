-- Prove2me | solution 1 for BauerleRiederMDP.Indifference.theorem_4_9_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:15:27.215067+00:00
-- url     : https://prove2.me/submissions/00686fa7-a6dc-4198-94ca-a2c431331fe3

import Mathlib
import Definitions.hex_8c.hex_ee.Def_BauerleRiederMDP_Indifference_Market_VH
import Definitions.hex_38.hex_68.Def_BauerleRiederMDP_Indifference_Market_IsIndifferencePrice
import Definitions.hex_ab.hex_75.Def_BauerleRiederMDP_Indifference_Market_v
import Definitions.hex_cb.hex_1c.Def_BauerleRiederMDP_Indifference_Market_dseq
open MeasureTheory
namespace BauerleRiederMDP.Indifference.MainProof
open Market
variable (M : Market)
theorem integral_P (f : Fin 4 → ℝ) : ∫ ω, f ω ∂M.P = ∑ k, M.p k * f k := by
  unfold Market.P
  rw [integral_finsetSum_measure (fun k _ =>
    (Integrable.of_finite (μ := Measure.dirac k)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (M.p_pos k).le, smul_eq_mul]
noncomputable def obj (D : ℝ → ℝ → ℝ) (s ŝ a : ℝ) : ℝ :=
  ∫ ω, Real.exp (-M.γ * a * (M.Rt ω - 1)) * D (s * M.Rt ω) (ŝ * M.Rh ω) ∂M.P
theorem obj_eq (D : ℝ → ℝ → ℝ) (s ŝ a : ℝ) : obj M D s ŝ a =
    ∑ k, M.p k * (Real.exp (-M.γ * a * (M.Rt k - 1)) * D (s * M.Rt k) (ŝ * M.Rh k)) :=
  integral_P M _
theorem dGo_succ (H : Claim) (k : ℕ) (s ŝ : ℝ) :
    M.dGo H (k + 1) s ŝ = ⨅ a : ℝ, obj M (M.dGo H k) s ŝ a := rfl
theorem obj_nonneg (D : ℝ → ℝ → ℝ) (hD : ∀ s ŝ, 0 ≤ D s ŝ) (s ŝ a : ℝ) : 0 ≤ obj M D s ŝ a := by
  rw [obj_eq]
  exact Finset.sum_nonneg fun k _ =>
    mul_nonneg (M.p_pos k).le (mul_nonneg (Real.exp_pos _).le (hD _ _))
theorem bdd_obj (D : ℝ → ℝ → ℝ) (hD : ∀ s ŝ, 0 ≤ D s ŝ) (s ŝ : ℝ) :
    BddBelow (Set.range (obj M D s ŝ)) :=
  ⟨0, by rintro _ ⟨a, rfl⟩; exact obj_nonneg M D hD s ŝ a⟩
theorem dGo_nonneg (H : Claim) : ∀ k s ŝ, 0 ≤ M.dGo H k s ŝ
  | 0, s, ŝ => (Real.exp_pos _).le
  | k + 1, s, ŝ => by
    rw [dGo_succ]
    exact Real.iInf_nonneg fun a => obj_nonneg M _ (dGo_nonneg H k) s ŝ a
theorem continuous_obj (D : ℝ → ℝ → ℝ) (s ŝ : ℝ) : Continuous (obj M D s ŝ) := by
  have : obj M D s ŝ = fun a =>
      ∑ k, M.p k * (Real.exp (-M.γ * a * (M.Rt k - 1)) * D (s * M.Rt k) (ŝ * M.Rh k)) := by
    funext a; exact obj_eq M D s ŝ a
  rw [this]; fun_prop
theorem measurable_obj (D : ℝ → ℝ → ℝ) (hD : Measurable (Function.uncurry D)) (a : ℝ) :
    Measurable (fun p : ℝ × ℝ => obj M D p.1 p.2 a) := by
  have : (fun p : ℝ × ℝ => obj M D p.1 p.2 a) = fun p =>
      ∑ k, M.p k * (Real.exp (-M.γ * a * (M.Rt k - 1)) * D (p.1 * M.Rt k) (p.2 * M.Rh k)) := by
    funext p; exact obj_eq M D _ _ a
  rw [this]
  refine Finset.measurable_sum _ fun k _ => ?_
  have h2 : Measurable fun p : ℝ × ℝ => D (p.1 * M.Rt k) (p.2 * M.Rh k) :=
    hD.comp ((measurable_fst.mul_const _).prodMk (measurable_snd.mul_const _))
  exact measurable_const.mul (measurable_const.mul h2)
theorem iInf_real_eq_rat (f : ℝ → ℝ) (hf : Continuous f) (hb : BddBelow (Set.range f)) :
    ⨅ a : ℝ, f a = ⨅ q : ℚ, f q := by
  have hbq : BddBelow (Set.range fun q : ℚ => f q) := by
    obtain ⟨c, hc⟩ := hb
    exact ⟨c, by rintro _ ⟨q, rfl⟩; exact hc ⟨q, rfl⟩⟩
  apply le_antisymm
  · exact le_ciInf fun q => ciInf_le hb q
  · refine le_ciInf fun a => ?_
    have hS : IsClosed {x : ℝ | (⨅ q : ℚ, f q) ≤ f x} := isClosed_le continuous_const hf
    have hsub : Set.range ((↑) : ℚ → ℝ) ⊆ {x : ℝ | (⨅ q : ℚ, f q) ≤ f x} := by
      rintro _ ⟨q, rfl⟩; exact ciInf_le hbq q
    have := hS.closure_subset_iff.2 hsub
    rw [Rat.denseRange_cast.closure_range] at this
    exact this (Set.mem_univ a)
theorem measurable_dGo (H : Claim) : ∀ k, Measurable (Function.uncurry (M.dGo H k))
  | 0 => by
    show Measurable fun p : ℝ × ℝ => Real.exp (M.γ * H p.1 p.2)
    exact (measurable_const.mul H.measurable).exp
  | k + 1 => by
    have : Function.uncurry (M.dGo H (k + 1)) =
        fun p : ℝ × ℝ => ⨅ q : ℚ, obj M (M.dGo H k) p.1 p.2 q := by
      funext p
      show M.dGo H (k + 1) p.1 p.2 = _
      rw [dGo_succ]
      exact iInf_real_eq_rat _ (continuous_obj M _ _ _) (bdd_obj M _ (dGo_nonneg M H k) _ _)
    rw [this]
    exact Measurable.iInf fun q => measurable_obj M _ (measurable_dGo H k) q
theorem obj_one_ge (a : ℝ) : min (M.p 0) (M.p 2) ≤ ∫ ω, Real.exp (-M.γ * a * (M.Rt ω - 1)) ∂M.P := by
  rw [integral_P, Fin.sum_univ_four]
  have h0 := M.p_pos 0; have h1 := M.p_pos 1; have h2 := M.p_pos 2; have h3 := M.p_pos 3
  have e1 := (Real.exp_pos (-M.γ * a * (M.Rt 1 - 1))).le
  have e3 := (Real.exp_pos (-M.γ * a * (M.Rt 3 - 1))).le
  have hγ := M.γ_pos
  rcases le_total 0 a with ha | ha
  · have : 1 ≤ Real.exp (-M.γ * a * (M.Rt 2 - 1)) := by
      apply Real.one_le_exp
      have : M.Rt 2 = M.d := rfl
      rw [this]
      have := M.d_lt_one
      have : 0 ≤ M.γ * a := mul_nonneg hγ.le ha
      nlinarith
    have e0 := (Real.exp_pos (-M.γ * a * (M.Rt 0 - 1))).le
    have := min_le_right (M.p 0) (M.p 2)
    nlinarith [mul_nonneg h0.le e0, mul_nonneg h1.le e1, mul_nonneg h3.le e3]
  · have : 1 ≤ Real.exp (-M.γ * a * (M.Rt 0 - 1)) := by
      apply Real.one_le_exp
      have : M.Rt 0 = M.u := rfl
      rw [this]
      have := M.one_lt_u
      have : M.γ * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hγ.le ha
      nlinarith
    have e2 := (Real.exp_pos (-M.γ * a * (M.Rt 2 - 1))).le
    have := min_le_left (M.p 0) (M.p 2)
    nlinarith [mul_nonneg h2.le e2, mul_nonneg h1.le e1, mul_nonneg h3.le e3]
theorem v_pos : 0 < M.v := by
  have hpos : 0 < min (M.p 0) (M.p 2) := lt_min (M.p_pos 0) (M.p_pos 2)
  exact lt_of_lt_of_le hpos (le_ciInf fun a => obj_one_ge M a)
theorem obj_one_bdd : BddBelow (Set.range fun a : ℝ => ∫ ω, Real.exp (-M.γ * a * (M.Rt ω - 1)) ∂M.P) :=
  ⟨0, by rintro _ ⟨a, rfl⟩; exact integral_nonneg fun _ => (Real.exp_pos _).le⟩
theorem Rt_pos (ω : Fin 4) : 0 < M.Rt ω := by
  have := M.d_pos; have := M.one_lt_u
  fin_cases ω <;> simp [Market.Rt] <;> linarith
theorem Rh_nonneg (hdhat : 0 ≤ M.dhat) (ω : Fin 4) : 0 ≤ M.Rh ω := by
  have := M.dhat_lt_uhat
  fin_cases ω <;> simp [Market.Rh] <;> linarith
theorem dGo_ge (hdhat : 0 ≤ M.dhat) (H : Claim) : ∀ k s ŝ, 0 ≤ s → 0 ≤ ŝ → M.v ^ k ≤ M.dGo H k s ŝ
  | 0, s, ŝ, hs, hŝ => by
    simp only [pow_zero]
    exact Real.one_le_exp (mul_nonneg M.γ_pos.le (H.nonneg s ŝ hs hŝ))
  | k + 1, s, ŝ, hs, hŝ => by
    rw [dGo_succ, pow_succ']
    refine le_ciInf fun a => ?_
    have hv := (v_pos M).le
    calc M.v * M.v ^ k ≤ (∫ ω, Real.exp (-M.γ * a * (M.Rt ω - 1)) ∂M.P) * M.v ^ k :=
          mul_le_mul_of_nonneg_right (ciInf_le (obj_one_bdd M) a) (pow_nonneg hv k)
      _ = ∫ ω, Real.exp (-M.γ * a * (M.Rt ω - 1)) * M.v ^ k ∂M.P := (integral_mul_const _ _).symm
      _ ≤ obj M (M.dGo H k) s ŝ a := by
          unfold obj
          refine integral_mono Integrable.of_finite Integrable.of_finite fun ω => ?_
          exact mul_le_mul_of_nonneg_left
            (dGo_ge hdhat H k _ _ (mul_nonneg hs (Rt_pos M ω).le) (mul_nonneg hŝ (Rh_nonneg M hdhat ω)))
            (Real.exp_pos _).le
theorem dGo_pos (hdhat : 0 ≤ M.dhat) (H : Claim) (k : ℕ) (s ŝ : ℝ) (hs : 0 ≤ s) (hŝ : 0 ≤ ŝ) :
    0 < M.dGo H k s ŝ :=
  lt_of_lt_of_le (pow_pos (v_pos M) k) (dGo_ge M hdhat H k s ŝ hs hŝ)
theorem dGo_zero_claim : ∀ k s ŝ, M.dGo Claim.zero k s ŝ = M.v ^ k
  | 0, s, ŝ => by simp [Market.dGo, Claim.zero]
  | k + 1, s, ŝ => by
    rw [dGo_succ]
    have : ∀ a, obj M (M.dGo Claim.zero k) s ŝ a =
        M.v ^ k * ∫ ω, Real.exp (-M.γ * a * (M.Rt ω - 1)) ∂M.P := by
      intro a
      unfold obj
      simp_rw [dGo_zero_claim k]
      rw [integral_mul_const, mul_comm]
    simp_rw [this]
    rw [← Real.mul_iInf_of_nonneg (pow_nonneg (v_pos M).le k), pow_succ]
    rfl
end BauerleRiederMDP.Indifference.MainProof

open MeasureTheory ProbabilityTheory
namespace BauerleRiederMDP.Indifference.MainProof
open Market
variable (M : Market)
theorem kernel_eq (xa : (ℝ × ℝ × ℝ) × ℝ) :
    M.kernel xa = ∑ k, ENNReal.ofReal (M.p k) • Measure.dirac (M.nextState (xa, k)) := by
  ext s hs
  rw [Market.kernel, Kernel.map_apply' _ M.measurable_nextState _ hs,
    Kernel.prod_apply' _ _ _ (M.measurable_nextState hs)]
  rw [Kernel.id_apply, lintegral_dirac, Kernel.const_apply]
  simp only [Market.P, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Measure.dirac_apply, Measure.dirac_apply]
  simp [Set.indicator]
  rfl
theorem erealIntegral_kernel (xa : (ℝ × ℝ × ℝ) × ℝ) (w : ℝ × ℝ × ℝ → ℝ) :
    MDPFinance.Bellman.erealIntegral (M.kernel xa) (fun y => (w y : EReal)) =
      ((∑ k, M.p k * w (M.nextState (xa, k)) : ℝ) : EReal) := by
  unfold MDPFinance.Bellman.erealIntegral
  rw [kernel_eq]
  simp only [lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have h1 : ∀ k, ENNReal.ofReal (M.p k) * ((w (M.nextState (xa, k)) : EReal) ⊔ 0).toENNReal =
      ENNReal.ofReal (M.p k * max (w (M.nextState (xa, k))) 0) := by
    intro k
    rw [ENNReal.ofReal_mul (M.p_pos k).le]
    congr 1
  have h2 : ∀ k, ENNReal.ofReal (M.p k) * ((-(w (M.nextState (xa, k)) : EReal)) ⊔ 0).toENNReal =
      ENNReal.ofReal (M.p k * max (-w (M.nextState (xa, k))) 0) := by
    intro k
    rw [ENNReal.ofReal_mul (M.p_pos k).le]
    congr 1
  simp only [h1, h2]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (M.p_pos k).le (le_max_right _ _)),
    ← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (M.p_pos k).le (le_max_right _ _))]
  have hA : 0 ≤ ∑ k, M.p k * max (w (M.nextState (xa, k))) 0 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (M.p_pos k).le (le_max_right _ _)
  have hB : 0 ≤ ∑ k, M.p k * max (-w (M.nextState (xa, k))) 0 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (M.p_pos k).le (le_max_right _ _)
  rw [EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
    max_eq_left (by exact_mod_cast hA), max_eq_left (by exact_mod_cast hB)]
  have hsplit : ∀ r : ℝ, r = max r 0 - max (-r) 0 := fun r => by
    rcases le_total 0 r with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hsum : ∑ k, M.p k * w (M.nextState (xa, k)) =
      ∑ k, M.p k * max (w (M.nextState (xa, k))) 0 - ∑ k, M.p k * max (-w (M.nextState (xa, k))) 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_sub, ← hsplit]
  rw [← EReal.coe_neg, ← EReal.coe_add, hsum, sub_eq_add_neg]
end BauerleRiederMDP.Indifference.MainProof

open MeasureTheory ProbabilityTheory MDPFinance.Bellman
namespace BauerleRiederMDP.Indifference.MainProof
open Market
variable (M : Market) (N : ℕ) (H : Claim)
noncomputable def Wpi (π : Policy (M.model N H)) : ℕ → ℕ → ℝ × ℝ × ℝ → ℝ
  | 0, _, e => -Real.exp (-M.γ * (e.1 - H e.2.1 e.2.2))
  | k + 1, n, e => ∑ j, M.p j * Wpi π k (n + 1) (M.nextState ((e, π.1 n e), j))
theorem EFromToAcc_eq (π : Policy (M.model N H)) : ∀ k n e,
    EFromToAcc (M.model N H) π (fun x => ((M.model N H).g x : EReal)) k n e 0 =
      ((Wpi M N H π k n e : ℝ) : EReal)
  | 0, n, e => by
    simp only [EFromToAcc, zero_add, Wpi]
    rfl
  | k + 1, n, e => by
    simp only [EFromToAcc]
    have h0 : (0 : EReal) + (((M.model N H).r n (e, π.1 n e) : ℝ) : EReal) = 0 := by
      simp [Market.model]
    rw [h0]
    simp_rw [EFromToAcc_eq π k (n + 1)]
    exact erealIntegral_kernel M (e, π.1 n e) (Wpi M N H π k (n + 1))
theorem Vpi_eq (π : Policy (M.model N H)) (n : ℕ) (e : ℝ × ℝ × ℝ) :
    Vpi (M.model N H) π n e = ((Wpi M N H π (N - n) n e : ℝ) : EReal) :=
  EFromToAcc_eq M N H π (N - n) n e
theorem nextState_eq (x s ŝ a : ℝ) (j : Fin 4) :
    M.nextState (((x, s, ŝ), a), j) = (x + a * (M.Rt j - 1), s * M.Rt j, ŝ * M.Rh j) := rfl
theorem term_eq (x s ŝ : ℝ) :
    -Real.exp (-M.γ * (x - H s ŝ)) = -Real.exp (-M.γ * x) * M.dGo H 0 s ŝ := by
  simp only [Market.dGo]
  rw [show -Real.exp (-M.γ * x) * Real.exp (M.γ * H s ŝ) =
    -(Real.exp (-M.γ * x) * Real.exp (M.γ * H s ŝ)) by ring, ← Real.exp_add]; ring_nf
theorem step_eq (D : ℝ → ℝ → ℝ) (c x s ŝ a : ℝ) :
    ∑ j, M.p j * (-Real.exp (-M.γ * (x + a * (M.Rt j - 1))) * c * D (s * M.Rt j) (ŝ * M.Rh j)) =
      -Real.exp (-M.γ * x) * c * obj M D s ŝ a := by
  rw [obj_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : Real.exp (-M.γ * (x + a * (M.Rt j - 1))) =
      Real.exp (-M.γ * x) * Real.exp (-M.γ * a * (M.Rt j - 1)) := by
    rw [← Real.exp_add]; ring_nf
  rw [this]; ring
theorem Wpi_le (hdhat : 0 ≤ M.dhat) (π : Policy (M.model N H)) : ∀ k n x s ŝ, 0 ≤ s → 0 ≤ ŝ →
    Wpi M N H π k n (x, s, ŝ) ≤ -Real.exp (-M.γ * x) * M.dGo H k s ŝ
  | 0, n, x, s, ŝ, _, _ => by
    simp only [Wpi]; rw [term_eq]
  | k + 1, n, x, s, ŝ, hs, hŝ => by
    simp only [Wpi]
    set a := π.1 n (x, s, ŝ)
    calc ∑ j, M.p j * Wpi M N H π k (n + 1) (M.nextState (((x, s, ŝ), a), j))
        ≤ ∑ j, M.p j * (-Real.exp (-M.γ * (x + a * (M.Rt j - 1))) * 1 *
            M.dGo H k (s * M.Rt j) (ŝ * M.Rh j)) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (M.p_pos j).le
          rw [nextState_eq, mul_one]
          exact Wpi_le hdhat π k (n + 1) _ _ _ (mul_nonneg hs (Rt_pos M j).le)
            (mul_nonneg hŝ (Rh_nonneg M hdhat j))
      _ = -Real.exp (-M.γ * x) * 1 * obj M (M.dGo H k) s ŝ a := step_eq M _ _ _ _ _ _
      _ ≤ -Real.exp (-M.γ * x) * M.dGo H (k + 1) s ŝ := by
          rw [mul_one, dGo_succ]
          exact mul_le_mul_of_nonpos_left (ciInf_le (bdd_obj M _ (dGo_nonneg M H k) s ŝ) a)
            (by have := Real.exp_pos (-M.γ * x); linarith)
end BauerleRiederMDP.Indifference.MainProof

open MeasureTheory ProbabilityTheory MDPFinance.Bellman Filter Topology
namespace BauerleRiederMDP.Indifference.MainProof
open Market
variable (M : Market) (N : ℕ) (H : Claim)
theorem exists_sel (hdhat : 0 ≤ M.dhat) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : ℝ × ℝ → ℝ, Measurable f ∧ ∀ s ŝ, 0 ≤ s → 0 ≤ ŝ →
      obj M (M.dGo H k) s ŝ (f (s, ŝ)) ≤ (1 + ε) * M.dGo H (k + 1) s ŝ := by
  classical
  let q : ℕ → ℚ := fun j => (Encodable.decode (α := ℚ) j).getD 0
  let P : ℝ × ℝ → ℕ → Prop := fun x j =>
    obj M (M.dGo H k) x.1 x.2 (q j) ≤ (1 + ε) * M.dGo H (k + 1) x.1 x.2 ∨
      M.dGo H (k + 1) x.1 x.2 ≤ 0
  have hP : ∀ x, ∃ j, P x j := by
    intro x
    by_cases hx : M.dGo H (k + 1) x.1 x.2 ≤ 0
    · exact ⟨0, Or.inr hx⟩
    have hx' : 0 < M.dGo H (k + 1) x.1 x.2 := lt_of_not_ge hx
    have hlt : ⨅ r : ℚ, obj M (M.dGo H k) x.1 x.2 r < (1 + ε) * M.dGo H (k + 1) x.1 x.2 := by
      rw [← iInf_real_eq_rat _ (continuous_obj M _ _ _) (bdd_obj M _ (dGo_nonneg M H k) _ _),
        ← dGo_succ]
      nlinarith
    obtain ⟨r, hr⟩ := exists_lt_of_ciInf_lt hlt
    refine ⟨Encodable.encode r, Or.inl ?_⟩
    simp only [q, Encodable.encodek, Option.getD_some]
    exact hr.le
  have hmeas : ∀ j, MeasurableSet {x | P x j} := fun j =>
    (measurableSet_le (measurable_obj M _ (measurable_dGo M H k) _)
      (measurable_const.mul (measurable_dGo M H (k + 1)))).union
      (measurableSet_le (measurable_dGo M H (k + 1)) measurable_const)
  refine ⟨fun x => (q (Nat.find (hP x)) : ℝ), ?_, ?_⟩
  · exact (measurable_from_nat (f := fun j => (q j : ℝ))).comp (measurable_find hP hmeas)
  · intro s ŝ hs hŝ
    rcases Nat.find_spec (hP (s, ŝ)) with h | h
    · exact h
    · exfalso
      have := dGo_pos M hdhat H (k + 1) s ŝ hs hŝ
      exact absurd h (not_le.2 this)
noncomputable def selPolicy (sel : ℕ → ℝ × ℝ → ℝ) (hsel : ∀ k, Measurable (sel k)) :
    Policy (M.model N H) :=
  ⟨fun n e => sel (N - n - 1) (e.2.1, e.2.2),
    fun _ => (hsel _).comp (measurable_snd.fst.prodMk measurable_snd.snd),
    fun _ _ _ => Set.mem_univ _⟩
theorem Wpi_ge (hdhat : 0 ≤ M.dhat) (ε : ℝ) (hε : 0 < ε) (sel : ℕ → ℝ × ℝ → ℝ)
    (hsel : ∀ k, Measurable (sel k))
    (hgood : ∀ k s ŝ, 0 ≤ s → 0 ≤ ŝ →
      obj M (M.dGo H k) s ŝ (sel k (s, ŝ)) ≤ (1 + ε) * M.dGo H (k + 1) s ŝ) :
    ∀ k n, n + k = N → ∀ x s ŝ, 0 ≤ s → 0 ≤ ŝ →
      -Real.exp (-M.γ * x) * (1 + ε) ^ k * M.dGo H k s ŝ ≤
        Wpi M N H (selPolicy M N H sel hsel) k n (x, s, ŝ)
  | 0, n, _, x, s, ŝ, _, _ => by
    simp only [Wpi, pow_zero, mul_one]; rw [term_eq]
  | k + 1, n, hn, x, s, ŝ, hs, hŝ => by
    simp only [Wpi]
    have ha : (selPolicy M N H sel hsel).1 n (x, s, ŝ) = sel k (s, ŝ) := by
      show sel (N - n - 1) (s, ŝ) = sel k (s, ŝ)
      congr 1; omega
    rw [ha]
    set a := sel k (s, ŝ)
    have hE := (Real.exp_pos (-M.γ * x))
    calc -Real.exp (-M.γ * x) * (1 + ε) ^ (k + 1) * M.dGo H (k + 1) s ŝ
        = -Real.exp (-M.γ * x) * (1 + ε) ^ k * ((1 + ε) * M.dGo H (k + 1) s ŝ) := by ring
      _ ≤ -Real.exp (-M.γ * x) * (1 + ε) ^ k * obj M (M.dGo H k) s ŝ a := by
          refine mul_le_mul_of_nonpos_left (hgood k s ŝ hs hŝ) ?_
          have := pow_pos (by linarith : (0:ℝ) < 1 + ε) k
          nlinarith
      _ = ∑ j, M.p j * (-Real.exp (-M.γ * (x + a * (M.Rt j - 1))) * (1 + ε) ^ k *
            M.dGo H k (s * M.Rt j) (ŝ * M.Rh j)) := (step_eq M _ _ _ _ _ _).symm
      _ ≤ ∑ j, M.p j * Wpi M N H (selPolicy M N H sel hsel) k (n + 1)
            (M.nextState (((x, s, ŝ), a), j)) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (M.p_pos j).le
          rw [nextState_eq]
          exact Wpi_ge hdhat ε hε sel hsel hgood k (n + 1) (by omega) _ _ _
            (mul_nonneg hs (Rt_pos M j).le) (mul_nonneg hŝ (Rh_nonneg M hdhat j))
theorem V_eq (hdhat : 0 ≤ M.dhat) (n : ℕ) (hn : n ≤ N) (x s ŝ : ℝ) (hs : 0 ≤ s) (hŝ : 0 ≤ ŝ) :
    V (M.model N H) n (x, s, ŝ) = ((-Real.exp (-M.γ * x) * M.dGo H (N - n) s ŝ : ℝ) : EReal) := by
  set t := -Real.exp (-M.γ * x) * M.dGo H (N - n) s ŝ
  have hup : V (M.model N H) n (x, s, ŝ) ≤ (t : EReal) := by
    refine iSup_le fun π => ?_
    rw [Vpi_eq]
    exact EReal.coe_le_coe_iff.2 (Wpi_le M N H hdhat π _ _ _ _ _ hs hŝ)
  have hlow : ∀ ε : ℝ, 0 < ε → ((t * (1 + ε) ^ (N - n) : ℝ) : EReal) ≤ V (M.model N H) n (x, s, ŝ) := by
    intro ε hε
    choose sel hsel hgood using fun k => exists_sel M H hdhat k ε hε
    refine le_trans ?_ (le_iSup _ (selPolicy M N H sel hsel))
    rw [Vpi_eq]
    refine EReal.coe_le_coe_iff.2 (le_of_eq_of_le ?_ (Wpi_ge M N H hdhat ε hε sel hsel hgood
      (N - n) n (by omega) x s ŝ hs hŝ))
    ring
  have hne_top : V (M.model N H) n (x, s, ŝ) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top t) hup
  have hne_bot : V (M.model N H) n (x, s, ŝ) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hlow 1 one_pos)
  rw [← EReal.coe_toReal hne_top hne_bot] at hup hlow ⊢
  set r := (V (M.model N H) n (x, s, ŝ)).toReal
  have hup' : r ≤ t := EReal.coe_le_coe_iff.1 hup
  have hlow' : ∀ ε : ℝ, 0 < ε → t * (1 + ε) ^ (N - n) ≤ r := fun ε hε =>
    EReal.coe_le_coe_iff.1 (hlow ε hε)
  have hT : Tendsto (fun ε : ℝ => t * (1 + ε) ^ (N - n)) (𝓝[>] 0) (𝓝 t) := by
    have hc : Continuous (fun ε : ℝ => t * (1 + ε) ^ (N - n)) := by fun_prop
    have := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  have : t ≤ r := le_of_tendsto hT (eventually_nhdsWithin_of_forall fun ε hε => hlow' ε hε)
  rw [le_antisymm hup' this]
end BauerleRiederMDP.Indifference.MainProof

open MeasureTheory ProbabilityTheory MDPFinance.Bellman
namespace BauerleRiederMDP.Indifference.MainProof
open Market
variable (M : Market)
theorem VH_eq (hdhat : 0 ≤ M.dhat) (N : ℕ) (H : Claim) (n : ℕ) (hn : n ≤ N) (x s ŝ : ℝ)
    (hs : 0 ≤ s) (hŝ : 0 ≤ ŝ) :
    M.VH N H n x s ŝ = ((-Real.exp (-M.γ * x) * M.dseq N H n s ŝ : ℝ) : EReal) :=
  V_eq M N H hdhat n hn x s ŝ hs hŝ
theorem VH0_eq (hdhat : 0 ≤ M.dhat) (N : ℕ) (n : ℕ) (hn : n ≤ N) (x s ŝ : ℝ)
    (hs : 0 ≤ s) (hŝ : 0 ≤ ŝ) :
    M.VH N Claim.zero n x s ŝ = ((-Real.exp (-M.γ * x) * M.v ^ (N - n) : ℝ) : EReal) := by
  rw [VH_eq M hdhat N Claim.zero n hn x s ŝ hs hŝ, Market.dseq, dGo_zero_claim]
theorem price_formula (hdhat : 0 ≤ M.dhat) (N : ℕ) (H : Claim) (n : ℕ) (hn : n ≤ N) (s ŝ : ℝ)
    (hs : 0 ≤ s) (hŝ : 0 ≤ ŝ) :
    (∀ w : ℝ, M.IsIndifferencePrice N H n s ŝ w ↔
        w = 1 / M.γ * Real.log (M.dseq N H n s ŝ / M.v ^ (N - n))) ∧
      M.indifferencePrice N H n s ŝ =
        1 / M.γ * Real.log (M.dseq N H n s ŝ / M.v ^ (N - n)) := by
  set d := M.dseq N H n s ŝ
  set c := M.v ^ (N - n)
  have hd : 0 < d := dGo_pos M hdhat H _ s ŝ hs hŝ
  have hc : 0 < c := pow_pos (v_pos M) _
  have hγ := M.γ_pos
  set w0 := 1 / M.γ * Real.log (d / c)
  have hw0 : Real.exp (-M.γ * w0) * d = c := by
    have : -M.γ * w0 = -Real.log (d / c) := by simp only [w0]; field_simp
    rw [this, Real.exp_neg, Real.exp_log (div_pos hd hc)]
    field_simp
  have key : ∀ w, M.IsIndifferencePrice N H n s ŝ w ↔ w = w0 := by
    intro w
    unfold Market.IsIndifferencePrice
    simp_rw [VH0_eq M hdhat N n hn _ s ŝ hs hŝ, VH_eq M hdhat N H n hn _ s ŝ hs hŝ, EReal.coe_eq_coe_iff]
    have hx : ∀ x, Real.exp (-M.γ * (x + w)) = Real.exp (-M.γ * x) * Real.exp (-M.γ * w) := by
      intro x; rw [← Real.exp_add]; ring_nf
    simp_rw [hx]
    change (∀ x, -Real.exp (-M.γ * x) * c = -(Real.exp (-M.γ * x) * Real.exp (-M.γ * w)) * d) ↔ w = w0
    constructor
    · intro h
      have h0 := h 0
      have h1 : Real.exp (-M.γ * w) * d = Real.exp (-M.γ * w0) * d := by
        rw [hw0, neg_mul]; simp at h0; exact h0.symm
      have h2 := mul_right_cancel₀ hd.ne' h1
      rw [Real.exp_eq_exp] at h2
      have := mul_left_cancel₀ (neg_ne_zero.2 hγ.ne') h2
      exact this
    · rintro rfl x
      rw [← hw0]; ring
  refine ⟨key, ?_⟩
  exact (key _).1 (Classical.epsilon_spec (p := M.IsIndifferencePrice N H n s ŝ) ⟨w0, (key w0).2 rfl⟩)
noncomputable def priceClaim (hdhat : 0 ≤ M.dhat) (H : Claim) (m : ℕ) : Claim where
  h := fun s ŝ => 1 / M.γ * Real.log (M.dGo H m s ŝ / M.v ^ m)
  measurable := by
    have := measurable_dGo M H m
    exact measurable_const.mul ((this.div_const _).log)
  nonneg := fun s ŝ hs hŝ => by
    have hc : 0 < M.v ^ m := pow_pos (v_pos M) _
    have h1 : 1 ≤ M.dGo H m s ŝ / M.v ^ m := by
      rw [le_div_iff₀ hc, one_mul]; exact dGo_ge M hdhat H m s ŝ hs hŝ
    exact mul_nonneg (by have := M.γ_pos; positivity) (Real.log_nonneg h1)
theorem dGo_priceClaim (hdhat : 0 ≤ M.dhat) (H : Claim) (m : ℕ) (s ŝ : ℝ) (hs : 0 ≤ s) (hŝ : 0 ≤ ŝ) :
    M.dGo (priceClaim M hdhat H m) 1 s ŝ = (M.v ^ m)⁻¹ * M.dGo H (m + 1) s ŝ := by
  rw [dGo_succ, dGo_succ, Real.mul_iInf_of_nonneg (inv_nonneg.2 (pow_nonneg (v_pos M).le m))]
  refine iInf_congr fun a => ?_
  rw [obj_eq, obj_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hy1 : 0 ≤ s * M.Rt j := mul_nonneg hs (Rt_pos M j).le
  have hy2 : 0 ≤ ŝ * M.Rh j := mul_nonneg hŝ (Rh_nonneg M hdhat j)
  have hD := dGo_pos M hdhat H m _ _ hy1 hy2
  have hc : 0 < M.v ^ m := pow_pos (v_pos M) _
  have : M.dGo (priceClaim M hdhat H m) 0 (s * M.Rt j) (ŝ * M.Rh j) =
      M.dGo H m (s * M.Rt j) (ŝ * M.Rh j) / M.v ^ m := by
    show Real.exp (M.γ * (1 / M.γ * Real.log (M.dGo H m (s * M.Rt j) (ŝ * M.Rh j) / M.v ^ m))) = _
    rw [← mul_assoc, mul_one_div_cancel M.γ_pos.ne', one_mul, Real.exp_log (div_pos hD hc)]
  rw [this]; field_simp
end BauerleRiederMDP.Indifference.MainProof
open BauerleRiederMDP.Indifference.MainProof in
theorem BauerleRiederMDP.Indifference.MainProof.main (M : BauerleRiederMDP.Indifference.Market)
    (hdhat : 0 ≤ M.dhat) (N : ℕ) (H : BauerleRiederMDP.Indifference.Claim) :
    (∀ n, n ≤ N → ∀ x s ŝ : ℝ, 0 ≤ s → 0 ≤ ŝ →
      M.VH N H n x s ŝ = ((-Real.exp (-M.γ * x) * M.dseq N H n s ŝ : ℝ) : EReal)) ∧
    (∀ s ŝ : ℝ, M.dseq N H N s ŝ = Real.exp (M.γ * H s ŝ)) ∧
    (∀ n, n < N → ∀ s ŝ : ℝ, M.dseq N H n s ŝ =
      ⨅ a : ℝ, ∫ ω, Real.exp (-M.γ * a * (M.Rt ω - 1)) *
        M.dseq N H (n + 1) (s * M.Rt ω) (ŝ * M.Rh ω) ∂M.P) ∧
    (∀ n, n ≤ N → ∀ x s ŝ : ℝ, 0 ≤ s → 0 ≤ ŝ →
      M.VH N BauerleRiederMDP.Indifference.Claim.zero n x s ŝ =
        ((-Real.exp (-M.γ * x) * M.v ^ (N - n) : ℝ) : EReal)) ∧
    (∀ n, n ≤ N → ∀ s ŝ : ℝ, 0 ≤ s → 0 ≤ ŝ →
      (∀ w : ℝ, M.IsIndifferencePrice N H n s ŝ w ↔
        w = 1 / M.γ * Real.log (M.dseq N H n s ŝ / M.v ^ (N - n))) ∧
      M.indifferencePrice N H n s ŝ =
        1 / M.γ * Real.log (M.dseq N H n s ŝ / M.v ^ (N - n))) ∧
    (∀ n, n < N → ∃ W : BauerleRiederMDP.Indifference.Claim,
      (∀ s' ŝ' : ℝ, 0 ≤ s' → 0 ≤ ŝ' → W s' ŝ' = M.indifferencePrice N H (n + 1) s' ŝ') ∧
      ∀ s ŝ : ℝ, 0 ≤ s → 0 ≤ ŝ →
        M.indifferencePrice (n + 1) W n s ŝ = M.indifferencePrice N H n s ŝ) := by
  refine ⟨fun n hn x s ŝ hs hŝ => VH_eq M hdhat N H n hn x s ŝ hs hŝ, ?_, ?_,
    fun n hn x s ŝ hs hŝ => VH0_eq M hdhat N n hn x s ŝ hs hŝ,
    fun n hn s ŝ hs hŝ => price_formula M hdhat N H n hn s ŝ hs hŝ, ?_⟩
  · intro s ŝ
    simp [BauerleRiederMDP.Indifference.Market.dseq, BauerleRiederMDP.Indifference.Market.dGo]
  · intro n hn s ŝ
    unfold BauerleRiederMDP.Indifference.Market.dseq
    rw [show N - n = (N - (n + 1)) + 1 by omega]
    rfl
  · intro n hn
    refine ⟨priceClaim M hdhat H (N - (n + 1)), ?_, ?_⟩
    · intro s' ŝ' hs hŝ
      rw [(price_formula M hdhat N H (n + 1) hn s' ŝ' hs hŝ).2]
      rfl
    · intro s ŝ hs hŝ
      rw [(price_formula M hdhat (n + 1) _ n (Nat.le_succ n) s ŝ hs hŝ).2,
        (price_formula M hdhat N H n hn.le s ŝ hs hŝ).2]
      congr 2
      unfold BauerleRiederMDP.Indifference.Market.dseq
      rw [show n + 1 - n = 1 by omega, dGo_priceClaim M hdhat H _ s ŝ hs hŝ,
        show N - (n + 1) + 1 = N - n by omega]
      have hc : 0 < M.v ^ (N - (n + 1)) := pow_pos (v_pos M) _
      rw [show N - n = (N - (n + 1)) + 1 by omega, pow_one, pow_succ]
      field_simp

open MeasureTheory
open BauerleRiederMDP.Indifference

theorem solution (M : Market) (hdhat : 0 ≤ M.dhat) (N : ℕ) (H : Claim) :
    (∀ n, n ≤ N → ∀ x s ŝ : ℝ, 0 ≤ s → 0 ≤ ŝ →
      M.VH N H n x s ŝ = ((-Real.exp (-M.γ * x) * M.dseq N H n s ŝ : ℝ) : EReal)) ∧
    (∀ s ŝ : ℝ, M.dseq N H N s ŝ = Real.exp (M.γ * H s ŝ)) ∧
    (∀ n, n < N → ∀ s ŝ : ℝ, M.dseq N H n s ŝ =
      ⨅ a : ℝ, ∫ ω, Real.exp (-M.γ * a * (M.Rt ω - 1)) *
        M.dseq N H (n + 1) (s * M.Rt ω) (ŝ * M.Rh ω) ∂M.P) ∧
    (∀ n, n ≤ N → ∀ x s ŝ : ℝ, 0 ≤ s → 0 ≤ ŝ →
      M.VH N Claim.zero n x s ŝ = ((-Real.exp (-M.γ * x) * M.v ^ (N - n) : ℝ) : EReal)) ∧
    (∀ n, n ≤ N → ∀ s ŝ : ℝ, 0 ≤ s → 0 ≤ ŝ →
      (∀ w : ℝ, M.IsIndifferencePrice N H n s ŝ w ↔
        w = 1 / M.γ * Real.log (M.dseq N H n s ŝ / M.v ^ (N - n))) ∧
      M.indifferencePrice N H n s ŝ =
        1 / M.γ * Real.log (M.dseq N H n s ŝ / M.v ^ (N - n))) ∧
    (∀ n, n < N → ∃ W : Claim,
      (∀ s' ŝ' : ℝ, 0 ≤ s' → 0 ≤ ŝ' → W s' ŝ' = M.indifferencePrice N H (n + 1) s' ŝ') ∧
      ∀ s ŝ : ℝ, 0 ≤ s → 0 ≤ ŝ →
        M.indifferencePrice (n + 1) W n s ŝ = M.indifferencePrice N H n s ŝ) :=
  BauerleRiederMDP.Indifference.MainProof.main M hdhat N H
