-- Prove2me | solution 1 for StructEstMDP.FiniteTime.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:07:25.642013+00:00
-- url     : https://prove2.me/submissions/410c82a3-1b17-4790-b099-c0fb89d4ed6c

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_17.hex_46.Def_FoundationsML_ReinforcementLearning_IsPolicy
import Definitions.hex_d6.hex_f5.Def_StructEstMDP_FiniteTime_Setting
import Theorems.hex_50.hex_b4.Thm_StructEstMDP_FiniteTime_optQ_fixedPoint
import Theorems.hex_cb.hex_d5.Thm_FoundationsML_ReinforcementLearning_bellman_equations

open FoundationsML.ReinforcementLearning MeasureTheory StructEstMDP.FiniteTime

namespace Aux_lemma_7

/-- `G_σ(Q)(s) = ∑ₐ σ(a|s) Q(s,a) + H(σ(·|s))`. -/
noncomputable def G {S A : Type*} [Fintype A] (σ : S → A → ℝ) (Q : S → A → ℝ) (s : S) : ℝ :=
  ∑ a, σ s a * Q s a + entropy (σ s)

theorem G_mono {S A : Type*} [Fintype A] (σ : S → A → ℝ) (hσ : IsPolicy σ)
    (Q Q' : S → A → ℝ) (s : S) (c : ℝ) (h : ∀ a, Q s a ≤ Q' s a + c) :
    G σ Q s ≤ G σ Q' s + c := by
  unfold G
  have : ∑ a, σ s a * Q s a ≤ ∑ a, σ s a * Q' s a + c := by
    calc ∑ a, σ s a * Q s a ≤ ∑ a, σ s a * (Q' s a + c) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) ((hσ s).1 a)
      _ = ∑ a, σ s a * Q' s a + c := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hσ s).2, one_mul]
  linarith

theorem gibbs {A : Type*} [Fintype A] [Nonempty A] (σ x : A → ℝ) (hσ0 : ∀ a, 0 ≤ σ a)
    (hσ1 : ∑ a, σ a = 1) :
    ∑ a, σ a * x a + entropy σ ≤ Real.log (∑ a, Real.exp (x a)) := by
  set Z := ∑ a, Real.exp (x a) with hZdef
  have hZ : 0 < Z := Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
  have hterm : ∀ a, σ a * x a + Real.negMulLog (σ a) - σ a * Real.log Z ≤
      Real.exp (x a) / Z - σ a := by
    intro a
    rcases (hσ0 a).eq_or_lt with h0 | hpos
    · rw [← h0]; simp only [Real.negMulLog_zero, zero_mul, add_zero, sub_zero]
      positivity
    · have hlog : Real.log (Real.exp (x a) / (σ a * Z)) = x a - Real.log (σ a) - Real.log Z := by
        rw [Real.log_div (Real.exp_pos _).ne' (mul_pos hpos hZ).ne', Real.log_exp,
          Real.log_mul hpos.ne' hZ.ne']; ring
      have hle := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (x a)) (mul_pos hpos hZ))
      rw [hlog] at hle
      have e1 : σ a * x a + Real.negMulLog (σ a) - σ a * Real.log Z =
          σ a * (x a - Real.log (σ a) - Real.log Z) := by
        rw [Real.negMulLog]; ring
      have e2 : Real.exp (x a) / Z - σ a = σ a * (Real.exp (x a) / (σ a * Z) - 1) := by
        field_simp
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left hle hpos.le
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hterm a
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    hσ1, ← Finset.sum_div, ← hZdef, div_self hZ.ne'] at hsum
  unfold entropy
  linarith

theorem gibbs_eq {S A : Type*} [Fintype A] [Nonempty A] (x : S → A → ℝ) (s : S) :
    ∑ a, softmax x s a * x s a + entropy (softmax x s) = logSumExp x s := by
  set Z := ∑ b, Real.exp (x s b) with hZdef
  have hZ : 0 < Z := Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
  unfold entropy logSumExp
  rw [← hZdef, ← Finset.sum_add_distrib]
  have : ∀ a, softmax x s a * x s a + Real.negMulLog (softmax x s a) =
      Real.exp (x s a) / Z * Real.log Z := by
    intro a
    simp only [softmax, Real.negMulLog, ← hZdef]
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    ring
  simp only [this, ← Finset.sum_mul, ← Finset.sum_div, ← hZdef, div_self hZ.ne', one_mul]

theorem softmax_isPolicy {S A : Type*} [Fintype A] [Nonempty A] (w : S → A → ℝ) :
    IsPolicy (softmax w) := by
  intro s
  have hpos : 0 < ∑ b, Real.exp (w s b) :=
    Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
  refine ⟨fun a => div_nonneg (Real.exp_pos _).le hpos.le, ?_⟩
  simp only [softmax, ← Finset.sum_div]
  exact div_self hpos.ne'

theorem softV_eq {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (γ : ℝ) (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {p : ℕ} (r : S → A → EuclideanSpace ℝ (Fin p) → ℝ) (θ : EuclideanSpace ℝ (Fin p))
    (σ : S → A → ℝ) (hσ : IsPolicy σ) (s : S) :
    softV P γ r θ σ s = G σ (softQ P γ r θ σ) s := by
  have hb := bellman_equations σ hσ P hP (softReward r θ σ) γ hγ0 hγ1 s
  unfold softV
  rw [hb]
  simp only [G, softQ, InducedReward, InducedTransition, softReward, softV]
  have h1 : ∑ a, σ s a * (r s a θ + entropy (σ s)) = ∑ a, σ s a * r s a θ + entropy (σ s) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hσ s).2, one_mul]
  have h2 : ∑ s', (∑ a, σ s a * P s a s') * PolicyValue σ P (softReward r θ σ) γ s' =
      ∑ a, σ s a * ∑ s', P s a s' * PolicyValue σ P (softReward r θ σ) γ s' := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s' _ => by ring
  rw [h1, h2]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  have h3 : ∀ i, γ * (σ s i * ∑ s', P s i s' * PolicyValue σ P (softReward r θ σ) γ s') =
      σ s i * (γ * ∑ s', P s i s' * PolicyValue σ P (softReward r θ σ) γ s') := fun i => by ring
  simp only [h3]
  ring

theorem stoch_le {S A : Type*} [Fintype S] (P : S → A → S → ℝ) (hP : IsTransitionKernel P)
    (s : S) (a : A) (f : S → ℝ) (c : ℝ) (h : ∀ s', f s' ≤ c) : ∑ s', P s a s' * f s' ≤ c := by
  calc ∑ s', P s a s' * f s' ≤ ∑ s', P s a s' * c :=
        Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (h s') ((hP s a).1 s')
    _ = c := by rw [← Finset.sum_mul, (hP s a).2, one_mul]

theorem stoch_ge {S A : Type*} [Fintype S] (P : S → A → S → ℝ) (hP : IsTransitionKernel P)
    (s : S) (a : A) (f : S → ℝ) (c : ℝ) (h : ∀ s', c ≤ f s') : c ≤ ∑ s', P s a s' * f s' := by
  calc c = ∑ s', P s a s' * c := by rw [← Finset.sum_mul, (hP s a).2, one_mul]
    _ ≤ ∑ s', P s a s' * f s' :=
        Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (h s') ((hP s a).1 s')

theorem lse_le {S A : Type*} [Fintype A] [Nonempty A] (Q Q' : S → A → ℝ) (s : S) (δ : ℝ)
    (h : ∀ b, Q s b ≤ Q' s b + δ) : logSumExp Q s ≤ logSumExp Q' s + δ := by
  unfold logSumExp
  have hpos' : 0 < ∑ b, Real.exp (Q' s b) :=
    Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
  have hpos : 0 < ∑ b, Real.exp (Q s b) :=
    Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
  have hle : ∑ b, Real.exp (Q s b) ≤ Real.exp δ * ∑ b, Real.exp (Q' s b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [h b])
  calc Real.log (∑ b, Real.exp (Q s b)) ≤ Real.log (Real.exp δ * ∑ b, Real.exp (Q' s b)) :=
        Real.log_le_log hpos hle
    _ = Real.log (∑ b, Real.exp (Q' s b)) + δ := by
        rw [Real.log_mul (Real.exp_pos _).ne' hpos'.ne', Real.log_exp]; ring

end Aux_lemma_7

open Aux_lemma_7 in
theorem solution {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [DecidableEq A] [Nonempty A]
    (P : S → A → S → ℝ) (γ : ℝ)
    (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {p : ℕ} (r : S → A → EuclideanSpace ℝ (Fin p) → ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) (π : S → A → ℝ) (hπ : IsPolicy π)
    (Qhat : S → A → ℝ) (ε : ℝ) (hQ : supNorm (Qhat - softQ P γ r θ π) ≤ ε) :
    (∀ (s : S) (a : A),
        softQ P γ r θ π s a ≤ softQ P γ r θ (softmax Qhat) s a + 2 * γ * ε / (1 - γ)) ∧
      supNorm (optQ P γ r θ - softQ P γ r θ (softmax Qhat)) ≤
        γ * supNorm (optQ P γ r θ - softQ P γ r θ π) + 2 * γ * ε / (1 - γ) := by
  have hle_sup : ∀ (f : S → A → ℝ) (s : S) (a : A), |f s a| ≤ supNorm f := by
    intro f s a
    exact Finset.le_sup' (fun x : S × A => |f x.1 x.2|) (Finset.mem_univ (s, a))
  have hsup_le : ∀ (f : S → A → ℝ) (c : ℝ), (∀ s a, |f s a| ≤ c) → supNorm f ≤ c :=
    fun f c h => Finset.sup'_le _ _ (fun x _ => h x.1 x.2)
  set π' := softmax Qhat with hπ'def
  have hπ' : IsPolicy π' := softmax_isPolicy Qhat
  set Qπ := softQ P γ r θ π with hQπ
  set Qπ' := softQ P γ r θ π' with hQπ'
  have h1γ : 0 < 1 - γ := by linarith
  have hε : ∀ s a, |Qhat s a - Qπ s a| ≤ ε := by
    intro s a
    have := hle_sup (Qhat - Qπ) s a
    simp only [Pi.sub_apply] at this
    linarith
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hε (Classical.arbitrary S) (Classical.arbitrary A))
  have hVπ : ∀ s, softV P γ r θ π s = G π Qπ s :=
    softV_eq P γ hP hγ0 hγ1 r θ π hπ
  have hVπ' : ∀ s, softV P γ r θ π' s = G π' Qπ' s :=
    softV_eq P γ hP hγ0 hγ1 r θ π' hπ'
  -- G_{π'}(Q̂) = lse Q̂ ≥ G_σ(Q̂)
  have hGhat : ∀ s, G π' Qhat s = logSumExp Qhat s := fun s => gibbs_eq Qhat s
  have hGle : ∀ σ : S → A → ℝ, IsPolicy σ → ∀ (Q : S → A → ℝ) s, G σ Q s ≤ logSumExp Q s :=
    fun σ hσ Q s => gibbs (σ s) (Q s) (hσ s).1 (hσ s).2
  -- V^π ≤ G_{π'}(Q^π) + 2ε
  have hVA : ∀ s, softV P γ r θ π s ≤ G π' Qπ s + 2 * ε := by
    intro s
    have a1 : G π Qπ s ≤ G π Qhat s + ε :=
      G_mono π hπ Qπ Qhat s ε (fun a => by have := abs_le.mp (hε s a); linarith)
    have a2 := hGle π hπ Qhat s
    have a3 : G π' Qhat s ≤ G π' Qπ s + ε :=
      G_mono π' hπ' Qhat Qπ s ε (fun a => by have := abs_le.mp (hε s a); linarith)
    rw [hVπ]; rw [hGhat] at a3; linarith
  have hdiff : ∀ s a, Qπ s a - Qπ' s a =
      γ * ∑ s', P s a s' * (softV P γ r θ π s' - softV P γ r θ π' s') := by
    intro s a
    simp only [hQπ, hQπ', softQ, mul_sub, Finset.sum_sub_distrib]; ring
  -- (32)
  have h32 : ∀ s a, Qπ s a ≤ Qπ' s a + 2 * γ * ε / (1 - γ) := by
    obtain ⟨x0, hx0⟩ := Finite.exists_max (fun x : S × A => Qπ x.1 x.2 - Qπ' x.1 x.2)
    set M := Qπ x0.1 x0.2 - Qπ' x0.1 x0.2 with hM
    have hstep : ∀ s a, Qπ s a - Qπ' s a ≤ γ * (M + 2 * ε) := by
      intro s a
      rw [hdiff]
      refine mul_le_mul_of_nonneg_left (stoch_le P hP s a _ _ fun s' => ?_) hγ0
      have b1 := hVA s'
      have b2 : G π' Qπ s' ≤ G π' Qπ' s' + M :=
        G_mono π' hπ' Qπ Qπ' s' M (fun a => by have := hx0 (s', a); simp only at this; linarith)
      rw [hVπ' s']; linarith
    have hM' : M ≤ γ * (M + 2 * ε) := hstep x0.1 x0.2
    have hMb : M ≤ 2 * γ * ε / (1 - γ) := by
      rw [le_div_iff₀ h1γ]; nlinarith
    intro s a
    have := hx0 (s, a)
    simp only at this
    linarith
  refine ⟨h32, ?_⟩
  -- (33)
  set Qθ := optQ P γ r θ with hQθ
  have hfix : softBellman P γ r θ Qθ = Qθ := (optQ_fixedPoint P γ hP hγ0 hγ1 r θ).1
  set δ := supNorm (Qθ - Qπ) with hδ
  set c32 := 2 * γ * ε / (1 - γ) with hc32
  have hQθd : ∀ s a, Qθ s a - Qπ' s a =
      γ * ∑ s', P s a s' * (logSumExp Qθ s' - softV P γ r θ π' s') := by
    intro s a
    rw [show Qθ s a = softBellman P γ r θ Qθ s a from (congrFun (congrFun hfix s) a).symm]
    simp only [hQπ', softBellman, softQ, mul_sub, Finset.sum_sub_distrib]; ring
  have hupper : ∀ s a, Qθ s a - Qπ' s a ≤ γ * δ + c32 := by
    intro s a
    have hstep : ∀ s', logSumExp Qθ s' - softV P γ r θ π' s' ≤ δ + 2 * ε + c32 := by
      intro s'
      have c1 : logSumExp Qθ s' ≤ logSumExp Qπ s' + δ :=
        lse_le Qθ Qπ s' δ (fun b => by
          have := hle_sup (Qθ - Qπ) s' b; simp only [Pi.sub_apply] at this
          have := abs_le.mp this; linarith)
      have c2 : logSumExp Qπ s' ≤ logSumExp Qhat s' + ε :=
        lse_le Qπ Qhat s' ε (fun b => by have := abs_le.mp (hε s' b); linarith)
      have c3 : G π' Qhat s' ≤ G π' Qπ s' + ε :=
        G_mono π' hπ' Qhat Qπ s' ε (fun b => by have := abs_le.mp (hε s' b); linarith)
      have c4 : G π' Qπ s' ≤ G π' Qπ' s' + c32 := G_mono π' hπ' Qπ Qπ' s' c32 (h32 s')
      rw [hGhat] at c3
      rw [hVπ' s']
      linarith
    rw [hQθd]
    have := mul_le_mul_of_nonneg_left (stoch_le P hP s a _ _ hstep) hγ0
    have e : γ * (δ + 2 * ε + c32) = γ * δ + c32 := by
      rw [hc32]; field_simp; ring
    linarith
  have hlower : ∀ s a, 0 ≤ Qθ s a - Qπ' s a := by
    obtain ⟨x0, hx0⟩ := Finite.exists_min (fun x : S × A => Qθ x.1 x.2 - Qπ' x.1 x.2)
    set m := Qθ x0.1 x0.2 - Qπ' x0.1 x0.2 with hm
    have hstep : ∀ s a, γ * m ≤ Qθ s a - Qπ' s a := by
      intro s a
      rw [hQθd]
      refine mul_le_mul_of_nonneg_left (stoch_ge P hP s a _ _ fun s' => ?_) hγ0
      have d1 := hGle π' hπ' Qθ s'
      have d2 : G π' Qπ' s' ≤ G π' Qθ s' + (-m) :=
        G_mono π' hπ' Qπ' Qθ s' (-m) (fun a => by have := hx0 (s', a); simp only at this; linarith)
      rw [hVπ' s']; linarith
    have hm0 : 0 ≤ m := by
      have := hstep x0.1 x0.2
      nlinarith
    intro s a
    have := hx0 (s, a)
    simp only at this
    linarith
  refine hsup_le _ _ (fun s a => ?_)
  simp only [Pi.sub_apply]
  rw [abs_of_nonneg (hlower s a)]
  exact hupper s a
