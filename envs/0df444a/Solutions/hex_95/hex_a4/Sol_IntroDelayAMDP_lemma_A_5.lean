-- Prove2me | solution 1 for IntroDelayAMDP.lemma_A_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:59:17.243058+00:00
-- url     : https://prove2.me/submissions/6dc8ba02-7048-4c20-9c68-ad3e1f1908da

import Mathlib
import Definitions.hex_87.hex_17.Def_IntroDelayAMDP_LayeredSpace
import Definitions.hex_09.hex_c0.Def_IntroDelayAMDP_IsTransition
import Definitions.hex_4a.hex_7e.Def_IntroDelayAMDP_tabParams
import Definitions.hex_83.hex_15.Def_IntroDelayAMDP_Tape
import Definitions.hex_a7.hex_7f.Def_IntroDelayAMDP_alg1Policy
import Theorems.hex_01.hex_a5.Thm_IntroDelayAMDP_Infra_run_invariants

namespace IntroDelayAMDP.A5Aux
open IntroDelayAMDP


theorem core (C S A H K d ι ν η θ x y : ℝ) (M : ℕ) (hC : 1 ≤ C) (hS : 1 ≤ S) (hA : 1 ≤ A)
    (hH : 1 ≤ H) (hK : 1 ≤ K) (hd : 0 ≤ d) (hdK : d ≤ K) (hι : 20 ≤ ι) (hν : ν = 10 * ι ^ 2)
    (hx : x = 1 / (C ^ 3 * H ^ 2 * (ν + H) * (ι + d)))
    (hy : y = Real.sqrt ((H * Real.log A + ι ^ 3) / (H ^ 3 * (ν + H) * ι * S * A * K)))
    (hη : η = min x y) (hθ : θ = C ^ 2 * η * H ^ 2 * (ν + H) * ι) (hM : M = Nat.ceil (4 * ι / θ)) :
    0 < θ ∧ (θ ≤ 1 / C ∧ C * ν * η * H ^ 3 ≤ H * θ) ∧
      ((M : ℝ) + 2 * d) * η * H ^ 2 * (ν + 2 * H) ≤ 8 / C ^ 2 + 4 / C ^ 3 ∧
      1 / θ ≤ C * (1 + d) + Real.sqrt (S * A * K) := by
  have hνpos : 0 < ν := by rw [hν]; positivity
  have hι0 : 0 < ι := by linarith
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hxpos : 0 < x := by rw [hx]; positivity
  have hNpos : 0 < (H * Real.log A + ι ^ 3) / (H ^ 3 * (ν + H) * ι * S * A * K) := by positivity
  have hypos : 0 < y := by rw [hy]; exact Real.sqrt_pos.2 hNpos
  have hηpos : 0 < η := by rw [hη]; exact lt_min hxpos hypos
  have hηx : η ≤ x := by rw [hη]; exact min_le_left _ _
  have hD : 0 < C ^ 2 * H ^ 2 * (ν + H) * ι := by positivity
  have hθpos : 0 < θ := by rw [hθ]; positivity
  -- θ ≤ C²xH²(ν+H)ι = ι/(C(ι+d))
  have hθx : θ ≤ ι / (C * (ι + d)) := by
    rw [hθ]
    calc C ^ 2 * η * H ^ 2 * (ν + H) * ι ≤ C ^ 2 * x * H ^ 2 * (ν + H) * ι := by gcongr
      _ = ι / (C * (ι + d)) := by rw [hx]; field_simp
  have hθC : θ ≤ 1 / C := by
    refine hθx.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨hθpos, ⟨hθC, ?_⟩, ?_, ?_⟩
  · rw [hθ]
    have h0 : ν + H ≤ C * (ν + H) := le_mul_of_one_le_left (by linarith) hC
    have h1 : C * (ν + H) ≤ C * (ν + H) * ι := le_mul_of_one_le_right (by positivity) (by linarith)
    have : ν ≤ C * (ν + H) * ι := by linarith
    have h2 : 0 ≤ C * η * H ^ 3 := by positivity
    nlinarith
  · have hM1 : (M : ℝ) ≤ 4 * ι / θ + 1 := by
      rw [hM]; exact (Nat.ceil_lt_add_one (by positivity)).le
    have hA1 : 4 * ι / θ * η * H ^ 2 * (ν + 2 * H) ≤ 8 / C ^ 2 := by
      rw [hθ]
      have : 4 * ι / (C ^ 2 * η * H ^ 2 * (ν + H) * ι) * η * H ^ 2 * (ν + 2 * H) =
          4 * (ν + 2 * H) / (C ^ 2 * (ν + H)) := by field_simp
      rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ C ^ 2 := by positivity
      nlinarith
    have hA2 : (1 + 2 * d) * η * H ^ 2 * (ν + 2 * H) ≤ 4 / C ^ 3 := by
      calc (1 + 2 * d) * η * H ^ 2 * (ν + 2 * H) ≤ (1 + 2 * d) * x * H ^ 2 * (2 * (ν + H)) := by
            gcongr; linarith
        _ = 2 * (1 + 2 * d) / (C ^ 3 * (ι + d)) := by rw [hx]; field_simp
        _ ≤ 4 / C ^ 3 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : 0 ≤ C ^ 3 := by positivity
            nlinarith
    have : ((M : ℝ) + 2 * d) * η * H ^ 2 * (ν + 2 * H) ≤
        (4 * ι / θ + 1 + 2 * d) * η * H ^ 2 * (ν + 2 * H) := by gcongr
    nlinarith
  · -- 1/θ bound by cases on η
    rcases min_choice x y with h | h <;> rw [← hη] at h
    · have : 1 / θ = C * (ι + d) / ι := by rw [hθ, h, hx]; field_simp
      rw [this]
      have h1 : C * (ι + d) / ι ≤ C * (1 + d) := by
        rw [div_le_iff₀ hι0]
        have : C * d ≤ C * d * ι := le_mul_of_one_le_right (by positivity) (by linarith)
        calc C * (ι + d) = C * ι + C * d := by ring
          _ ≤ C * ι + C * d * ι := by linarith
          _ = C * (1 + d) * ι := by ring
      have := Real.sqrt_nonneg (S * A * K)
      linarith
    · -- 1 ≤ sqrt(SAK) θ
      have hq : 1 ≤ Real.sqrt (S * A * K) * θ := by
        have hsq : (Real.sqrt (S * A * K) * θ) ^ 2 =
            C ^ 4 * (H * Real.log A + ι ^ 3) * H * (ν + H) * ι := by
          rw [mul_pow, Real.sq_sqrt (by positivity), hθ, h, hy, mul_pow, mul_pow, mul_pow, mul_pow,
            Real.sq_sqrt hNpos.le]
          field_simp
        have h1 : 1 ≤ C ^ 4 * (H * Real.log A + ι ^ 3) * H * (ν + H) * ι := by
          have h2 : 1 ≤ C ^ 4 := one_le_pow₀ hC
          have h3 : 1 ≤ ι ^ 3 := one_le_pow₀ (by linarith)
          have h4 : 0 ≤ H * Real.log A := by positivity
          have h4' : 1 ≤ H * Real.log A + ι ^ 3 := by linarith
          have h8 : 1 ≤ ν + H := by linarith
          have h5 := one_le_mul_of_one_le_of_one_le h2 h4'
          have h6 := one_le_mul_of_one_le_of_one_le h5 hH
          have h7 := one_le_mul_of_one_le_of_one_le h6 h8
          exact one_le_mul_of_one_le_of_one_le h7 (by linarith)
        have hpos : 0 ≤ Real.sqrt (S * A * K) * θ := by positivity
        exact (sq_le_sq₀ zero_le_one hpos).1 (by rw [one_pow, hsq]; exact h1)
      have : 1 / θ ≤ Real.sqrt (S * A * K) := by
        rw [div_le_iff₀ hθpos]; linarith
      have : 0 ≤ C * (1 + d) := by positivity
      linarith


theorem log6_lt : Real.log 6 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith

theorem params (C : ℝ) (hC : Real.exp 10 ≤ C) (S A H K dbar : ℕ) (hS : 1 ≤ S) (hA : 1 ≤ A)
    (hH : 1 ≤ H) (hK : 1 ≤ K) (hd : dbar ≤ K) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    let p := tabParams C dbar S A H K δ
    1 ≤ C ∧ 20 ≤ p.iota ∧ 0 < p.eta ∧ 0 < p.theta ∧
    (p.theta ≤ 1 / C ∧ p.c1 * p.eta * (H : ℝ) ^ 3 ≤ (H : ℝ) * p.theta) ∧
      ((p.M : ℝ) + 2 * dbar) * p.eta * (H : ℝ) ^ 2 * (p.nu + 2 * H) ≤ 8 / C ^ 2 + 4 / C ^ 3 ∧
      Real.logb 2 (2 / p.theta) ≤ p.iota := by
  intro p
  have hC1 : 1 ≤ C := le_trans (by have := Real.add_one_le_exp 10; linarith) hC
  have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hd' : (0 : ℝ) ≤ dbar := by positivity
  have hdK : (dbar : ℝ) ≤ K := by exact_mod_cast hd
  have hSAH : (1 : ℝ) ≤ S * A * H := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hS' hA') hH'
  have hY : C ≤ C * S * A * H * K := by
    have := one_le_mul_of_one_le_of_one_le hSAH hK'
    calc C = C * 1 := by ring
      _ ≤ C * (S * A * H * K) := by gcongr
      _ = C * S * A * H * K := by ring
  have hXY : C * S * A * H * K ≤ C * S * A * H * K / δ :=
    le_div_self (by positivity) hδ hδ1.le
  have hLX : 10 ≤ Real.log (C * S * A * H * K / δ) := by
    have := Real.log_le_log (Real.exp_pos 10) (hC.trans (hY.trans hXY))
    rwa [Real.log_exp] at this
  have hι : 20 ≤ p.iota := by show 20 ≤ 2 * Real.log (C * S * A * H * K / δ); linarith
  obtain ⟨hθ, hP1, hP2, hinv⟩ := core C S A H K dbar p.iota p.nu p.eta p.theta
    (1 / (C ^ 3 * (H : ℝ) ^ 2 * (p.nu + H) * (p.iota + dbar)))
    (Real.sqrt ((H * Real.log A + p.iota ^ 3) / ((H : ℝ) ^ 3 * (p.nu + H) * p.iota * S * A * K)))
    p.M hC1 hS' hA' hH' hK' hd' hdK hι rfl rfl rfl rfl rfl rfl
  have hηpos : 0 < p.eta := by
    have : p.theta = C ^ 2 * p.eta * H ^ 2 * (p.nu + H) * p.iota := rfl
    have hν : 0 < p.nu + H := by
      have : p.nu = 10 * p.iota ^ 2 := rfl
      have : 0 ≤ p.nu := by rw [this]; positivity
      linarith
    by_contra hc; push_neg at hc
    have : p.theta ≤ 0 := by
      rw [this]
      have : 0 ≤ C ^ 2 * H ^ 2 * (p.nu + H) * p.iota := by positivity
      nlinarith
    linarith
  refine ⟨hC1, hι, hηpos, hθ, ⟨hP1.1, ?_⟩, hP2, ?_⟩
  · have : p.c1 = C * p.nu := rfl
    rw [this]; exact hP1.2
  · -- P3
    have h2θ : 2 / p.theta ≤ 6 * (C * S * A * H * K) := by
      have h1 : 2 / p.theta = 2 * (1 / p.theta) := by ring
      have hsq : Real.sqrt (S * A * K) ≤ S * A * K := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have : (1 : ℝ) ≤ S * A * K := one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hS' hA') hK'
        nlinarith
      have hb1 : C * (1 + dbar) ≤ 2 * (C * S * A * H * K) := by
        have : C * (1 + dbar) ≤ C * (2 * K) := by gcongr; linarith
        have h3 : C * K ≤ C * S * A * H * K := by
          calc C * K = C * K * 1 := by ring
            _ ≤ C * K * (S * A * H) := by gcongr
            _ = C * S * A * H * K := by ring
        linarith
      have hb2 : (S : ℝ) * A * K ≤ C * S * A * H * K := by
        have : (1 : ℝ) ≤ C * H := one_le_mul_of_one_le_of_one_le hC1 hH'
        calc (S : ℝ) * A * K = S * A * K * 1 := by ring
          _ ≤ S * A * K * (C * H) := by gcongr
          _ = C * S * A * H * K := by ring
      rw [h1]; linarith
    have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
    have hlog : Real.log (2 / p.theta) ≤ Real.log 6 + Real.log (C * S * A * H * K / δ) := by
      calc Real.log (2 / p.theta) ≤ Real.log (6 * (C * S * A * H * K)) :=
            Real.log_le_log (by positivity) h2θ
        _ = Real.log 6 + Real.log (C * S * A * H * K) := Real.log_mul (by norm_num) (by positivity)
        _ ≤ Real.log 6 + Real.log (C * S * A * H * K / δ) := by
            gcongr
    rw [Real.logb, div_le_iff₀ (by linarith)]
    show Real.log (2 / p.theta) ≤ 2 * Real.log (C * S * A * H * K / δ) * Real.log 2
    have h6 := log6_lt
    nlinarith


section gen
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A]

theorem Z_pos (η : ℝ) (G : St → A → ℝ) (s : St) : 0 < ∑ a', Real.exp (-η * G s a') :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem expPolicy_pos (η : ℝ) (G : St → A → ℝ) (s : St) (a : A) : 0 < expPolicy η G s a :=
  div_pos (Real.exp_pos _) (Z_pos η G s)

theorem expPolicy_sum (η : ℝ) (G : St → A → ℝ) (s : St) : ∑ a, expPolicy η G s a = 1 := by
  unfold expPolicy; rw [← Finset.sum_div, div_self (Z_pos η G s).ne']

theorem log_expPolicy (η : ℝ) (G : St → A → ℝ) (s : St) (a : A) :
    Real.log (expPolicy η G s a) = -η * G s a - Real.log (∑ a', Real.exp (-η * G s a')) := by
  unfold expPolicy
  rw [Real.log_div (Real.exp_pos _).ne' (Z_pos η G s).ne', Real.log_exp]

theorem log_step (η : ℝ) (hη : 0 ≤ η) (G g : St → A → ℝ) (lo hi : ℝ)
    (hg : ∀ s a, lo ≤ g s a ∧ g s a ≤ hi) (s : St) (a : A) :
    |Real.log (expPolicy η (fun s a => G s a + g s a) s a) - Real.log (expPolicy η G s a)| ≤
      η * (hi - lo) := by
  rw [log_expPolicy, log_expPolicy]
  set Z := ∑ a', Real.exp (-η * G s a')
  have hZ : 0 < Z := Z_pos η G s
  have hZ' : ∑ a', Real.exp (-η * (G s a' + g s a')) =
      ∑ a', Real.exp (-η * G s a') * Real.exp (-η * g s a') := by
    refine Finset.sum_congr rfl (fun b _ => ?_); rw [← Real.exp_add]; ring_nf
  have hup : ∑ a', Real.exp (-η * (G s a' + g s a')) ≤ Z * Real.exp (-η * lo) := by
    rw [hZ', Finset.sum_mul]
    refine Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by nlinarith [(hg s b).1])) (Real.exp_pos _).le)
  have hlo : Z * Real.exp (-η * hi) ≤ ∑ a', Real.exp (-η * (G s a' + g s a')) := by
    rw [hZ', Finset.sum_mul]
    refine Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by nlinarith [(hg s b).2])) (Real.exp_pos _).le)
  have hpos : 0 < ∑ a', Real.exp (-η * (G s a' + g s a')) := lt_of_lt_of_le (by positivity) hlo
  have l1 := Real.log_le_log hpos hup
  have l2 := Real.log_le_log (by positivity) hlo
  rw [Real.log_mul hZ.ne' (Real.exp_pos _).ne', Real.log_exp] at l1 l2
  have g1 := (hg s a).1
  have g2 := (hg s a).2
  have e1 : η * lo ≤ η * g s a := mul_le_mul_of_nonneg_left g1 hη
  have e2 : η * g s a ≤ η * hi := mul_le_mul_of_nonneg_left g2 hη
  rw [abs_le]; constructor <;> nlinarith

theorem bonus_bounds (c1 η θ : ℝ) (H : ℕ) (π q : St → A → ℝ) (hπ0 : ∀ s a, 0 ≤ π s a)
    (hπ1 : ∀ s, ∑ a, π s a = 1) (hc : 0 ≤ c1 * η) (hθ : 0 < θ)
    (hP1 : c1 * η * (H : ℝ) ^ 3 ≤ H * θ) (s : St) :
    0 ≤ bonus c1 η θ H π q s ∧ bonus c1 η θ H π q s ≤ H := by
  unfold bonus
  have hterm : ∀ a, 0 ≤ (if θ ≤ q s a then c1 * η * (H : ℝ) ^ 3 / q s a else (H : ℝ)) ∧
      (if θ ≤ q s a then c1 * η * (H : ℝ) ^ 3 / q s a else (H : ℝ)) ≤ H := by
    intro a
    split_ifs with h
    · have hq : 0 < q s a := lt_of_lt_of_le hθ h
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hq]
      calc c1 * η * (H : ℝ) ^ 3 ≤ H * θ := hP1
        _ ≤ H * q s a := by gcongr
    · exact ⟨by positivity, le_refl _⟩
  constructor
  · exact Finset.sum_nonneg (fun a _ => mul_nonneg (hπ0 s a) (hterm a).1)
  · calc ∑ a, π s a * _ ≤ ∑ a, π s a * (H : ℝ) :=
          Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hterm a).2 (hπ0 s a))
      _ = H := by rw [← Finset.sum_mul, hπ1, one_mul]

theorem row_sum_le {H : ℕ} (L : LayeredSpace St H) (P' : St → A → St → ℝ) (hP' : IsTransition L P')
    (s : St) (a : A) : ∑ s', P' s a s' ≤ 1 := by
  by_cases h : L.layer s + 1 < H
  · exact (hP'.2.2 s a h).le
  · have : ∀ s', P' s a s' = 0 := by
      intro s'; by_contra hne
      have := hP'.2.1 s a s' hne
      have := L.layer_lt s'
      omega
    simp [this]

theorem bonusIter_bounds {H : ℕ} (L : LayeredSpace St H) (cs : Set (St → A → St → ℝ))
    (hcs : ∀ P' ∈ cs, IsTransition L P') (π : St → A → ℝ) (hπ0 : ∀ s a, 0 ≤ π s a)
    (hπ1 : ∀ s, ∑ a, π s a = 1) (b : St → ℝ) (hb : ∀ s, 0 ≤ b s ∧ b s ≤ H) :
    ∀ n s a, 0 ≤ bonusIter cs π b n s a ∧ bonusIter cs π b n s a ≤ n * H := by
  intro n
  induction n with
  | zero => intro s a; simp [bonusIter]
  | succ n ih =>
    intro s a
    have hval : ∀ P' : cs, 0 ≤ ∑ s', (P' : St → A → St → ℝ) s a s' *
          ∑ a', π s' a' * bonusIter cs π b n s' a' ∧
        ∑ s', (P' : St → A → St → ℝ) s a s' * ∑ a', π s' a' * bonusIter cs π b n s' a' ≤ n * H := by
      intro P'
      have hT := hcs P'.1 P'.2
      have hin : ∀ s', 0 ≤ ∑ a', π s' a' * bonusIter cs π b n s' a' ∧
          ∑ a', π s' a' * bonusIter cs π b n s' a' ≤ n * H := by
        intro s'
        refine ⟨Finset.sum_nonneg (fun a' _ => mul_nonneg (hπ0 s' a') (ih s' a').1), ?_⟩
        calc ∑ a', π s' a' * bonusIter cs π b n s' a' ≤ ∑ a', π s' a' * (n * H) :=
              Finset.sum_le_sum (fun a' _ => mul_le_mul_of_nonneg_left (ih s' a').2 (hπ0 s' a'))
          _ = n * H := by rw [← Finset.sum_mul, hπ1, one_mul]
      refine ⟨Finset.sum_nonneg (fun s' _ => mul_nonneg (hT.1 s a s') (hin s').1), ?_⟩
      calc _ ≤ ∑ s', (P' : St → A → St → ℝ) s a s' * (n * H) :=
            Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left (hin s').2 (hT.1 s a s'))
        _ = (∑ s', (P' : St → A → St → ℝ) s a s') * (n * H) := by rw [Finset.sum_mul]
        _ ≤ 1 * (n * H) := by
            gcongr
            · exact row_sum_le L _ hT s a
        _ = n * H := one_mul _
    have hsup0 : 0 ≤ ⨆ P' : cs, ∑ s', (P' : St → A → St → ℝ) s a s' *
        ∑ a', π s' a' * bonusIter cs π b n s' a' := Real.iSup_nonneg (fun P' => (hval P').1)
    have hsup1 : (⨆ P' : cs, ∑ s', (P' : St → A → St → ℝ) s a s' *
        ∑ a', π s' a' * bonusIter cs π b n s' a') ≤ n * H :=
      Real.iSup_le (fun P' => (hval P').2) (by positivity)
    simp only [bonusIter]
    refine ⟨by linarith [(hb s).1], ?_⟩
    push_cast
    linarith [(hb s).2]

end gen


section alg
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] {H K : ℕ}
  (L : LayeredSpace St H) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ) (p : AlgParams)
  (ω : Tape St A K H)

open Classical in
noncomputable def gL (t : ℕ) (s : St) (a : A) : ℝ :=
  -alg1BonusQ L P ℓ p ω t s a + ∑ k ∈ Finset.range t,
    if (runState L P ℓ p ω t).active k s a then (runState L P ℓ p ω K).piece k s a else 0

open Classical in
theorem g_bounds (hη : 0 ≤ p.eta) (hθ : 0 < p.theta) (hc : 0 ≤ p.c1 * p.eta)
    (hP1 : p.c1 * p.eta * (H : ℝ) ^ 3 ≤ H * p.theta) (hM : 1 ≤ p.M) (hν : 0 ≤ p.nu)
    (hℓ : ∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1) (t : ℕ) (ht : t < K) (s : St) (a : A) :
    -(H : ℝ) ^ 2 ≤ gL L P ℓ p ω t s a ∧ gL L P ℓ p ω t s a ≤ (p.nu + 1) * H / 2 := by
  obtain ⟨_, hcount, _, _, _, _, hpiece, _, _, _, _⟩ :=
    IntroDelayAMDP.Infra.run_invariants L P ℓ p hM hν ω
  -- bonus Q bounds
  have hπ0 : ∀ s a, 0 ≤ alg1Policy L P ℓ p ω t s a := fun s a => (expPolicy_pos _ _ s a).le
  have hπ1 : ∀ s, ∑ a, alg1Policy L P ℓ p ω t s a = 1 := fun s => expPolicy_sum _ _ s
  have hb := bonus_bounds p.c1 p.eta p.theta H (alg1Policy L P ℓ p ω t) (alg1QLow L P ℓ p ω t)
    hπ0 hπ1 hc hθ hP1
  have hB := bonusIter_bounds L (alg1Conf L P ℓ p ω t) (fun P' hP' => hP'.1)
    (alg1Policy L P ℓ p ω t) hπ0 hπ1 (alg1Bonus L P ℓ p ω t) hb (H - L.layer s) s a
  have hBQ : 0 ≤ alg1BonusQ L P ℓ p ω t s a ∧ alg1BonusQ L P ℓ p ω t s a ≤ (H : ℝ) ^ 2 := by
    refine ⟨hB.1, hB.2.trans ?_⟩
    have : ((H - L.layer s : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.sub_le _ _
    nlinarith [(Nat.cast_nonneg H : (0:ℝ) ≤ H)]
  -- piece bounds
  have hpc : ∀ k ∈ Finset.range t, 0 ≤ (runState L P ℓ p ω K).piece k s a ∧
      (runState L P ℓ p ω K).piece k s a ≤ H / 2 := by
    intro k hk
    have hkK : k < K := lt_trans (Finset.mem_range.1 hk) ht
    rw [hpiece k s a hkK]
    split_ifs
    · unfold lossToGo
      have h0 : 0 ≤ ∑ h' ∈ Finset.Ico (L.layer s) H,
          ℓ k (alg1Traj L P ℓ p ω k h').1 (alg1Traj L P ℓ p ω k h').2 :=
        Finset.sum_nonneg (fun _ _ => (hℓ k hkK _ _).1)
      have h1 : ∑ h' ∈ Finset.Ico (L.layer s) H,
          ℓ k (alg1Traj L P ℓ p ω k h').1 (alg1Traj L P ℓ p ω k h').2 ≤ H := by
        calc _ ≤ ∑ h' ∈ Finset.Ico (L.layer s) H, (1 : ℝ) :=
              Finset.sum_le_sum (fun _ _ => (hℓ k hkK _ _).2)
          _ = ((H - L.layer s : ℕ) : ℝ) := by simp
          _ ≤ H := by exact_mod_cast Nat.sub_le _ _
      constructor <;> linarith
    · constructor <;> positivity
  have hsum : ∑ k ∈ Finset.range t,
      (if (runState L P ℓ p ω t).active k s a then (runState L P ℓ p ω K).piece k s a else 0) =
      ∑ k ∈ (Finset.range t).filter (fun k => (runState L P ℓ p ω t).active k s a),
        (runState L P ℓ p ω K).piece k s a := by rw [Finset.sum_filter]
  have hS0 : 0 ≤ ∑ k ∈ (Finset.range t).filter (fun k => (runState L P ℓ p ω t).active k s a),
      (runState L P ℓ p ω K).piece k s a :=
    Finset.sum_nonneg (fun k hk => (hpc k (Finset.mem_filter.1 hk).1).1)
  have hS1 : ∑ k ∈ (Finset.range t).filter (fun k => (runState L P ℓ p ω t).active k s a),
      (runState L P ℓ p ω K).piece k s a ≤ (p.nu + 1) * H / 2 := by
    calc _ ≤ ∑ k ∈ (Finset.range t).filter (fun k => (runState L P ℓ p ω t).active k s a),
          ((H : ℝ) / 2) := Finset.sum_le_sum (fun k hk => (hpc k (Finset.mem_filter.1 hk).1).2)
      _ = (((Finset.range t).filter (fun k => (runState L P ℓ p ω t).active k s a)).card : ℝ) *
          (H / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p.nu + 1) * (H / 2) := by
          gcongr
          have := hcount t s a
          convert this.le using 3
      _ = (p.nu + 1) * H / 2 := by ring
  unfold gL
  rw [hsum]
  constructor <;> linarith [hBQ.1, hBQ.2]

theorem pol_succ (hM : 1 ≤ p.M) (hν : 0 ≤ p.nu) (t : ℕ) (ht : t < K) :
    alg1Policy L P ℓ p ω (t + 1) =
      expPolicy p.eta (fun s a => (runState L P ℓ p ω t).cumG s a + gL L P ℓ p ω t s a) := by
  obtain ⟨_, _, _, _, _, _, _, _, hcum, _, _⟩ :=
    IntroDelayAMDP.Infra.run_invariants L P ℓ p hM hν ω
  unfold alg1Policy
  congr 1
  funext s a
  rw [hcum t s a ht]; rfl


theorem log_tele (hη : 0 ≤ p.eta) (hθ : 0 < p.theta) (hc : 0 ≤ p.c1 * p.eta)
    (hP1 : p.c1 * p.eta * (H : ℝ) ^ 3 ≤ H * p.theta) (hM : 1 ≤ p.M) (hν : 0 ≤ p.nu)
    (hℓ : ∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1) (i : ℕ) : ∀ n, i + n < K → ∀ s a,
    |Real.log (alg1Policy L P ℓ p ω (i + n) s a) - Real.log (alg1Policy L P ℓ p ω i s a)| ≤
      n * (p.eta * ((p.nu + 1) * H / 2 + (H : ℝ) ^ 2)) := by
  intro n
  induction n with
  | zero => intro _ s a; simp
  | succ n ih =>
    intro hn s a
    have hstep := log_step p.eta hη (runState L P ℓ p ω (i + n)).cumG (gL L P ℓ p ω (i + n))
      (-(H : ℝ) ^ 2) ((p.nu + 1) * H / 2)
      (fun s a => g_bounds L P ℓ p ω hη hθ hc hP1 hM hν hℓ (i + n) (by omega) s a) s a
    rw [← pol_succ L P ℓ p ω hM hν (i + n) (by omega)] at hstep
    have h1 := ih (by omega) s a
    rw [show i + (n + 1) = i + n + 1 by omega]
    have : |Real.log (alg1Policy L P ℓ p ω (i + n + 1) s a) -
        Real.log (alg1Policy L P ℓ p ω (i + n) s a)| ≤
        p.eta * ((p.nu + 1) * H / 2 + (H : ℝ) ^ 2) := by
      have e : (p.nu + 1) * H / 2 - -(H : ℝ) ^ 2 = (p.nu + 1) * H / 2 + (H : ℝ) ^ 2 := by ring
      rw [e] at hstep; exact hstep
    calc _ ≤ |Real.log (alg1Policy L P ℓ p ω (i + n + 1) s a) -
            Real.log (alg1Policy L P ℓ p ω (i + n) s a)| +
          |Real.log (alg1Policy L P ℓ p ω (i + n) s a) - Real.log (alg1Policy L P ℓ p ω i s a)| :=
          abs_sub_le _ _ _
      _ ≤ _ := by push_cast; linarith

end alg
end IntroDelayAMDP.A5Aux

open IntroDelayAMDP IntroDelayAMDP.A5Aux in
theorem solution :
    ∃ C₀ : ℝ, ∀ C ≥ C₀,
      ∀ (St A : Type) [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] (H K : ℕ)
      (L : LayeredSpace St H) (P : St → A → St → ℝ), IsTransition L P →
      ∀ ℓ : ℕ → St → A → ℝ, (∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ < 1 → 1 ≤ K →
      ∀ dbar : ℕ, dbar ≤ K →
      let p := tabParams C dbar (Fintype.card St) (Fintype.card A) H K δ
      ∀ ω : Tape St A K H, ∀ k κ : ℕ, k < K → κ < K → ((k : ℤ) - κ).natAbs ≤ p.M + 2 * dbar →
      ∀ h < H, ∀ t : Fin (h + 1) → St × A,
        Real.exp (-(1 / 4)) ≤ ∏ i, alg1Policy L P ℓ p ω k (t i).1 (t i).2 /
            alg1Policy L P ℓ p ω κ (t i).1 (t i).2 ∧
          ∏ i, alg1Policy L P ℓ p ω k (t i).1 (t i).2 / alg1Policy L P ℓ p ω κ (t i).1 (t i).2 ≤
            Real.exp (1 / 4) := by
  refine ⟨Real.exp 10, ?_⟩
  intro C hC St A _ _ _ _ H K L P _hP ℓ hℓ δ hδ hδ1 hK dbar hd p ω k κ hk hκ hkκ h hh t
  have hH : 1 ≤ H := by have := L.layer_lt L.s0; omega
  have hS : 1 ≤ Fintype.card St := Fintype.card_pos_iff.2 ⟨L.s0⟩
  have hA : 1 ≤ Fintype.card A := Fintype.card_pos
  obtain ⟨hC1, hι, hη, hθ, ⟨_, hP1b⟩, hP2, -⟩ :=
    params C hC (Fintype.card St) (Fintype.card A) H K dbar hS hA hH hK hd δ hδ hδ1
  have hν : 0 ≤ p.nu := by show 0 ≤ 10 * p.iota ^ 2; positivity
  have hM : 1 ≤ p.M := by
    show 1 ≤ Nat.ceil (4 * p.iota / p.theta)
    have h0 : (0:ℝ) < p.iota := by linarith
    have h1 : (0:ℝ) < 4 * p.iota / p.theta := by positivity
    exact Nat.ceil_pos.2 h1
  have hc : 0 ≤ p.c1 * p.eta := by
    show 0 ≤ C * p.nu * p.eta; have : 0 ≤ C := by linarith
    positivity
  set R : ℝ := p.eta * ((p.nu + 1) * H / 2 + (H : ℝ) ^ 2) with hR
  have hR0 : 0 ≤ R := by positivity
  have hdist : ∀ s a, |Real.log (alg1Policy L P ℓ p ω k s a) - Real.log (alg1Policy L P ℓ p ω κ s a)|
      ≤ ((p.M + 2 * dbar : ℕ) : ℝ) * R := by
    intro s a
    rcases le_total k κ with hle | hle
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hle
      have hn : n ≤ p.M + 2 * dbar := by omega
      have := log_tele L P ℓ p ω hη.le hθ hc hP1b hM hν hℓ k n hκ s a
      rw [abs_sub_comm]
      calc _ ≤ (n : ℝ) * R := this
        _ ≤ _ := by gcongr
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hle
      have hn : n ≤ p.M + 2 * dbar := by omega
      have := log_tele L P ℓ p ω hη.le hθ hc hP1b hM hν hℓ κ n hk s a
      calc _ ≤ (n : ℝ) * R := this
        _ ≤ _ := by gcongr
  have hpk : ∀ s a, 0 < alg1Policy L P ℓ p ω k s a := fun s a => expPolicy_pos _ _ s a
  have hpκ : ∀ s a, 0 < alg1Policy L P ℓ p ω κ s a := fun s a => expPolicy_pos _ _ s a
  have hprod_pos : 0 < ∏ i, alg1Policy L P ℓ p ω k (t i).1 (t i).2 /
      alg1Policy L P ℓ p ω κ (t i).1 (t i).2 :=
    Finset.prod_pos (fun i _ => div_pos (hpk _ _) (hpκ _ _))
  have hlog : Real.log (∏ i, alg1Policy L P ℓ p ω k (t i).1 (t i).2 /
      alg1Policy L P ℓ p ω κ (t i).1 (t i).2) = ∑ i, (Real.log (alg1Policy L P ℓ p ω k (t i).1 (t i).2)
        - Real.log (alg1Policy L P ℓ p ω κ (t i).1 (t i).2)) := by
    rw [Real.log_prod (fun i _ => (div_pos (hpk _ _) (hpκ _ _)).ne')]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Real.log_div (hpk _ _).ne' (hpκ _ _).ne']
  have hbound : |Real.log (∏ i, alg1Policy L P ℓ p ω k (t i).1 (t i).2 /
      alg1Policy L P ℓ p ω κ (t i).1 (t i).2)| ≤ 1 / 4 := by
    rw [hlog]
    have hD : ((p.M + 2 * dbar : ℕ) : ℝ) = (p.M : ℝ) + 2 * dbar := by push_cast; ring
    calc _ ≤ ∑ i : Fin (h + 1), |Real.log (alg1Policy L P ℓ p ω k (t i).1 (t i).2)
          - Real.log (alg1Policy L P ℓ p ω κ (t i).1 (t i).2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (h + 1), ((p.M + 2 * dbar : ℕ) : ℝ) * R :=
          Finset.sum_le_sum (fun i _ => hdist _ _)
      _ = ((h + 1 : ℕ) : ℝ) * (((p.M : ℝ) + 2 * dbar) * R) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hD]
      _ ≤ (H : ℝ) * (((p.M : ℝ) + 2 * dbar) * R) := by
          gcongr; exact_mod_cast hh
      _ ≤ ((p.M : ℝ) + 2 * dbar) * p.eta * (H : ℝ) ^ 2 * (p.nu + 2 * H) := by
          rw [hR]
          have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
          have hMd : 0 ≤ ((p.M : ℝ) + 2 * dbar) * p.eta * (H : ℝ) ^ 2 := by positivity
          have : (H : ℝ) * (((p.M : ℝ) + 2 * dbar) * (p.eta * ((p.nu + 1) * H / 2 + (H : ℝ) ^ 2))) =
              ((p.M : ℝ) + 2 * dbar) * p.eta * (H : ℝ) ^ 2 * ((p.nu + 1 + 2 * H) / 2) := by ring
          rw [this]
          gcongr
          linarith
      _ ≤ 8 / C ^ 2 + 4 / C ^ 3 := hP2
      _ ≤ 1 / 4 := by
          have hC10 : 10 ≤ C := le_trans (by have := Real.add_one_le_exp 10; linarith) hC
          have h1 : 8 / C ^ 2 ≤ 8 / 100 := by
            apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); nlinarith
          have h2 : 4 / C ^ 3 ≤ 4 / 1000 := by
            apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
            have : (10:ℝ) ^ 3 ≤ C ^ 3 := by gcongr
            linarith
          linarith
  rw [← Real.exp_log hprod_pos]
  rw [abs_le] at hbound
  exact ⟨Real.exp_le_exp.2 hbound.1, Real.exp_le_exp.2 hbound.2⟩
