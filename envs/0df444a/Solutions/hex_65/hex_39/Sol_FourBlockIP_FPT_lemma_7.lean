-- Prove2me | solution 1 for FourBlockIP.FPT.lemma_7
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:12:50.418691+00:00
-- url     : https://prove2.me/submissions/42a4abdd-f2d8-4722-93c0-75e05559aa1e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_e4.hex_e9.Thm_FourBlockIP_FPT_lemma_6
import Theorems.hex_03.hex_9a.Thm_FourBlockIP_FPT_lemma_1

open FourBlockIP.FPT

namespace FourBlockIP.FPT.L7Aux

theorem valueFn_shift {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (f : SepConvexExt n)
    (r : Fin m → ℤ) (M : ℕ) (z : Fin m → ℤ) :
    valueFn A f r M z = valueFn A f (r + M • z) 0 0 := by
  unfold valueFn
  simp

theorem valueFn_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (f : SepConvexExt n)
    (r : Fin m → ℤ) (K M : ℕ) (z : Fin m → ℤ) :
    valueFn A f r (K * M) z = valueFn A f r M (K • z) := by
  unfold valueFn
  rw [smul_smul, mul_comm M K]

theorem pow_le (p : ℕ) : (max (2 * p) 1) ^ p ≤ 2 ^ (p ^ 2 * Nat.log 2 (p + 2)) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have h1 : max (2 * p) 1 = 2 * p := by omega
    have h2 : 2 * p ≤ 2 ^ p := by
      have := Nat.lt_two_pow_self (n := p)
      rcases p with _ | p
      · omega
      · have h3 : p + 1 ≤ 2 ^ p := Nat.lt_two_pow_self
        rw [pow_succ]; omega
    have hlog : 1 ≤ Nat.log 2 (p + 2) := by
      apply Nat.le_log_of_pow_le (by norm_num); omega
    rw [h1]
    calc (2 * p) ^ p ≤ (2 ^ p) ^ p := Nat.pow_le_pow_left h2 _
      _ = 2 ^ (p ^ 2) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ (p ^ 2 * Nat.log 2 (p + 2)) := by
          apply Nat.pow_le_pow_right (by norm_num)
          exact Nat.le_mul_of_pos_right _ hlog

theorem bound_le (c p M U : ℕ) (Topt : ℕ → ℕ) (Tmul m ell width : ℕ) (rho : ℝ)
    (hrho : 0 < rho) :
    frameworkBound c p (max (2 * p) 1 * M) U Topt Tmul m ell width rho ≤
      frameworkBound (c + 1) p M U Topt Tmul m ell width rho := by
  unfold frameworkBound
  set L := Real.logb 2 (rho + 2) with hL
  set T : ℝ := ((Topt ((1 + 2 * U) * width) + Tmul + m + ell : ℕ) : ℝ)
  set lg := Nat.log 2 (p + 2)
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    simp; linarith
  have hT : 0 ≤ T := by positivity
  have hK := pow_le p
  have hKr : ((max (2 * p) 1 : ℕ) : ℝ) ^ p ≤ (2 : ℝ) ^ (p ^ 2 * lg) := by
    exact_mod_cast hK
  have hLc : L ^ c ≤ L ^ (c + 1) := pow_le_pow_right₀ hL1 (by omega)
  have hA : 0 ≤ L ^ c + L * T := by positivity
  have hpow : ((max (2 * p) 1 * M : ℕ) : ℝ) ^ p =
      ((max (2 * p) 1 : ℕ) : ℝ) ^ p * (M : ℝ) ^ p := by
    push_cast; rw [mul_pow]
  have h2 : (2 : ℝ) ^ ((c + 1) * p ^ 2 * lg) = (2 : ℝ) ^ (p ^ 2 * lg) * (2 : ℝ) ^ (c * p ^ 2 * lg) := by
    rw [← pow_add]; congr 1; ring
  rw [hpow, h2]
  have hM0 : (0 : ℝ) ≤ (M : ℝ) ^ p := by positivity
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := by positivity
  have h2c : (0 : ℝ) ≤ (2 : ℝ) ^ (c * p ^ 2 * lg) := by positivity
  have hKp : (0 : ℝ) ≤ ((max (2 * p) 1 : ℕ) : ℝ) ^ p := by positivity
  calc (c : ℝ) * (((max (2 * p) 1 : ℕ) : ℝ) ^ p * (M : ℝ) ^ p) * (2 : ℝ) ^ (c * p ^ 2 * lg) *
        (L ^ c + L * T)
      ≤ (c : ℝ) * ((2 : ℝ) ^ (p ^ 2 * lg) * (M : ℝ) ^ p) * (2 : ℝ) ^ (c * p ^ 2 * lg) *
        (L ^ c + L * T) := by gcongr
    _ ≤ ((c + 1 : ℕ) : ℝ) * (M : ℝ) ^ p * ((2 : ℝ) ^ (p ^ 2 * lg) * (2 : ℝ) ^ (c * p ^ 2 * lg)) *
        (L ^ (c + 1) + L * T) := by
          have : (c : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := by push_cast; linarith
          have hA' : L ^ c + L * T ≤ L ^ (c + 1) + L * T := by linarith
          have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (p ^ 2 * lg) := by positivity
          calc (c : ℝ) * ((2 : ℝ) ^ (p ^ 2 * lg) * (M : ℝ) ^ p) * (2 : ℝ) ^ (c * p ^ 2 * lg) *
                (L ^ c + L * T)
              = (c : ℝ) * (M : ℝ) ^ p * ((2 : ℝ) ^ (p ^ 2 * lg) * (2 : ℝ) ^ (c * p ^ 2 * lg)) *
                (L ^ c + L * T) := by ring
            _ ≤ ((c + 1 : ℕ) : ℝ) * (M : ℝ) ^ p * ((2 : ℝ) ^ (p ^ 2 * lg) * (2 : ℝ) ^ (c * p ^ 2 * lg)) *
                (L ^ (c + 1) + L * T) := by gcongr

end FourBlockIP.FPT.L7Aux

open FourBlockIP.FPT.L7Aux in
theorem solution : ∃ c : ℕ, 2 ≤ c ∧
    ∀ (m n p U M : ℕ) (A : Matrix (Fin m) (Fin n) ℤ)
    (Topt : ℕ → ℕ) (Tmul : ℕ) (Popt Pmul : Program) (hM : 1 ≤ M)
    (h1 : ∀ (r : Fin m → ℤ) (fbar : SepConvexExt (n+m)),
      EverywhereFinite (augment A) fbar →
        IntMidpointConvex (fun z => (valueFn (augment A) fbar r M z).toReal))
    (h2 : ∀ (lbar ubar : Fin (n+m) → ℤ) (b : Fin m → ℤ)
      (fbar : (Fin (n+m) → ℝ) → ℝ), SepConvex fbar →
      ∀ (sigma : ℕ) (x0 : Fin (n+m) → ℤ),
      eqBoxFeasible (augment A) lbar ubar b x0 → domainLength lbar ubar ≤ sigma →
      ∃ t, halted Popt (run Popt (vectorOracle fbar) (optInput A lbar ubar b x0) [] t) = true ∧
        (run Popt (vectorOracle fbar) (optInput A lbar ubar b x0) [] t).cost ≤ Topt sigma ∧
        ∃ x, eqBoxOptimal (augment A) lbar ubar b fbar x ∧
          output (run Popt (vectorOracle fbar) (optInput A lbar ubar b x0) [] t) = encodeVec x)
    (h3 : ∀ x : Fin n → ℤ, ∃ t,
      halted Pmul (run Pmul noOracle (mulInput A x) [] t) = true ∧
      (run Pmul noOracle (mulInput A x) [] t).cost ≤ Tmul ∧
      output (run Pmul noOracle (mulInput A x) [] t) =
        encodeVec (fun i => ∑ j, A i j * x j))
    (h4 : ∀ i, (∑ j, (A i j).natAbs) ≤ U),
    ∃ P : Program, ∀ (ell : ℕ) (C : Matrix (Fin m) (Fin p) ℤ)
      (l u : Fin n → ℤ) (b : Fin m → ℤ)
      (V : Matrix (Fin ell) (Fin p) ℝ) (w : Fin ell → ℝ)
      (center : Fin p → ℝ) (rho : ℝ), 0 < rho →
      (∀ y : Fin p → ℝ, (∀ i, (∑ j, V i j * y j) ≤ w i) →
        ∀ j, |y j - center j| ≤ rho) →
      ∀ (g : (Fin p → ℝ) → ℝ) (f : (Fin n → ℝ) → ℝ),
      ConvexOn ℝ Set.univ g → SepConvex f →
      ∃ t,
        let st := run P (vectorOracle (mixedObjective g f))
          (frameworkInput ell A C l u b) (frameworkRealInput V w center rho) t
        halted P st = true ∧
        (st.cost : ℝ) ≤ frameworkBound c p M U Topt Tmul m ell (domainLength l u) rho ∧
        mixedCorrect A C l u b V w g f (output st) := by
  obtain ⟨c, hc2, H⟩ := lemma_6
  refine ⟨c + 1, by omega, ?_⟩
  intro m n p U M A Topt Tmul Popt Pmul hM h1 h2 h3 h4
  have hM' : 1 ≤ max (2 * p) 1 * M := by
    have : 1 ≤ max (2 * p) 1 := le_max_right _ _
    nlinarith
  have h1' : ∀ (r : Fin m → ℤ) (S : Submodule ℝ (Fin m → ℝ)),
      Module.finrank ℝ S ≤ p → ∀ fbar : SepConvexExt (n+m),
        EverywhereFinite (augment A) fbar →
        ConvexExtensibleOn (valueFn (augment A) fbar r (max (2 * p) 1 * M))
          {z | castVec z ∈ S} := by
    intro r S hS fbar hfin
    have hmid := h1 r fbar hfin
    have hd : 2 * Module.finrank ℝ S ≤ max (2 * p) 1 := by omega
    obtain ⟨F, hF1, hF2, hF3⟩ := lemma_1 _ (max (2 * p) 1) S hmid hd
    refine ⟨F, hF1, hF2, ?_⟩
    intro z hz
    rw [hF3 z hz, valueFn_mul]
    obtain ⟨v, hv⟩ := hfin (r + M • (max (2 * p) 1 • z))
    have hv' : valueFn (augment A) fbar r M (max (2 * p) 1 • z) = (v : EReal) := by
      rw [valueFn_shift]; exact hv
    show ((valueFn (augment A) fbar r M (max (2 * p) 1 • z)).toReal : EReal) = _
    rw [hv']
    simp
  obtain ⟨P, HP⟩ := H m n p U (max (2 * p) 1 * M) A Topt Tmul Popt Pmul hM' h1' h2 h3 h4
  refine ⟨P, ?_⟩
  intro ell C l u b V w center rho hrho hbox g f hg hf
  obtain ⟨t, ht1, ht2, ht3⟩ := HP ell C l u b V w center rho hrho hbox g f hg hf
  exact ⟨t, ht1, le_trans ht2 (bound_le c p M U Topt Tmul m ell _ rho hrho), ht3⟩
