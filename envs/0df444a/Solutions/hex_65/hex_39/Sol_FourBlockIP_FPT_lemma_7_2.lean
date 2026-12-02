-- Prove2me | solution 2 for FourBlockIP.FPT.lemma_7
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ohnesorgefelix
-- created : 2026-12-02T12:45:54.586325+00:00
-- url     : https://prove2.me/submissions/1dedc89e-18b8-4adc-96df-8c95f20db5dd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_a7.hex_67.Def_FourBlockIP_FPT_Framework
import Theorems.hex_e4.hex_e9.Thm_FourBlockIP_FPT_lemma_6
import Theorems.hex_03.hex_9a.Thm_FourBlockIP_FPT_lemma_1

namespace FourBlockIP.FPT.FB7

open FourBlockIP.FPT

theorem valueFn_shift {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (f : SepConvexExt n)
    (r : Fin m → ℤ) (M : ℕ) (z : Fin m → ℤ) :
    valueFn A f r M z = valueFn A f (r + M • z) 0 0 := by
  unfold valueFn; simp

theorem valueFn_dil {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (f : SepConvexExt n)
    (r : Fin m → ℤ) (M k : ℕ) (z : Fin m → ℤ) :
    valueFn A f r M (k • z) = valueFn A f r (M * k) z := by
  unfold valueFn; rw [smul_smul]

theorem coe_toReal_valueFn {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (f : SepConvexExt n)
    (hf : EverywhereFinite A f) (r : Fin m → ℤ) (M : ℕ) (z : Fin m → ℤ) :
    ((valueFn A f r M z).toReal : EReal) = valueFn A f r M z := by
  obtain ⟨v, hv⟩ := hf (r + M • z)
  rw [valueFn_shift, hv, EReal.toReal_coe]

theorem k_le (p : ℕ) : max (2 * p) 1 ≤ 2 ^ p := by
  rcases Nat.eq_zero_or_pos p with h | h
  · subst h; simp
  · have : 2 * p ≤ 2 ^ p := by
      induction p with
      | zero => omega
      | succ q ih =>
        rcases Nat.eq_zero_or_pos q with h0 | h0
        · subst h0; simp
        · have := ih h0; rw [pow_succ]; omega
    exact max_le this (Nat.one_le_two_pow)

theorem bound_mono (c p M U : ℕ) (Topt : ℕ → ℕ) (Tmul m ell width : ℕ) (rho : ℝ)
    (hrho : 0 < rho) :
    frameworkBound c p (M * max (2 * p) 1) U Topt Tmul m ell width rho ≤
      frameworkBound (c + 1) p M U Topt Tmul m ell width rho := by
  unfold frameworkBound
  set k := max (2 * p) 1 with hk
  set L := Nat.log 2 (p + 2)
  set X := Real.logb 2 (rho + 2) with hXdef
  set T : ℝ := ((Topt ((1+2*U)*width) + Tmul + m + ell : ℕ) : ℝ) with hT
  have hX : 1 ≤ X := by
    rw [hXdef, Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simp; linarith
  have hT0 : 0 ≤ T := Nat.cast_nonneg _
  have hL : 1 ≤ L := by
    apply Nat.le_log_of_pow_le (by norm_num); simp
  have hkp : ((k : ℝ))^p ≤ (2 : ℝ)^(p^2 * L) := by
    have h1 : k ^ p ≤ 2 ^ (p ^ 2 * L) := by
      calc k ^ p ≤ (2 ^ p) ^ p := Nat.pow_le_pow_left (k_le p) p
        _ = 2 ^ (p * p) := by rw [← pow_mul]
        _ ≤ 2 ^ (p ^ 2 * L) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    exact_mod_cast h1
  have hXc : X ^ c ≤ X ^ (c + 1) := pow_le_pow_right₀ hX (by omega)
  have hQ : X ^ c + X * T ≤ X ^ (c + 1) + X * T := by linarith
  have hQ0 : 0 ≤ X ^ c + X * T := by positivity
  have h2 : (2 : ℝ) ^ ((c + 1) * p ^ 2 * L) = 2 ^ (c * p ^ 2 * L) * 2 ^ (p ^ 2 * L) := by
    rw [← pow_add]; congr 1; ring
  push_cast
  rw [h2, mul_pow]
  have hM0 : (0 : ℝ) ≤ (M : ℝ) ^ p := by positivity
  have hA : (0:ℝ) ≤ 2 ^ (c * p ^ 2 * L) := by positivity
  calc (c : ℝ) * ((M : ℝ) ^ p * (k : ℝ) ^ p) * 2 ^ (c * p ^ 2 * L) * (X ^ c + X * T)
      ≤ ((c : ℝ) + 1) * ((M : ℝ) ^ p * (2 : ℝ) ^ (p ^ 2 * L)) * 2 ^ (c * p ^ 2 * L) *
          (X ^ (c + 1) + X * T) := by
        gcongr
        linarith
    _ = ((c : ℝ) + 1) * (M : ℝ) ^ p * (2 ^ (c * p ^ 2 * L) * 2 ^ (p ^ 2 * L)) *
          (X ^ (c + 1) + X * T) := by ring

theorem main : ∃ c : ℕ, 2 ≤ c ∧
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
  obtain ⟨c, hc, H⟩ := FourBlockIP.FPT.lemma_6
  refine ⟨c + 1, by omega, ?_⟩
  intro m n p U M A Topt Tmul Popt Pmul hM h1 h2 h3 h4
  have hk : 1 ≤ max (2 * p) 1 := le_max_right _ _
  have hM' : 1 ≤ M * max (2 * p) 1 := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (by omega))
  have h1' : ∀ (r : Fin m → ℤ) (S : Submodule ℝ (Fin m → ℝ)),
      Module.finrank ℝ S ≤ p → ∀ fbar : SepConvexExt (n+m),
        EverywhereFinite (augment A) fbar →
        ConvexExtensibleOn (valueFn (augment A) fbar r (M * max (2 * p) 1))
          {z | castVec z ∈ S} := by
    intro r S hS fbar hfin
    have hd : 2 * Module.finrank ℝ S ≤ max (2 * p) 1 := le_trans (by omega) (le_max_left _ _)
    have L1 := FourBlockIP.FPT.lemma_1
      (fun z => (valueFn (augment A) fbar r M z).toReal) (max (2 * p) 1) S (h1 r fbar hfin) hd
    have heq : (fun z => (((valueFn (augment A) fbar r M (max (2 * p) 1 • z)).toReal : ℝ) : EReal))
        = valueFn (augment A) fbar r (M * max (2 * p) 1) := by
      funext z
      rw [coe_toReal_valueFn _ _ hfin, valueFn_dil]
    rw [← heq]; exact L1
  obtain ⟨P, HP⟩ := H m n p U (M * max (2 * p) 1) A Topt Tmul Popt Pmul hM' h1' h2 h3 h4
  refine ⟨P, ?_⟩
  intro ell C l u b V w center rho hrho hbox g f hg hf
  obtain ⟨t, ht1, ht2, ht3⟩ := HP ell C l u b V w center rho hrho hbox g f hg hf
  exact ⟨t, ht1, le_trans ht2 (bound_mono c p M U Topt Tmul m ell _ rho hrho), ht3⟩

end FourBlockIP.FPT.FB7

open FourBlockIP.FPT in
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
        mixedCorrect A C l u b V w g f (output st) :=
  FourBlockIP.FPT.FB7.main
