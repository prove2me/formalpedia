-- Prove2me | solution 1 for RandomStreamCI.CodeIntersection.classical_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:04:03.213267+00:00
-- url     : https://prove2.me/submissions/b0e33c89-48fb-48c7-bf3e-51713cdcfb87

import Definitions.hex_e7.hex_4e.Def_RandomStreamCI_CodeIntersection_Separation
import Theorems.hex_46.hex_e6.Thm_RandomStreamCI_CodeIntersection_potential_bounds_success
import Theorems.hex_c8.hex_67.Thm_RandomStreamCI_CodeIntersection_forgetting_potential
import Theorems.hex_91.hex_fb.Thm_RandomStreamCI_CodeIntersection_potential_evolution

noncomputable section

open RandomStreamCI.CodeIntersection
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace T18

/-- Polynomials are eventually below `2^{ε n^c}`. -/
lemma eventually_poly_le (c ε B : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → B * ((n : ℝ) ^ 3 + 1) ≤ (2 : ℝ) ^ (ε * (n : ℝ) ^ c) := by
  set B' : ℝ := max B 1 with hB'
  have hB'1 : 1 ≤ B' := le_max_right _ _
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set δ : ℝ := ε * Real.log 2 / 6 with hδ
  have hδpos : 0 < δ := by positivity
  set K : ℝ := 2 * (Real.log B' + Real.log 2) / (ε * Real.log 2) with hK
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x‖ ≤ δ * ‖x ^ c‖ :=
    (isLittleO_log_rpow_atTop hc).bound hδpos
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, K ≤ x ^ c :=
    (tendsto_rpow_atTop hc).eventually (Filter.eventually_ge_atTop K)
  have h3 : ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ x := Filter.eventually_ge_atTop 1
  have hall : ∀ᶠ x : ℝ in Filter.atTop, B * (x ^ (3:ℕ) + 1) ≤ (2 : ℝ) ^ (ε * x ^ c) := by
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    have hx0 : 0 < x := by linarith
    have hxc : 0 < x ^ c := Real.rpow_pos_of_pos hx0 c
    have hlogx : Real.log x ≤ δ * x ^ c := by
      have h := hx1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx3),
        abs_of_pos hxc] at h
      exact h
    -- B (x³+1) ≤ B' · 2 · x³
    have hstep1 : B * (x ^ (3:ℕ) + 1) ≤ B' * 2 * x ^ (3:ℕ) := by
      have hx3' : 1 ≤ x ^ (3:ℕ) := one_le_pow₀ hx3
      have : B ≤ B' := le_max_left _ _
      nlinarith
    have hpos : 0 < B' * 2 * x ^ (3:ℕ) := by positivity
    have hlog : Real.log (B' * 2 * x ^ (3:ℕ)) ≤ ε * x ^ c * Real.log 2 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by norm_num),
        Real.log_pow]
      have hK' : K ≤ x ^ c := hx2
      rw [hK, div_le_iff₀ (by positivity)] at hK'
      push_cast
      nlinarith
    have hfinal : B' * 2 * x ^ (3:ℕ) ≤ (2 : ℝ) ^ (ε * x ^ c) := by
      rw [← Real.exp_log hpos, Real.rpow_def_of_pos (by norm_num)]
      apply Real.exp_le_exp.mpr
      linarith [mul_comm (Real.log 2) (ε * x ^ c)]
    linarith
  have hnat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hall
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hnat
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  simpa using this


/-- The final numeric estimate. -/
lemma numeric (a ρ : ℝ) (ha : 1 - ρ = 16 * a) (hapos : 0 < a) (n : ℕ) (hn3 : 3 ≤ a * n)
    (κ : ℤ) (hκ1 : 1 ≤ κ) (hκu : (κ : ℝ) ≤ ρ * n + 4 * a * n + 2) (Lr : ℝ) (hL0 : 0 ≤ Lr)
    (hL : Lr ≤ (2 : ℝ) ^ (a * n)) (Ml : ℝ) (hM0 : 0 ≤ 1 + Ml) (hM : 1 + Ml ≤ (2 : ℝ) ^ (a * n))
    (hnb : (n : ℝ) ≤ (2 : ℝ) ^ (a * n)) :
    2 * (2 : ℝ) ^ (-(2 * a * n)) + (Lr + 1) * ((n : ℝ) - κ + 1) *
      (2 : ℝ) ^ (-((n : ℝ) - κ + 1)) * (1 + Ml) ≤ (2 : ℝ) ^ (-a * n) := by
  set E : ℝ := (2 : ℝ) ^ (a * n) with hE
  have hE8 : 8 ≤ E := by
    rw [hE]
    have : (2 : ℝ) ^ (3 : ℝ) ≤ (2 : ℝ) ^ (a * n) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hn3
    norm_num at this
    linarith
  have hEpos : 0 < E := by linarith
  have hpow : ∀ k : ℕ, (2 : ℝ) ^ (-((k : ℝ) * (a * n))) = (E ^ k)⁻¹ := by
    intro k
    rw [Real.rpow_neg (by norm_num), hE, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      mul_comm]
  have h1 : (2 : ℝ) ^ (-(2 * a * n)) = (E ^ 2)⁻¹ := by
    rw [← hpow 2]; congr 1; push_cast; ring
  have hR : (2 : ℝ) ^ (-a * n) = E⁻¹ := by
    rw [show -a * (n : ℝ) = -(((1 : ℕ) : ℝ) * (a * n)) by push_cast; ring, hpow 1, pow_one]
  have hκn : (n : ℝ) - κ + 1 ≤ n := by
    have : (1 : ℝ) ≤ κ := by exact_mod_cast hκ1
    linarith
  have hρn : ρ * (n : ℝ) = (n : ℝ) - 16 * (a * n) := by
    have : ρ = 1 - 16 * a := by linarith
    rw [this]; ring
  have hκl : 12 * (a * n) - 1 ≤ (n : ℝ) - κ + 1 := by linarith
  have hA : Lr + 1 ≤ 2 * E := by linarith
  have hB : 0 ≤ (n : ℝ) - κ + 1 := by linarith
  have hB' : (n : ℝ) - κ + 1 ≤ E := le_trans hκn hnb
  have hC : (2 : ℝ) ^ (-((n : ℝ) - κ + 1)) ≤ 2 * (E ^ 12)⁻¹ := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show -((n : ℝ) - κ + 1) ≤ 1 + (-(((12 : ℕ) : ℝ) * (a * n))) by push_cast; linarith)
    rw [Real.rpow_add (by norm_num), Real.rpow_one, hpow 12] at h
    exact h
  have hCpos : 0 ≤ (2 : ℝ) ^ (-((n : ℝ) - κ + 1)) := Real.rpow_nonneg (by norm_num) _
  have hsecond : (Lr + 1) * ((n : ℝ) - κ + 1) * (2 : ℝ) ^ (-((n : ℝ) - κ + 1)) * (1 + Ml) ≤
      (2 * E) * E * (2 * (E ^ 12)⁻¹) * E := by
    apply mul_le_mul _ hM hM0 (by positivity)
    apply mul_le_mul _ hC hCpos (by positivity)
    exact mul_le_mul hA hB' hB (by positivity)
  rw [h1, hR]
  have hfin : 2 * (E ^ 2)⁻¹ + (2 * E) * E * (2 * (E ^ 12)⁻¹) * E ≤ E⁻¹ := by
    have e1 : (2 * E) * E * (2 * (E ^ 12)⁻¹) * E = 4 * (E ^ 9)⁻¹ := by
      field_simp
      ring
    rw [e1]
    have e2 : (2 : ℝ) * (E ^ 2)⁻¹ + 4 * (E ^ 9)⁻¹ = (2 * E ^ 7 + 4) / E ^ 9 := by
      field_simp
    rw [e2, div_le_iff₀ (by positivity)]
    have e3 : E⁻¹ * E ^ 9 = E ^ 8 := by field_simp
    rw [e3]
    have h7 : 1 ≤ E ^ 7 := one_le_pow₀ (by linarith)
    have e4 : E ^ 8 = E * E ^ 7 := by ring
    nlinarith
  linarith

lemma harmonic_bound (M : ℕ) :
    ∑ t : Fin M, 1 / ((M : ℝ) - (t : ℝ)) ≤ 1 + Real.log M := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 1 / ((M : ℝ) - (i : ℝ))) M]
  rw [← Finset.sum_range_reflect]
  have h1 : ∀ j ∈ Finset.range M, 1 / ((M : ℝ) - ((M - 1 - j : ℕ) : ℝ)) =
      (((j + 1 : ℕ) : ℝ))⁻¹ := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    rw [one_div]
    congr 1
    ring
  rw [Finset.sum_congr rfl h1]
  have h := harmonic_le_one_add_log M
  have h2 : ((harmonic M : ℚ) : ℝ) = ∑ j ∈ Finset.range M, (((j + 1 : ℕ) : ℝ))⁻¹ := by
    unfold harmonic
    push_cast
    rfl
  rw [← h2]
  exact h

/-- One deterministic program: Lemmas 14, 15 and 17 telescoped over the stream. -/
lemma det_bound {n w : ℕ} {Alphabet : Type} [Fintype Alphabet] [DecidableEq Alphabet]
    (B : BranchingProgram n Alphabet w) (C : Finset (Word n Alphabet)) (ρ γ η ℓ L : ℝ)
    (hC : ListRecoverable C ρ ℓ L) (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η) (hη2 : η < 1 / 2)
    (hκ : 1 ≤ crossingThreshold n ρ γ η) (hκn : crossingThreshold n ρ γ η ≤ (n : ℤ))
    (hspace : log₂ w ≤ (1 - γ) * ℓ - log₂ C.card - log₂ (1 / η)) (hL0 : 0 ≤ L) :
    B.success C ≤ 2 * η + (L + 1) * ((n : ℝ) - (crossingThreshold n ρ γ η : ℝ) + 1) *
      (2 : ℝ) ^ (-((n : ℝ) - (crossingThreshold n ρ γ η : ℝ) + 1)) *
        (1 + Real.log (Fintype.card (Address n Alphabet))) := by
  set κ := crossingThreshold n ρ γ η with hκdef
  set M := Fintype.card (Address n Alphabet) with hM
  obtain ⟨h0, hsucc⟩ := potential_bounds_success B C κ hκ hκn η hη hη2
  set bnd : ℝ := (L + 1) * ((n : ℝ) - (κ : ℝ) + 1) * (2 : ℝ) ^ (-((n : ℝ) - (κ : ℝ) + 1))
    with hbnd
  have hbnd0 : 0 ≤ bnd := by
    have hκr : (κ : ℝ) ≤ n := by exact_mod_cast hκn
    apply mul_nonneg (mul_nonneg (by linarith) (by linarith))
    exact Real.rpow_nonneg (by norm_num) _
  have htel : vertexPotential B C η κ M = ∑ t : Fin M,
      (vertexPotential B C η κ (t.val + 1) - vertexPotential B C η κ t.val) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun i => vertexPotential B C η κ (i + 1) - vertexPotential B C η κ i) M,
      Finset.sum_range_sub, h0, sub_zero]
  have hstep : ∀ t : Fin M, vertexPotential B C η κ (t.val + 1) - vertexPotential B C η κ t.val ≤
      bnd / ((M : ℝ) - t.val) := by
    intro t
    have h15 := forgetting_potential B C κ hκ hκn η hη hη2 t
    have h17 := potential_evolution B C ρ γ η ℓ L hC hγ hγ1 hη hη2 hκ hκn hspace t
    rw [hbnd]
    linarith
  have hpos : ∀ t : Fin M, 0 < (M : ℝ) - t.val := by
    intro t
    have := t.isLt
    have h2 : (t.val : ℝ) < M := by exact_mod_cast this
    linarith
  calc B.success C ≤ 2 * η + vertexPotential B C η κ M := hsucc
    _ = 2 * η + ∑ t : Fin M,
          (vertexPotential B C η κ (t.val + 1) - vertexPotential B C η κ t.val) := by rw [htel]
    _ ≤ 2 * η + ∑ t : Fin M, bnd / ((M : ℝ) - t.val) := by
        apply add_le_add le_rfl
        exact Finset.sum_le_sum (fun t _ => hstep t)
    _ = 2 * η + bnd * ∑ t : Fin M, 1 / ((M : ℝ) - (t : ℝ)) := by
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [mul_one_div]
    _ ≤ 2 * η + bnd * (1 + Real.log M) := by
        apply add_le_add le_rfl
        exact mul_le_mul_of_nonneg_left (harmonic_bound M) hbnd0

lemma cube_ge (n : ℝ) (hn : 1 ≤ n) : n ≤ n ^ 3 ∧ n * n ≤ n ^ 3 := by
  have h2 : 1 ≤ n ^ 2 := one_le_pow₀ hn
  have h0 : 0 ≤ n := by linarith
  constructor
  · have := mul_le_mul_of_nonneg_left h2 h0
    calc n = n * 1 := (mul_one n).symm
      _ ≤ n * n ^ 2 := this
      _ = n ^ 3 := by ring
  · have := mul_le_mul_of_nonneg_left hn (mul_nonneg h0 h0)
    calc n * n = n * n * 1 := (mul_one _).symm
      _ ≤ n * n * n := this
      _ = n ^ 3 := by ring

lemma space_ineq (X S bC a n Cl lr : ℝ) (hn1 : 1 ≤ n) (hbC : 0 < bC) (ha : 0 < a)
    (hX1 : 2 * (bC + 2 * a + 4) * (n ^ 3 + 1) ≤ X) (hl : X ^ 2 ≤ lr) (hC : Cl ≤ bC * n ^ 3)
    (hS : S ≤ X) : S ≤ (1 - 1 / 2) * lr - Cl - 2 * a * n := by
  have hn3 := (cube_ge n hn1).1
  have hpos3 : 0 ≤ n ^ 3 := by positivity
  have e : 2 * (bC + 2 * a + 4) * (n ^ 3 + 1) =
      2 * bC * n ^ 3 + 4 * a * n ^ 3 + 8 * n ^ 3 + 2 * bC + 4 * a + 8 := by ring
  have han : a * n ≤ a * n ^ 3 := mul_le_mul_of_nonneg_left hn3 ha.le
  have hp1 : 0 ≤ bC * n ^ 3 := mul_nonneg hbC.le hpos3
  have hp2 : 0 ≤ a * n ^ 3 := mul_nonneg ha.le hpos3
  have hX8 : 8 ≤ X := by linarith
  have hXb : 2 * (bC * n ^ 3 + 2 * a * n) ≤ X := by linarith
  have hsq : 0 ≤ X ^ 2 - 3 * X := by
    have : X ^ 2 - 3 * X = X * (X - 3) := by ring
    rw [this]
    exact mul_nonneg (by linarith) (by linarith)
  linarith

lemma addr_ineq (n lM lS bS a E : ℝ) (hn1 : 1 ≤ n) (hbS : 0 < bS) (hlM : lM ≤ n)
    (hlS : lS ≤ bS * (n * n)) (hE : (1 + bS) * (n ^ 3 + 1) ≤ E) : 1 + (lM + lS) ≤ E := by
  obtain ⟨h1, h2⟩ := cube_ge n hn1
  have h3 : bS * (n * n) ≤ bS * n ^ 3 := mul_le_mul_of_nonneg_left h2 hbS.le
  have e : (1 + bS) * (n ^ 3 + 1) = n ^ 3 + 1 + bS * n ^ 3 + bS := by ring
  linarith

end T18

open T18 in
/-- Theorem 18, p. 16, with every asymptotic and machine quantifier expanded in ClassicalHard. -/
theorem solution (F : CodeFamily) (c c' : ℝ)
    (hc : 0 < c) (hcc : c < c') (hc' : c' < 1) (hF : FamilyProperties F c c') :
    ClassicalHard F := by
  obtain ⟨_, _, _, hSig, hCsize, ρ, ℓ, L, hρ0, hρ1, hℓ, _, hLsub, _, _, _, _, N0, _, hprops⟩ := hF
  obtain ⟨aℓ, bℓ, haℓ, hbℓ, Nℓ, hNℓ⟩ := hℓ
  obtain ⟨bC, hbC, NC, hNC⟩ := hCsize
  obtain ⟨aSig, bSig, haSig, hbSig, NSig, hNSig⟩ := hSig
  set a : ℝ := (1 - ρ) / 16 with ha
  have hapos : 0 < a := by rw [ha]; linarith
  have ha16 : 1 - ρ = 16 * a := by rw [ha]; ring
  obtain ⟨NL, hNL⟩ := hLsub a hapos
  obtain ⟨N1, hN1⟩ := eventually_poly_le c (aℓ / 2) (2 * (bC + 2 * a + 4)) hc (by positivity)
  obtain ⟨N2, hN2⟩ := eventually_poly_le 1 a (1 + bSig) one_pos hapos
  obtain ⟨N3, hN3⟩ := eventually_poly_le 1 a 1 one_pos hapos
  refine ⟨aℓ / 2, c, a, by positivity, hc, hapos,
    max (max (max Nℓ NC) (max NSig NL)) (max (max N0 N1) (max (max N2 N3) (⌈3 / a⌉₊ + 1))), ?_⟩
  intro n hn S hS Ω _ p B
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨⟨⟨hnℓ, hnC⟩, hnSig, hnL⟩, ⟨hn0, hn1⟩, ⟨hn2, hn3⟩, hn4⟩ := hn
  have hn1' : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1'
  have han3 : 3 ≤ a * n := by
    have h1 : 3 / a ≤ (⌈3 / a⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈3 / a⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn4
    push_cast at h2
    have h3 : 3 / a ≤ n := by linarith
    rw [div_le_iff₀ hapos] at h3
    linarith
  have hlist := (hprops n hn0).2.2.2.1
  -- the list size
  have hL0 : (0 : ℝ) ≤ (L n : ℝ) := Nat.cast_nonneg _
  have hLb : (L n : ℝ) ≤ (2 : ℝ) ^ (a * n) := by
    have h := hNL n hnL
    rcases Nat.eq_zero_or_pos (L n) with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero]; exact Real.rpow_nonneg (by norm_num) _
    · have hLpos : (0 : ℝ) < L n := by exact_mod_cast hpos
      calc (L n : ℝ) = (2 : ℝ) ^ (log₂ (L n)) := by
            unfold log₂; rw [Real.rpow_logb (by norm_num) (by norm_num) hLpos]
        _ ≤ (2 : ℝ) ^ (a * n) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h
  -- η and κ
  set η : ℝ := (2 : ℝ) ^ (-(2 * a * n)) with hηdef
  have hη0 : 0 < η := Real.rpow_pos_of_pos (by norm_num) _
  have hη2 : η < 1 / 2 := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (show -(2 * a * n) < (-1 : ℝ) by linarith)
    rw [Real.rpow_neg_one] at h
    linarith
  have hlogη : log₂ (1 / η) = 2 * a * n := by
    rw [hηdef, one_div, ← Real.rpow_neg (by norm_num), neg_neg]
    unfold log₂
    rw [Real.logb_rpow (by norm_num) (by norm_num)]
  have hκeq : crossingThreshold n ρ (1 / 2) η = ⌈ρ * n + 4 * a * n⌉ + 1 := by
    unfold crossingThreshold
    rw [hlogη]
    congr 2
    ring
  have hceil0 : 0 ≤ ⌈ρ * n + 4 * a * n⌉ := Int.ceil_nonneg (by positivity)
  have hκ1 : 1 ≤ crossingThreshold n ρ (1 / 2) η := by rw [hκeq]; omega
  have hκu : (crossingThreshold n ρ (1 / 2) η : ℝ) ≤ ρ * n + 4 * a * n + 2 := by
    rw [hκeq]
    have := Int.ceil_lt_add_one (ρ * n + 4 * a * n)
    push_cast
    linarith
  have hκn : crossingThreshold n ρ (1 / 2) η ≤ (n : ℤ) := by
    have h1 : ρ * (n : ℝ) = (n : ℝ) - 16 * (a * n) := by
      have : ρ = 1 - 16 * a := by linarith
      rw [this]; ring
    have h2 : (crossingThreshold n ρ (1 / 2) η : ℝ) ≤ n := by linarith
    exact_mod_cast h2
  -- the space budget
  have hspace : log₂ ((2 ^ S : ℕ) : ℝ) ≤ (1 - 1 / 2) * (ℓ n : ℝ) - log₂ ((F n).code.card) -
      log₂ (1 / η) := by
    rw [hlogη]
    have hlog2S : log₂ ((2 ^ S : ℕ) : ℝ) = S := by
      unfold log₂
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      ring
    rw [hlog2S]
    set X : ℝ := (2 : ℝ) ^ (aℓ / 2 * (n : ℝ) ^ c) with hX
    have hXsq : X ^ 2 = (2 : ℝ) ^ (aℓ * (n : ℝ) ^ c) := by
      rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    have hℓb : X ^ 2 ≤ (ℓ n : ℝ) := by
      have h := (hNℓ n hnℓ).1
      beta_reduce at h
      have hnc : 0 < (n : ℝ) ^ c := Real.rpow_pos_of_pos (by linarith) c
      have hℓpos : (0 : ℝ) < ℓ n := by
        rcases Nat.eq_zero_or_pos (ℓ n) with h0 | hpos
        · exfalso
          rw [h0] at h
          simp [log₂] at h
          nlinarith
        · exact_mod_cast hpos
      rw [hXsq]
      calc (2 : ℝ) ^ (aℓ * (n : ℝ) ^ c) ≤ (2 : ℝ) ^ (log₂ (ℓ n)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h
        _ = ℓ n := by unfold log₂; rw [Real.rpow_logb (by norm_num) (by norm_num) hℓpos]
    have hlogn : log₂ (n : ℝ) ≤ n := by
      have h1 : (n : ℝ) < (2 : ℝ) ^ (n : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast Nat.lt_two_pow_self
      have h2 : log₂ (n : ℝ) < log₂ ((2 : ℝ) ^ (n : ℝ)) := by
        unfold log₂
        exact Real.logb_lt_logb (by norm_num) (by linarith) h1
      unfold log₂ at h2 ⊢
      rw [Real.logb_rpow (by norm_num) (by norm_num)] at h2
      linarith
    have hCb : log₂ ((F n).code.card) ≤ bC * (n : ℝ) ^ 3 := by
      have h := hNC n hnC
      beta_reduce at h
      have hlog0 : 0 ≤ log₂ (n : ℝ) := Real.logb_nonneg (by norm_num) hnR
      calc log₂ ((F n).code.card) ≤ bC * ((n : ℝ) ^ 2 * log₂ n) := h
        _ ≤ bC * ((n : ℝ) ^ 2 * n) := by
            apply mul_le_mul_of_nonneg_left _ hbC.le
            exact mul_le_mul_of_nonneg_left hlogn (by positivity)
        _ = bC * (n : ℝ) ^ 3 := by ring
    have hX1 := hN1 n hn1
    exact space_ineq X S bC a n _ _ hnR hbC hapos hX1 hℓb hCb hS
  -- the address count
  have hMpos : (0 : ℝ) < Fintype.card (Address n (F n).Alphabet) := by
    have : 0 < Fintype.card (Address n (F n).Alphabet) := by
      haveI : Nonempty (Address n (F n).Alphabet) := ⟨(⟨0, by omega⟩, fun _ => 0)⟩
      exact Fintype.card_pos
    exact_mod_cast this
  have hM0 : 0 ≤ 1 + Real.log (Fintype.card (Address n (F n).Alphabet)) := by
    have : (1 : ℝ) ≤ Fintype.card (Address n (F n).Alphabet) := by
      have : 0 < Fintype.card (Address n (F n).Alphabet) := by exact_mod_cast hMpos
      exact_mod_cast this
    have := Real.log_nonneg this
    linarith
  have hMb : 1 + Real.log (Fintype.card (Address n (F n).Alphabet)) ≤ (2 : ℝ) ^ (a * n) := by
    have hcard : (Fintype.card (Address n (F n).Alphabet) : ℝ) =
        (n : ℝ) * (Fintype.card (F n).Alphabet : ℝ) := by
      simp [Address, Fintype.card_prod, Fintype.card_fin]
    have hSigpos : (0 : ℝ) < Fintype.card (F n).Alphabet := by
      have : 0 < Fintype.card (F n).Alphabet := by
        haveI : Nonempty (F n).Alphabet := ⟨fun _ => 0⟩
        exact Fintype.card_pos
      exact_mod_cast this
    rw [hcard, Real.log_mul (by linarith) hSigpos.ne']
    have hlogn : Real.log n ≤ n := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
      linarith
    have hlogSig : Real.log (Fintype.card (F n).Alphabet) ≤ bSig * ((n : ℝ) * n) := by
      have h := (hNSig n hnSig).2
      beta_reduce at h
      have hl2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hSig1 : (1 : ℝ) ≤ Fintype.card (F n).Alphabet := by
        have : 0 < Fintype.card (F n).Alphabet := by exact_mod_cast hSigpos
        exact_mod_cast this
      have hlogb : log₂ (Fintype.card (F n).Alphabet : ℝ) =
          Real.log (Fintype.card (F n).Alphabet) / Real.log 2 := rfl
      have hlog0 : 0 ≤ Real.log (Fintype.card (F n).Alphabet) := Real.log_nonneg hSig1
      have hlogn2 : log₂ (n : ℝ) ≤ n := by
        have h1 : (n : ℝ) < (2 : ℝ) ^ (n : ℝ) := by
          rw [Real.rpow_natCast]
          exact_mod_cast Nat.lt_two_pow_self
        have h2 : log₂ (n : ℝ) < log₂ ((2 : ℝ) ^ (n : ℝ)) := by
          unfold log₂
          exact Real.logb_lt_logb (by norm_num) (by linarith) h1
        unfold log₂ at h2 ⊢
        rw [Real.logb_rpow (by norm_num) (by norm_num)] at h2
        linarith
      have h3 : Real.log (Fintype.card (F n).Alphabet) ≤
          log₂ (Fintype.card (F n).Alphabet : ℝ) := by
        rw [hlogb, le_div_iff₀ hl2pos]
        nlinarith
      calc Real.log (Fintype.card (F n).Alphabet) ≤ log₂ (Fintype.card (F n).Alphabet : ℝ) := h3
        _ ≤ bSig * ((n : ℝ) * log₂ n) := h
        _ ≤ bSig * ((n : ℝ) * n) := by
            apply mul_le_mul_of_nonneg_left _ hbSig.le
            exact mul_le_mul_of_nonneg_left hlogn2 (by linarith)
    have h2 := hN2 n hn2
    rw [Real.rpow_one] at h2
    exact addr_ineq n _ _ bSig a _ hnR hbSig hlogn hlogSig h2
  have hnb : (n : ℝ) ≤ (2 : ℝ) ^ (a * n) := by
    have h3 := hN3 n hn3
    rw [Real.rpow_one] at h3
    have := (cube_ge (n : ℝ) hnR).1
    linarith
  -- each deterministic program
  have hdet : ∀ ω, (B ω).success (F n).code ≤ (2 : ℝ) ^ (-a * n) := by
    intro ω
    have h := det_bound (B ω) (F n).code ρ (1 / 2) η (ℓ n) (L n) hlist (by norm_num) (by norm_num)
      hη0 hη2 hκ1 hκn hspace hL0
    exact le_trans h (numeric a ρ ha16 hapos n han3 _ hκ1 hκu (L n) hL0 hLb _ hM0 hMb hnb)
  -- the mixture
  have hwsum : ∑ ω, weights p ω = 1 := by
    have h := p.tsum_coe
    rw [tsum_fintype] at h
    unfold weights
    rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top p a), h]
    rfl
  unfold BranchingProgram.randomizedSuccess
  calc ∑ ω, weights p ω * (B ω).success (F n).code
      ≤ ∑ ω, weights p ω * (2 : ℝ) ^ (-a * n) :=
        Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hdet ω) ENNReal.toReal_nonneg)
    _ = (2 : ℝ) ^ (-a * n) := by rw [← Finset.sum_mul, hwsum, one_mul]
