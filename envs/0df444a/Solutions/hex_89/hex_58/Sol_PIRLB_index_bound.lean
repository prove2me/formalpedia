-- Prove2me | solution 1 for PIRLB.index_bound
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-30T20:03:04.714824+00:00
-- url     : https://prove2.me/submissions/6e3d7d92-fdc1-4c56-b64b-e405d2af4df7

import Definitions.hex_f3.hex_64.Def_PIRLB
open Filter Topology

namespace PIRLB

/-- Moment generating function of the signed agreement with a fixed string. -/
lemma mgf_agree (n : ℕ) (g : Fin n → Bool) (l : ℝ) :
    ∑ D : DB n, Real.exp (l * ∑ i, (if g i = D i then (1/2 : ℝ) else -1/2)) =
      (Real.exp (l/2) + Real.exp (-(l/2))) ^ n := by
  set F : Fin n → Bool → ℝ := fun i b => Real.exp (l * if g i = b then (1/2 : ℝ) else -1/2)
    with hF
  have h : ∀ D : DB n, Real.exp (l * ∑ i, (if g i = D i then (1/2 : ℝ) else -1/2)) =
      ∏ i, F i (D i) := by
    intro D
    rw [Finset.mul_sum, Real.exp_sum]
  rw [Finset.sum_congr rfl (fun D _ => h D)]
  rw [show (∑ D : DB n, ∏ i, F i (D i)) = ∏ i, ∑ b, F i b from (Fintype.prod_sum F).symm]
  have h2 : ∀ i : Fin n, ∑ b : Bool, Real.exp (l * if g i = b then (1/2 : ℝ) else -1/2) =
      Real.exp (l/2) + Real.exp (-(l/2)) := by
    intro i
    rw [Fintype.sum_bool]
    cases g i <;> simp <;> ring_nf
  rw [show (∏ i, ∑ b, F i b) = ∏ _i : Fin n, (Real.exp (l/2) + Real.exp (-(l/2))) from
    Finset.prod_congr rfl (fun i _ => h2 i)]
  simp

/-- The guessing lemma behind the Index bound: for any `2 ^ t` candidate strings and any
selection rule `f`, the total agreement is at most `2^n (n/2 + 2 t log 2 + n/16)`. -/
lemma agree_sum_le (n t : ℕ) (g : Fin (2 ^ t) → Fin n → Bool) (f : DB n → Fin (2 ^ t)) :
    ∑ D : DB n, ∑ i, (if g (f D) i = D i then (1 : ℝ) else 0) ≤
      2 ^ n * (n / 2 + 2 * t * Real.log 2 + n / 16) := by
  set X : Fin (2 ^ t) → DB n → ℝ := fun c D => ∑ i, (if g c i = D i then (1/2 : ℝ) else -1/2)
    with hX
  have hagree : ∀ D : DB n, ∑ i, (if g (f D) i = D i then (1 : ℝ) else 0) = X (f D) D + n / 2 := by
    intro D
    simp only [hX]
    have : ∀ i, (if g (f D) i = D i then (1 : ℝ) else 0) =
        (if g (f D) i = D i then (1/2 : ℝ) else -1/2) + 1/2 := by
      intro i; split_ifs <;> norm_num
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib]
    simp
    ring
  simp_rw [hagree]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (DB n) : ℝ) = 2 ^ n := by
    simp [DB]
  rw [hcard]
  -- main estimate: ∑_D X (f D) D ≤ 2^n (2 t log 2 + n/16)
  suffices hmain : ∑ D, X (f D) D ≤ 2 ^ n * (2 * t * Real.log 2 + n / 16) by
    nlinarith
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  set w : ℝ := 1 / 2 ^ n with hw
  have hw0 : 0 ≤ w := by positivity
  have hw1 : ∑ _D : DB n, w = 1 := by
    simp [Finset.sum_const, Finset.card_univ, hw]
  -- Jensen
  have hJ := (convexOn_exp).map_sum_le (t := Finset.univ) (w := fun _ : DB n => w)
    (p := fun D => (1/2 : ℝ) * X (f D) D) (fun _ _ => hw0) hw1 (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hJ
  -- bound the right-hand side
  have hsum : ∑ D : DB n, Real.exp ((1/2 : ℝ) * X (f D) D) ≤
      2 ^ t * (Real.exp (1/4) + Real.exp (-(1/4))) ^ n := by
    calc ∑ D : DB n, Real.exp ((1/2 : ℝ) * X (f D) D)
        ≤ ∑ D : DB n, ∑ c, Real.exp ((1/2 : ℝ) * X c D) := by
          apply Finset.sum_le_sum
          intro D _
          exact Finset.single_le_sum (f := fun c => Real.exp ((1/2 : ℝ) * X c D))
            (fun c _ => (Real.exp_pos _).le) (Finset.mem_univ (f D))
      _ = ∑ c, ∑ D : DB n, Real.exp ((1/2 : ℝ) * X c D) := Finset.sum_comm
      _ = ∑ _c : Fin (2 ^ t), (Real.exp (1/4) + Real.exp (-(1/4))) ^ n := by
          apply Finset.sum_congr rfl
          intro c _
          have := mgf_agree n (g c) (1/2)
          rw [show (1/4 : ℝ) = 1/2/2 by norm_num]
          exact this
      _ = 2 ^ t * (Real.exp (1/4) + Real.exp (-(1/4))) ^ n := by simp
  have hcosh : Real.exp (1/4) + Real.exp (-(1/4)) ≤ 2 * Real.exp (1/32) := by
    have := Real.cosh_le_exp_half_sq (1/4)
    rw [Real.cosh_eq] at this
    norm_num at this ⊢
    linarith
  have hpow : (Real.exp (1/4) + Real.exp (-(1/4))) ^ n ≤ 2 ^ n * Real.exp (n / 32) := by
    calc (Real.exp (1/4) + Real.exp (-(1/4))) ^ n ≤ (2 * Real.exp (1/32)) ^ n :=
          pow_le_pow_left₀ (by positivity) hcosh n
      _ = 2 ^ n * Real.exp (n / 32) := by
          rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have h2t : (2 : ℝ) ^ t = Real.exp (t * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf
  have hR : ∑ D : DB n, w * Real.exp ((1/2 : ℝ) * X (f D) D) ≤
      Real.exp (t * Real.log 2 + n / 32) := by
    rw [← Finset.mul_sum]
    calc w * ∑ D : DB n, Real.exp ((1/2 : ℝ) * X (f D) D)
        ≤ w * (2 ^ t * (2 ^ n * Real.exp (n / 32))) := by
          apply mul_le_mul_of_nonneg_left _ hw0
          refine le_trans hsum ?_
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = Real.exp (t * Real.log 2 + n / 32) := by
          rw [hw, h2t, Real.exp_add]; field_simp
  have hL := le_trans hJ hR
  rw [Real.exp_le_exp] at hL
  rw [← Finset.mul_sum, ← Finset.mul_sum, hw] at hL
  have : (1 / 2 ^ n) * ((1/2 : ℝ) * ∑ D, X (f D) D) ≤ t * Real.log 2 + n / 32 := hL
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos] at this
  nlinarith

end PIRLB

open PIRLB

theorem solution (n t : ℕ) (ht : 100 * t < n) (T : DualPIR n 1 t 0) :
    T.success < 0.6 := by
  classical
  have hn : 0 < n := by omega
  have hsub : ∀ a b : Fin (2 ^ 0), a = b := by
    intro a b; ext; have ha : (a : ℕ) < 1 := by simp
    have hb : (b : ℕ) < 1 := by simp
    omega
  set h0 : Fin (2 ^ 0) := ⟨0, by norm_num⟩
  -- per-ρ guessing strings
  set g : T.R → Fin (2 ^ t) → Fin n → Bool := fun ρ c i => T.recon ρ (fun _ => i) c h0 0
  have hiff : ∀ (x : T.R × DB n × Batch n 1),
      (let a := T.advice x.1 x.2.1; T.recon x.1 x.2.2 a (T.hint x.1 x.2.1 x.2.2 a) = PIRLB.read x.2.1 x.2.2) ↔
      g x.1 (T.advice x.1 x.2.1) (x.2.2 0) = x.2.1 (x.2.2 0) := by
    rintro ⟨ρ, D, Q⟩
    have hQ : Q = fun _ => Q 0 := by funext j; rw [Subsingleton.elim j 0]
    simp only [g]
    rw [hsub (T.hint ρ D Q _) h0]
    constructor
    · intro h
      have := congrFun h 0
      simp only [PIRLB.read] at this
      rw [← hQ]; exact this
    · intro h
      funext j
      rw [Subsingleton.elim j 0]
      simp only [PIRLB.read]
      rw [← hQ] at h; exact h
  have hcount : ((Finset.univ.filter fun x : T.R × DB n × Batch n 1 =>
        let a := T.advice x.1 x.2.1
        T.recon x.1 x.2.2 a (T.hint x.1 x.2.1 x.2.2 a) = PIRLB.read x.2.1 x.2.2).card : ℝ) ≤
      Fintype.card T.R * (2 ^ n * (n / 2 + 2 * t * Real.log 2 + n / 16)) := by
    rw [Finset.card_filter]
    push_cast
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ (le_of_eq (by simp :
      ∑ _ρ : T.R, (2 ^ n * (n / 2 + 2 * t * Real.log 2 + n / 16) : ℝ) =
        (Fintype.card T.R : ℝ) * (2 ^ n * (n / 2 + 2 * t * Real.log 2 + n / 16))))
    apply Finset.sum_le_sum
    intro ρ _
    rw [Fintype.sum_prod_type]
    refine le_trans (le_of_eq ?_) (agree_sum_le n t (g ρ) (T.advice ρ))
    apply Finset.sum_congr rfl
    intro D _
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ ?_
    intro Q
    have := hiff (ρ, D, Q)
    simp only at this
    have e0 : (Equiv.funUnique (Fin 1) (Fin n)) Q = Q 0 := rfl
    rw [e0]
    by_cases hc : g ρ (T.advice ρ D) (Q 0) = D (Q 0)
    · rw [if_pos (this.2 hc), if_pos hc]
    · rw [if_neg (fun h => hc (this.1 h)), if_neg hc]
  have hR : (0 : ℝ) < Fintype.card T.R := by exact_mod_cast Fintype.card_pos
  have hcardΩ : (Fintype.card (T.R × DB n × Batch n 1) : ℝ) =
      Fintype.card T.R * (2 ^ n * n) := by
    simp [Fintype.card_prod, DB, Batch]
  rw [DualPIR.success, prob, hcardΩ, div_lt_iff₀ (by positivity)]
  calc _ ≤ (Fintype.card T.R : ℝ) * (2 ^ n * (n / 2 + 2 * t * Real.log 2 + n / 16)) := by
        convert hcount using 3
        ext x
        simp
    _ < _ := ?_
  rw [show (0.6 : ℝ) * (Fintype.card T.R * (2 ^ n * n)) =
    Fintype.card T.R * (2 ^ n * (0.6 * n)) by ring]
  apply mul_lt_mul_of_pos_left _ hR
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have hlog := Real.log_two_lt_d9
  have ht' : (100 * t : ℝ) < n := by exact_mod_cast ht
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : 2 * (t : ℝ) * Real.log 2 ≤ 2 * t * 0.6931471808 :=
    mul_le_mul_of_nonneg_left hlog.le (by positivity)
  nlinarith
