-- Prove2me | solution 1 for XORFullTilt.Hardness.Supplement.co_optimal_relations
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:23:11.226664+00:00
-- url     : https://prove2.me/submissions/78997a62-1bb9-4200-974b-29b0fe064ece

import Mathlib
import Definitions.hex_ab.hex_b7.Def_XORFullTilt_Hardness_Supplement_CommutingModel

open Matrix Kronecker

namespace COaux

open XORFullTilt.Hardness XORFullTilt.Hardness.Supplement

section basic

variable (S : COStrategy (Fin 4) (Fin 4) Bool Bool)

lemma cA_pos (x : Fin 4) (a : Bool) : (coAlice S x a).IsPositive := S.P_pos 0 _ _

lemma cB_pos (y : Fin 4) (b : Bool) : (coBob S y b).IsPositive := S.P_pos 1 _ _

lemma cA_sum (x : Fin 4) : coAlice S x false + coAlice S x true = 1 := by
  have h := S.P_sum 0 (Fintype.equivFin (Fin 4) x)
  have h2 : ∑ a : Bool, coAlice S x a = 1 := by
    unfold coAlice
    rw [Fintype.sum_equiv (Fintype.equivFin Bool) _ (fun a' => S.P 0 (Fintype.equivFin (Fin 4) x) a')
      (fun _ => rfl)]
    exact h
  simpa [Fintype.sum_bool, add_comm] using h2

lemma cB_sum (y : Fin 4) : coBob S y false + coBob S y true = 1 := by
  have h := S.P_sum 1 (Fintype.equivFin (Fin 4) y)
  have h2 : ∑ b : Bool, coBob S y b = 1 := by
    unfold coBob
    rw [Fintype.sum_equiv (Fintype.equivFin Bool) _ (fun b' => S.P 1 (Fintype.equivFin (Fin 4) y) b')
      (fun _ => rfl)]
    exact h
  simpa [Fintype.sum_bool, add_comm] using h2

lemma cAB_comm (x y : Fin 4) (a b : Bool) : Commute (coAlice S x a) (coBob S y b) :=
  S.comm_players 0 1 (by decide) _ _ _ _

/-- `⟨Ω, X Ω⟩` (real part). -/
noncomputable def cb (X : S.H →L[ℂ] S.H) : ℝ := (inner ℂ S.Ω (X S.Ω)).re

lemma cb_add (X Y : S.H →L[ℂ] S.H) : cb S (X + Y) = cb S X + cb S Y := by
  simp [cb, inner_add_right]

lemma cb_sub (X Y : S.H →L[ℂ] S.H) : cb S (X - Y) = cb S X - cb S Y := by
  simp [cb, inner_sub_right]

lemma cb_smul (c : ℝ) (X : S.H →L[ℂ] S.H) : cb S ((c : ℂ) • X) = c * cb S X := by
  simp [cb, inner_smul_right]

lemma cb_one : cb S 1 = 1 := by
  have h : (1 : S.H →L[ℂ] S.H) S.Ω = S.Ω := rfl
  simp only [cb, h, inner_self_eq_norm_sq_to_K]
  rw [S.Ω_norm]
  simp

lemma cb_zero : cb S 0 = 0 := by simp [cb]

lemma cb_sum {ι : Type} (s : Finset ι) (X : ι → S.H →L[ℂ] S.H) :
    cb S (∑ i ∈ s, X i) = ∑ i ∈ s, cb S (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cb_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, cb_add, Finset.sum_insert ha, ih]

lemma xor_co (P Q : Bool → S.H →L[ℂ] S.H) (hP : P false + P true = 1) (hQ : Q false + Q true = 1)
    (f : Bool) :
    ∑ a, ∑ b, (if decide ((a ^^ b) = f) = true then (1 : ℝ) else 0) * cb S (P a * Q b) =
      1 / 2 + (if f then -1 else 1) / 2 * cb S ((P false - P true) * (Q false - Q true)) := by
  have h1 : cb S ((P false + P true) * (Q false + Q true)) = 1 := by rw [hP, hQ, mul_one, cb_one]
  simp only [add_mul, mul_add, cb_add] at h1
  have h2 : cb S ((P false - P true) * (Q false - Q true)) =
      cb S (P false * Q false) - cb S (P false * Q true) -
        (cb S (P true * Q false) - cb S (P true * Q true)) := by
    simp only [sub_mul, mul_sub, cb_sub]; ring
  rw [h2]
  cases f <;> simp [Fintype.sum_bool] <;> linarith

lemma tilt_co (P Q : Bool → S.H →L[ℂ] S.H) (hP : P false + P true = 1) (hQ : Q false + Q true = 1)
    (f : Bool) :
    ∑ a, ∑ b, (if decide (b = f) = true then (1 : ℝ) else 0) * cb S (P a * Q b) =
      1 / 2 + (if f then -1 else 1) / 2 * cb S (1 * (Q false - Q true)) := by
  have hPQ : ∀ b, cb S (P false * Q b) + cb S (P true * Q b) = cb S (Q b) := by
    intro b; rw [← cb_add, ← add_mul, hP, one_mul]
  have h1 : cb S (Q false) + cb S (Q true) = 1 := by rw [← cb_add, hQ, cb_one]
  rw [one_mul, cb_sub]
  have e1 := hPQ false
  have e2 := hPQ true
  cases f <;> simp [Fintype.sum_bool] <;> linarith

/-- Alice's effective observables (`1` at the ignored question). -/
noncomputable def At (x : Fin 4) : S.H →L[ℂ] S.H := if x = 0 then 1 else coAliceObservable S x

/-- The sign pattern of the cube games. -/
def sgn (x y : Fin 4) : ℝ := if x = y then 1 else -1

lemma sgn_eq (x y : Fin 4) : (if decide (x ≠ y) then (-1 : ℝ) else 1) = sgn x y := by
  by_cases h : x = y <;> simp [sgn, h]

lemma co_value : coStrategyValue tiltedCube.game S = 1 / 2 + (1 / 32) *
    ∑ x, ∑ y, sgn x y * cb S (At S x * coBobObservable S y) := by
  have hμ : ∀ x y, tiltedCube.game.μ x y = 1 / 16 := fun _ _ => rfl
  have hD : ∀ x y a b, tiltedCube.game.D x y a b =
      decide ((if x = 0 then b else (a ^^ b)) = decide (x ≠ y)) := fun _ _ _ _ => rfl
  have hterm : ∀ x y, ∑ a, ∑ b, (1 / 16 : ℝ) *
      (if decide ((if x = 0 then b else (a ^^ b)) = decide (x ≠ y)) = true then (1 : ℝ) else 0) *
        (inner ℂ S.Ω (coAlice S x a (coBob S y b S.Ω))).re =
      (1 / 16) * (1 / 2 + sgn x y / 2 * cb S (At S x * coBobObservable S y)) := by
    intro x y
    have hc : ∀ a b, (inner ℂ S.Ω (coAlice S x a (coBob S y b S.Ω))).re =
        cb S (coAlice S x a * coBob S y b) := fun _ _ => rfl
    simp only [hc, mul_assoc, ← Finset.mul_sum]
    congr 1
    by_cases hx : x = 0
    · simp only [hx, if_true, At]
      rw [tilt_co S (coAlice S 0) (coBob S y) (cA_sum S 0) (cB_sum S y), sgn_eq]
      rfl
    · simp only [hx, if_false, At]
      rw [xor_co S (coAlice S x) (coBob S y) (cA_sum S x) (cB_sum S y), sgn_eq]
      rfl
  unfold coStrategyValue
  simp only [hμ, hD, hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_add]
  congr 1
  · norm_num
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring

lemma At_sa (x : Fin 4) : IsSelfAdjoint (At S x) := by
  unfold At; split_ifs
  · exact IsSelfAdjoint.one _
  · exact (cA_pos S x false).isSelfAdjoint.sub (cA_pos S x true).isSelfAdjoint

lemma Bo_sa (y : Fin 4) : IsSelfAdjoint (coBobObservable S y) :=
  (cB_pos S y false).isSelfAdjoint.sub (cB_pos S y true).isSelfAdjoint

lemma At_Bo_comm (x y : Fin 4) : Commute (At S x) (coBobObservable S y) := by
  unfold At coBobObservable; split_ifs
  · exact Commute.one_left _
  · unfold coAliceObservable
    exact ((cAB_comm S x y false false).sub_right (cAB_comm S x y false true)).sub_left
      ((cAB_comm S x y true false).sub_right (cAB_comm S x y true true))

lemma At_sq (hA : ∀ x, star (coAliceObservable S x) * coAliceObservable S x = 1) (x : Fin 4) :
    At S x * At S x = 1 := by
  unfold At; split_ifs with hx
  · exact one_mul 1
  · have h := hA x
    have hsa : star (coAliceObservable S x) = coAliceObservable S x := by
      have := At_sa S x; unfold At at this; rw [if_neg hx] at this; exact this.star_eq
    rwa [hsa] at h

lemma Bo_sq (hB : ∀ y, star (coBobObservable S y) * coBobObservable S y = 1) (y : Fin 4) :
    coBobObservable S y * coBobObservable S y = 1 := by
  have h := hB y
  rwa [(Bo_sa S y).star_eq] at h

/-- `T_y = Σ_x s_{xy} A_x`. -/
noncomputable def Tm (y : Fin 4) : S.H →L[ℂ] S.H := ∑ x, ((sgn x y : ℝ) : ℂ) • At S x

lemma Tm_sa (y : Fin 4) : IsSelfAdjoint (Tm S y) := by
  unfold Tm
  refine isSelfAdjoint_sum _ fun x _ => ?_
  have hr : IsSelfAdjoint ((sgn x y : ℝ) : ℂ) := by
    rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]
  exact IsSelfAdjoint.smul hr (At_sa S x)

lemma Tm_Bo_comm (y : Fin 4) : Commute (Tm S y) (coBobObservable S y) := by
  unfold Tm
  exact Commute.sum_left _ _ _ fun x _ => (At_Bo_comm S x y).smul_left _

lemma sgn_orth (x x' : Fin 4) :
    ∑ y, sgn x y * sgn x' y = if x = x' then 4 else 0 := by
  fin_cases x <;> fin_cases x' <;> simp [sgn, Fin.sum_univ_four] <;> norm_num

lemma sum_Tsq (hA : ∀ x, star (coAliceObservable S x) * coAliceObservable S x = 1) :
    ∑ y, Tm S y * Tm S y = ((16 : ℝ) : ℂ) • (1 : S.H →L[ℂ] S.H) := by
  have h1 : ∀ y, Tm S y * Tm S y = ∑ x, ∑ x', ((sgn x y * sgn x' y : ℝ) : ℂ) •
      (At S x * At S x') := by
    intro y
    rw [Tm, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [smul_mul_smul_comm, Complex.ofReal_mul]
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ x, ∑ y, ∑ x', ((sgn x y * sgn x' y : ℝ) : ℂ) • (At S x * At S x') =
      ((4 : ℝ) : ℂ) • (1 : S.H →L[ℂ] S.H) := by
    intro x
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Complex.ofReal_sum, sgn_orth]
    rw [Finset.sum_eq_single x]
    · simp [At_sq S hA x]
    · intro x' _ hx'; simp [Ne.symm hx']
    · simp
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul]
  norm_num

lemma inner_sa (T : S.H →L[ℂ] S.H) (hT : IsSelfAdjoint T) (u v : S.H) :
    inner ℂ (T u) v = inner ℂ u (T v) :=
  hT.isSymmetric u v

lemma norm_sq_apply (T : S.H →L[ℂ] S.H) (hT : IsSelfAdjoint T) :
    ‖T S.Ω‖ ^ 2 = cb S (T * T) := by
  rw [@norm_sq_eq_re_inner ℂ, cb, inner_sa S T hT]
  rfl

lemma cb_Tm_Bo (y : Fin 4) :
    cb S (Tm S y * coBobObservable S y) = ∑ x, sgn x y * cb S (At S x * coBobObservable S y) := by
  rw [Tm, Finset.sum_mul, cb_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_mul_assoc, cb_smul]

lemma sos (hA : ∀ x, star (coAliceObservable S x) * coAliceObservable S x = 1)
    (hB : ∀ y, star (coBobObservable S y) * coBobObservable S y = 1) :
    ∑ y, ‖((2 : ℝ) : ℂ) • (coBobObservable S y) S.Ω - (Tm S y) S.Ω‖ ^ 2 =
      96 - 128 * coStrategyValue tiltedCube.game S := by
  have hterm : ∀ y, ‖((2 : ℝ) : ℂ) • (coBobObservable S y) S.Ω - (Tm S y) S.Ω‖ ^ 2 =
      4 - 4 * cb S (Tm S y * coBobObservable S y) + cb S (Tm S y * Tm S y) := by
    intro y
    rw [@norm_sub_sq ℂ, norm_smul, mul_pow, norm_sq_apply S _ (Bo_sa S y), Bo_sq S hB, cb_one,
      norm_sq_apply S _ (Tm_sa S y), inner_smul_left]
    have hc : RCLike.re (inner ℂ ((coBobObservable S y) S.Ω) ((Tm S y) S.Ω)) =
        cb S (Tm S y * coBobObservable S y) := by
      rw [inner_sa S _ (Bo_sa S y), cb]
      have : (coBobObservable S y) ((Tm S y) S.Ω) = (Tm S y * coBobObservable S y) S.Ω := by
        rw [(Tm_Bo_comm S y).eq]; rfl
      rw [this]; rfl
    simp only [Complex.norm_real, Real.norm_eq_abs, Complex.conj_ofReal, RCLike.re_to_complex]
    rw [Complex.re_ofReal_mul]
    simp only [RCLike.re_to_complex] at hc
    rw [hc]
    norm_num
    ring
  have h16 : ∑ y, cb S (Tm S y * Tm S y) = 16 := by
    rw [← cb_sum, sum_Tsq S hA, cb_smul, cb_one]; norm_num
  have hcross : ∑ y, cb S (Tm S y * coBobObservable S y) =
      32 * (coStrategyValue tiltedCube.game S - 1 / 2) := by
    simp only [cb_Tm_Bo]
    rw [Finset.sum_comm, co_value]
    ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h16, hcross]
  simp
  ring

end basic

/-! ### Bounded values -/

lemma cA_norm (S : COStrategy (Fin 4) (Fin 4) Bool Bool) (x : Fin 4) (a : Bool) :
    ‖coAlice S x a‖ ≤ 1 := by
  have h0 : 0 ≤ coAlice S x a := (ContinuousLinearMap.nonneg_iff_isPositive _).2 (cA_pos S x a)
  have h1 : coAlice S x a ≤ 1 := by
    rw [ContinuousLinearMap.le_def]
    have hs := cA_sum S x
    cases a
    · rw [show (1 : S.H →L[ℂ] S.H) - coAlice S x false = coAlice S x true by rw [← hs]; abel]
      exact cA_pos S x true
    · rw [show (1 : S.H →L[ℂ] S.H) - coAlice S x true = coAlice S x false by rw [← hs]; abel]
      exact cA_pos S x false
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ h0).2 h1

lemma cB_norm (S : COStrategy (Fin 4) (Fin 4) Bool Bool) (y : Fin 4) (b : Bool) :
    ‖coBob S y b‖ ≤ 1 := by
  have h0 : 0 ≤ coBob S y b := (ContinuousLinearMap.nonneg_iff_isPositive _).2 (cB_pos S y b)
  have h1 : coBob S y b ≤ 1 := by
    rw [ContinuousLinearMap.le_def]
    have hs := cB_sum S y
    cases b
    · rw [show (1 : S.H →L[ℂ] S.H) - coBob S y false = coBob S y true by rw [← hs]; abel]
      exact cB_pos S y true
    · rw [show (1 : S.H →L[ℂ] S.H) - coBob S y true = coBob S y false by rw [← hs]; abel]
      exact cB_pos S y false
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ h0).2 h1

lemma value_le_four (S : COStrategy (Fin 4) (Fin 4) Bool Bool) :
    coStrategyValue tiltedCube.game S ≤ 4 := by
  have hμ : ∀ x y, tiltedCube.game.μ x y = 1 / 16 := fun _ _ => rfl
  have hterm : ∀ x y a b, tiltedCube.game.μ x y *
      (if tiltedCube.game.D x y a b then (1 : ℝ) else 0) *
        (inner ℂ S.Ω (coAlice S x a (coBob S y b S.Ω))).re ≤ 1 / 16 := by
    intro x y a b
    rw [hμ]
    have hb : (inner ℂ S.Ω (coAlice S x a (coBob S y b S.Ω))).re ≤ 1 := by
      calc (inner ℂ S.Ω (coAlice S x a (coBob S y b S.Ω))).re
          ≤ ‖inner ℂ S.Ω (coAlice S x a (coBob S y b S.Ω))‖ := Complex.re_le_norm _
        _ ≤ ‖S.Ω‖ * ‖coAlice S x a (coBob S y b S.Ω)‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (1 * (1 * 1)) := by
            rw [S.Ω_norm]
            gcongr
            calc ‖coAlice S x a (coBob S y b S.Ω)‖ ≤ ‖coAlice S x a‖ * ‖coBob S y b S.Ω‖ :=
                  (coAlice S x a).le_opNorm _
              _ ≤ 1 * (1 * 1) := by
                  gcongr
                  · exact cA_norm S x a
                  · calc ‖coBob S y b S.Ω‖ ≤ ‖coBob S y b‖ * ‖S.Ω‖ := (coBob S y b).le_opNorm _
                      _ ≤ 1 * 1 := by rw [S.Ω_norm]; gcongr; exact cB_norm S y b
        _ = 1 := by norm_num
    split_ifs
    · linarith
    · norm_num
  unfold coStrategyValue
  calc ∑ x, ∑ y, ∑ a, ∑ b, tiltedCube.game.μ x y * (if tiltedCube.game.D x y a b then 1 else 0) *
        (inner ℂ S.Ω (coAlice S x a (coBob S y b S.Ω))).re
      ≤ ∑ x : Fin 4, ∑ y : Fin 4, ∑ a : Bool, ∑ b : Bool, (1 / 16 : ℝ) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun a _ =>
          Finset.sum_le_sum fun b _ => hterm x y a b
    _ = 4 := by simp; norm_num

lemma bdd : BddAbove {v | ∃ S : COStrategy (Fin 4) (Fin 4) Bool Bool,
    v = coStrategyValue tiltedCube.game S} := by
  refine ⟨4, ?_⟩
  rintro v ⟨S, rfl⟩
  exact value_le_four S


/-! ### A deterministic strategy on the same space -/

/-- The answer index of player `i` on question index `n`. -/
noncomputable def gNat (gA gB : Fin 4 → Bool) (i : Fin 2) (n : ℕ) : ℕ :=
  if i = 0 then
    (if h : n < Fintype.card (Fin 4) then
      (Fintype.equivFin Bool (gA ((Fintype.equivFin (Fin 4)).symm ⟨n, h⟩))).val else 0)
  else
    (if h : n < Fintype.card (Fin 4) then
      (Fintype.equivFin Bool (gB ((Fintype.equivFin (Fin 4)).symm ⟨n, h⟩))).val else 0)

lemma gNat_lt (gA gB : Fin 4 → Bool) (i : Fin 2) (n : ℕ) : gNat gA gB i n < 2 := by
  unfold gNat
  have hb : ∀ b : Bool, (Fintype.equivFin Bool b).val < 2 := fun b =>
    (Fintype.equivFin Bool b).isLt.trans_le (by simp)
  split_ifs <;> first | exact hb _ | omega

lemma o_eq (i : Fin 2) : (![Fintype.card Bool, Fintype.card Bool] : Fin 2 → ℕ) i = 2 := by
  fin_cases i <;> rfl

/-- Replace all measurements of `S` by deterministic ones. -/
noncomputable def detCO (S : COStrategy (Fin 4) (Fin 4) Bool Bool) (gA gB : Fin 4 → Bool) :
    COStrategy (Fin 4) (Fin 4) Bool Bool where
  H := S.H
  Ω := S.Ω
  Ω_norm := S.Ω_norm
  P := fun i x a => if a.val = gNat gA gB i x.val then 1 else 0
  P_pos := by
    intro i x a
    split_ifs
    · exact ContinuousLinearMap.isPositive_one
    · exact ContinuousLinearMap.isPositive_zero
  P_sum := by
    intro i x
    have hlt : gNat gA gB i x.val < (![Fintype.card Bool, Fintype.card Bool] : Fin 2 → ℕ) i := by
      rw [o_eq]; exact gNat_lt gA gB i x.val
    rw [Finset.sum_eq_single ⟨gNat gA gB i x.val, hlt⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Fin.ext h)
    · intro h; exact absurd (Finset.mem_univ _) h
  comm_players := by
    intro i j _ x a y b
    split_ifs <;> simp
  classical := by
    intro i hi
    exact absurd (Finset.mem_univ i) hi

lemma gNat_A (gA gB : Fin 4 → Bool) (x : Fin 4) :
    gNat gA gB 0 (Fintype.equivFin (Fin 4) x).val = (Fintype.equivFin Bool (gA x)).val := by
  have hx : (⟨(Fintype.equivFin (Fin 4) x).val, (Fintype.equivFin (Fin 4) x).isLt⟩ :
      Fin (Fintype.card (Fin 4))) = Fintype.equivFin (Fin 4) x := Fin.eta _ _
  unfold gNat
  rw [if_pos rfl, dif_pos (Fintype.equivFin (Fin 4) x).isLt, hx, Equiv.symm_apply_apply]

lemma gNat_B (gA gB : Fin 4 → Bool) (y : Fin 4) :
    gNat gA gB 1 (Fintype.equivFin (Fin 4) y).val = (Fintype.equivFin Bool (gB y)).val := by
  have hy : (⟨(Fintype.equivFin (Fin 4) y).val, (Fintype.equivFin (Fin 4) y).isLt⟩ :
      Fin (Fintype.card (Fin 4))) = Fintype.equivFin (Fin 4) y := Fin.eta _ _
  unfold gNat
  rw [if_neg (by decide), dif_pos (Fintype.equivFin (Fin 4) y).isLt, hy, Equiv.symm_apply_apply]

lemma detCO_A (S : COStrategy (Fin 4) (Fin 4) Bool Bool) (gA gB : Fin 4 → Bool) (x : Fin 4)
    (a : Bool) : coAlice (detCO S gA gB) x a = if a = gA x then 1 else 0 := by
  show (if (Fintype.equivFin Bool a).val = gNat gA gB 0 (Fintype.equivFin (Fin 4) x).val
    then (1 : S.H →L[ℂ] S.H) else 0) = _
  rw [gNat_A]
  by_cases ha : a = gA x
  · rw [if_pos (by rw [ha]), if_pos ha]; rfl
  · have hne : ¬ ((Fintype.equivFin Bool a).val = (Fintype.equivFin Bool (gA x)).val) :=
      fun h => ha ((Fintype.equivFin Bool).injective (Fin.ext h))
    rw [if_neg hne, if_neg ha]; rfl

lemma detCO_B (S : COStrategy (Fin 4) (Fin 4) Bool Bool) (gA gB : Fin 4 → Bool) (y : Fin 4)
    (b : Bool) : coBob (detCO S gA gB) y b = if b = gB y then 1 else 0 := by
  show (if (Fintype.equivFin Bool b).val = gNat gA gB 1 (Fintype.equivFin (Fin 4) y).val
    then (1 : S.H →L[ℂ] S.H) else 0) = _
  rw [gNat_B]
  by_cases hb : b = gB y
  · rw [if_pos (by rw [hb]), if_pos hb]; rfl
  · have hne : ¬ ((Fintype.equivFin Bool b).val = (Fintype.equivFin Bool (gB y)).val) :=
      fun h => hb ((Fintype.equivFin Bool).injective (Fin.ext h))
    rw [if_neg hne, if_neg hb]; rfl

lemma ite_op (S : COStrategy (Fin 4) (Fin 4) Bool Bool) (c : Prop) [Decidable c] (v : S.H) :
    ((if c then 1 else 0 : S.H →L[ℂ] S.H) v) = if c then v else 0 := by
  split_ifs <;> rfl

lemma detCO_value_gen (S : COStrategy (Fin 4) (Fin 4) Bool Bool) (gA gB : Fin 4 → Bool) :
    coStrategyValue tiltedCube.game (detCO S gA gB) =
      ∑ x, ∑ y, tiltedCube.game.μ x y *
        (if tiltedCube.game.D x y (gA x) (gB y) then 1 else 0) := by
  have hΩ : (inner ℂ S.Ω S.Ω).re = 1 := by
    rw [inner_self_eq_norm_sq_to_K, S.Ω_norm]; simp
  unfold coStrategyValue
  simp only [detCO_A, detCO_B]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hterm : ∀ a b, (inner ℂ (detCO S gA gB).Ω
      ((if a = gA x then (1 : (detCO S gA gB).H →L[ℂ] (detCO S gA gB).H) else 0)
        ((if b = gB y then (1 : (detCO S gA gB).H →L[ℂ] (detCO S gA gB).H) else 0)
          (detCO S gA gB).Ω))).re =
      if a = gA x ∧ b = gB y then 1 else 0 := by
    intro a b
    change (inner ℂ S.Ω ((if a = gA x then (1 : S.H →L[ℂ] S.H) else 0)
        ((if b = gB y then (1 : S.H →L[ℂ] S.H) else 0) S.Ω))).re = _
    rw [ite_op, ite_op]
    by_cases ha : a = gA x <;> by_cases hb : b = gB y <;> simp [ha, hb, S.Ω_norm]
  simp only [hterm]
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  cases gA x <;> cases gB y <;> simp

def gDet : Fin 4 → Bool := fun x => decide (2 ≤ x.val)

lemma detCO_value (S : COStrategy (Fin 4) (Fin 4) Bool Bool) :
    coStrategyValue tiltedCube.game (detCO S gDet gDet) = 3 / 4 := by
  rw [detCO_value_gen]
  have hμ : ∀ x y, tiltedCube.game.μ x y = 1 / 16 := fun _ _ => rfl
  have hD : ∀ x y a b, tiltedCube.game.D x y a b =
      decide ((if x = 0 then b else (a ^^ b)) = decide (x ≠ y)) := fun _ _ _ _ => rfl
  simp only [hμ, hD, Fin.sum_univ_four, gDet]
  norm_num [Fin.ext_iff]


lemma pair_alg {R : Type*} [Ring R] (a b c : R) (ha : a * a = 1) (hb : b * b = 1)
    (hc : c * c = 1) :
    (1 - a - b - c) * (1 - a - b - c) + (-1 + a - b - c) * (-1 + a - b - c) =
      (1 + 1 + 1 + 1) + (1 + 1 + 1 + 1) - (a + a) - (a + a) + (b * c + c * b) +
        (b * c + c * b) := by
  have key : (1 - a - b - c) * (1 - a - b - c) + (-1 + a - b - c) * (-1 + a - b - c) =
      (1 + a * a + b * b + c * c) + (1 + a * a + b * b + c * c) - (a + a) - (a + a) +
        (b * c + c * b) + (b * c + c * b) := by noncomm_ring
  rw [key, ha, hb, hc]

section main

variable (S : COStrategy (Fin 4) (Fin 4) Bool Bool)

lemma Tm0 : Tm S 0 = 1 - coAliceObservable S 1 - coAliceObservable S 2 -
    coAliceObservable S 3 := by
  simp [Tm, Fin.sum_univ_four, sgn, At]
  abel

lemma Tm1 : Tm S 1 = -1 + coAliceObservable S 1 - coAliceObservable S 2 -
    coAliceObservable S 3 := by
  simp [Tm, Fin.sum_univ_four, sgn, At]
  abel

lemma Tm2 : Tm S 2 = -1 - coAliceObservable S 1 + coAliceObservable S 2 -
    coAliceObservable S 3 := by
  simp [Tm, Fin.sum_univ_four, sgn, At]
  abel

lemma Tm3 : Tm S 3 = -1 - coAliceObservable S 1 - coAliceObservable S 2 +
    coAliceObservable S 3 := by
  simp [Tm, Fin.sum_univ_four, sgn, At]
  abel

lemma value_eq (hoptimal : coStrategyValue tiltedCube.game S = coValue tiltedCube.game)
    (hA : ∀ x, star (coAliceObservable S x) * coAliceObservable S x = 1)
    (hB : ∀ y, star (coBobObservable S y) * coBobObservable S y = 1) :
    coStrategyValue tiltedCube.game S = 3 / 4 := by
  have hge : 3 / 4 ≤ coStrategyValue tiltedCube.game S := by
    rw [hoptimal, ← detCO_value S]
    exact le_csSup bdd ⟨_, rfl⟩
  have hsos := sos S hA hB
  have hnn : 0 ≤ ∑ y, ‖((2 : ℝ) : ℂ) • (coBobObservable S y) S.Ω - (Tm S y) S.Ω‖ ^ 2 :=
    Finset.sum_nonneg fun y _ => sq_nonneg _
  linarith

lemma tau_eq (hoptimal : coStrategyValue tiltedCube.game S = coValue tiltedCube.game)
    (hA : ∀ x, star (coAliceObservable S x) * coAliceObservable S x = 1)
    (hB : ∀ y, star (coBobObservable S y) * coBobObservable S y = 1) (y : Fin 4) :
    (Tm S y) S.Ω = ((2 : ℝ) : ℂ) • (coBobObservable S y) S.Ω := by
  have hsos := sos S hA hB
  rw [value_eq S hoptimal hA hB] at hsos
  have h0 : ∑ y, ‖((2 : ℝ) : ℂ) • (coBobObservable S y) S.Ω - (Tm S y) S.Ω‖ ^ 2 = 0 := by
    rw [hsos]; norm_num
  have hy := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg _).1 h0 y (Finset.mem_univ y)
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hy
  rw [norm_eq_zero, sub_eq_zero] at this
  exact this.symm

lemma Tsq (hoptimal : coStrategyValue tiltedCube.game S = coValue tiltedCube.game)
    (hA : ∀ x, star (coAliceObservable S x) * coAliceObservable S x = 1)
    (hB : ∀ y, star (coBobObservable S y) * coBobObservable S y = 1) (y : Fin 4) :
    (Tm S y * Tm S y) S.Ω = ((4 : ℝ) : ℂ) • S.Ω := by
  have ht := tau_eq S hoptimal hA hB y
  have hc : (Tm S y) ((coBobObservable S y) S.Ω) = (coBobObservable S y) ((Tm S y) S.Ω) := by
    change (Tm S y * coBobObservable S y) S.Ω = (coBobObservable S y * Tm S y) S.Ω
    rw [(Tm_Bo_comm S y).eq]
  have hBB : (coBobObservable S y) ((coBobObservable S y) S.Ω) = S.Ω := by
    change (coBobObservable S y * coBobObservable S y) S.Ω = S.Ω
    rw [Bo_sq S hB]; rfl
  rw [ContinuousLinearMap.mul_apply, ht, map_smul, hc, ht, map_smul, hBB, smul_smul]
  norm_num

lemma par (u w z : S.H) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1)
    (h : u + w = ((2 : ℝ) : ℂ) • z) : u = z ∧ w = z := by
  have h1 : ‖u + w‖ = 2 := by rw [h, norm_smul, hz]; simp
  have hpar := parallelogram_law_with_norm ℂ u w
  rw [h1, hu, hw] at hpar
  have h2 : ‖u - w‖ = 0 := by nlinarith [norm_nonneg (u - w)]
  rw [norm_eq_zero, sub_eq_zero] at h2
  subst h2
  have h3 : ((2 : ℝ) : ℂ) • u = ((2 : ℝ) : ℂ) • z := by
    rw [← h, show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, two_smul]
  have h4 : u = z := by
    have := congrArg (fun v => ((1 / 2 : ℝ) : ℂ) • v) h3
    simp only [smul_smul, ← Complex.ofReal_mul] at this
    norm_num at this
    exact this
  exact ⟨h4, h4⟩

lemma pair_vec (a b c : S.H →L[ℂ] S.H) (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (h0 : ((1 - a - b - c) * (1 - a - b - c)) S.Ω = ((4 : ℝ) : ℂ) • S.Ω)
    (h1 : ((-1 + a - b - c) * (-1 + a - b - c)) S.Ω = ((4 : ℝ) : ℂ) • S.Ω) :
    b (c S.Ω) + c (b S.Ω) = ((2 : ℝ) : ℂ) • a S.Ω := by
  have h8 : ((1 - a - b - c) * (1 - a - b - c) + (-1 + a - b - c) * (-1 + a - b - c)) S.Ω =
      ((4 : ℝ) : ℂ) • S.Ω + ((4 : ℝ) : ℂ) • S.Ω := by
    rw [ContinuousLinearMap.add_apply, h0, h1]
  rw [pair_alg a b c ha hb hc] at h8
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply] at h8
  have hone : (1 : S.H →L[ℂ] S.H) S.Ω = S.Ω := rfl
  rw [hone] at h8
  linear_combination (norm := module) (1 / 2 : ℂ) • h8

lemma norm_inv (a : S.H →L[ℂ] S.H) (ha : IsSelfAdjoint a) (ha2 : a * a = 1) (v : S.H) :
    ‖a v‖ = ‖v‖ := by
  have h : ‖a v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, inner_sa S a ha]
    have : a (a v) = v := by
      change (a * a) v = v
      rw [ha2]; rfl
    rw [this]
  have := abs_eq_abs.mpr (Or.inl rfl : ‖a v‖ = ‖a v‖ ∨ _)
  nlinarith [norm_nonneg (a v), norm_nonneg v, sq_nonneg (‖a v‖ - ‖v‖), sq_nonneg (‖a v‖ + ‖v‖)]

end main

end COaux

open XORFullTilt.Hardness XORFullTilt.Hardness.Supplement

open COaux in
/-- Lemma 6.3, with state-vector identities rather than global identities. -/
theorem solution (S : COStrategy (Fin 4) (Fin 4) Bool Bool)
    (hoptimal : coStrategyValue tiltedCube.game S = coValue tiltedCube.game)
    (hA : ∀ x, star (coAliceObservable S x) * coAliceObservable S x = 1)
    (hB : ∀ y, star (coBobObservable S y) * coBobObservable S y = 1) :
    (∀ i j : Fin 3,
      (coAliceObservable S i.succ * coAliceObservable S j.succ -
        coAliceObservable S j.succ * coAliceObservable S i.succ) S.Ω = 0) ∧
    (coAliceObservable S 1 * coAliceObservable S 2 *
      coAliceObservable S 3) S.Ω = S.Ω := by
  have hsa : ∀ x, IsSelfAdjoint (coAliceObservable S x) := fun x =>
    (cA_pos S x false).isSelfAdjoint.sub (cA_pos S x true).isSelfAdjoint
  have hsq : ∀ x, coAliceObservable S x * coAliceObservable S x = 1 := by
    intro x
    have h := hA x
    rwa [(hsa x).star_eq] at h
  have hT := Tsq S hoptimal hA hB
  set A1 := coAliceObservable S 1 with hdef1
  set A2 := coAliceObservable S 2 with hdef2
  set A3 := coAliceObservable S 3 with hdef3
  have p23 : A2 (A3 S.Ω) + A3 (A2 S.Ω) = ((2 : ℝ) : ℂ) • A1 S.Ω :=
    pair_vec S A1 A2 A3 (hsq 1) (hsq 2) (hsq 3) (by rw [← Tm0]; exact hT 0)
      (by rw [← Tm1]; exact hT 1)
  have p13 : A1 (A3 S.Ω) + A3 (A1 S.Ω) = ((2 : ℝ) : ℂ) • A2 S.Ω :=
    pair_vec S A2 A1 A3 (hsq 2) (hsq 1) (hsq 3)
      (by rw [show 1 - A2 - A1 - A3 = Tm S 0 by rw [Tm0]; abel]; exact hT 0)
      (by rw [show -1 + A2 - A1 - A3 = Tm S 2 by rw [Tm2]; abel]; exact hT 2)
  have p12 : A1 (A2 S.Ω) + A2 (A1 S.Ω) = ((2 : ℝ) : ℂ) • A3 S.Ω :=
    pair_vec S A3 A1 A2 (hsq 3) (hsq 1) (hsq 2)
      (by rw [show 1 - A3 - A1 - A2 = Tm S 0 by rw [Tm0]; abel]; exact hT 0)
      (by rw [show -1 + A3 - A1 - A2 = Tm S 3 by rw [Tm3]; abel]; exact hT 3)
  have hn : ∀ x y : Fin 4, ‖coAliceObservable S x (coAliceObservable S y S.Ω)‖ = 1 := by
    intro x y
    rw [norm_inv S _ (hsa x) (hsq x), norm_inv S _ (hsa y) (hsq y), S.Ω_norm]
  have hn1 : ∀ x : Fin 4, ‖coAliceObservable S x S.Ω‖ = 1 := by
    intro x
    rw [norm_inv S _ (hsa x) (hsq x), S.Ω_norm]
  obtain ⟨e23, e32⟩ := par S _ _ _ (hn 2 3) (hn 3 2) (hn1 1) p23
  obtain ⟨e13, e31⟩ := par S _ _ _ (hn 1 3) (hn 3 1) (hn1 2) p13
  obtain ⟨e12, e21⟩ := par S _ _ _ (hn 1 2) (hn 2 1) (hn1 3) p12
  refine ⟨?_, ?_⟩
  · have key : ∀ x y : Fin 4, (x = 1 ∨ x = 2 ∨ x = 3) → (y = 1 ∨ y = 2 ∨ y = 3) →
        coAliceObservable S x (coAliceObservable S y S.Ω) =
          coAliceObservable S y (coAliceObservable S x S.Ω) := by
      rintro x y (rfl | rfl | rfl) (rfl | rfl | rfl) <;>
        simp only [← hdef1, ← hdef2, ← hdef3] <;>
        first
        | rfl
        | (rw [e12, e21])
        | (rw [e21, e12])
        | (rw [e13, e31])
        | (rw [e31, e13])
        | (rw [e23, e32])
        | (rw [e32, e23])
    intro i j
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
      key i.succ j.succ (by fin_cases i <;> decide) (by fin_cases j <;> decide), sub_self]
  · rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, e23]
    change (A1 * A1) S.Ω = S.Ω
    rw [hsq 1]; rfl
