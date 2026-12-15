-- Prove2me | solution 1 for DecodablePOMDP.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:47:31.277156+00:00
-- url     : https://prove2.me/submissions/2efacf5a-adee-4171-a565-e0ecb7795808

import Mathlib
import Definitions.hex_90.hex_81.Def_DecodablePOMDP_Killed

open CalibratedCE.Forecast DecodablePOMDP

namespace DP8

variable {S A O : Type} [Fintype S] [Fintype A] [Fintype O]

lemma joint_sub (Q : POMDP S A O) (h : ℕ) (β β' : S → ℝ) (π : PolicyFn A O) :
    ∀ t (hist : Hist A O t) s, jointFrom Q h (fun x => β x - β' x) π t hist s =
      jointFrom Q h β π t hist s - jointFrom Q h β' π t hist s
  | 0, _, _ => rfl
  | t+1, hist, s => by
    simp only [jointFrom, joint_sub Q h β β' π t, sub_mul, Finset.sum_sub_distrib]

lemma joint_abs (Q : POMDP S A O) (hQ : Q.IsValid) (h : ℕ) (hh : 1 ≤ h) (γ : S → ℝ)
    (π : PolicyFn A O) (hπ : IsRandPolicy π) :
    ∀ t, h + t ≤ Q.H → ∀ (hist : Hist A O t) s,
      |jointFrom Q h γ π t hist s| ≤ jointFrom Q h (fun x => |γ x|) π t hist s
  | 0, _, _, _ => le_refl _
  | t+1, ht, hist, s => by
    simp only [jointFrom]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    have := joint_abs Q hQ h hh γ π hπ t (by omega) (Fin.tail hist) x
    have hπ0 := (hπ t (Fin.tail hist)).1 (hist 0).1
    have hT0 := (hQ.2.2.1 (h+t) (by omega) (by omega) x (hist 0).1).1 s
    have hK0 := (hQ.2.2.2.1 (h+t+1) (by omega) (by omega) s).1 (hist 0).2
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hπ0, abs_of_nonneg hT0, abs_of_nonneg hK0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right this hπ0) hT0) hK0

lemma mass_succ (Q : POMDP S A O) (hQ : Q.IsValid) (h : ℕ) (hh : 1 ≤ h) (γ : S → ℝ)
    (π : PolicyFn A O) (hπ : IsRandPolicy π) (t : ℕ) (ht : h + t + 1 ≤ Q.H) :
    ∑ hist : Hist A O (t+1), ∑ s, jointFrom Q h γ π (t+1) hist s =
      ∑ hist : Hist A O t, ∑ s, jointFrom Q h γ π t hist s := by
  rw [← (Fin.consEquiv (fun _ : Fin (t+1) => A × O)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  have e : ∀ (p : A × O) (tl : Hist A O t),
      Fin.tail ((Fin.consEquiv fun _ : Fin (t+1) => A × O) (p, tl)) = tl := fun _ _ => rfl
  have e0 : ∀ (p : A × O) (tl : Hist A O t),
      ((Fin.consEquiv fun _ : Fin (t+1) => A × O) (p, tl)) 0 = p := fun _ _ => rfl
  simp only [jointFrom, e, e0]
  have hT := fun x a => (hQ.2.2.1 (h+t) (by omega) (by omega) x a).2
  have hK := fun s => (hQ.2.2.2.1 (h+t+1) (by omega) (by omega) s).2
  have hP := fun tl => (hπ t tl).2
  -- order (a, y, tl, s', s)
  conv_lhs => enter [2, a, 2, y, 2, tl]; rw [Finset.sum_comm]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  conv_lhs => enter [2, a, 2, tl]; rw [Finset.sum_comm]
  conv_lhs => enter [2, a, 2, tl, 2, s]; rw [Finset.sum_comm]
  -- order (a, tl, s, s', y)
  simp only [← Finset.mul_sum, hK, mul_one, hT]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun tl _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hP, mul_one]

lemma mass_eq (Q : POMDP S A O) (hQ : Q.IsValid) (h : ℕ) (hh : 1 ≤ h) (γ : S → ℝ)
    (π : PolicyFn A O) (hπ : IsRandPolicy π) :
    ∀ t, h + t ≤ Q.H → ∑ hist : Hist A O t, ∑ s, jointFrom Q h γ π t hist s = ∑ s, γ s
  | 0, _ => by simp [jointFrom]
  | t+1, ht => by
    rw [mass_succ Q hQ h hh γ π hπ t (by omega), mass_eq Q hQ h hh γ π hπ t (by omega)]

lemma value_abs (Q : POMDP S A O) (hQ : Q.IsValid) (h : ℕ) (hh : 1 ≤ h) (γ : S → ℝ)
    (π : PolicyFn A O) (hπ : IsRandPolicy π) :
    |valueFrom Q h γ π| ≤ (Q.H : ℝ) * ∑ s, |γ s| := by
  unfold valueFrom
  have hstep : ∀ t ∈ Finset.range (Q.H - h),
      |∑ hist : Hist A O (t + 1), ∑ s, jointFrom Q h γ π (t + 1) hist s *
        Q.r (h + t + 1) (hist 0).2| ≤ ∑ s, |γ s| := by
    intro t ht
    rw [Finset.mem_range] at ht
    rw [← mass_eq Q hQ h hh (fun x => |γ x|) π hπ (t+1) (by omega)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun hist _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    have hr := hQ.2.2.2.2 (h+t+1) (by omega) (by omega) (hist 0).2
    have hj := joint_abs Q hQ h hh γ π hπ (t+1) (by omega) hist s
    rw [abs_mul, abs_of_nonneg hr.1]
    calc |jointFrom Q h γ π (t + 1) hist s| * Q.r (h + t + 1) (hist 0).2
        ≤ |jointFrom Q h γ π (t + 1) hist s| * 1 :=
          mul_le_mul_of_nonneg_left hr.2 (abs_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact hj
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hstep).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h0 : 0 ≤ ∑ s, |γ s| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) h0

lemma value_sub (Q : POMDP S A O) (h : ℕ) (β β' : S → ℝ) (π : PolicyFn A O) :
    valueFrom Q h β π - valueFrom Q h β' π = valueFrom Q h (fun x => β x - β' x) π := by
  simp only [valueFrom, joint_sub, sub_mul, Finset.sum_sub_distrib]

theorem lipschitz (Q : POMDP S A O) (hQ : Q.IsValid) (h : ℕ) (hh : 1 ≤ h) (β β' : S → ℝ) :
    (∀ π : PolicyFn A O, IsRandPolicy π →
      |valueFrom Q h β π - valueFrom Q h β' π| ≤ (Q.H : ℝ) * ∑ ξ, |β ξ - β' ξ|) ∧
    |optValueFrom Q h β - optValueFrom Q h β'| ≤ (Q.H : ℝ) * ∑ ξ, |β ξ - β' ξ| := by
  have h1 : ∀ π : PolicyFn A O, IsRandPolicy π →
      |valueFrom Q h β π - valueFrom Q h β' π| ≤ (Q.H : ℝ) * ∑ ξ, |β ξ - β' ξ| := by
    intro π hπ
    rw [value_sub]
    exact value_abs Q hQ h hh _ π hπ
  refine ⟨h1, ?_⟩
  have h0 : 0 ≤ (Q.H : ℝ) * ∑ ξ, |β ξ - β' ξ| :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  unfold optValueFrom
  rcases isEmpty_or_nonempty {π : PolicyFn A O // IsRandPolicy π} with hE | hN
  · simp only [Real.iSup_of_isEmpty, sub_self, abs_zero]
    exact h0
  · have hb : ∀ γ : S → ℝ, BddAbove (Set.range fun π : {π : PolicyFn A O // IsRandPolicy π} =>
        valueFrom Q h γ π.1) := by
      intro γ
      refine ⟨(Q.H : ℝ) * ∑ s, |γ s|, ?_⟩
      rintro _ ⟨π, rfl⟩
      exact (le_abs_self _).trans (value_abs Q hQ h hh γ π.1 π.2)
    rw [abs_le]
    constructor
    · have : (⨆ π : {π : PolicyFn A O // IsRandPolicy π}, valueFrom Q h β' π.1) ≤
          (⨆ π : {π : PolicyFn A O // IsRandPolicy π}, valueFrom Q h β π.1) +
            (Q.H : ℝ) * ∑ ξ, |β ξ - β' ξ| := by
        refine ciSup_le fun π => ?_
        have := (abs_le.1 (h1 π.1 π.2)).1
        have := le_ciSup (hb β) π
        linarith
      linarith
    · have : (⨆ π : {π : PolicyFn A O // IsRandPolicy π}, valueFrom Q h β π.1) ≤
          (⨆ π : {π : PolicyFn A O // IsRandPolicy π}, valueFrom Q h β' π.1) +
            (Q.H : ℝ) * ∑ ξ, |β ξ - β' ξ| := by
        refine ciSup_le fun π => ?_
        have := (abs_le.1 (h1 π.1 π.2)).2
        have := le_ciSup (hb β') π
        linarith
      linarith

end DP8
namespace DP8

variable {S A O : Type} [Fintype S] [Fintype A] [Fintype O]

lemma reveal_dist [DecidableEq S] (P : POMDP S A O) (D : ℕ → O → S → ℝ) (ρ : ℝ)
    (hP : P.IsValid) (hD : IsRhoDecoderFamily P D ρ) (hρ : 0 < ρ)
    (k : ℕ) (hk : 2 ≤ k) (hk2 : k ≤ P.H) (x : S) : IsDist (reveal P D k x) := by
  have hd : 0 < decodeProb P D k x := lt_of_lt_of_le hρ (hD.2 k hk hk2 x)
  have hK0 := (hP.2.2.2.1 k hk hk2 x).1
  have hD0 := fun y => (hD.1 k hk hk2 y).1
  refine ⟨fun z => ?_, ?_⟩
  · unfold reveal
    split_ifs
    · exact div_nonneg (mul_nonneg (hK0 _) (hD0 _ _)) hd.le
    · exact le_refl _
  · rw [Fintype.sum_prod_type]
    simp only [reveal, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_div]
    exact div_self hd.ne'

lemma aug_sum (P : POMDP S A O) (D : ℕ → O → S → ℝ)
    (hP : P.IsValid) (hD : IsDecoderFamily P D)
    (k : ℕ) (hk : 2 ≤ k) (hk2 : k ≤ P.H) (x : S) : ∑ z, (augmented P D).K k x z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [augmented, ← Finset.mul_sum, (hD k hk hk2 _).2, mul_one]
  exact (hP.2.2.2.1 k hk hk2 x).2

lemma residual_dist [DecidableEq S] (P : POMDP S A O) (D : ℕ → O → S → ℝ) (ρ : ℝ)
    (hP : P.IsValid) (hD : IsRhoDecoderFamily P D ρ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (k : ℕ) (hk : 2 ≤ k) (hk2 : k ≤ P.H) (x : S) : IsDist (residual P D ρ k x) := by
  have hdρ := hD.2 k hk hk2 x
  have hd : 0 < decodeProb P D k x := lt_of_lt_of_le hρ hdρ
  have hK0 := (hP.2.2.2.1 k hk hk2 x).1
  have hD0 := fun y => (hD.1 k hk hk2 y).1
  have hc : 0 < 1 - ρ / 2 := by linarith
  refine ⟨fun z => ?_, ?_⟩
  · unfold DecodablePOMDP.residual
    refine div_nonneg ?_ hc.le
    unfold reveal
    show 0 ≤ P.K k x z.1 * D k z.1 z.2 - ρ / 2 * _
    split_ifs with hz
    · rw [hz]
      have hkd := mul_nonneg (hK0 z.1) (hD0 z.1 x)
      have : ρ / 2 * (P.K k x z.1 * D k z.1 x / decodeProb P D k x) ≤
          P.K k x z.1 * D k z.1 x := by
        rw [← mul_div_assoc, div_le_iff₀ hd]
        nlinarith
      linarith
    · have := mul_nonneg (hK0 z.1) (hD0 z.1 z.2)
      linarith
  · unfold DecodablePOMDP.residual
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
      aug_sum P D hP hD.1 k hk hk2 x, (reveal_dist P D ρ hP hD hρ k hk hk2 x).2, mul_one]
    exact div_self hc.ne'

lemma ageZero_sum (L : ℕ) (hL : 1 ≤ L) (c : ℝ) :
    ∑ q : Option (Fin L), (if isAgeZero q then c else 0) = c := by
  rw [Fintype.sum_option]
  simp only [isAgeZero, Bool.false_eq_true, if_false, zero_add, beq_iff_eq]
  rw [Finset.sum_eq_single (⟨0, hL⟩ : Fin L)]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h0
    exact hb (Fin.ext h0)
  · simp

lemma killed_valid [DecidableEq S] (P : POMDP S A O) (D : ℕ → O → S → ℝ) (ρ : ℝ) (L : ℕ)
    (hP : P.IsValid) (hD : IsRhoDecoderFamily P D ρ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hL : 1 ≤ L) :
    (killed P D ρ L).IsValid := by
  refine ⟨hP.1, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro (_ | ⟨x, (_ | q)⟩)
    · exact le_refl _
    · exact hP.2.1.1 x
    · exact le_refl _
  · rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [Fintype.sum_option]
    show (0:ℝ) + ∑ x, (P.μ₁ x + ∑ q : Fin L, (0:ℝ)) = 1
    simp only [Finset.sum_const_zero, add_zero, zero_add]
    exact hP.2.1.2
  · intro k hk1 hk2 ξ a
    have hk2' : k ≤ P.H - 1 := hk2
    rcases ξ with _ | ⟨x, q⟩
    · refine ⟨?_, ?_⟩
      · rintro (_ | _)
        · show (0:ℝ) ≤ 1
          norm_num
        · exact le_refl _
      · rw [Fintype.sum_option]
        show (1:ℝ) + ∑ x : S × Option (Fin L), (0:ℝ) = 1
        simp
    · have hT := hP.2.2.1 k hk1 hk2' x a
      refine ⟨?_, ?_⟩
      · rintro (_ | ⟨x', q'⟩)
        · show (0:ℝ) ≤ if ageNext L k q = none then 1 - ρ / 2 else 0
          split_ifs <;> linarith
        · show (0:ℝ) ≤ P.T k x a x' * ((if isAgeZero q' then ρ / 2 else 0) +
            (if ageNext L k q = some q' then 1 - ρ / 2 else 0))
          refine mul_nonneg (hT.1 x') (add_nonneg ?_ ?_) <;> split_ifs <;> linarith
      · rw [Fintype.sum_option, Fintype.sum_prod_type]
        show (if ageNext L k q = none then 1 - ρ / 2 else 0) +
          ∑ x', ∑ q', P.T k x a x' * ((if isAgeZero q' then ρ / 2 else 0) +
            (if ageNext L k q = some q' then 1 - ρ / 2 else 0)) = 1
        simp only [← Finset.mul_sum, ← Finset.sum_mul, hT.2, one_mul, Finset.sum_add_distrib,
          ageZero_sum L hL]
        cases hq : ageNext L k q with
        | none => simp
        | some q0 => simp
  · intro k hk1 hk2 ξ
    have hk2' : k ≤ P.H := hk2
    rcases ξ with _ | ⟨x, q⟩
    · refine ⟨?_, ?_⟩
      · rintro (_ | _)
        · show (0:ℝ) ≤ 1
          norm_num
        · exact le_refl _
      · rw [Fintype.sum_option]
        show (1:ℝ) + ∑ x : O × S, (0:ℝ) = 1
        simp
    · have h1 := reveal_dist P D ρ hP hD hρ k hk1 hk2' x
      have h2 := residual_dist P D ρ hP hD hρ hρ1 k hk1 hk2' x
      refine ⟨?_, ?_⟩
      · rintro (_ | z)
        · exact le_refl _
        · show (0:ℝ) ≤ if isAgeZero q then reveal P D k x z else residual P D ρ k x z
          split_ifs
          · exact h1.1 z
          · exact h2.1 z
      · rw [Fintype.sum_option]
        show (0:ℝ) + ∑ z, (if isAgeZero q then reveal P D k x z else residual P D ρ k x z) = 1
        rw [zero_add]
        split_ifs
        · exact h1.2
        · exact h2.2
  · rintro k hk1 hk2 (_ | z)
    · show (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 1
      norm_num
    · exact hP.2.2.2.2 k hk1 hk2 z.1

end DP8

theorem solution {S A O : Type} [Fintype S] [Fintype A] [Fintype O] [DecidableEq S]
    (P : POMDP S A O) (D : ℕ → O → S → ℝ) (ρ : ℝ) (L : ℕ) (hP : P.IsValid)
    (hD : IsRhoDecoderFamily P D ρ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hL : 1 ≤ L)
    (h : ℕ) (hh1 : 1 ≤ h) (β β' : Option (S × Option (Fin L)) → ℝ) (hβ : IsDist β)
    (hβ' : IsDist β') :
    (∀ π : PolicyFn A (Option (O × S)), IsRandPolicy π →
      |valueFrom (killed P D ρ L) h β π - valueFrom (killed P D ρ L) h β' π| ≤
        (P.H : ℝ) * ∑ ξ, |β ξ - β' ξ|) ∧
    |optValueFrom (killed P D ρ L) h β - optValueFrom (killed P D ρ L) h β'| ≤
        (P.H : ℝ) * ∑ ξ, |β ξ - β' ξ| :=
  DP8.lipschitz (killed P D ρ L) (DP8.killed_valid P D ρ L hP hD hρ hρ1 hL) h hh1 β β'
