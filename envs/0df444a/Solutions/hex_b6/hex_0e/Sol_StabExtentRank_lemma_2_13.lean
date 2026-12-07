-- Prove2me | solution 1 for StabExtentRank.lemma_2_13
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-07T22:17:37.588354+00:00
-- url     : https://prove2.me/submissions/32f7f2c5-faaa-42dc-90e2-b4edf30d2e1a

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic
import Definitions.hex_9d.hex_66.Def_StabExtentRank_Norms

-- Alexander Richard Towell (queelius), with Antigravity/Gemini assistance.
-- Formalizes `StabExtentRank.lemma_2_13` (b60e349b-afc7-5c85-aa17-7fa0c981b44f).

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

private lemma inner_symm_norm {n : ℕ} (u v : QState n) : ‖inner u v‖ = ‖inner v u‖ := by
  have h : inner u v = conj (inner v u) := by
    unfold inner
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, Complex.conj_conj, mul_comm]
  rw [h, RCLike.norm_conj]

private lemma inner_self_eq_normSq {n : ℕ} (v : QState n) : inner v v = (normSq v : ℂ) := by
  unfold inner normSq
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.conj_mul', Complex.ofReal_pow]

private lemma inner_add_right {n : ℕ} (ϕ u v : QState n) :
    inner ϕ (u + v) = inner ϕ u + inner ϕ v := by
  unfold inner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => by simp [mul_add]

private lemma inner_smul_right {n : ℕ} (ϕ v : QState n) (c : ℂ) :
    inner ϕ (c • v) = c * inner ϕ v := by
  unfold inner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by simp [Pi.smul_apply]; ring

private lemma inner_sum_right {n : ℕ} {ι : Type*} (s : Finset ι) (ϕ : QState n) (f : ι → QState n) :
    inner ϕ (∑ j ∈ s, f j) = ∑ j ∈ s, inner ϕ (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, inner_add_right, ih, Finset.sum_insert ha]

private lemma inner_cauchy_schwarz {n : ℕ} (u v : QState n) :
    ‖inner u v‖ ^ 2 ≤ normSq u * normSq v := by
  have h1 : ‖inner u v‖ ≤ ∑ x, ‖u x‖ * ‖v x‖ := by
    unfold inner
    calc ‖∑ x, conj (u x) * v x‖
        ≤ ∑ x, ‖conj (u x) * v x‖ := norm_sum_le _ _
      _ = ∑ x, ‖u x‖ * ‖v x‖ := Finset.sum_congr rfl fun x _ => by rw [norm_mul, RCLike.norm_conj]
  have hcs : (∑ x, ‖u x‖ * ‖v x‖) ^ 2 ≤ normSq u * normSq v :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖u x‖) (fun x => ‖v x‖)
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) hcs

private lemma normSq_mulVec_unitary {n : ℕ} {U : Op n} (hU : U ∈ Matrix.unitaryGroup (Bits n) ℂ)
    (v : QState n) : normSq (U *ᵥ v) = normSq v := by
  have hinner : inner (U *ᵥ v) (U *ᵥ v) = inner v v := by
    have hstar : star U * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp hU)
    unfold inner
    simp only [Matrix.mulVec, dotProduct]
    calc ∑ x, conj (∑ y, U x y * v y) * ∑ z, U x z * v z
        = ∑ x, ∑ y, ∑ z, conj (v y) * (star U y x * U x z) * v z := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            simp only [map_mul, Matrix.star_apply, RCLike.star_def]
            ring
      _ = ∑ y, ∑ z, conj (v y) * (∑ x, star U y x * U x z) * v z := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ y, ∑ z, conj (v y) * ((star U * U) y z) * v z := rfl
      _ = ∑ y, conj (v y) * v y := by
            rw [hstar]
            refine Finset.sum_congr rfl fun y _ => ?_
            simp [Matrix.one_apply]
  rw [inner_self_eq_normSq, inner_self_eq_normSq] at hinner
  exact Complex.ofReal_injective hinner

private lemma normSq_zeroState (n : ℕ) : normSq (zeroState n) = 1 := by
  unfold normSq zeroState
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma normSq_of_isStabilizerState {n : ℕ} {s : QState n} (hs : IsStabilizerState s) :
    normSq s = 1 := by
  rcases hs with ⟨U, hU, rfl⟩
  rw [normSq_mulVec_unitary hU.1, normSq_zeroState]

private lemma pauliMatrix_mul_pauliMatrix {n : ℕ} (a₁ b₁ a₂ b₂ : Bits n) :
    pauliMatrix a₁ b₁ * pauliMatrix a₂ b₂ =
      ((-1 : ℂ) ^ (Finset.univ.filter fun i => b₁ i && a₂ i).card) •
        pauliMatrix (fun i => xor (a₁ i) (a₂ i)) (fun i => xor (b₁ i) (b₂ i)) := by
  ext y x
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pauliMatrix, Matrix.of_apply]
  have hsum : ∑ z : Bits n,
      (if y = fun i => xor (a₁ i) (z i) then (-1 : ℂ) ^ (Finset.univ.filter fun i => b₁ i && z i).card else 0) *
      (if z = fun i => xor (a₂ i) (x i) then (-1 : ℂ) ^ (Finset.univ.filter fun i => b₂ i && x i).card else 0) =
      if y = fun i => xor (a₁ i) (xor (a₂ i) (x i)) then
        (-1 : ℂ) ^ (Finset.univ.filter fun i => b₁ i && xor (a₂ i) (x i)).card *
        (-1 : ℂ) ^ (Finset.univ.filter fun i => b₂ i && x i).card
      else 0 := by
    rw [Finset.sum_eq_single (fun i => xor (a₂ i) (x i))]
    · simp
    · intro z _ hz; simp [hz]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum]
  have hxor : (fun i => xor (a₁ i) (xor (a₂ i) (x i))) = (fun i => xor (xor (a₁ i) (a₂ i)) (x i)) := by
    funext i; cases a₁ i <;> cases a₂ i <;> cases x i <;> rfl
  rw [hxor]
  split_ifs with hy
  · rw [← pow_add, ← pow_add]
    have hpar : ∀ (p : Fin n → Bool),
        (-1 : ℂ) ^ (Finset.univ.filter fun i => p i).card = ∏ i : Fin n, if p i then (-1 : ℂ) else 1 := by
      intro p
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rw [pow_add, pow_add, hpar, hpar, hpar, hpar, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases b₁ i <;> cases a₂ i <;> cases b₂ i <;> cases x i <;> simp
  · simp

private lemma pauliMatrix_x_star {n : ℕ} (a : Bits n) :
    star (pauliMatrix a (fun _ => false)) = pauliMatrix a (fun _ => false) := by
  ext y x
  simp only [Matrix.star_apply, pauliMatrix, Matrix.of_apply, RCLike.star_def, Bool.false_and,
    Finset.filter_false, Finset.card_empty, pow_zero]
  have heq : (x = fun i => xor (a i) (y i)) ↔ (y = fun i => xor (a i) (x i)) := by
    constructor
    · intro h; subst h; funext i; dsimp only; cases a i <;> cases y i <;> rfl
    · intro h; subst h; funext i; dsimp only; cases a i <;> cases x i <;> rfl
  by_cases h1 : x = fun i => xor (a i) (y i)
  · have h2 : y = fun i => xor (a i) (x i) := heq.mp h1
    rw [if_pos h1, if_pos h2]
    simp
  · have h2 : ¬ (y = fun i => xor (a i) (x i)) := fun h => h1 (heq.mpr h)
    rw [if_neg h1, if_neg h2]
    simp

private lemma pauliMatrix_zero_eq_one (n : ℕ) :
    pauliMatrix (fun _ : Fin n => false) (fun _ : Fin n => false) = 1 := by
  ext y x
  simp [pauliMatrix, Matrix.one_apply, eq_comm]

private lemma pauliMatrix_x_isClifford {n : ℕ} (a : Bits n) :
    IsCliffordUnitary (pauliMatrix a (fun _ => false)) := by
  have hsq : pauliMatrix a (fun _ => false) * pauliMatrix a (fun _ => false) = 1 := by
    rw [pauliMatrix_mul_pauliMatrix]
    have hx : (fun i => xor (a i) (a i)) = (fun _ => false) := by funext i; cases a i <;> rfl
    simp [hx, pauliMatrix_zero_eq_one]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', pauliMatrix_x_star, hsq]
  · rintro P ⟨c, a', b', rfl⟩
    rw [pauliMatrix_x_star, Matrix.mul_smul, Matrix.smul_mul, pauliMatrix_mul_pauliMatrix,
      Matrix.smul_mul, pauliMatrix_mul_pauliMatrix, smul_smul, smul_smul]
    have ha : (fun i => xor (xor (a i) (a' i)) (a i)) = a' := by
      funext i; cases a i <;> cases a' i <;> rfl
    have hb : (fun i => xor (xor false (b' i)) false) = b' := by
      funext i; cases b' i <;> rfl
    rw [ha, hb]
    set k := (Finset.univ.filter fun i => b' i && a i).card
    have hphase : (-1 : ℂ) ^ k = Complex.I ^ (2 * (k % 2)) := by
      rw [pow_mul, Complex.I_sq]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · rw [hk, pow_zero, Even.neg_one_pow (Nat.even_iff.mpr hk)]
      · rw [hk, pow_one, Odd.neg_one_pow (Nat.odd_iff.mpr hk)]
    refine ⟨⟨(c.val + 2 * (k % 2)) % 4, Nat.mod_lt _ (by decide)⟩, a', b', ?_⟩
    have hI4 : ∀ m : ℕ, Complex.I ^ (m % 4) = Complex.I ^ m := by
      intro m
      conv_rhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul]
      have : Complex.I ^ 4 = 1 := by norm_num
      rw [this, one_pow, one_mul]
    rw [hI4, pow_add, ← hphase]
    congr 1
    have h0 : (Finset.univ.filter fun i : Fin n => false && a' i).card = 0 := by simp
    have h1 : (Finset.univ.filter fun i : Fin n => xor false (b' i) && a i).card = k := by simp [k]
    rw [h0, h1]
    ring

private lemma basisState_isStabilizerState {n : ℕ} (x : Bits n) :
    IsStabilizerState (fun y : Bits n => if y = x then (1 : ℂ) else 0) := by
  refine ⟨pauliMatrix x (fun _ => false), pauliMatrix_x_isClifford x, ?_⟩
  funext y
  simp only [Matrix.mulVec, dotProduct, pauliMatrix, Matrix.of_apply, zeroState,
    Bool.false_and, Finset.filter_false, Finset.card_empty, pow_zero]
  rw [Finset.sum_eq_single (fun _ => false)]
  · have hx : (fun i => xor (x i) false) = x := by funext i; cases x i <;> rfl
    simp [hx]
  · intro z _ hz; simp [hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma lamS_set_nonempty {n : ℕ} (v : QState n) :
    ({r : ℝ | ∃ (m : ℕ) (c : Fin m → ℂ) (s : Fin m → QState n),
      (∀ j, IsStabilizerState (s j)) ∧ v = ∑ j, c j • s j ∧ r = ∑ j, ‖c j‖}).Nonempty := by
  let e := Fintype.equivFin (Bits n)
  let m := Fintype.card (Bits n)
  let c : Fin m → ℂ := fun j => v (e.symm j)
  let s : Fin m → QState n := fun j y => if y = e.symm j then 1 else 0
  refine ⟨∑ j, ‖c j‖, m, c, s, fun j => basisState_isStabilizerState (e.symm j), ?_, rfl⟩
  funext y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, s]
  rw [Finset.sum_eq_single (e y)]
  · simp
  · intro j _ hj
    have : y ≠ e.symm j := fun h => hj (by rw [h, Equiv.apply_symm_apply])
    simp [this]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Lemma 2.13 (Overlap bound from the coefficient norm; arXiv:2610.06819v1, p. 9). -/
theorem lemma_2_13 (n : ℕ) :
    (∀ ϕ v : QState n, ‖inner ϕ v‖ ≤ Real.sqrt (stabFid ϕ) * lamS v) ∧
    (∀ v : QState n, normSq v = 1 → 1 ≤ extent v * stabFid v) := by
  have hfid_bdd : ∀ ϕ : QState n,
      BddAbove {r : ℝ | ∃ s : QState n, IsStabilizerState s ∧ r = ‖inner s ϕ‖ ^ 2} := by
    intro ϕ
    refine ⟨normSq ϕ, ?_⟩
    rintro r ⟨s, hs, rfl⟩
    have hcs := inner_cauchy_schwarz s ϕ
    rw [normSq_of_isStabilizerState hs, one_mul] at hcs
    exact hcs
  have hfid_ge : ∀ (ϕ s : QState n), IsStabilizerState s → ‖inner ϕ s‖ ≤ Real.sqrt (stabFid ϕ) := by
    intro ϕ s hs
    rw [inner_symm_norm]
    exact Real.le_sqrt_of_sq_le (le_csSup (hfid_bdd ϕ) ⟨s, hs, rfl⟩)
  have hpart1 : ∀ ϕ v : QState n, ‖inner ϕ v‖ ≤ Real.sqrt (stabFid ϕ) * lamS v := by
    intro ϕ v
    have hdecomp : ∀ r ∈ {r : ℝ | ∃ (m : ℕ) (c : Fin m → ℂ) (s : Fin m → QState n),
        (∀ j, IsStabilizerState (s j)) ∧ v = ∑ j, c j • s j ∧ r = ∑ j, ‖c j‖},
        ‖inner ϕ v‖ ≤ Real.sqrt (stabFid ϕ) * r := by
      rintro r ⟨m, c, s, hs, rfl, rfl⟩
      rw [inner_sum_right]
      calc ‖∑ j, inner ϕ (c j • s j)‖
          ≤ ∑ j, ‖inner ϕ (c j • s j)‖ := norm_sum_le _ _
        _ = ∑ j, ‖c j‖ * ‖inner ϕ (s j)‖ := Finset.sum_congr rfl fun j _ => by
              rw [inner_smul_right, norm_mul]
        _ ≤ ∑ j, ‖c j‖ * Real.sqrt (stabFid ϕ) := Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hfid_ge ϕ (s j) (hs j)) (norm_nonneg _)
        _ = Real.sqrt (stabFid ϕ) * ∑ j, ‖c j‖ := by rw [← Finset.sum_mul, mul_comm]
    by_cases hfid0 : Real.sqrt (stabFid ϕ) = 0
    · obtain ⟨r₀, hr₀⟩ := lamS_set_nonempty v
      have h0 := hdecomp r₀ hr₀
      rw [hfid0, zero_mul] at h0 ⊢
      exact h0
    · have hfid_pos : 0 < Real.sqrt (stabFid ϕ) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hfid0)
      have hle : ‖inner ϕ v‖ / Real.sqrt (stabFid ϕ) ≤ lamS v := by
        unfold lamS
        refine le_csInf (lamS_set_nonempty v) fun r hr => ?_
        rw [div_le_iff₀ hfid_pos]
        have := hdecomp r hr
        linarith
      rw [div_le_iff₀ hfid_pos] at hle
      linarith
  refine ⟨hpart1, ?_⟩
  intro v hv
  have h1 := hpart1 v v
  have hinn : ‖inner v v‖ = 1 := by
    rw [inner_self_eq_normSq, hv]
    simp
  rw [hinn] at h1
  have hfid_nn : 0 ≤ stabFid v := by
    have h0 := basisState_isStabilizerState (fun _ : Fin n => false)
    exact le_trans (sq_nonneg _) (le_csSup (hfid_bdd v) ⟨_, h0, rfl⟩)
  have hsq : (1 : ℝ) ^ 2 ≤ (Real.sqrt (stabFid v) * lamS v) ^ 2 :=
    pow_le_pow_left₀ zero_le_one h1 2
  rw [mul_pow, Real.sq_sqrt hfid_nn] at hsq
  unfold extent
  linarith

end StabExtentRank

theorem solution (n : ℕ) :
    (∀ ϕ v : QState n, ‖StabExtentRank.inner ϕ v‖ ≤ Real.sqrt (StabExtentRank.stabFid ϕ) * StabExtentRank.lamS v) ∧
    (∀ v : QState n, StabExtentRank.normSq v = 1 → 1 ≤ StabExtentRank.extent v * StabExtentRank.stabFid v) :=
  StabExtentRank.lemma_2_13 n
