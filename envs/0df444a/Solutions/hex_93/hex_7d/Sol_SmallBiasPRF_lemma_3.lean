-- Prove2me | solution 1 for SmallBiasPRF.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:14:17.865857+00:00
-- url     : https://prove2.me/submissions/fc90591e-ef84-4ad4-a822-3bd22b013450

import Mathlib
import Definitions.hex_87.hex_4f.Def_SmallBiasPRF_IsPerfectERF

set_option autoImplicit false

namespace SB3

variable {n : ℕ}

/-- inner product over `𝔽₂` -/
def ip (x y : Fin n → ZMod 2) : ZMod 2 := ∑ i, x i * y i

/-- the character `(-1)^{⟨x,y⟩}` -/
noncomputable def e (x y : Fin n → ZMod 2) : ℝ := (-1 : ℝ) ^ (ip x y).val

lemma pow_val_add (a b : ZMod 2) : (-1 : ℝ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
  have h : ∀ a b : ZMod 2, (a + b).val % 2 = (a.val + b.val) % 2 := by decide
  rw [← pow_add, neg_one_pow_eq_pow_mod_two (R := ℝ) (n := (a + b).val),
    neg_one_pow_eq_pow_mod_two (R := ℝ) (n := a.val + b.val), h]

lemma ip_add_left (x x' y : Fin n → ZMod 2) : ip (x + x') y = ip x y + ip x' y := by
  simp [ip, add_mul, Finset.sum_add_distrib]

lemma ip_add_right (x y y' : Fin n → ZMod 2) : ip x (y + y') = ip x y + ip x y' := by
  simp [ip, mul_add, Finset.sum_add_distrib]

lemma ip_comm (x y : Fin n → ZMod 2) : ip x y = ip y x := by
  simp [ip, mul_comm]

lemma e_add_left (x x' y : Fin n → ZMod 2) : e (x + x') y = e x y * e x' y := by
  unfold e; rw [ip_add_left, pow_val_add]

lemma e_add_right (x y y' : Fin n → ZMod 2) : e x (y + y') = e x y * e x y' := by
  unfold e; rw [ip_add_right, pow_val_add]

lemma e_comm (x y : Fin n → ZMod 2) : e x y = e y x := by unfold e; rw [ip_comm]

lemma e_cases (x y : Fin n → ZMod 2) : e x y = 1 ∨ e x y = -1 := neg_one_pow_eq_or ℝ _

lemma e_sq (x y : Fin n → ZMod 2) : e x y * e x y = 1 := by
  rcases e_cases x y with h | h <;> rw [h] <;> norm_num

lemma e_zero_left (y : Fin n → ZMod 2) : e 0 y = 1 := by simp [e, ip]

lemma e_zero_right (x : Fin n → ZMod 2) : e x 0 = 1 := by simp [e, ip]

lemma card_cube : (Fintype.card (Fin n → ZMod 2) : ℝ) = 2 ^ n := by simp [ZMod.card]

lemma orth (w : Fin n → ZMod 2) : ∑ z, e z w = if w = 0 then (2 : ℝ) ^ n else 0 := by
  classical
  by_cases hw : w = 0
  · subst hw
    simp only [e_zero_right, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact card_cube
  · rw [if_neg hw]
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra h; push Not at h; exact hw (funext h)
    have hi1 : w i = 1 := by
      have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      exact this _ hi
    have hd : e (Pi.single i 1) w = -1 := by
      have : ip (Pi.single i 1) w = 1 := by
        unfold ip
        rw [Finset.sum_eq_single i]
        · simp [hi1]
        · intro j _ hj; simp [Pi.single_apply, hj]
        · simp
      unfold e; rw [this]; simp [ZMod.val_one]
    have hS : ∑ z, e z w = -∑ z, e z w := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.addRight (Pi.single i 1)) _ _ ?_
      intro z
      simp only [Equiv.coe_addRight]
      rw [e_add_left, hd]; ring
    linarith

lemma add_eq_zero_iff' (y y' : Fin n → ZMod 2) : y' + y = 0 ↔ y' = y := by
  have h : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  constructor
  · intro hh; funext i; exact (h _ _).1 (congrFun hh i)
  · intro hh; funext i; exact (h _ _).2 (congrFun hh i)

lemma orth2 (y' y : Fin n → ZMod 2) :
    ∑ z, e z y' * e z y = if y' = y then (2 : ℝ) ^ n else 0 := by
  simp only [← e_add_right, orth, add_eq_zero_iff']

lemma orth2' (x' x : Fin n → ZMod 2) :
    ∑ y, e x' y * e x y = if x' = x then (2 : ℝ) ^ n else 0 := by
  rw [← orth2 x' x]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [e_comm x' y, e_comm x y]


/-- `e` at a unit vector. -/
lemma e_single (b : Fin n → ZMod 2) (j : Fin n) (hj : b j ≠ 0) : e b (Pi.single j 1) = -1 := by
  classical
  have hj1 : b j = 1 := by
    have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    exact this _ hj
  have : ip b (Pi.single j 1) = 1 := by
    unfold ip
    rw [Finset.sum_eq_single j]
    · simp [hj1]
    · intro i _ hi; simp [Pi.single_apply, hi]
    · simp
  unfold e; rw [this]; simp [ZMod.val_one]

/-- A character that is nontrivial outside `I` sums to zero on the subcube fixing `I`. -/
lemma cube_sum_zero (I : Finset (Fin n)) (x' b : Fin n → ZMod 2) (j : Fin n) (hjI : j ∉ I)
    (hj : b j ≠ 0) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 => ∀ i ∈ I, x i = x' i), e b x = 0 := by
  classical
  have hS : ∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 => ∀ i ∈ I, x i = x' i), e b x
      = -∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 => ∀ i ∈ I, x i = x' i), e b x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_equiv (Equiv.addRight (Pi.single j 1)) ?_ ?_
    · intro x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_addRight]
      constructor
      · intro h i hi
        have hij : i ≠ j := fun h' => hjI (h' ▸ hi)
        simp [Pi.single_apply, hij, h i hi]
      · intro h i hi
        have hij : i ≠ j := fun h' => hjI (h' ▸ hi)
        have := h i hi
        simpa [Pi.single_apply, hij] using this
    · intro x _
      simp only [Equiv.coe_addRight]
      rw [e_add_right, e_single b j hj]; ring
  linarith

/-- adjointness of the transpose -/
lemma ip_transpose {c₁ c₂ : ℕ} (R : (Fin c₁ → ZMod 2) →ₗ[ZMod 2] (Fin c₂ → ZMod 2))
    (a : Fin c₂ → ZMod 2) (x : Fin c₁ → ZMod 2) :
    ip a (R x) = ip (Matrix.toLin' (LinearMap.toMatrix' R).transpose a) x := by
  have hR : R x = (LinearMap.toMatrix' R).mulVec x := by
    rw [LinearMap.toMatrix'_mulVec]
  unfold ip
  rw [hR]
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma e_transpose {c₁ c₂ : ℕ} (R : (Fin c₁ → ZMod 2) →ₗ[ZMod 2] (Fin c₂ → ZMod 2))
    (a : Fin c₂ → ZMod 2) (x : Fin c₁ → ZMod 2) :
    e a (R x) = e (Matrix.toLin' (LinearMap.toMatrix' R).transpose a) x := by
  unfold e; rw [ip_transpose]

end SB3

open SmallBiasPRF in
theorem solution {c₁ c₂ : ℕ} (R : (Fin c₁ → ZMod 2) →ₗ[ZMod 2] (Fin c₂ → ZMod 2)) (k : ℕ)
    (hk1 : 1 ≤ k) (hkc : k ≤ c₁) :
    IsPerfectERF R k ↔
      ∀ a : Fin c₂ → ZMod 2, a ≠ 0 →
        c₁ - k + 1 ≤ hammingNorm (Matrix.toLin' (LinearMap.toMatrix' R).transpose a) := by
  classical
  set T : (Fin c₂ → ZMod 2) → (Fin c₁ → ZMod 2) :=
    fun a => Matrix.toLin' (LinearMap.toMatrix' R).transpose a with hT
  constructor
  · -- ERF ⇒ distance
    rintro ⟨-, -, hERF⟩ a ha
    by_contra hlt
    rw [not_le] at hlt
    have hsupp : (Finset.univ.filter (fun i => T a i ≠ 0)).card ≤ c₁ - k := by
      have h1 : hammingNorm (T a) = (Finset.univ.filter (fun i => T a i ≠ 0)).card := rfl
      have h2 : hammingNorm (T a) < c₁ - k + 1 := hlt
      omega
    obtain ⟨I, hsub, hIc⟩ := Finset.exists_superset_card_eq hsupp
      (by rw [Fintype.card_fin]; omega)
    obtain ⟨j0, hj0⟩ : ∃ j, a j ≠ 0 := by
      by_contra h; push Not at h; exact ha (funext h)
    have hcount := hERF I hIc 0 (Pi.single j0 1)
    have hempty : Finset.univ.filter (fun x : Fin c₁ → ZMod 2 =>
        (∀ i ∈ I, x i = (0 : Fin c₁ → ZMod 2) i) ∧ R x = Pi.single j0 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro x - ⟨hx, hRx⟩
      have h1 : SB3.ip a (R x) = 0 := by
        rw [SB3.ip_transpose]
        unfold SB3.ip
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : i ∈ I
        · rw [hx i hi]; simp
        · have : T a i = 0 := by
            by_contra hne
            exact hi (hsub (Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩))
          show T a i * x i = 0
          rw [this, zero_mul]
      rw [hRx] at h1
      have h2 : SB3.ip a (Pi.single j0 1) = a j0 := by
        unfold SB3.ip
        rw [Finset.sum_eq_single j0]
        · simp
        · intro i _ hi; simp [Pi.single_apply, hi]
        · simp
      rw [h2] at h1
      exact hj0 h1
    rw [hempty, Finset.card_empty, zero_mul] at hcount
    have hpos : 0 < (Finset.univ.filter
        (fun x : Fin c₁ → ZMod 2 => ∀ i ∈ I, x i = (0 : Fin c₁ → ZMod 2) i)).card :=
      Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i _ => rfl⟩⟩
    omega
  · -- distance ⇒ ERF
    intro hdist
    refine ⟨hk1, hkc, fun I hIc x' y => ?_⟩
    set S := Finset.univ.filter (fun x : Fin c₁ → ZMod 2 => ∀ i ∈ I, x i = x' i) with hS
    have hfilter : Finset.univ.filter
        (fun x : Fin c₁ → ZMod 2 => (∀ i ∈ I, x i = x' i) ∧ R x = y)
        = S.filter (fun x => R x = y) := by
      rw [hS, Finset.filter_filter]
    rw [hfilter]
    have hreal : ((S.filter (fun x => R x = y)).card : ℝ) * 2 ^ c₂ = (S.card : ℝ) := by
      have hind : ∀ x : Fin c₁ → ZMod 2,
          (if R x = y then (2 : ℝ) ^ c₂ else 0) = ∑ a : Fin c₂ → ZMod 2, SB3.e a y * SB3.e a (R x) := by
        intro x
        rw [SB3.orth2 y (R x)]
        by_cases h : R x = y
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (fun h' => h h'.symm)]
      calc ((S.filter (fun x => R x = y)).card : ℝ) * 2 ^ c₂
          = ∑ x ∈ S, (if R x = y then (2 : ℝ) ^ c₂ else 0) := by
            rw [Finset.card_filter]; push_cast; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            split_ifs <;> simp
        _ = ∑ a : Fin c₂ → ZMod 2, SB3.e a y * ∑ x ∈ S, SB3.e (T a) x := by
            simp only [hind]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [SB3.e_transpose]
        _ = SB3.e 0 y * ∑ x ∈ S, SB3.e (T 0) x := by
            refine Finset.sum_eq_single 0 (fun a _ ha => ?_) (fun h => absurd (Finset.mem_univ _) h)
            have hw := hdist a ha
            have hw' : c₁ - k + 1 ≤ (Finset.univ.filter (fun i => T a i ≠ 0)).card := hw
            have hex : ∃ j, j ∈ Finset.univ.filter (fun i => T a i ≠ 0) ∧ j ∉ I := by
              by_contra hcon
              push Not at hcon
              have := Finset.card_le_card (fun j hj => hcon j hj :
                Finset.univ.filter (fun i => T a i ≠ 0) ⊆ I)
              omega
            obtain ⟨j, hj, hjI⟩ := hex
            rw [SB3.cube_sum_zero I x' (T a) j hjI (Finset.mem_filter.1 hj).2, mul_zero]
        _ = (S.card : ℝ) := by
            have hT0 : T 0 = 0 := by simp [hT]
            rw [hT0, SB3.e_zero_left]
            simp [SB3.e_zero_left]
    exact_mod_cast hreal
