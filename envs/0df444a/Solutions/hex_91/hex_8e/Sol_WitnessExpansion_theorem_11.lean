-- Prove2me | solution 1 for WitnessExpansion.theorem_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:56:06.940585+00:00
-- url     : https://prove2.me/submissions/4de790a2-7da5-4840-b691-52489c6e281a

import Mathlib
import Definitions.hex_9c.hex_1d.Def_WitnessExpansion_Entanglement
import Theorems.hex_9b.hex_da.Thm_WitnessExpansion_theorem_10

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section
namespace WitnessExpansion

/-! ## The commutant of `U ⊗ U` -/

section comm1
variable {d : ℕ}

/-- the flip on `Fin d × Fin d` -/
def flipM (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun x z => if z = (x.2, x.1) then 1 else 0

/-- the diagonal projector `Σ_a |aa⟩⟨aa|` -/
def diagP (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun x z => if x.1 = x.2 ∧ z = x then 1 else 0

theorem kron_apply' (A B : Matrix (Fin d) (Fin d) ℂ) (x z : Fin d × Fin d) :
    (A ⊗ₖ B) x z = A x.1 z.1 * B x.2 z.2 := rfl

theorem kron_mul_apply (A B : Matrix (Fin d) (Fin d) ℂ) (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (x y : Fin d × Fin d) :
    ((A ⊗ₖ B) * M) x y = ∑ a, ∑ b, A x.1 a * B x.2 b * M (a, b) y := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]; rfl

theorem mul_kron_apply (A B : Matrix (Fin d) (Fin d) ℂ) (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (x y : Fin d × Fin d) :
    (M * (A ⊗ₖ B)) x y = ∑ a, ∑ b, M x (a, b) * (A a y.1 * B b y.2) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]; rfl

theorem swap_eq_iff (y z : Fin d × Fin d) : y = (z.2, z.1) ↔ z = (y.2, y.1) := by
  constructor <;> intro h <;> rw [h]

theorem flip_mul_apply (N : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (x y : Fin d × Fin d) :
    (flipM d * N) x y = N (x.2, x.1) y := by
  rw [Matrix.mul_apply]; simp [flipM]

theorem mul_flip_apply (N : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (x y : Fin d × Fin d) :
    (N * flipM d) x y = N x (y.2, y.1) := by
  rw [Matrix.mul_apply]; simp only [flipM, swap_eq_iff y, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']; simp

theorem flip_kron (A B : Matrix (Fin d) (Fin d) ℂ) :
    flipM d * (A ⊗ₖ B) = (B ⊗ₖ A) * flipM d := by
  ext x y
  rw [flip_mul_apply, mul_flip_apply, kron_apply', kron_apply', mul_comm]

theorem diag_comm_entry (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (u : Fin d → ℂ)
    (h : (Matrix.diagonal u ⊗ₖ Matrix.diagonal u) * M = M * (Matrix.diagonal u ⊗ₖ Matrix.diagonal u))
    (x y : Fin d × Fin d) : u x.1 * u x.2 * M x y = M x y * (u y.1 * u y.2) := by
  have := congrFun (congrFun h x) y
  rw [kron_mul_apply, mul_kron_apply] at this
  simpa [Matrix.diagonal_apply, ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq'] using this

theorem diagU_mem (j : Fin d) :
    Matrix.diagonal (fun k => if k = j then Complex.I else 1) ∈ unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext k
  by_cases h : k = j <;> simp [h, Complex.ext_iff]

theorem cnt_eq (x y : Fin d × Fin d)
    (h : ∀ j : Fin d, (if x.1 = j then 1 else 0) + (if x.2 = j then 1 else 0) =
      (if y.1 = j then 1 else 0) + (if y.2 = j then (1 : ℕ) else 0)) :
    y = x ∨ y = (x.2, x.1) := by
  have E1 := h x.1
  have E2 := h x.2
  by_cases e1 : y.1 = x.1
  · left
    refine Prod.ext e1 ?_
    by_contra e2
    rw [e1, if_neg e2, if_pos rfl] at E2
    by_cases e : x.1 = x.2
    · rw [if_pos e] at E2; omega
    · rw [if_neg e] at E2; omega
  · right
    rw [if_pos rfl, if_neg e1] at E1
    by_cases e2 : y.2 = x.1
    · refine Prod.ext ?_ e2
      rw [e2, if_pos rfl] at E2
      by_contra e3
      rw [if_neg e3] at E2
      by_cases e : x.1 = x.2
      · rw [if_pos e] at E2; omega
      · rw [if_neg e] at E2; omega
    · rw [if_neg e2] at E1
      split_ifs at E1 <;> omega

theorem supp_of_comm (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hM : ∀ U ∈ unitaryGroup (Fin d) ℂ, (U ⊗ₖ U) * M = M * (U ⊗ₖ U))
    (x y : Fin d × Fin d) (hxy : M x y ≠ 0) : y = x ∨ y = (x.2, x.1) := by
  apply cnt_eq
  intro j
  have := diag_comm_entry M _ (hM _ (diagU_mem j)) x y
  have key : ∀ (a b : Fin d), (if a = j then Complex.I else 1) * (if b = j then Complex.I else 1) =
      Complex.I ^ ((if a = j then 1 else 0) + (if b = j then (1 : ℕ) else 0)) := by
    intro a b; split_ifs <;> simp [pow_succ]
  rw [key, key, mul_comm (M x y)] at this
  have hpow := mul_right_cancel₀ hxy this
  have hI : ∀ m m' : ℕ, m ≤ 2 → m' ≤ 2 → Complex.I ^ m = Complex.I ^ m' → m = m' := by
    intro m m' hm hm' h
    interval_cases m <;> interval_cases m' <;> simp [Complex.ext_iff, pow_succ] at h ⊢ <;> norm_num at h
  apply hI _ _ _ _ hpow <;> split_ifs <;> omega

/-- the permutation matrix of `σ` -/
def permM (σ : Equiv.Perm (Fin d)) : Matrix (Fin d) (Fin d) ℂ := fun a b => if a = σ b then 1 else 0

theorem permM_mem (σ : Equiv.Perm (Fin d)) : permM σ ∈ unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (σ.symm a)]
  · simp only [permM, Matrix.star_apply, Equiv.apply_symm_apply, if_true, one_mul]
    by_cases h : a = b
    · subst h; simp
    · rw [if_neg, if_neg h]
      · simp
      · intro h'; apply h; rw [← Equiv.apply_symm_apply σ a, ← h']; simp
  · intro c _ hc
    simp only [permM]
    rw [if_neg (by intro h; apply hc; rw [h]; simp)]; simp
  · simp

theorem sum_permM_left (σ : Equiv.Perm (Fin d)) (x : Fin d) (f : Fin d → ℂ) :
    ∑ a, permM σ x a * f a = f (σ.symm x) := by
  rw [Finset.sum_eq_single (σ.symm x)]
  · simp [permM]
  · intro a _ ha; simp only [permM]; rw [if_neg (by intro h; apply ha; rw [h]; simp)]; simp
  · simp

theorem sum_permM_right (σ : Equiv.Perm (Fin d)) (y : Fin d) (f : Fin d → ℂ) :
    ∑ a, f a * permM σ a y = f (σ y) := by
  rw [Finset.sum_eq_single (σ y)]
  · simp [permM]
  · intro a _ ha; simp only [permM]; rw [if_neg ha]; simp
  · simp

theorem perm_inv (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hM : ∀ U ∈ unitaryGroup (Fin d) ℂ, (U ⊗ₖ U) * M = M * (U ⊗ₖ U))
    (σ : Equiv.Perm (Fin d)) (x y : Fin d × Fin d) :
    M (σ x.1, σ x.2) (σ y.1, σ y.2) = M x y := by
  have := congrFun (congrFun (hM _ (permM_mem σ)) (σ x.1, σ x.2)) y
  rw [kron_mul_apply, mul_kron_apply] at this
  have lhs : ∑ a, ∑ b, permM σ (σ x.1, σ x.2).1 a * permM σ (σ x.1, σ x.2).2 b * M (a, b) y = M x y := by
    simp only [mul_assoc]
    rw [show (∑ a, ∑ b, permM σ (σ x.1) a * (permM σ (σ x.2) b * M (a, b) y)) =
      ∑ a, permM σ (σ x.1) a * ∑ b, permM σ (σ x.2) b * M (a, b) y from
      Finset.sum_congr rfl (fun a _ => by rw [Finset.mul_sum])]
    simp only [sum_permM_left, Equiv.symm_apply_apply]
  have rhs : ∑ a, ∑ b, M (σ x.1, σ x.2) (a, b) * (permM σ a y.1 * permM σ b y.2) =
      M (σ x.1, σ x.2) (σ y.1, σ y.2) := by
    rw [show (∑ a, ∑ b, M (σ x.1, σ x.2) (a, b) * (permM σ a y.1 * permM σ b y.2)) =
      ∑ a, (∑ b, M (σ x.1, σ x.2) (a, b) * permM σ b y.2) * permM σ a y.1 from
      Finset.sum_congr rfl (fun a _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun b _ => by ring))]
    simp only [sum_permM_right]
  rw [lhs, rhs] at this
  exact this.symm

theorem perm_exists (a b a' b' : Fin d) (hab : a ≠ b) (hab' : a' ≠ b') :
    ∃ σ : Equiv.Perm (Fin d), σ a = a' ∧ σ b = b' := by
  set τ1 := Equiv.swap a a'
  set b'' := τ1 b
  have hb'' : b'' ≠ a' := by
    intro h; apply hab; apply τ1.injective
    rw [show τ1 a = a' from Equiv.swap_apply_left a a']; exact h.symm
  refine ⟨Equiv.swap b'' b' * τ1, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply]
    rw [show τ1 a = a' from Equiv.swap_apply_left a a']
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hb'') hab'
  · simp only [Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_left b'' b'

end comm1

section comm1b
variable {d : ℕ}

theorem mul_diagP_apply (N : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (x y : Fin d × Fin d) :
    (N * diagP d) x y = if y.1 = y.2 then N x y else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : y.1 = y.2
  · rw [if_pos h, Finset.sum_eq_single y]
    · simp [diagP, h]
    · intro z _ hz; simp only [diagP]; rw [if_neg (by rintro ⟨_, h'⟩; exact hz h'.symm)]; simp
    · simp
  · rw [if_neg h]; apply Finset.sum_eq_zero; intro z _
    simp only [diagP]; rw [if_neg (by rintro ⟨h1, h'⟩; apply h; rw [h']; exact h1)]; simp

theorem diagP_mul_apply (N : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (x y : Fin d × Fin d) :
    (diagP d * N) x y = if x.1 = x.2 then N x y else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : x.1 = x.2
  · rw [if_pos h, Finset.sum_eq_single x]
    · simp [diagP, h]
    · intro z _ hz; simp only [diagP]; rw [if_neg (by rintro ⟨_, h'⟩; exact hz h')]; simp
    · simp
  · rw [if_neg h]; apply Finset.sum_eq_zero; intro z _
    simp only [diagP]; rw [if_neg (by rintro ⟨h1, _⟩; exact h h1)]; simp

/-- the Householder vector `(3 e₀ + 4 e₁)/5` -/
def hvec5 (i0 i1 : Fin d) : Fin d → ℂ := fun a => if a = i0 then 3 / 5 else if a = i1 then 4 / 5 else 0

/-- the Householder reflection `1 − 2vvᵀ` -/
def house (i0 i1 : Fin d) : Matrix (Fin d) (Fin d) ℂ := 1 - (2 : ℂ) • vecMulVec (hvec5 i0 i1) (hvec5 i0 i1)

theorem hvec5_dot (i0 i1 : Fin d) (h01 : i0 ≠ i1) : hvec5 i0 i1 ⬝ᵥ hvec5 i0 i1 = 1 := by
  have e : ∀ a, hvec5 i0 i1 a * hvec5 i0 i1 a =
      (if a = i0 then (9 / 25 : ℂ) else 0) + (if a = i1 then (16 / 25 : ℂ) else 0) := by
    intro a
    by_cases h0 : a = i0
    · subst h0; simp [hvec5, h01]; norm_num
    · by_cases h1 : a = i1
      · subst h1; simp [hvec5, h0]; norm_num
      · simp [hvec5, h0, h1]
  simp only [dotProduct, e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num

theorem star_hvec5 (i0 i1 : Fin d) : star (hvec5 i0 i1) = hvec5 i0 i1 := by
  funext a
  simp only [hvec5, Pi.star_apply]
  split_ifs
  · rw [show (3 / 5 : ℂ) = ((3 / 5 : ℝ) : ℂ) by push_cast; ring, Complex.star_def, Complex.conj_ofReal]
  · rw [show (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) by push_cast; ring, Complex.star_def, Complex.conj_ofReal]
  · simp

theorem house_mem (i0 i1 : Fin d) (h01 : i0 ≠ i1) : house i0 i1 ∈ unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hs : star (house i0 i1) = house i0 i1 := by
    unfold house
    rw [star_sub, star_one, star_smul, Matrix.star_eq_conjTranspose (vecMulVec _ _),
      Matrix.conjTranspose_vecMulVec, star_hvec5]
    congr 1
    simp
  rw [hs]
  unfold house
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.vecMulVec_mul_vecMulVec, hvec5_dot i0 i1 h01, one_smul]
  rw [show (1 : Matrix (Fin d) (Fin d) ℂ) - (2 : ℂ) • vecMulVec (hvec5 i0 i1) (hvec5 i0 i1) -
      ((2 : ℂ) • vecMulVec (hvec5 i0 i1) (hvec5 i0 i1) - (2 * 2 : ℂ) • vecMulVec (hvec5 i0 i1) (hvec5 i0 i1)) = 1
      by rw [show (2 * 2 : ℂ) = 2 + 2 by norm_num, add_smul]; abel]

theorem comm1 (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (hd : 2 ≤ d)
    (hM : ∀ U ∈ unitaryGroup (Fin d) ℂ, (U ⊗ₖ U) * M = M * (U ⊗ₖ U)) :
    ∃ p s : ℂ, M = p • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + s • flipM d := by
  set i0 : Fin d := ⟨0, by omega⟩
  set i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  set p := M (i0, i1) (i0, i1)
  set s := M (i0, i1) (i1, i0)
  set t := M (i0, i0) (i0, i0)
  have hform : M = p • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + s • flipM d + (t - p - s) • diagP d := by
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, flipM, diagP, smul_eq_mul]
    by_cases hyx : y = x
    · subst hyx
      by_cases hd' : y.1 = y.2
      · have hsw : (y.2, y.1) = y := Prod.ext hd'.symm hd'
        rw [if_pos rfl, if_pos hsw.symm, if_pos ⟨hd', rfl⟩]
        obtain ⟨a, b⟩ := y
        simp only at hd'
        subst hd'
        have := perm_inv M hM (Equiv.swap i0 a) (i0, i0) (i0, i0)
        simp only [Equiv.swap_apply_left] at this
        rw [this]; ring
      · rw [if_pos rfl, if_neg (by intro h; apply hd'; have := congrArg Prod.fst h; simpa using this),
          if_neg (by rintro ⟨h, _⟩; exact hd' h)]
        obtain ⟨σ, h1, h2⟩ := perm_exists i0 i1 y.1 y.2 h01 hd'
        have := perm_inv M hM σ (i0, i1) (i0, i1)
        simp only [h1, h2] at this
        rw [show ((y.1, y.2) : Fin d × Fin d) = y from rfl] at this
        rw [this]; ring
    · by_cases hys : y = (x.2, x.1)
      · have hd' : x.1 ≠ x.2 := by
          intro h; apply hyx; rw [hys]; ext <;> simp [h]
        rw [if_neg (fun h => hyx h.symm), if_pos hys, if_neg (by rintro ⟨_, h⟩; exact hyx h)]
        obtain ⟨σ, h1, h2⟩ := perm_exists i0 i1 x.1 x.2 h01 hd'
        have := perm_inv M hM σ (i0, i1) (i1, i0)
        simp only [h1, h2] at this
        rw [show ((x.1, x.2) : Fin d × Fin d) = x from rfl, ← hys] at this
        rw [this]; ring
      · rw [if_neg (fun h => hyx h.symm), if_neg hys, if_neg (by rintro ⟨_, h⟩; exact hyx h)]
        by_contra hne
        rcases supp_of_comm M hM x y (by simpa using hne) with h | h
        · exact hyx h
        · exact hys h
  -- the Householder reflection forces `t = p + s`
  have hc : t - p - s = 0 := by
    have hR := hM _ (house_mem i0 i1 h01)
    rw [hform] at hR
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, flip_kron] at hR
    have e := congrFun (congrFun hR (i0, i0)) (i0, i1)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_diagP_apply, diagP_mul_apply,
      if_neg h01, if_pos rfl, mul_zero, add_zero] at e
    have hk : (house i0 i1 ⊗ₖ house i0 i1) (i0, i0) (i0, i1) ≠ 0 := by
      rw [kron_apply']
      simp only [house, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, vecMulVec_apply, hvec5,
        if_pos rfl, if_neg (Ne.symm h01), if_neg h01, smul_eq_mul]
      norm_num
    have : (t - p - s) * (house i0 i1 ⊗ₖ house i0 i1) (i0, i0) (i0, i1) = 0 := left_eq_add.mp e
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hk
  refine ⟨p, s, ?_⟩
  rw [hform, hc, zero_smul, add_zero]

end comm1b

/-! ## The commutant of the two-copy local unitaries -/

section comm2
variable {d : ℕ}

/-- `U ⊗ 1` -/
def PA (U : Matrix (Fin d) (Fin d) ℂ) : Matrix (Bip d) (Bip d) ℂ := U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)
/-- `1 ⊗ U` -/
def PB (U : Matrix (Fin d) (Fin d) ℂ) : Matrix (Bip d) (Bip d) ℂ := (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ U

theorem kronPA_mul_apply (U : Matrix (Fin d) (Fin d) ℂ) (M : Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ)
    (X Y : Bip d × Bip d) :
    ((PA U ⊗ₖ PA U) * M) X Y = ∑ a, ∑ b, U X.1.1 a * U X.2.1 b * M ((a, X.1.2), (b, X.2.2)) Y := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  simp only [PA, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try (refine Finset.sum_congr rfl (fun a _ => ?_))
  try (rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true])
  try (refine Finset.sum_congr rfl (fun b _ => by ring))

theorem mul_kronPA_apply (U : Matrix (Fin d) (Fin d) ℂ) (M : Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ)
    (X Y : Bip d × Bip d) :
    (M * (PA U ⊗ₖ PA U)) X Y = ∑ a, ∑ b, M X ((a, Y.1.2), (b, Y.2.2)) * (U a Y.1.1 * U b Y.2.1) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  simp only [PA, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try (refine Finset.sum_congr rfl (fun a _ => ?_))
  try (rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true])
  try (refine Finset.sum_congr rfl (fun b _ => by ring))

theorem kronPB_mul_apply (U : Matrix (Fin d) (Fin d) ℂ) (M : Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ)
    (X Y : Bip d × Bip d) :
    ((PB U ⊗ₖ PB U) * M) X Y = ∑ a, ∑ b, U X.1.2 a * U X.2.2 b * M ((X.1.1, a), (X.2.1, b)) Y := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single X.1.1]
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Fintype.sum_prod_type, Finset.sum_eq_single X.2.1]
    · refine Finset.sum_congr rfl (fun b _ => ?_)
      simp only [PB, Matrix.kroneckerMap_apply, Matrix.one_apply, if_true]; ring
    · intro z2 _ hz2; apply Finset.sum_eq_zero; intro b _
      simp [PB, Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hz2]
    · simp
  · intro z1 _ hz1; apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro z2 _
    simp [PB, Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hz1]
  · simp

theorem mul_kronPB_apply (U : Matrix (Fin d) (Fin d) ℂ) (M : Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ)
    (X Y : Bip d × Bip d) :
    (M * (PB U ⊗ₖ PB U)) X Y = ∑ a, ∑ b, M X ((Y.1.1, a), (Y.2.1, b)) * (U a Y.1.2 * U b Y.2.2) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single Y.1.1]
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Fintype.sum_prod_type, Finset.sum_eq_single Y.2.1]
    · refine Finset.sum_congr rfl (fun b _ => ?_)
      simp only [PB, Matrix.kroneckerMap_apply, Matrix.one_apply, if_true]; ring
    · intro z2 _ hz2; apply Finset.sum_eq_zero; intro b _
      simp [PB, Matrix.kroneckerMap_apply, Matrix.one_apply, hz2]
    · simp
  · intro z1 _ hz1; apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro z2 _
    simp [PB, Matrix.kroneckerMap_apply, Matrix.one_apply, hz1]
  · simp

/-- the `A`-block at fixed `B` indices -/
def blockA (M : Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ) (α β γ δ : Fin d) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun x y => M ((x.1, α), (x.2, β)) ((y.1, γ), (y.2, δ))

/-- the `B`-block at fixed `A` indices -/
def blockB (M : Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ) (a b c e : Fin d) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun z w => M ((a, z.1), (b, z.2)) ((c, w.1), (e, w.2))

theorem blockA_comm (M : Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ)
    (hA : ∀ U ∈ unitaryGroup (Fin d) ℂ, (PA U ⊗ₖ PA U) * M = M * (PA U ⊗ₖ PA U)) (α β γ δ : Fin d) :
    ∀ U ∈ unitaryGroup (Fin d) ℂ, (U ⊗ₖ U) * blockA M α β γ δ = blockA M α β γ δ * (U ⊗ₖ U) := by
  intro U hU
  ext x y
  have := congrFun (congrFun (hA U hU) ((x.1, α), (x.2, β))) ((y.1, γ), (y.2, δ))
  rw [kronPA_mul_apply, mul_kronPA_apply] at this
  rw [kron_mul_apply, mul_kron_apply]
  exact this

theorem blockB_comm (M : Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ)
    (hB : ∀ U ∈ unitaryGroup (Fin d) ℂ, (PB U ⊗ₖ PB U) * M = M * (PB U ⊗ₖ PB U)) (a b c e : Fin d) :
    ∀ U ∈ unitaryGroup (Fin d) ℂ, (U ⊗ₖ U) * blockB M a b c e = blockB M a b c e * (U ⊗ₖ U) := by
  intro U hU
  ext z w
  have := congrFun (congrFun (hB U hU) ((a, z.1), (b, z.2))) ((c, w.1), (e, w.2))
  rw [kronPB_mul_apply, mul_kronPB_apply] at this
  rw [kron_mul_apply, mul_kron_apply]
  exact this

/-- swap of the `A` parts of the two copies -/
def SA2 (d : ℕ) : Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ :=
  fun X Y => if (Y.1.1, Y.2.1) = (X.2.1, X.1.1) ∧ (Y.1.2, Y.2.2) = (X.1.2, X.2.2) then 1 else 0
/-- swap of the `B` parts of the two copies -/
def SB2 (d : ℕ) : Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ :=
  fun X Y => if (Y.1.1, Y.2.1) = (X.1.1, X.2.1) ∧ (Y.1.2, Y.2.2) = (X.2.2, X.1.2) then 1 else 0
/-- swap of the two copies -/
def SAB2 (d : ℕ) : Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ :=
  fun X Y => if (Y.1.1, Y.2.1) = (X.2.1, X.1.1) ∧ (Y.1.2, Y.2.2) = (X.2.2, X.1.2) then 1 else 0

theorem one_two_apply (X Y : Bip d × Bip d) : (1 : Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ) X Y =
    if (Y.1.1, Y.2.1) = (X.1.1, X.2.1) ∧ (Y.1.2, Y.2.2) = (X.1.2, X.2.2) then 1 else 0 := by
  rw [Matrix.one_apply]
  congr 1
  apply propext
  obtain ⟨⟨a, α⟩, ⟨b, β⟩⟩ := X
  obtain ⟨⟨c, γ⟩, ⟨e, δ⟩⟩ := Y
  simp only [Prod.mk.injEq]
  tauto

theorem ite_and_mul (p q : Prop) [Decidable p] [Decidable q] :
    (if p ∧ q then (1 : ℂ) else 0) = (if p then 1 else 0) * (if q then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem comm2 (M : Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ) (hd : 2 ≤ d)
    (hA : ∀ U ∈ unitaryGroup (Fin d) ℂ, (PA U ⊗ₖ PA U) * M = M * (PA U ⊗ₖ PA U))
    (hB : ∀ U ∈ unitaryGroup (Fin d) ℂ, (PB U ⊗ₖ PB U) * M = M * (PB U ⊗ₖ PB U)) :
    ∃ c0 cA cB cAB : ℂ, M = c0 • (1 : Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ) + cA • SA2 d +
      cB • SB2 d + cAB • SAB2 d := by
  set i0 : Fin d := ⟨0, by omega⟩
  set i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  choose p s hps using fun (α β γ δ : Fin d) => comm1 (blockA M α β γ δ) hd (blockA_comm M hA α β γ δ)
  have hM : ∀ (a α b β c γ e δ : Fin d), M ((a, α), (b, β)) ((c, γ), (e, δ)) =
      p α β γ δ * (if (c, e) = (a, b) then 1 else 0) + s α β γ δ * (if (c, e) = (b, a) then 1 else 0) := by
    intro a α b β c γ e δ
    have := congrFun (congrFun (hps α β γ δ) (a, b)) (c, e)
    simp only [blockA, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, flipM, smul_eq_mul] at this
    rw [this]
    simp only [show ((a, b) = (c, e)) ↔ ((c, e) = (a, b)) from ⟨Eq.symm, Eq.symm⟩]
  have hP : (fun z w : Fin d × Fin d => p z.1 z.2 w.1 w.2) = blockB M i0 i1 i0 i1 := by
    funext z w
    simp only [blockB, hM]
    simp [h01]
  have hS : (fun z w : Fin d × Fin d => s z.1 z.2 w.1 w.2) = blockB M i0 i1 i1 i0 := by
    funext z w
    simp only [blockB, hM]
    simp [h01, Ne.symm h01]
  obtain ⟨p1, p2, hp⟩ := comm1 (fun z w : Fin d × Fin d => p z.1 z.2 w.1 w.2) hd
    (by rw [hP]; exact blockB_comm M hB i0 i1 i0 i1)
  obtain ⟨s1, s2, hs⟩ := comm1 (fun z w : Fin d × Fin d => s z.1 z.2 w.1 w.2) hd
    (by rw [hS]; exact blockB_comm M hB i0 i1 i1 i0)
  have hpe : ∀ α β γ δ : Fin d, p α β γ δ =
      p1 * (if (α, β) = (γ, δ) then 1 else 0) + p2 * (if (γ, δ) = (β, α) then 1 else 0) := by
    intro α β γ δ
    have := congrFun (congrFun hp (α, β)) (γ, δ)
    simpa [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, flipM] using this
  have hse : ∀ α β γ δ : Fin d, s α β γ δ =
      s1 * (if (α, β) = (γ, δ) then 1 else 0) + s2 * (if (γ, δ) = (β, α) then 1 else 0) := by
    intro α β γ δ
    have := congrFun (congrFun hs (α, β)) (γ, δ)
    simpa [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, flipM] using this
  refine ⟨p1, s1, p2, s2, ?_⟩
  ext ⟨⟨a, α⟩, ⟨b, β⟩⟩ ⟨⟨c, γ⟩, ⟨e, δ⟩⟩
  rw [hM, hpe, hse]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_two_apply, SA2, SB2, SAB2,
    ite_and_mul]
  have e1 : (if ((α, β) : Fin d × Fin d) = (γ, δ) then (1 : ℂ) else 0) = if (γ, δ) = (α, β) then 1 else 0 := by
    congr 1; apply propext; constructor <;> intro h <;> exact h.symm
  rw [e1]
  ring

end comm2

/-! ## The two-copy twirl over the local unitaries -/

section twirl
variable {d : ℕ}

theorem haarC_mul_left {D : Type} [Fintype D] [DecidableEq D]
    (G : Subgroup (unitaryGroup D ℂ)) (h : unitaryGroup D ℂ) (hh : h ∈ G)
    (f : unitaryGroup D ℂ → ℂ) (hf : Continuous f) :
    ∫ U, f (h * U) ∂(haarProb G) = ∫ U, f U ∂(haarProb G) := by
  unfold haarProb
  have hm : Measurable (Subtype.val : G.topologicalClosure → unitaryGroup D ℂ) := measurable_subtype_coe
  have hm2 : Measurable (fun U : unitaryGroup D ℂ => f (h * U)) :=
    (hf.comp (continuous_const.mul continuous_id)).measurable
  rw [integral_map hm.aemeasurable hm2.aestronglyMeasurable,
    integral_map hm.aemeasurable hf.aestronglyMeasurable]
  let g : G.topologicalClosure := ⟨h, G.le_topologicalClosure hh⟩
  have := MeasureTheory.integral_mul_left_eq_self (μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G.topologicalClosure)) (fun U : G.topologicalClosure => f (U : unitaryGroup D ℂ)) g
  simpa [g] using this

theorem haarProb_isProb' {D : Type} [Fintype D] [DecidableEq D] (G : Subgroup (unitaryGroup D ℂ)) :
    IsProbabilityMeasure (haarProb G) := by
  unfold haarProb
  have h : (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G.topologicalClosure)) Set.univ = 1 := by
    have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G.topologicalClosure))
    simpa using this
  constructor
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
  simpa using h

theorem haarC_congr {D : Type} [Fintype D] [DecidableEq D]
    (G : Subgroup (unitaryGroup D ℂ)) (f g : unitaryGroup D ℂ → ℂ) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ U ∈ G.topologicalClosure, f U = g U) :
    ∫ U, f U ∂(haarProb G) = ∫ U, g U ∂(haarProb G) := by
  unfold haarProb
  have hm : Measurable (Subtype.val : G.topologicalClosure → unitaryGroup D ℂ) := measurable_subtype_coe
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable, integral_map hm.aemeasurable hg.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun x => h x.1 x.2))

/-- `V ⊗ V` -/
def K2 (V : Matrix (Bip d) (Bip d) ℂ) : Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ := V ⊗ₖ V

theorem contV : Continuous (fun V : unitaryGroup (Bip d) ℂ => (V : Matrix (Bip d) (Bip d) ℂ)) :=
  continuous_subtype_val

theorem contK2 : Continuous (fun V : unitaryGroup (Bip d) ℂ => K2 (V : Matrix (Bip d) (Bip d) ℂ)) := by
  refine continuous_pi (fun X => continuous_pi (fun Y => ?_))
  show Continuous (fun V : unitaryGroup (Bip d) ℂ => (V : Matrix (Bip d) (Bip d) ℂ) X.1 Y.1 *
    (V : Matrix (Bip d) (Bip d) ℂ) X.2 Y.2)
  exact (((continuous_apply Y.1).comp ((continuous_apply X.1).comp contV))).mul
    (((continuous_apply Y.2).comp ((continuous_apply X.2).comp contV)))

theorem cont_conj (Y : Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ) :
    Continuous (fun V : unitaryGroup (Bip d) ℂ =>
      K2 (V : Matrix (Bip d) (Bip d) ℂ) * Y * star (K2 (V : Matrix (Bip d) (Bip d) ℂ))) :=
  (contK2.matrix_mul continuous_const).matrix_mul contK2.star

theorem cont_entry {f : unitaryGroup (Bip d) ℂ → Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ}
    (hf : Continuous f) (X Z : Bip d × Bip d) : Continuous (fun V => f V X Z) :=
  (continuous_apply Z).comp ((continuous_apply X).comp hf)

theorem integrableC (f : unitaryGroup (Bip d) ℂ → ℂ) (hf : Continuous f) :
    Integrable f (haarProb (localUnitaries d)) := by
  haveI := haarProb_isProb' (localUnitaries d)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- the two-copy twirl, entrywise -/
noncomputable def twirl (Y : Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ) :
    Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ :=
  Matrix.of fun X Z => ∫ V, (K2 (V : Matrix (Bip d) (Bip d) ℂ) * Y *
    star (K2 (V : Matrix (Bip d) (Bip d) ℂ))) X Z ∂(haarProb (localUnitaries d))

theorem K2_mul (V W : Matrix (Bip d) (Bip d) ℂ) : K2 V * K2 W = K2 (V * W) := by
  unfold K2; rw [← Matrix.mul_kronecker_mul]

theorem twirl_inv (Y : Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ) (W : unitaryGroup (Bip d) ℂ)
    (hW : W ∈ localUnitaries d) :
    K2 (W : Matrix (Bip d) (Bip d) ℂ) * twirl Y * star (K2 (W : Matrix (Bip d) (Bip d) ℂ)) = twirl Y := by
  ext X Z
  set KW := K2 (W : Matrix (Bip d) (Bip d) ℂ)
  have e1 : (KW * twirl Y * star KW) X Z = ∑ A, ∑ B, KW X A * twirl Y A B * star KW B Z := by
    rw [Matrix.mul_apply]; simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [e1]
  simp only [twirl, Matrix.of_apply]
  have e2 : ∀ A B, KW X A * (∫ V, (K2 (V : Matrix (Bip d) (Bip d) ℂ) * Y *
      star (K2 (V : Matrix (Bip d) (Bip d) ℂ))) A B ∂(haarProb (localUnitaries d))) * star KW B Z =
      ∫ V, KW X A * (K2 (V : Matrix (Bip d) (Bip d) ℂ) * Y * star (K2 (V : Matrix (Bip d) (Bip d) ℂ))) A B *
        star KW B Z ∂(haarProb (localUnitaries d)) := by
    intro A B
    rw [← integral_const_mul, ← integral_mul_const]
  simp only [e2]
  have hin : ∀ A, ∑ B, ∫ V, KW X A * (K2 (V : Matrix (Bip d) (Bip d) ℂ) * Y *
      star (K2 (V : Matrix (Bip d) (Bip d) ℂ))) A B * star KW B Z ∂(haarProb (localUnitaries d)) =
      ∫ V, ∑ B, KW X A * (K2 (V : Matrix (Bip d) (Bip d) ℂ) * Y *
      star (K2 (V : Matrix (Bip d) (Bip d) ℂ))) A B * star KW B Z ∂(haarProb (localUnitaries d)) := by
    intro A
    exact (integral_finset_sum _ (fun B _ => integrableC
      (fun V : unitaryGroup (Bip d) ℂ => KW X A * (K2 (V : Matrix (Bip d) (Bip d) ℂ) * Y *
        star (K2 (V : Matrix (Bip d) (Bip d) ℂ))) A B * star KW B Z)
      ((continuous_const.mul (cont_entry (cont_conj Y) A B)).mul continuous_const))).symm
  simp only [hin]
  have hout : ∑ A, ∫ V, ∑ B, KW X A * (K2 (V : Matrix (Bip d) (Bip d) ℂ) * Y *
      star (K2 (V : Matrix (Bip d) (Bip d) ℂ))) A B * star KW B Z ∂(haarProb (localUnitaries d)) =
      ∫ V, ∑ A, ∑ B, KW X A * (K2 (V : Matrix (Bip d) (Bip d) ℂ) * Y *
      star (K2 (V : Matrix (Bip d) (Bip d) ℂ))) A B * star KW B Z ∂(haarProb (localUnitaries d)) :=
    (integral_finset_sum _ (fun A _ => integrableC
      (fun V : unitaryGroup (Bip d) ℂ => ∑ B, KW X A * (K2 (V : Matrix (Bip d) (Bip d) ℂ) * Y *
        star (K2 (V : Matrix (Bip d) (Bip d) ℂ))) A B * star KW B Z)
      (continuous_finset_sum _ (fun B _ =>
        (continuous_const.mul (cont_entry (cont_conj Y) A B)).mul continuous_const)))).symm
  rw [hout]
  have e3 : ∀ V : unitaryGroup (Bip d) ℂ, ∑ A, ∑ B, KW X A * (K2 (V : Matrix (Bip d) (Bip d) ℂ) * Y *
      star (K2 (V : Matrix (Bip d) (Bip d) ℂ))) A B * star KW B Z =
      (K2 ((W * V : unitaryGroup (Bip d) ℂ) : Matrix (Bip d) (Bip d) ℂ) * Y *
        star (K2 ((W * V : unitaryGroup (Bip d) ℂ) : Matrix (Bip d) (Bip d) ℂ))) X Z := by
    intro V
    have : K2 ((W * V : unitaryGroup (Bip d) ℂ) : Matrix (Bip d) (Bip d) ℂ) * Y *
        star (K2 ((W * V : unitaryGroup (Bip d) ℂ) : Matrix (Bip d) (Bip d) ℂ)) =
        KW * (K2 (V : Matrix (Bip d) (Bip d) ℂ) * Y * star (K2 (V : Matrix (Bip d) (Bip d) ℂ))) * star KW := by
      rw [show ((W * V : unitaryGroup (Bip d) ℂ) : Matrix (Bip d) (Bip d) ℂ) =
        (W : Matrix (Bip d) (Bip d) ℂ) * (V : Matrix (Bip d) (Bip d) ℂ) from rfl, ← K2_mul, star_mul]
      simp only [mul_assoc]
      rfl
    rw [this, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp only [e3]
  exact haarC_mul_left (localUnitaries d) W hW
    (fun V => (K2 (V : Matrix (Bip d) (Bip d) ℂ) * Y * star (K2 (V : Matrix (Bip d) (Bip d) ℂ))) X Z)
    (cont_entry (cont_conj Y) X Z)

theorem kron_unit (A B : unitaryGroup (Fin d) ℂ) :
    (A : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (B : Matrix (Fin d) (Fin d) ℂ) ∈ unitaryGroup (Bip d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff.mp A.2, Matrix.mem_unitaryGroup_iff.mp B.2, Matrix.one_kronecker_one]

theorem loc_mem (A B : unitaryGroup (Fin d) ℂ) :
    (⟨_, kron_unit A B⟩ : unitaryGroup (Bip d) ℂ) ∈ localUnitaries d :=
  Subgroup.subset_closure ⟨A, B, rfl⟩

theorem twirl_comm (Y : Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ) (W : unitaryGroup (Bip d) ℂ)
    (hW : W ∈ localUnitaries d) :
    K2 (W : Matrix (Bip d) (Bip d) ℂ) * twirl Y = twirl Y * K2 (W : Matrix (Bip d) (Bip d) ℂ) := by
  have h1 : star (K2 (W : Matrix (Bip d) (Bip d) ℂ)) * K2 (W : Matrix (Bip d) (Bip d) ℂ) = 1 := by
    unfold K2
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp W.2, Matrix.one_kronecker_one]
  calc K2 (W : Matrix (Bip d) (Bip d) ℂ) * twirl Y
      = K2 (W : Matrix (Bip d) (Bip d) ℂ) * twirl Y * (star (K2 (W : Matrix (Bip d) (Bip d) ℂ)) *
          K2 (W : Matrix (Bip d) (Bip d) ℂ)) := by rw [h1, mul_one]
    _ = _ := by rw [← mul_assoc, twirl_inv Y W hW]

theorem twirl_form (Y : Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ) (hd : 2 ≤ d) :
    ∃ c0 cA cB cAB : ℂ, twirl Y = c0 • (1 : Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ) + cA • SA2 d +
      cB • SB2 d + cAB • SAB2 d := by
  apply comm2 _ hd
  · intro U hU
    have := twirl_comm Y ⟨_, kron_unit ⟨U, hU⟩ 1⟩ (loc_mem ⟨U, hU⟩ 1)
    exact this
  · intro U hU
    have := twirl_comm Y ⟨_, kron_unit 1 ⟨U, hU⟩⟩ (loc_mem 1 ⟨U, hU⟩)
    exact this

end twirl

/-! ## Permutation matrices of the two copies; traces against the twirl -/

section perm2
variable {d : ℕ}

/-- the permutation matrix of `f`: `⟨X|P|Y⟩ = [Y = f X]` -/
def pmat (f : Bip d × Bip d → Bip d × Bip d) : Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ :=
  fun X Y => if Y = f X then 1 else 0

def swA (X : Bip d × Bip d) : Bip d × Bip d := ((X.2.1, X.1.2), (X.1.1, X.2.2))
def swB (X : Bip d × Bip d) : Bip d × Bip d := ((X.1.1, X.2.2), (X.2.1, X.1.2))
def swAB (X : Bip d × Bip d) : Bip d × Bip d := (X.2, X.1)

theorem one_eq_pmat : (1 : Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ) = pmat id := by
  ext X Y; simp only [Matrix.one_apply, pmat, id]; congr 1; apply propext; exact eq_comm

theorem SA2_eq : SA2 d = pmat swA := by
  ext X Y; simp only [SA2, pmat, swA]; congr 1; apply propext
  obtain ⟨⟨a, α⟩, ⟨b, β⟩⟩ := X; obtain ⟨⟨c, γ⟩, ⟨e, δ⟩⟩ := Y; simp only [Prod.mk.injEq]; tauto

theorem SB2_eq : SB2 d = pmat swB := by
  ext X Y; simp only [SB2, pmat, swB]; congr 1; apply propext
  obtain ⟨⟨a, α⟩, ⟨b, β⟩⟩ := X; obtain ⟨⟨c, γ⟩, ⟨e, δ⟩⟩ := Y; simp only [Prod.mk.injEq]; tauto

theorem SAB2_eq : SAB2 d = pmat swAB := by
  ext X Y; simp only [SAB2, pmat, swAB]; congr 1; apply propext
  obtain ⟨⟨a, α⟩, ⟨b, β⟩⟩ := X; obtain ⟨⟨c, γ⟩, ⟨e, δ⟩⟩ := Y; simp only [Prod.mk.injEq]; tauto

theorem pmat_mul (f g : Bip d × Bip d → Bip d × Bip d) : pmat f * pmat g = pmat (g ∘ f) := by
  ext X Y
  rw [Matrix.mul_apply, Finset.sum_eq_single (f X)]
  · simp [pmat]
  · intro Z _ hZ; simp [pmat, hZ]
  · simp

theorem mul_pmat_apply (N : Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ) (f : Bip d × Bip d → Bip d × Bip d)
    (hf : ∀ X, f (f X) = X) (X Y : Bip d × Bip d) : (N * pmat f) X Y = N X (f Y) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f Y)]
  · simp [pmat, hf]
  · intro Z _ hZ; simp only [pmat]; rw [if_neg (by intro h; apply hZ; rw [h, hf])]; simp
  · simp

theorem pmat_mul_apply (N : Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ) (f : Bip d × Bip d → Bip d × Bip d)
    (X Y : Bip d × Bip d) : (pmat f * N) X Y = N (f X) Y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f X)]
  · simp [pmat]
  · intro Z _ hZ; simp [pmat, hZ]
  · simp

theorem swA_inv (X : Bip d × Bip d) : swA (swA X) = X := rfl
theorem swB_inv (X : Bip d × Bip d) : swB (swB X) = X := rfl
theorem swAB_inv (X : Bip d × Bip d) : swAB (swAB X) = X := rfl

theorem trace_pmat_id : (pmat (id : Bip d × Bip d → Bip d × Bip d)).trace = (d : ℂ) ^ 4 := by
  simp [Matrix.trace, pmat, Fintype.card_prod]; ring

theorem trace_pmat_swA : (pmat (swA : Bip d × Bip d → Bip d × Bip d)).trace = (d : ℂ) ^ 3 := by
  have hX : ∀ X : Bip d × Bip d, (if X = swA X then (1 : ℂ) else 0) = if X.1.1 = X.2.1 then 1 else 0 := by
    intro X; obtain ⟨⟨a, α⟩, ⟨b, β⟩⟩ := X
    by_cases h : a = b
    · subst h; simp [swA]
    · simp [swA, h]
  simp only [Matrix.trace, Matrix.diag, pmat, hX]
  rw [Fintype.sum_prod_type]
  have inner : ∀ x1 : Bip d, ∑ x2 : Bip d, (if x1.1 = x2.1 then (1 : ℂ) else 0) = d := by
    intro x1; rw [Fintype.sum_prod_type, Finset.sum_comm]; simp
  simp only [inner, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

theorem trace_pmat_swB : (pmat (swB : Bip d × Bip d → Bip d × Bip d)).trace = (d : ℂ) ^ 3 := by
  have hX : ∀ X : Bip d × Bip d, (if X = swB X then (1 : ℂ) else 0) = if X.1.2 = X.2.2 then 1 else 0 := by
    intro X; obtain ⟨⟨a, α⟩, ⟨b, β⟩⟩ := X
    by_cases h : α = β
    · subst h; simp [swB]
    · simp [swB, h]
  simp only [Matrix.trace, Matrix.diag, pmat, hX]
  rw [Fintype.sum_prod_type]
  have inner : ∀ x1 : Bip d, ∑ x2 : Bip d, (if x1.2 = x2.2 then (1 : ℂ) else 0) = d := by
    intro x1; rw [Fintype.sum_prod_type]; simp
  simp only [inner, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

theorem trace_pmat_swAB : (pmat (swAB : Bip d × Bip d → Bip d × Bip d)).trace = (d : ℂ) ^ 2 := by
  have hX : ∀ X : Bip d × Bip d, (if X = swAB X then (1 : ℂ) else 0) = if X.1 = X.2 then 1 else 0 := by
    intro X; obtain ⟨x1, x2⟩ := X; simp only [swAB, Prod.mk.injEq]
    congr 1; apply propext; constructor
    · rintro ⟨h, _⟩; exact h
    · intro h; exact ⟨h, h.symm⟩
  simp only [Matrix.trace, Matrix.diag, pmat, hX]
  rw [Fintype.sum_prod_type]
  have inner : ∀ x1 : Bip d, ∑ x2 : Bip d, (if x1 = x2 then (1 : ℂ) else 0) = 1 := by
    intro x1; simp
  simp only [inner, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- closure elements of the local unitaries are product unitaries -/
theorem closure_prod (V : unitaryGroup (Bip d) ℂ) (hV : V ∈ (localUnitaries d).topologicalClosure) :
    ∃ A B : unitaryGroup (Fin d) ℂ, (V : Matrix (Bip d) (Bip d) ℂ) =
      (A : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (B : Matrix (Fin d) (Fin d) ℂ) := by
  set f : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ → unitaryGroup (Bip d) ℂ :=
    fun p => ⟨_, kron_unit p.1 p.2⟩ with hf
  have hfc : Continuous f := by
    apply Continuous.subtype_mk
    refine continuous_pi (fun X => continuous_pi (fun Y => ?_))
    show Continuous (fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
      (p.1 : Matrix (Fin d) (Fin d) ℂ) X.1 Y.1 * (p.2 : Matrix (Fin d) (Fin d) ℂ) X.2 Y.2)
    have hc1 : Continuous (fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
        (p.1 : Matrix (Fin d) (Fin d) ℂ)) := continuous_subtype_val.comp continuous_fst
    have hc2 : Continuous (fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
        (p.2 : Matrix (Fin d) (Fin d) ℂ)) := continuous_subtype_val.comp continuous_snd
    exact (hc1.matrix_elem X.1 Y.1).mul (hc2.matrix_elem X.2 Y.2)
  have hcl : IsClosed (Set.range f) := (isCompact_range hfc).isClosed
  have hsub : ((localUnitaries d : Subgroup _) : Set (unitaryGroup (Bip d) ℂ)) ⊆ Set.range f := by
    intro W hW
    rw [SetLike.mem_coe, localUnitaries] at hW
    induction hW using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨A, B, h⟩ := hx
      exact ⟨(A, B), Subtype.ext h.symm⟩
    | one => exact ⟨(1, 1), Subtype.ext (by simp [hf])⟩
    | mul a b _ _ ha hb =>
      obtain ⟨⟨A, B⟩, rfl⟩ := ha
      obtain ⟨⟨A', B'⟩, rfl⟩ := hb
      exact ⟨(A * A', B * B'), Subtype.ext (by simp [hf, Matrix.mul_kronecker_mul])⟩
    | inv a _ ha =>
      obtain ⟨⟨A, B⟩, rfl⟩ := ha
      refine ⟨(A⁻¹, B⁻¹), Subtype.ext ?_⟩
      show ((A⁻¹ : unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ ((B⁻¹ : unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) =
        star ((A : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (B : Matrix (Fin d) (Fin d) ℂ))
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]; rfl
  have hV' : V ∈ closure ((localUnitaries d : Subgroup _) : Set (unitaryGroup (Bip d) ℂ)) := by
    rw [← Subgroup.topologicalClosure_coe]; exact hV
  obtain ⟨⟨A, B⟩, hAB⟩ := closure_minimal hsub hcl hV'
  exact ⟨A, B, by rw [← hAB]⟩

theorem K2_pmat_comm (A B : Matrix (Fin d) (Fin d) ℂ) (f : Bip d × Bip d → Bip d × Bip d)
    (hf : ∀ X, f (f X) = X)
    (hK : ∀ X Y, K2 (A ⊗ₖ B) X (f Y) = K2 (A ⊗ₖ B) (f X) Y) :
    K2 (A ⊗ₖ B) * pmat f = pmat f * K2 (A ⊗ₖ B) := by
  ext X Y; rw [mul_pmat_apply _ f hf, pmat_mul_apply, hK]

theorem K2_swA (A B : Matrix (Fin d) (Fin d) ℂ) (X Y : Bip d × Bip d) :
    K2 (A ⊗ₖ B) X (swA Y) = K2 (A ⊗ₖ B) (swA X) Y := by
  simp only [K2, swA, Matrix.kroneckerMap_apply]; ring

theorem K2_swB (A B : Matrix (Fin d) (Fin d) ℂ) (X Y : Bip d × Bip d) :
    K2 (A ⊗ₖ B) X (swB Y) = K2 (A ⊗ₖ B) (swB X) Y := by
  simp only [K2, swB, Matrix.kroneckerMap_apply]; ring

theorem K2_swAB (A B : Matrix (Fin d) (Fin d) ℂ) (X Y : Bip d × Bip d) :
    K2 (A ⊗ₖ B) X (swAB Y) = K2 (A ⊗ₖ B) (swAB X) Y := by
  simp only [K2, swAB, Matrix.kroneckerMap_apply]; ring

theorem trace_twirl (Y : Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ) (f : Bip d × Bip d → Bip d × Bip d)
    (hf : ∀ X, f (f X) = X)
    (hK : ∀ (A B : Matrix (Fin d) (Fin d) ℂ) X Y, K2 (A ⊗ₖ B) X (f Y) = K2 (A ⊗ₖ B) (f X) Y) :
    (twirl Y * pmat f).trace = (Y * pmat f).trace := by
  haveI := haarProb_isProb' (localUnitaries d)
  have e1 : (twirl Y * pmat f).trace = ∫ V, (K2 (V : Matrix (Bip d) (Bip d) ℂ) * Y *
      star (K2 (V : Matrix (Bip d) (Bip d) ℂ)) * pmat f).trace ∂(haarProb (localUnitaries d)) := by
    simp only [Matrix.trace, Matrix.diag, mul_pmat_apply _ f hf, twirl, Matrix.of_apply]
    rw [integral_finset_sum _ (fun X _ => integrableC _ (cont_entry (cont_conj Y) X (f X)))]
  rw [e1]
  rw [haarC_congr (localUnitaries d) _ (fun _ => (Y * pmat f).trace)
    ((cont_conj Y).matrix_mul continuous_const).matrix_trace continuous_const]
  · simp
  · intro V hV
    obtain ⟨A, B, hAB⟩ := closure_prod V hV
    have hc := K2_pmat_comm (A : Matrix (Fin d) (Fin d) ℂ) B f hf (hK A B)
    have hu : star (K2 (V : Matrix (Bip d) (Bip d) ℂ)) * K2 (V : Matrix (Bip d) (Bip d) ℂ) = 1 := by
      unfold K2
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp V.2, Matrix.one_kronecker_one]
    rw [← hAB] at hc
    set K := K2 (V : Matrix (Bip d) (Bip d) ℂ)
    have e : star K * pmat f * K = pmat f := by rw [mul_assoc, ← hc, ← mul_assoc, hu, one_mul]
    calc (K * Y * star K * pmat f).trace = (K * (Y * star K * pmat f)).trace := by simp only [mul_assoc]
      _ = ((Y * star K * pmat f) * K).trace := Matrix.trace_mul_comm _ _
      _ = (Y * (star K * pmat f * K)).trace := by simp only [mul_assoc]
      _ = (Y * pmat f).trace := by rw [e]

end perm2

/-! ## The second-moment formula -/

section moment2
variable {d : ℕ}

theorem trace_kron_pmat_id (M N : Matrix (Bip d) (Bip d) ℂ) :
    ((M ⊗ₖ N) * pmat id).trace = M.trace * N.trace := by
  rw [← one_eq_pmat, Matrix.mul_one, Matrix.trace_kronecker]

theorem trace_kron_swAB (M : Matrix (Bip d) (Bip d) ℂ) :
    ((M ⊗ₖ M) * pmat swAB).trace = (M * M).trace := by
  simp only [Matrix.trace, Matrix.diag, mul_pmat_apply _ swAB swAB_inv, swAB, Matrix.kroneckerMap_apply,
    Matrix.mul_apply, Fintype.sum_prod_type]

theorem trace_kron_swA (M : Matrix (Bip d) (Bip d) ℂ) :
    ((M ⊗ₖ M) * pmat swA).trace = (ptraceB M * ptraceB M).trace := by
  simp only [Matrix.trace, Matrix.diag, mul_pmat_apply _ swA swA_inv, swA, Matrix.kroneckerMap_apply,
    Matrix.mul_apply, ptraceB, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_comm]

theorem trace_kron_swB (M : Matrix (Bip d) (Bip d) ℂ) :
    ((M ⊗ₖ M) * pmat swB).trace = (ptraceA M * ptraceA M).trace := by
  have lhs : ((M ⊗ₖ M) * pmat swB).trace =
      ∑ a, ∑ α, ∑ b, ∑ β, M (a, α) (a, β) * M (b, β) (b, α) := by
    simp only [Matrix.trace, Matrix.diag, mul_pmat_apply _ swB swB_inv, swB, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type]
  have rhs : (ptraceA M * ptraceA M).trace =
      ∑ α, ∑ β, ∑ b, ∑ a, M (a, α) (a, β) * M (b, β) (b, α) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ptraceA, Finset.sum_mul, Finset.mul_sum]
  rw [lhs, rhs, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun β _ => Finset.sum_comm)

theorem comp_AA : (swA ∘ swA : Bip d × Bip d → Bip d × Bip d) = id := rfl
theorem comp_BB : (swB ∘ swB : Bip d × Bip d → Bip d × Bip d) = id := rfl
theorem comp_ABAB : (swAB ∘ swAB : Bip d × Bip d → Bip d × Bip d) = id := rfl
theorem comp_BA : (swB ∘ swA : Bip d × Bip d → Bip d × Bip d) = swAB := rfl
theorem comp_AB : (swA ∘ swB : Bip d × Bip d → Bip d × Bip d) = swAB := rfl
theorem comp_ABA : (swAB ∘ swA : Bip d × Bip d → Bip d × Bip d) = swB := rfl
theorem comp_AAB : (swA ∘ swAB : Bip d × Bip d → Bip d × Bip d) = swB := rfl
theorem comp_ABB : (swAB ∘ swB : Bip d × Bip d → Bip d × Bip d) = swA := rfl
theorem comp_BAB : (swB ∘ swAB : Bip d × Bip d → Bip d × Bip d) = swA := rfl

/-- the four traces of the twirl coefficients -/
theorem twirl_eqs (Y : Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ) (hd : 2 ≤ d) :
    ∃ c0 cA cB cAB : ℂ, twirl Y = c0 • pmat id + cA • pmat swA + cB • pmat swB + cAB • pmat swAB ∧
      (Y * pmat id).trace = c0 * (d : ℂ) ^ 4 + cA * (d : ℂ) ^ 3 + cB * (d : ℂ) ^ 3 + cAB * (d : ℂ) ^ 2 ∧
      (Y * pmat swA).trace = c0 * (d : ℂ) ^ 3 + cA * (d : ℂ) ^ 4 + cB * (d : ℂ) ^ 2 + cAB * (d : ℂ) ^ 3 ∧
      (Y * pmat swB).trace = c0 * (d : ℂ) ^ 3 + cA * (d : ℂ) ^ 2 + cB * (d : ℂ) ^ 4 + cAB * (d : ℂ) ^ 3 ∧
      (Y * pmat swAB).trace = c0 * (d : ℂ) ^ 2 + cA * (d : ℂ) ^ 3 + cB * (d : ℂ) ^ 3 + cAB * (d : ℂ) ^ 4 := by
  obtain ⟨c0, cA, cB, cAB, h⟩ := twirl_form Y hd
  rw [one_eq_pmat, SA2_eq, SB2_eq, SAB2_eq] at h
  refine ⟨c0, cA, cB, cAB, h, ?_, ?_, ?_, ?_⟩
  · rw [← trace_twirl Y id (fun X => rfl) (fun A B X Y => rfl), h]
    simp only [Matrix.add_mul, Matrix.smul_mul, pmat_mul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, Function.comp_id, Function.id_comp, trace_pmat_id, trace_pmat_swA, trace_pmat_swB, trace_pmat_swAB]
  · rw [← trace_twirl Y swA swA_inv K2_swA, h]
    simp only [Matrix.add_mul, Matrix.smul_mul, pmat_mul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, Function.id_comp, Function.comp_id, comp_AA, comp_BB, comp_ABAB, comp_BA, comp_AB, comp_ABA, comp_AAB, comp_ABB, comp_BAB, trace_pmat_id, trace_pmat_swA,
      trace_pmat_swB, trace_pmat_swAB]
    try ring
  · rw [← trace_twirl Y swB swB_inv K2_swB, h]
    simp only [Matrix.add_mul, Matrix.smul_mul, pmat_mul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, Function.id_comp, Function.comp_id, comp_AA, comp_BB, comp_ABAB, comp_BA, comp_AB, comp_ABA, comp_AAB, comp_ABB, comp_BAB, trace_pmat_id, trace_pmat_swA,
      trace_pmat_swB, trace_pmat_swAB]
    try ring
  · rw [← trace_twirl Y swAB swAB_inv K2_swAB, h]
    simp only [Matrix.add_mul, Matrix.smul_mul, pmat_mul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, Function.id_comp, Function.comp_id, comp_AA, comp_BB, comp_ABAB, comp_BA, comp_AB, comp_ABA, comp_AAB, comp_ABB, comp_BAB, trace_pmat_id, trace_pmat_swA,
      trace_pmat_swB, trace_pmat_swAB]
    try ring

/-- `Tr(twirl Y · N) = ∫ Tr((V⊗V) Y (V⊗V)† N)` -/
theorem trace_twirl_mul (Y N : Matrix (Bip d × Bip d) (Bip d × Bip d) ℂ) :
    (twirl Y * N).trace = ∫ V, (K2 (V : Matrix (Bip d) (Bip d) ℂ) * Y *
      star (K2 (V : Matrix (Bip d) (Bip d) ℂ)) * N).trace ∂(haarProb (localUnitaries d)) := by
  have hR : ∀ V : unitaryGroup (Bip d) ℂ, (K2 (V : Matrix (Bip d) (Bip d) ℂ) * Y *
      star (K2 (V : Matrix (Bip d) (Bip d) ℂ)) * N).trace = ∑ X, ∑ Z, (K2 (V : Matrix (Bip d) (Bip d) ℂ) * Y *
      star (K2 (V : Matrix (Bip d) (Bip d) ℂ))) X Z * N Z X := fun V => rfl
  have hL : (twirl Y * N).trace = ∑ X, ∑ Z, twirl Y X Z * N Z X := rfl
  rw [hL]
  simp only [hR]
  have hin : ∀ X, ∑ Z, twirl Y X Z * N Z X =
      ∫ V, ∑ Z, (K2 (V : Matrix (Bip d) (Bip d) ℂ) * Y *
      star (K2 (V : Matrix (Bip d) (Bip d) ℂ))) X Z * N Z X ∂(haarProb (localUnitaries d)) := by
    intro X
    rw [integral_finset_sum _ (fun Z _ => integrableC
      (fun V : unitaryGroup (Bip d) ℂ => (K2 (V : Matrix (Bip d) (Bip d) ℂ) * Y *
        star (K2 (V : Matrix (Bip d) (Bip d) ℂ))) X Z * N Z X)
      ((cont_entry (cont_conj Y) X Z).mul continuous_const))]
    refine Finset.sum_congr rfl (fun Z _ => ?_)
    rw [integral_mul_const]; rfl
  simp only [hin]
  rw [integral_finset_sum _ (fun X _ => integrableC
    (fun V : unitaryGroup (Bip d) ℂ => ∑ Z, (K2 (V : Matrix (Bip d) (Bip d) ℂ) * Y *
      star (K2 (V : Matrix (Bip d) (Bip d) ℂ))) X Z * N Z X)
    (continuous_finset_sum _ (fun Z _ => (cont_entry (cont_conj Y) X Z).mul continuous_const)))]

end moment2

/-! ## The moment formula with explicit coefficients -/

section coeffs
variable {d : ℕ}

def s1 (M : Matrix (Bip d) (Bip d) ℂ) : ℂ := M.trace * M.trace
def sA (M : Matrix (Bip d) (Bip d) ℂ) : ℂ := (ptraceB M * ptraceB M).trace
def sB (M : Matrix (Bip d) (Bip d) ℂ) : ℂ := (ptraceA M * ptraceA M).trace
def sAB (M : Matrix (Bip d) (Bip d) ℂ) : ℂ := (M * M).trace

def al0 (O : Matrix (Bip d) (Bip d) ℂ) : ℂ :=
  (s1 O - sA O / d - sB O / d + sAB O / (d : ℂ) ^ 2) / ((d : ℂ) ^ 2 - 1) ^ 2
def alA (O : Matrix (Bip d) (Bip d) ℂ) : ℂ :=
  (sA O - s1 O / d - sAB O / d + sB O / (d : ℂ) ^ 2) / ((d : ℂ) ^ 2 - 1) ^ 2
def alB (O : Matrix (Bip d) (Bip d) ℂ) : ℂ :=
  (sB O - s1 O / d - sAB O / d + sA O / (d : ℂ) ^ 2) / ((d : ℂ) ^ 2 - 1) ^ 2
def alAB (O : Matrix (Bip d) (Bip d) ℂ) : ℂ :=
  (sAB O - sA O / d - sB O / d + s1 O / (d : ℂ) ^ 2) / ((d : ℂ) ^ 2 - 1) ^ 2

theorem tr_herm_real' {D : Type} [Fintype D] [DecidableEq D] (A ρ : Matrix D D ℂ) (hA : Aᴴ = A)
    (hρ : ρᴴ = ρ) : (A * ρ).trace.im = 0 := by
  have h : star (A * ρ).trace = (A * ρ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA, hρ, Matrix.trace_mul_comm]
  have := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im] at this
  linarith

theorem wexp_sq (O ρ : Matrix (Bip d) (Bip d) ℂ) (hO : Oᴴ = O) (hρ : ρᴴ = ρ) (V : unitaryGroup (Bip d) ℂ) :
    (wexp O V ρ) ^ 2 = ((K2 (V : Matrix (Bip d) (Bip d) ℂ) * (ρ ⊗ₖ ρ) *
      star (K2 (V : Matrix (Bip d) (Bip d) ℂ)) * (O ⊗ₖ O)).trace).re := by
  unfold wexp
  set Vm := (V : Matrix (Bip d) (Bip d) ℂ)
  have hH : (star Vm * O * Vm)ᴴ = star Vm * O * Vm := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose (star Vm),
      star_star, hO, ← Matrix.star_eq_conjTranspose, mul_assoc]
  have him := tr_herm_real' _ _ hH hρ
  have e : (K2 Vm * (ρ ⊗ₖ ρ) * star (K2 Vm) * (O ⊗ₖ O)).trace =
      (star Vm * O * Vm * ρ).trace * (star Vm * O * Vm * ρ).trace := by
    unfold K2
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, ← Matrix.star_eq_conjTranspose,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.trace_kronecker]
    have hc : (Vm * ρ * star Vm * O).trace = (star Vm * O * Vm * ρ).trace := by
      rw [show Vm * ρ * star Vm * O = Vm * (ρ * star Vm * O) by simp only [mul_assoc],
        Matrix.trace_mul_comm, show ρ * star Vm * O * Vm = ρ * (star Vm * O * Vm) by simp only [mul_assoc],
        Matrix.trace_mul_comm]
    rw [hc]
  rw [e, Complex.mul_re, him, mul_zero, sub_zero, sq]

theorem moment_twirl (O ρ : Matrix (Bip d) (Bip d) ℂ) (hO : Oᴴ = O) (hρ : ρᴴ = ρ) :
    weMoment O (localUnitaries d) 2 ρ = (twirl (ρ ⊗ₖ ρ) * (O ⊗ₖ O)).trace.re := by
  unfold weMoment
  simp only [wexp_sq O ρ hO hρ]
  rw [trace_twirl_mul]
  exact integral_re (integrableC _ (((cont_conj (ρ ⊗ₖ ρ)).matrix_mul continuous_const).matrix_trace))

theorem moment2_formula (hd : 2 ≤ d) (O ρ : Matrix (Bip d) (Bip d) ℂ) (hO : Oᴴ = O) (hρ : ρᴴ = ρ) :
    weMoment O (localUnitaries d) 2 ρ =
      (al0 O * s1 ρ + alA O * sA ρ + alB O * sB ρ + alAB O * sAB ρ).re := by
  rw [moment_twirl O ρ hO hρ]
  obtain ⟨c0, cA, cB, cAB, h, e1, e2, e3, e4⟩ := twirl_eqs (ρ ⊗ₖ ρ) hd
  rw [trace_kron_pmat_id] at e1
  rw [trace_kron_swA] at e2
  rw [trace_kron_swB] at e3
  rw [trace_kron_swAB] at e4
  have hT : (twirl (ρ ⊗ₖ ρ) * (O ⊗ₖ O)).trace = c0 * s1 O + cA * sA O + cB * sB O + cAB * sAB O := by
    rw [h]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    rw [Matrix.trace_mul_comm (pmat id), Matrix.trace_mul_comm (pmat swA), Matrix.trace_mul_comm (pmat swB),
      Matrix.trace_mul_comm (pmat swAB), trace_kron_pmat_id, trace_kron_swA, trace_kron_swB,
      trace_kron_swAB]
    rfl
  rw [hT]
  congr 1
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hd1 : (d : ℂ) ^ 2 - 1 ≠ 0 := by
    have : (d : ℂ) ^ 2 ≠ 1 := by
      intro h'; have : ((d ^ 2 : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by push_cast; exact h'
      have := Nat.cast_injective this
      have : 4 ≤ d ^ 2 := by nlinarith
      omega
    exact sub_ne_zero.mpr this
  have e1' : s1 ρ = c0 * (d : ℂ) ^ 4 + cA * (d : ℂ) ^ 3 + cB * (d : ℂ) ^ 3 + cAB * (d : ℂ) ^ 2 := e1
  have e2' : sA ρ = c0 * (d : ℂ) ^ 3 + cA * (d : ℂ) ^ 4 + cB * (d : ℂ) ^ 2 + cAB * (d : ℂ) ^ 3 := e2
  have e3' : sB ρ = c0 * (d : ℂ) ^ 3 + cA * (d : ℂ) ^ 2 + cB * (d : ℂ) ^ 4 + cAB * (d : ℂ) ^ 3 := e3
  have e4' : sAB ρ = c0 * (d : ℂ) ^ 2 + cA * (d : ℂ) ^ 3 + cB * (d : ℂ) ^ 3 + cAB * (d : ℂ) ^ 4 := e4
  unfold al0 alA alB alAB
  rw [e1', e2', e3', e4']
  field_simp
  ring

end coeffs

/-! ## Positivity of the coefficients via test operators -/

section alpha_pos
variable {d : ℕ}

theorem ptraceB_kron (A B : Matrix (Fin d) (Fin d) ℂ) : ptraceB (A ⊗ₖ B) = B.trace • A := by
  ext i j; simp only [ptraceB, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace,
    Matrix.diag, ← Finset.mul_sum, ← Finset.sum_mul]; ring

theorem ptraceA_kron (A B : Matrix (Fin d) (Fin d) ℂ) : ptraceA (A ⊗ₖ B) = A.trace • B := by
  ext i j; simp only [ptraceA, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace,
    Matrix.diag, ← Finset.sum_mul]

theorem s_kron (A B : Matrix (Fin d) (Fin d) ℂ) :
    s1 (A ⊗ₖ B) = (A.trace * B.trace) ^ 2 ∧ sA (A ⊗ₖ B) = B.trace ^ 2 * (A * A).trace ∧
      sB (A ⊗ₖ B) = A.trace ^ 2 * (B * B).trace ∧ sAB (A ⊗ₖ B) = (A * A).trace * (B * B).trace := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold s1; rw [Matrix.trace_kronecker]; ring
  · unfold sA; rw [ptraceB_kron, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]; ring
  · unfold sB; rw [ptraceA_kron, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]; ring
  · unfold sAB; rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

theorem weMoment_nonneg2' (O ρ : Matrix (Bip d) (Bip d) ℂ) : 0 ≤ weMoment O (localUnitaries d) 2 ρ :=
  integral_nonneg (fun U => sq_nonneg _)

/-- the test operator `diag(1, −1, 0, …)` -/
def Zt (i0 i1 : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal (fun k => if k = i0 then 1 else if k = i1 then -1 else 0)

theorem Zt_herm (i0 i1 : Fin d) : (Zt i0 i1)ᴴ = Zt i0 i1 := by
  unfold Zt; rw [Matrix.diagonal_conjTranspose]; congr 1; funext k
  by_cases h0 : k = i0
  · simp [h0]
  · by_cases h1 : k = i1
    · subst h1; simp [h0]
    · simp [h0, h1]

theorem Zt_tr (i0 i1 : Fin d) (h01 : i0 ≠ i1) : (Zt i0 i1).trace = 0 := by
  unfold Zt
  rw [Matrix.trace_diagonal]
  have : ∀ k : Fin d, (if k = i0 then (1 : ℂ) else if k = i1 then -1 else 0) =
      (if k = i0 then 1 else 0) + (if k = i1 then -1 else 0) := by
    intro k; by_cases h0 : k = i0
    · subst h0; simp [h01]
    · simp [h0]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]; ring

theorem Zt_sq (i0 i1 : Fin d) (h01 : i0 ≠ i1) : (Zt i0 i1 * Zt i0 i1).trace = 2 := by
  unfold Zt
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  have : ∀ k : Fin d, (if k = i0 then (1 : ℂ) else if k = i1 then -1 else 0) *
      (if k = i0 then (1 : ℂ) else if k = i1 then -1 else 0) =
      (if k = i0 then 1 else 0) + (if k = i1 then 1 else 0) := by
    intro k; by_cases h0 : k = i0
    · subst h0; simp [h01]
    · by_cases h1 : k = i1
      · subst h1; simp [h0]
      · simp [h0, h1]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]; norm_num

theorem kron_herm (A B : Matrix (Fin d) (Fin d) ℂ) (hA : Aᴴ = A) (hB : Bᴴ = B) : (A ⊗ₖ B)ᴴ = A ⊗ₖ B := by
  rw [Matrix.conjTranspose_kronecker, hA, hB]

theorem alpha_pos (hd : 2 ≤ d) (O : Matrix (Bip d) (Bip d) ℂ) (hO : Oᴴ = O) :
    0 ≤ (alAB O).re ∧ 0 ≤ (alA O).re + (alAB O).re / d ∧ 0 ≤ (alB O).re + (alAB O).re / d := by
  set i0 : Fin d := ⟨0, by omega⟩
  set i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hZ := Zt_herm i0 i1
  have h1 : (1 : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 := Matrix.conjTranspose_one
  have htr1 : (1 : Matrix (Fin d) (Fin d) ℂ).trace = d := by simp
  refine ⟨?_, ?_, ?_⟩
  · have hm := moment2_formula hd O _ hO (kron_herm _ _ hZ hZ)
    obtain ⟨e1, e2, e3, e4⟩ := s_kron (Zt i0 i1) (Zt i0 i1)
    rw [e1, e2, e3, e4, Zt_tr i0 i1 h01, Zt_sq i0 i1 h01] at hm
    have := weMoment_nonneg2' O (Zt i0 i1 ⊗ₖ Zt i0 i1)
    rw [hm] at this
    simp at this
    linarith
  · have hm := moment2_formula hd O _ hO (kron_herm _ _ hZ h1)
    obtain ⟨e1, e2, e3, e4⟩ := s_kron (Zt i0 i1) (1 : Matrix (Fin d) (Fin d) ℂ)
    rw [e1, e2, e3, e4, Zt_tr i0 i1 h01, Zt_sq i0 i1 h01, htr1, Matrix.mul_one, htr1] at hm
    have := weMoment_nonneg2' O (Zt i0 i1 ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))
    rw [hm] at this
    have e : (alA O * ((d : ℂ) ^ 2 * 2) + alAB O * (2 * (d : ℂ))).re =
        2 * (d : ℝ) ^ 2 * ((alA O).re + (alAB O).re / d) := by
      rw [show ((d : ℂ) ^ 2 * 2) = (((d : ℝ) ^ 2 * 2 : ℝ) : ℂ) by push_cast; ring,
        show (2 * (d : ℂ)) = ((2 * (d : ℝ) : ℝ) : ℂ) by push_cast; ring]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      field_simp
      try ring
    have hz : (alA O * ((d : ℂ) ^ 2 * 2) + alAB O * (2 * (d : ℂ))) =
        al0 O * ((0 : ℂ) * d) ^ 2 + alA O * ((d : ℂ) ^ 2 * 2) + alB O * ((0 : ℂ) ^ 2 * d) +
          alAB O * (2 * (d : ℂ)) := by ring
    rw [← hz, e] at this
    have : 0 ≤ (alA O).re + (alAB O).re / d := by
      by_contra hneg; push_neg at hneg
      have : 2 * (d : ℝ) ^ 2 * ((alA O).re + (alAB O).re / d) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hneg
      linarith
    exact this
  · have hm := moment2_formula hd O _ hO (kron_herm _ _ h1 hZ)
    obtain ⟨e1, e2, e3, e4⟩ := s_kron (1 : Matrix (Fin d) (Fin d) ℂ) (Zt i0 i1)
    rw [e1, e2, e3, e4, Zt_tr i0 i1 h01, Zt_sq i0 i1 h01, htr1, Matrix.mul_one, htr1] at hm
    have := weMoment_nonneg2' O ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Zt i0 i1)
    rw [hm] at this
    have e : (alB O * ((d : ℂ) ^ 2 * 2) + alAB O * ((d : ℂ) * 2)).re =
        2 * (d : ℝ) ^ 2 * ((alB O).re + (alAB O).re / d) := by
      rw [show ((d : ℂ) ^ 2 * 2) = (((d : ℝ) ^ 2 * 2 : ℝ) : ℂ) by push_cast; ring,
        show ((d : ℂ) * 2) = (((d : ℝ) * 2 : ℝ) : ℂ) by push_cast; ring]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      field_simp
      try ring
    have hz : (alB O * ((d : ℂ) ^ 2 * 2) + alAB O * ((d : ℂ) * 2)) =
        al0 O * ((d : ℂ) * 0) ^ 2 + alA O * ((0 : ℂ) ^ 2 * d) + alB O * ((d : ℂ) ^ 2 * 2) +
          alAB O * ((d : ℂ) * 2) := by ring
    rw [← hz, e] at this
    by_contra hneg; push_neg at hneg
    have : 2 * (d : ℝ) ^ 2 * ((alB O).re + (alAB O).re / d) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hneg
    linarith

end alpha_pos

/-! ## Positive semidefinite bounds -/

section psd
variable {d : ℕ}

theorem psd_entry {D : Type} [Fintype D] [DecidableEq D] (σ : Matrix D D ℂ) (hσ : σ.PosSemidef) (i j : D) :
    ‖σ i j‖ ^ 2 ≤ (σ i i).re * (σ j j).re := by
  have hs := hσ.submatrix ![i, j]
  have hdet := hs.det_nonneg
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  have hH : σᴴ = σ := hσ.1
  have hji : σ j i = star (σ i j) := by
    have := congrFun (congrFun hH j) i
    rw [Matrix.conjTranspose_apply] at this; exact this.symm
  have hii : (σ i i).im = 0 := by
    have := congrFun (congrFun hH i) i
    rw [Matrix.conjTranspose_apply] at this
    have := congrArg Complex.im this
    rw [Complex.star_def, Complex.conj_im] at this; linarith
  have hjj : (σ j j).im = 0 := by
    have := congrFun (congrFun hH j) j
    rw [Matrix.conjTranspose_apply] at this
    have := congrArg Complex.im this
    rw [Complex.star_def, Complex.conj_im] at this; linarith
  have hre := (Complex.nonneg_iff.mp hdet).1
  rw [hji, Complex.sub_re, Complex.mul_re, Complex.mul_re, hii, hjj] at hre
  simp only [mul_zero, sub_zero, Complex.star_def, Complex.conj_re, Complex.conj_im] at hre
  have hn : ‖σ i j‖ ^ 2 = (σ i j).re * (σ i j).re + (σ i j).im * (σ i j).im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [hn]; nlinarith

theorem diag_le_one {D : Type} [Fintype D] [DecidableEq D] (σ : Matrix D D ℂ) (hσ : σ.PosSemidef)
    (htr : σ.trace = 1) (i : D) : (σ i i).re ≤ 1 := by
  have h0 : ∀ k, 0 ≤ (σ k k).re := fun k => (Complex.nonneg_iff.mp (hσ.diag_nonneg)).1
  have hsum : ∑ k, (σ k k).re = 1 := by
    have := congrArg Complex.re htr
    rw [Matrix.trace, Complex.re_sum] at this; simpa using this
  rw [← hsum]
  exact Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ i)

theorem entry_le_one {D : Type} [Fintype D] [DecidableEq D] (σ : Matrix D D ℂ) (hσ : σ.PosSemidef)
    (htr : σ.trace = 1) (i j : D) : ‖σ i j‖ ≤ 1 := by
  have h := psd_entry σ hσ i j
  have hi := diag_le_one σ hσ htr i
  have hj := diag_le_one σ hσ htr j
  have hi0 : 0 ≤ (σ i i).re := (Complex.nonneg_iff.mp (hσ.diag_nonneg)).1
  have hj0 : 0 ≤ (σ j j).re := (Complex.nonneg_iff.mp (hσ.diag_nonneg)).1
  have : ‖σ i j‖ ^ 2 ≤ 1 := by nlinarith
  nlinarith [norm_nonneg (σ i j)]

theorem purity_le_one {D : Type} [Fintype D] [DecidableEq D] (σ : Matrix D D ℂ) (hσ : σ.PosSemidef)
    (htr : σ.trace = 1) : (σ * σ).trace.re ≤ 1 := by
  have hH : σᴴ = σ := hσ.1
  have e : (σ * σ).trace.re = ∑ i, ∑ j, ‖σ i j‖ ^ 2 := by
    rw [Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    have hji : σ j i = star (σ i j) := by
      have := congrFun (congrFun hH j) i
      rw [Matrix.conjTranspose_apply] at this; exact this.symm
    rw [hji, Complex.star_def, Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
    simp
  have hsum : ∑ k, (σ k k).re = 1 := by
    have := congrArg Complex.re htr
    rw [Matrix.trace, Complex.re_sum] at this; simpa using this
  rw [e]
  calc ∑ i, ∑ j, ‖σ i j‖ ^ 2 ≤ ∑ i, ∑ j, (σ i i).re * (σ j j).re :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => psd_entry σ hσ i j))
    _ = (∑ i, (σ i i).re) * (∑ j, (σ j j).re) := by rw [Finset.sum_mul_sum]
    _ = 1 := by rw [hsum, one_mul]

theorem ptraceB_psd (ρ : Matrix (Bip d) (Bip d) ℂ) (hρ : ρ.PosSemidef) : (ptraceB ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hρ ⊢
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, ptraceB, star_sum]
    refine Finset.sum_congr rfl (fun μ _ => ?_)
    have := congrFun (congrFun hρ.1 (i, μ)) (j, μ)
    rw [Matrix.conjTranspose_apply] at this; exact this
  · set y : Fin d → Bip d → ℂ := fun μ a => if a.2 = μ then x a.1 else 0 with hy0
    have hy : ∀ μ, star (y μ) ⬝ᵥ (ρ *ᵥ y μ) = ∑ i, ∑ j, star (x i) * (ρ (i, μ) (j, μ) * x j) := by
      intro μ
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply, hy0]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_eq_single μ]
      · simp only [if_true]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_eq_single μ]
        · simp
        · intro ν _ hν; simp [hν]
        · simp
      · intro ν _ hν; simp [hν]
      · simp
    have hL : star x ⬝ᵥ (ptraceB ρ *ᵥ x) = ∑ μ, ∑ i, ∑ j, star (x i) * (ρ (i, μ) (j, μ) * x j) := by
      simp only [dotProduct, Matrix.mulVec, ptraceB, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      conv_rhs => rw [Finset.sum_comm]
      try exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun μ _ => by ring))
    rw [hL]
    simp only [← hy]
    exact Finset.sum_nonneg (fun μ _ => hρ.2 _)

theorem ptraceB_tr (ρ : Matrix (Bip d) (Bip d) ℂ) : (ptraceB ρ).trace = ρ.trace := by
  simp [Matrix.trace, ptraceB, Fintype.sum_prod_type]

theorem ptraceA_psd (ρ : Matrix (Bip d) (Bip d) ℂ) (hρ : ρ.PosSemidef) : (ptraceA ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hρ ⊢
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, ptraceA, star_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have := congrFun (congrFun hρ.1 (a, i)) (a, j)
    rw [Matrix.conjTranspose_apply] at this; exact this
  · set y : Fin d → Bip d → ℂ := fun a z => if z.1 = a then x z.2 else 0 with hy0
    have hy : ∀ a, star (y a) ⬝ᵥ (ρ *ᵥ y a) = ∑ μ, ∑ ν, star (x μ) * (ρ (a, μ) (a, ν) * x ν) := by
      intro a
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply, hy0]
      rw [Finset.sum_eq_single a]
      · simp only [if_true]
        refine Finset.sum_congr rfl (fun μ _ => ?_)
        rw [Finset.mul_sum]
        rw [Finset.sum_eq_single a]
        · simp only [if_true]; rw [Finset.mul_sum]
        · intro j _ hj; simp [hj]
        · simp
      · intro i _ hi; simp [hi]
      · simp
    have hL : star x ⬝ᵥ (ptraceA ρ *ᵥ x) = ∑ a, ∑ μ, ∑ ν, star (x μ) * (ρ (a, μ) (a, ν) * x ν) := by
      simp only [dotProduct, Matrix.mulVec, ptraceA, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun μ _ => ?_)
      conv_rhs => rw [Finset.sum_comm]
      try exact Finset.sum_congr rfl (fun ν _ => Finset.sum_congr rfl (fun a _ => by ring))
    rw [hL]
    simp only [← hy]
    exact Finset.sum_nonneg (fun a _ => hρ.2 _)

theorem ptraceA_tr (ρ : Matrix (Bip d) (Bip d) ℂ) : (ptraceA ρ).trace = ρ.trace := by
  simp [Matrix.trace, ptraceA, Fintype.sum_prod_type]
  exact Finset.sum_comm

end psd

/-! ## Boundedness, the product state, the SWAP seed -/

section final1
variable {d : ℕ}

theorem sep_entry (σ : Matrix (Bip d) (Bip d) ℂ) (hσ : σ ∈ sepStates d) (X Y : Bip d) : ‖σ X Y‖ ≤ 1 := by
  have hconv : Convex ℝ {σ : Matrix (Bip d) (Bip d) ℂ | ∀ X Y, ‖σ X Y‖ ≤ 1} := by
    intro x hx y hy a b ha hb hab X Y
    simp only [Matrix.add_apply, Matrix.smul_apply]
    calc ‖a • x X Y + b • y X Y‖ ≤ ‖a • x X Y‖ + ‖b • y X Y‖ := norm_add_le _ _
      _ = a * ‖x X Y‖ + b * ‖y X Y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr; exact hx X Y; exact hy X Y
      _ = 1 := by rw [mul_one, mul_one, hab]
  have hsub : {ρ : Matrix (Bip d) (Bip d) ℂ | ∃ σA σB : Matrix (Fin d) (Fin d) ℂ, IsState σA ∧ IsState σB ∧
      ρ = σA ⊗ₖ σB} ⊆ {σ | ∀ X Y, ‖σ X Y‖ ≤ 1} := by
    rintro ρ ⟨σA, σB, hA, hB, rfl⟩ X Y
    rw [Matrix.kroneckerMap_apply, norm_mul]
    have h1 := entry_le_one σA hA.1 hA.2 X.1 Y.1
    have h2 := entry_le_one σB hB.1 hB.2 X.2 Y.2
    calc ‖σA X.1 Y.1‖ * ‖σB X.2 Y.2‖ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  exact convexHull_min hsub hconv hσ X Y

theorem wexp_bound (O : Matrix (Bip d) (Bip d) ℂ) (V : unitaryGroup (Bip d) ℂ)
    (σ : Matrix (Bip d) (Bip d) ℂ) (hσ : ∀ X Y, ‖σ X Y‖ ≤ 1) :
    |wexp O V σ| ≤ ∑ X : Bip d, ∑ Y : Bip d, ∑ k : Bip d, ∑ l : Bip d, ‖O k l‖ := by
  unfold wexp
  have hV : ∀ a b, ‖(V : Matrix (Bip d) (Bip d) ℂ) a b‖ ≤ 1 := fun a b => entry_norm_bound_of_unitary V.2 a b
  calc |(star (V : Matrix (Bip d) (Bip d) ℂ) * O * (V : Matrix (Bip d) (Bip d) ℂ) * σ).trace.re|
      ≤ ‖(star (V : Matrix (Bip d) (Bip d) ℂ) * O * (V : Matrix (Bip d) (Bip d) ℂ) * σ).trace‖ := Complex.abs_re_le_norm _
    _ = ‖∑ X, ∑ Y, (star (V : Matrix (Bip d) (Bip d) ℂ) * O * (V : Matrix (Bip d) (Bip d) ℂ)) X Y * σ Y X‖ := rfl
    _ ≤ ∑ X, ∑ Y, ‖(star (V : Matrix (Bip d) (Bip d) ℂ) * O * (V : Matrix (Bip d) (Bip d) ℂ)) X Y * σ Y X‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun X _ => norm_sum_le _ _))
    _ ≤ ∑ X, ∑ Y, ∑ k, ∑ l, ‖O k l‖ := by
        refine Finset.sum_le_sum (fun X _ => Finset.sum_le_sum (fun Y _ => ?_))
        rw [norm_mul]
        have hent : ‖(star (V : Matrix (Bip d) (Bip d) ℂ) * O * (V : Matrix (Bip d) (Bip d) ℂ)) X Y‖ ≤
            ∑ k, ∑ l, ‖O k l‖ := by
          have e : (star (V : Matrix (Bip d) (Bip d) ℂ) * O * (V : Matrix (Bip d) (Bip d) ℂ)) X Y =
              ∑ l, (∑ k, star ((V : Matrix (Bip d) (Bip d) ℂ) k X) * O k l) * (V : Matrix (Bip d) (Bip d) ℂ) l Y := by
            simp [Matrix.mul_apply, Matrix.star_apply]
          rw [e]
          calc ‖∑ l, (∑ k, star ((V : Matrix (Bip d) (Bip d) ℂ) k X) * O k l) * (V : Matrix (Bip d) (Bip d) ℂ) l Y‖
              ≤ ∑ l, ‖(∑ k, star ((V : Matrix (Bip d) (Bip d) ℂ) k X) * O k l) * (V : Matrix (Bip d) (Bip d) ℂ) l Y‖ :=
                norm_sum_le _ _
            _ ≤ ∑ l, ∑ k, ‖O k l‖ := by
                refine Finset.sum_le_sum (fun l _ => ?_)
                rw [norm_mul]
                calc ‖∑ k, star ((V : Matrix (Bip d) (Bip d) ℂ) k X) * O k l‖ * ‖(V : Matrix (Bip d) (Bip d) ℂ) l Y‖
                    ≤ (∑ k, ‖O k l‖) * 1 := by
                      apply mul_le_mul _ (hV l Y) (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
                      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
                      rw [norm_mul, norm_star]
                      calc ‖(V : Matrix (Bip d) (Bip d) ℂ) k X‖ * ‖O k l‖ ≤ 1 * ‖O k l‖ :=
                            mul_le_mul_of_nonneg_right (hV k X) (norm_nonneg _)
                        _ = ‖O k l‖ := one_mul _
                  _ = ∑ k, ‖O k l‖ := mul_one _
            _ = ∑ k, ∑ l, ‖O k l‖ := Finset.sum_comm
        calc ‖(star (V : Matrix (Bip d) (Bip d) ℂ) * O * (V : Matrix (Bip d) (Bip d) ℂ)) X Y‖ * ‖σ Y X‖
            ≤ (∑ k, ∑ l, ‖O k l‖) * 1 :=
              mul_le_mul hent (hσ Y X) (norm_nonneg _) (Finset.sum_nonneg (fun _ _ =>
                Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
          _ = ∑ k, ∑ l, ‖O k l‖ := mul_one _

theorem sep_bdd (O : Matrix (Bip d) (Bip d) ℂ) :
    BddAbove ((fun σ => weNorm O (localUnitaries d) 2 σ) '' sepStates d) := by
  haveI := haarProb_isProb' (localUnitaries d)
  set C := ∑ X : Bip d, ∑ Y : Bip d, ∑ k : Bip d, ∑ l : Bip d, ‖O k l‖ with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))))
  refine ⟨C, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  have hb := fun V => wexp_bound O V σ (sep_entry σ hσ)
  have hm : weMoment O (localUnitaries d) 2 σ ≤ C ^ 2 := by
    unfold weMoment
    calc ∫ U, (wexp O U σ) ^ 2 ∂(haarProb (localUnitaries d)) ≤ ∫ _U, C ^ 2 ∂(haarProb (localUnitaries d)) := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun U => sq_nonneg _))
            (integrable_const _) (Filter.Eventually.of_forall (fun U => ?_))
          have := hb U
          simp only
          nlinarith [abs_nonneg (wexp O U σ), sq_abs (wexp O U σ)]
      _ = C ^ 2 := by simp
  show weNorm O (localUnitaries d) 2 σ ≤ C
  unfold weNorm
  calc weMoment O (localUnitaries d) 2 σ ^ ((2 : ℕ) : ℝ)⁻¹ ≤ (C ^ 2) ^ ((2 : ℕ) : ℝ)⁻¹ :=
        Real.rpow_le_rpow (weMoment_nonneg2' O σ) hm (by positivity)
    _ = C := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hC0]
        norm_num

end final1

/-! ## Final assembly -/

section final2
variable {d : ℕ}

theorem ptraceB_herm (ρ : Matrix (Bip d) (Bip d) ℂ) (hρ : ρᴴ = ρ) : (ptraceB ρ)ᴴ = ptraceB ρ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, ptraceB, star_sum]
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  have := congrFun (congrFun hρ (i, μ)) (j, μ)
  rw [Matrix.conjTranspose_apply] at this; exact this

theorem ptraceA_herm (ρ : Matrix (Bip d) (Bip d) ℂ) (hρ : ρᴴ = ρ) : (ptraceA ρ)ᴴ = ptraceA ρ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, ptraceA, star_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have := congrFun (congrFun hρ (a, i)) (a, j)
  rw [Matrix.conjTranspose_apply] at this; exact this

theorem moment_real (hd : 2 ≤ d) (O ρ : Matrix (Bip d) (Bip d) ℂ) (hO : Oᴴ = O) (hρ : ρᴴ = ρ)
    (htr : ρ.trace = 1) :
    weMoment O (localUnitaries d) 2 ρ = (al0 O).re + (alA O).re * (sA ρ).re + (alB O).re * (sB ρ).re +
      (alAB O).re * (sAB ρ).re := by
  rw [moment2_formula hd O ρ hO hρ]
  have h1 : s1 ρ = 1 := by unfold s1; rw [htr, one_mul]
  have hA : (sA ρ).im = 0 := tr_herm_real' _ _ (ptraceB_herm ρ hρ) (ptraceB_herm ρ hρ)
  have hB : (sB ρ).im = 0 := tr_herm_real' _ _ (ptraceA_herm ρ hρ) (ptraceA_herm ρ hρ)
  have hAB : (sAB ρ).im = 0 := tr_herm_real' _ _ hρ hρ
  rw [h1]
  simp only [Complex.add_re, Complex.mul_re, hA, hB, hAB, mul_zero, sub_zero, Complex.one_re,
    Complex.one_im, mul_one]

theorem wn_eq (O : Matrix (Bip d) (Bip d) ℂ) (σ : Matrix (Bip d) (Bip d) ℂ) :
    weNorm O (localUnitaries d) 2 σ = weNormR O (localUnitaries d) 2 σ := by
  unfold weNorm weNormR weMoment weMomentR
  have : ∀ U, (wexp O U σ) ^ (2 : ℝ) = (wexp O U σ) ^ 2 := fun U => Real.rpow_two _
  simp only [this]
  norm_num

theorem thr_eq (O : Matrix (Bip d) (Bip d) ℂ) :
    weThreshold O (localUnitaries d) 2 (sepStates d) = weThresholdR O (localUnitaries d) 2 (sepStates d) := by
  unfold weThreshold weThresholdR
  simp only [wn_eq]

theorem swap_mul_swap : swapOp d * swapOp d = 1 := by
  ext X Y
  rw [Matrix.mul_apply, Finset.sum_eq_single (X.2, X.1)]
  · simp only [swapOp, Matrix.one_apply, true_and, and_self, if_true, one_mul]
    by_cases h : X = Y
    · subst h; simp
    · rw [if_neg, if_neg h]; intro h'; apply h; exact Prod.ext h'.2 h'.1
  · intro Z _ hZ; simp only [swapOp]
    rw [if_neg (by rintro ⟨h1, h2⟩; apply hZ; exact Prod.ext h2.symm h1.symm)]; simp
  · simp

theorem swap_herm : (swapOp d)ᴴ = swapOp d := by
  ext X Y; simp only [Matrix.conjTranspose_apply, swapOp]
  by_cases h : Y.1 = X.2 ∧ Y.2 = X.1
  · rw [if_pos h, if_pos ⟨h.2.symm, h.1.symm⟩, star_one]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.2.symm, h'.1.symm⟩), star_zero]

theorem swap_tr : (swapOp d).trace = d := by
  have e : ∀ X : Bip d, swapOp d X X = if X.1 = X.2 then 1 else 0 := by
    intro X; simp only [swapOp]; by_cases h : X.1 = X.2
    · rw [if_pos ⟨h, h.symm⟩, if_pos h]
    · rw [if_neg (fun h' => h h'.1), if_neg h]
  simp only [Matrix.trace, Matrix.diag, e, Fintype.sum_prod_type]
  simp

theorem ptraceB_swap : ptraceB (swapOp d) = 1 := by
  ext i j; simp only [ptraceB, swapOp, Matrix.one_apply]
  by_cases h : i = j
  · subst h; rw [Finset.sum_eq_single i] <;> simp_all
  · rw [if_neg h]; apply Finset.sum_eq_zero; intro μ _
    rw [if_neg (by rintro ⟨h1, h2⟩; exact h (h1.trans h2))]

theorem ptraceA_swap : ptraceA (swapOp d) = 1 := by
  ext μ ν; simp only [ptraceA, swapOp, Matrix.one_apply]
  by_cases h : μ = ν
  · subst h; rw [Finset.sum_eq_single μ] <;> simp_all
  · rw [if_neg h]; apply Finset.sum_eq_zero; intro i _
    rw [if_neg (by rintro ⟨h1, h2⟩; exact h (h2.trans h1))]

theorem ptraceB_one : ptraceB (1 : Matrix (Bip d) (Bip d) ℂ) = (d : ℂ) • 1 := by
  ext i j; simp only [ptraceB, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Prod.mk.injEq]
  by_cases h : i = j <;> simp [h]

theorem ptraceA_one : ptraceA (1 : Matrix (Bip d) (Bip d) ℂ) = (d : ℂ) • 1 := by
  ext i j; simp only [ptraceA, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Prod.mk.injEq]
  by_cases h : i = j <;> simp [h]

theorem s_swapStd :
    s1 (swapStd d) = ((d : ℂ) ^ 2 - d) ^ 2 ∧ sA (swapStd d) = ((d : ℂ) - 1) ^ 2 * d ∧
      sB (swapStd d) = ((d : ℂ) - 1) ^ 2 * d ∧ sAB (swapStd d) = 2 * (d : ℂ) ^ 2 - 2 * d := by
  have htr1 : (1 : Matrix (Bip d) (Bip d) ℂ).trace = (d : ℂ) ^ 2 := by
    simp [Matrix.trace, Fintype.card_prod]; ring
  have htr1' : (1 : Matrix (Fin d) (Fin d) ℂ).trace = d := by simp
  have hpB : ptraceB (swapStd d) = ((d : ℂ) - 1) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    unfold swapStd
    rw [show ptraceB (1 - swapOp d) = ptraceB (1 : Matrix (Bip d) (Bip d) ℂ) - ptraceB (swapOp d) by
      ext i j; simp [ptraceB, Finset.sum_sub_distrib], ptraceB_one, ptraceB_swap, sub_smul, one_smul]
  have hpA : ptraceA (swapStd d) = ((d : ℂ) - 1) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    unfold swapStd
    rw [show ptraceA (1 - swapOp d) = ptraceA (1 : Matrix (Bip d) (Bip d) ℂ) - ptraceA (swapOp d) by
      ext i j; simp [ptraceA, Finset.sum_sub_distrib], ptraceA_one, ptraceA_swap, sub_smul, one_smul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold s1 swapStd; rw [Matrix.trace_sub, htr1, swap_tr]; ring
  · unfold sA; rw [hpB, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one, Matrix.trace_smul,
      htr1', smul_eq_mul]; ring
  · unfold sB; rw [hpA, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one, Matrix.trace_smul,
      htr1', smul_eq_mul]; ring
  · unfold sAB swapStd
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, swap_mul_swap, Matrix.trace_sub,
      Matrix.trace_sub, Matrix.trace_sub, htr1, swap_tr]; ring

end final2

/-! ## The main argument for `d ≥ 2` -/

section main
variable {d : ℕ}

theorem main_ge2 (hd : 2 ≤ d) (O : Matrix (Bip d) (Bip d) ℂ) (hOh : Oᴴ = O)
    (ρ : Matrix (Bip d) (Bip d) ℂ) (hρ : IsState ρ)
    (hdet : weThreshold O (localUnitaries d) 2 (sepStates d) < weNorm O (localUnitaries d) 2 ρ) :
    weThreshold (swapStd d) (localUnitaries d) 2 (sepStates d) <
      weNorm (swapStd d) (localUnitaries d) 2 ρ := by
  have hρh : ρᴴ = ρ := hρ.1.1
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set i0 : Fin d := ⟨0, by omega⟩
  set σ0 : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun k => if k = i0 then 1 else 0) with hσ0def
  have hσ0 : IsState σ0 := by
    refine ⟨Matrix.PosSemidef.diagonal (fun k => ?_), ?_⟩
    · simp only [Pi.zero_apply]; split_ifs <;> simp
    · rw [hσ0def, Matrix.trace_diagonal]; simp
  have hσ0sq : (σ0 * σ0).trace = 1 := by
    rw [hσ0def, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]; simp
  set σs := σ0 ⊗ₖ σ0 with hσsdef
  have hσs_mem : σs ∈ sepStates d := subset_convexHull ℝ _ ⟨σ0, σ0, hσ0, hσ0, rfl⟩
  have hσs_h : σsᴴ = σs := kron_herm _ _ hσ0.1.1 hσ0.1.1
  have hσs_tr : σs.trace = 1 := by rw [hσsdef, Matrix.trace_kronecker, hσ0.2, one_mul]
  obtain ⟨e1, e2, e3, e4⟩ := s_kron σ0 σ0
  rw [hσ0.2, hσ0sq] at e2 e3
  rw [hσ0sq] at e4
  have mρ := moment_real hd O ρ hOh hρh hρ.2
  have mσ := moment_real hd O σs hOh hσs_h hσs_tr
  rw [e2, e3, e4] at mσ
  norm_num at mσ
  have hC : weNorm O (localUnitaries d) 2 σs ≤ weThreshold O (localUnitaries d) 2 (sepStates d) :=
    le_csSup (sep_bdd O) ⟨σs, hσs_mem, rfl⟩
  have hlt : weNorm O (localUnitaries d) 2 σs < weNorm O (localUnitaries d) 2 ρ := lt_of_le_of_lt hC hdet
  have hmlt : weMoment O (localUnitaries d) 2 σs < weMoment O (localUnitaries d) 2 ρ := by
    unfold weNorm at hlt
    exact (Real.rpow_lt_rpow_iff (weMoment_nonneg2' O σs) (weMoment_nonneg2' O ρ) (by norm_num)).mp hlt
  have hxA : (sA ρ).re ≤ 1 :=
    purity_le_one _ (ptraceB_psd ρ hρ.1) (by rw [ptraceB_tr, hρ.2])
  have hxB : (sB ρ).re ≤ 1 :=
    purity_le_one _ (ptraceA_psd ρ hρ.1) (by rw [ptraceA_tr, hρ.2])
  obtain ⟨p1, p2, p3⟩ := alpha_pos hd O hOh
  set xA := (sA ρ).re
  set xB := (sB ρ).re
  set x := (sAB ρ).re
  set aA := (alA O).re
  set aB := (alB O).re
  set aAB := (alAB O).re
  have hD : 0 < (d : ℝ) * x - xA - xB - d + 2 := by
    rw [mρ, mσ] at hmlt
    by_contra hneg
    push_neg at hneg
    have h1 : aA * (xA - 1) ≤ -(aAB / d) * (xA - 1) := by nlinarith
    have h2 : aB * (xB - 1) ≤ -(aAB / d) * (xB - 1) := by nlinarith
    have h3 : aAB / d * ((d : ℝ) * x - xA - xB - d + 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg p1 hdpos.le) hneg
    have h4 : aAB * (x - 1) - aAB / d * (xA - 1) - aAB / d * (xB - 1) =
        aAB / d * ((d : ℝ) * x - xA - xB - d + 2) := by field_simp; ring
    nlinarith
  -- the SWAP seed
  have hS : (swapStd d)ᴴ = swapStd d := by
    unfold swapStd; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, swap_herm]
  have mS := moment_real hd (swapStd d) ρ hS hρh hρ.2
  obtain ⟨f1, f2, f3, f4⟩ := s_swapStd (d := d)
  have hd1 : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hd1c : (d : ℂ) ^ 2 - 1 ≠ 0 := by
    intro h; apply hd1; exact_mod_cast h
  have hd0c : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hdp1 : (d : ℝ) + 1 ≠ 0 := by linarith
  have hdp1c : (d : ℂ) + 1 ≠ 0 := by
    intro h; apply hdp1; exact_mod_cast h
  have g0 : al0 (swapStd d) = ((((d : ℝ) - 1) / ((d : ℝ) + 1) - 1 / ((d : ℝ) ^ 2 - 1) +
      2 / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by
    unfold al0; rw [f1, f2, f3, f4]; push_cast; field_simp; ring
  have gA : alA (swapStd d) = ((-1 / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by
    unfold alA; rw [f1, f2, f3, f4]; push_cast; field_simp; ring
  have gB : alB (swapStd d) = ((-1 / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by
    unfold alB; rw [f1, f2, f3, f4]; push_cast; field_simp; ring
  have gAB : alAB (swapStd d) = ((1 / ((d : ℝ) ^ 2 - 1) : ℝ) : ℂ) := by
    unfold alAB; rw [f1, f2, f3, f4]; push_cast; field_simp; ring
  rw [g0, gA, gB, gAB] at mS
  simp only [Complex.ofReal_re] at mS
  have hmS : ((d : ℝ) - 1) / ((d : ℝ) + 1) < weMoment (swapStd d) (localUnitaries d) 2 ρ := by
    rw [mS]
    have : ((d : ℝ) - 1) / ((d : ℝ) + 1) - 1 / ((d : ℝ) ^ 2 - 1) + 2 / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) +
        -1 / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) * xA + -1 / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) * xB +
        1 / ((d : ℝ) ^ 2 - 1) * x - ((d : ℝ) - 1) / ((d : ℝ) + 1) =
        ((d : ℝ) * x - xA - xB - d + 2) / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) := by
      field_simp; ring
    have hpos : 0 < ((d : ℝ) * x - xA - xB - d + 2) / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) := by
      apply div_pos hD; apply mul_pos hdpos; nlinarith
    linarith
  -- the SWAP threshold from Theorem 10
  have hthr : weThreshold (swapStd d) (localUnitaries d) 2 (sepStates d) =
      Real.sqrt (((d : ℝ) - 1) / ((d : ℝ) + 1)) := by
    rw [thr_eq]; exact (theorem_10 d (by omega)).2.2.1
  rw [hthr]
  unfold weNorm
  rw [Real.sqrt_eq_rpow, show ((2 : ℕ) : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num]
  have hq0 : 0 ≤ ((d : ℝ) - 1) / ((d : ℝ) + 1) := div_nonneg (by linarith) (by linarith)
  exact Real.rpow_lt_rpow hq0 hmS (by norm_num)

end main

end WitnessExpansion

open WitnessExpansion
/-- **Theorem 11** (optimal seed operator of the WE 2-criterion for entanglement),
arXiv:2606.27105v1, p. 31. For every Hermitian operator `O` on `H_A ⊗ H_B` and every state `ρ`, if
the WE 2-criterion built from `O` detects `ρ`, so does the one built from `S̃ = I − S` (C42). The
2-norm of a Hermitian seed is `(E_U[Tr(U†OUρ)²])^{1/2}` (natural square, Eq. (9)). -/
theorem solution (d : ℕ) (O : Matrix (Bip d) (Bip d) ℂ) (hO : O.IsHermitian)
    (ρ : Matrix (Bip d) (Bip d) ℂ) (hρ : IsState ρ)
    (hdet : weThreshold O (localUnitaries d) 2 (sepStates d) < weNorm O (localUnitaries d) 2 ρ) :
    weThreshold (swapStd d) (localUnitaries d) 2 (sepStates d) <
      weNorm (swapStd d) (localUnitaries d) 2 ρ := by
  have hOh : Oᴴ = O := hO
  rcases Nat.lt_or_ge d 2 with hd | hd
  · exfalso
    interval_cases d
    · have h := hρ.2
      rw [Matrix.trace] at h
      simp at h
    · have hmem : ρ ∈ sepStates 1 := by
        apply subset_convexHull
        refine ⟨1, 1, ⟨Matrix.PosSemidef.one, by simp⟩, ⟨Matrix.PosSemidef.one, by simp⟩, ?_⟩
        have htr := hρ.2
        ext X Y
        have hXY : X = Y := Subsingleton.elim X Y
        subst hXY
        have hX : X = ((0 : Fin 1), (0 : Fin 1)) := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
        rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one]
        rw [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one] at htr
        rw [hX]; exact htr
      have := le_csSup (sep_bdd O) ⟨ρ, hmem, rfl⟩
      exact absurd hdet (not_lt.mpr this)
  · exact main_ge2 hd O hOh ρ hρ hdet
