-- Prove2me | solution 1 for EntAssistOneWay.Separation.lemma_6_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:49:22.796045+00:00
-- url     : https://prove2.me/submissions/313c22ee-6718-4214-9c93-f5fc349fb089

import Definitions.hex_2a.hex_4a.Def_EntAssistOneWay_Separation_Heisenberg

open scoped BigOperators
open Classical
set_option autoImplicit false

open EntAssistOneWay.Separation

namespace L62

variable {m : ℕ}

@[simp] lemma mul_u (a b : Heisenberg m) : (a * b).u = a.u + b.u := rfl
@[simp] lemma mul_v (a b : Heisenberg m) : (a * b).v = a.v + b.v := rfl
@[simp] lemma mul_w (a b : Heisenberg m) : (a * b).w = a.w + b.w + ∑ i, a.u i * b.v i := rfl
@[simp] lemma one_u : (1 : Heisenberg m).u = 0 := rfl
@[simp] lemma one_v : (1 : Heisenberg m).v = 0 := rfl
@[simp] lemma one_w : (1 : Heisenberg m).w = 0 := rfl
@[simp] lemma inv_u (a : Heisenberg m) : (a⁻¹).u = -a.u := rfl
@[simp] lemma inv_v (a : Heisenberg m) : (a⁻¹).v = -a.v := rfl
@[simp] lemma zeta_u : (heisenbergZeta m).u = 0 := rfl
@[simp] lemma zeta_v : (heisenbergZeta m).v = 0 := rfl
@[simp] lemma zeta_w : (heisenbergZeta m).w = 1 := rfl

lemma zeta_pow (n : ℕ) : (heisenbergZeta m) ^ n = ⟨0, 0, (n : ZMod 3)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    ext <;> simp

lemma central_elt (s : ZMod 3) : (⟨0, 0, s⟩ : Heisenberg m) = (heisenbergZeta m) ^ s.val := by
  rw [zeta_pow, ZMod.natCast_zmod_val]

lemma zeta_comm (x : Heisenberg m) : heisenbergZeta m * x = x * heisenbergZeta m := by
  ext <;> simp [add_comm]

lemma zeta_cube : (heisenbergZeta m) ^ 3 = 1 := by
  rw [zeta_pow]; ext <;> simp; rfl

/-- commutation for an element with nonzero `u`-part -/
lemma comm_u (k : Heisenberg m) (i : Fin m) :
    k * ⟨0, Pi.single i 1, 0⟩ = ⟨0, 0, k.u i⟩ * (⟨0, Pi.single i 1, 0⟩ * k) := by
  ext j
  · simp
  · simp [add_comm]
  · simp [Pi.single_apply]; ring

/-- commutation for an element with zero `u`-part -/
lemma comm_v (k : Heisenberg m) (hk : k.u = 0) (i : Fin m) :
    ⟨Pi.single i 1, 0, 0⟩ * k = ⟨0, 0, k.v i⟩ * (k * ⟨Pi.single i 1, 0, 0⟩) := by
  ext j
  · simp [hk]
  · simp
  · simp [Pi.single_apply, hk]; ring


section Rep

variable {d : ℕ} (ρ : Heisenberg m →* Matrix.GeneralLinearGroup (Fin d) ℂ)

/-- the matrix of a group element -/
noncomputable def R (g : Heisenberg m) : Matrix (Fin d) (Fin d) ℂ := ((ρ g : Matrix.GeneralLinearGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)

lemma R_mul (a b : Heisenberg m) : R ρ (a * b) = R ρ a * R ρ b := by
  simp [R, map_mul, Units.val_mul]

lemma R_one : R ρ (1 : Heisenberg m) = 1 := by
  simp [R]

lemma R_inv_mul (h : Heisenberg m) : R ρ h * R ρ h⁻¹ = 1 := by
  rw [← R_mul, mul_inv_cancel, R_one]

lemma Z_comm (x : Heisenberg m) : R ρ (heisenbergZeta m) * R ρ x = R ρ x * R ρ (heisenbergZeta m) := by
  rw [← R_mul, ← R_mul, zeta_comm]

lemma Zpow_comm (n : ℕ) (x : Heisenberg m) :
    R ρ (heisenbergZeta m) ^ n * R ρ x = R ρ x * R ρ (heisenbergZeta m) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_assoc, Z_comm, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

lemma R_central (s : ZMod 3) : R ρ (⟨0, 0, s⟩ : Heisenberg m) = R ρ (heisenbergZeta m) ^ s.val := by
  rw [central_elt]
  simp [R, map_pow, Units.val_pow_eq_pow_val]

lemma Z_cube : R ρ (heisenbergZeta m) ^ 3 = 1 := by
  rw [show R ρ (heisenbergZeta m) ^ 3 = R ρ ((heisenbergZeta m) ^ 3) by
    simp [R, map_pow, Units.val_pow_eq_pow_val], zeta_cube, R_one]

/-- the spectral projection -/
noncomputable def P (c : ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (1/3 : ℂ) • (1 + c ^ 2 • R ρ (heisenbergZeta m) + c • R ρ (heisenbergZeta m) ^ 2)

lemma P_comm (c : ℂ) (x : Heisenberg m) : P ρ c * R ρ x = R ρ x * P ρ c := by
  unfold P
  rw [Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  rw [add_mul, add_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, Z_comm, Zpow_comm, Matrix.one_mul, Matrix.mul_one]

lemma Z_P (c : ℂ) (hc : c ^ 3 = 1) :
    R ρ (heisenbergZeta m) * P ρ c = c • P ρ c := by
  unfold P
  set Z := R ρ (heisenbergZeta m)
  have hZ : Z ^ 3 = 1 := Z_cube ρ
  rw [Matrix.mul_smul, smul_comm]
  congr 1
  rw [mul_add, mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul]
  have h2 : Z * Z = Z ^ 2 := by rw [sq]
  have h3 : Z * Z ^ 2 = 1 := by rw [← pow_succ', hZ]
  rw [h2, h3, smul_add, smul_add, smul_smul, smul_smul, ← pow_succ', hc, one_smul]
  rw [show c * c = c ^ 2 by ring]
  abel

lemma Zpow_P (c : ℂ) (hc : c ^ 3 = 1) (n : ℕ) :
    R ρ (heisenbergZeta m) ^ n * P ρ c = c ^ n • P ρ c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, Z_P ρ c hc, smul_smul, pow_succ, mul_comm]

lemma P_idem (c : ℂ) (hc : c ^ 3 = 1) : P ρ c * P ρ c = P ρ c := by
  set Z := R ρ (heisenbergZeta m) with hZdef
  have h1 : Z ^ 2 * P ρ c = c ^ 2 • P ρ c := Zpow_P ρ c hc 2
  have h0 : Z * P ρ c = c • P ρ c := Z_P ρ c hc
  have hdef : P ρ c = (1/3 : ℂ) • (1 + c ^ 2 • Z + c • Z ^ 2) := rfl
  have e3 : (1/3 : ℂ) * (1 + c ^ 2 * c + c * c ^ 2) = 1 := by
    have e : c ^ 2 * c = c ^ 3 := by ring
    have e' : c * c ^ 2 = c ^ 3 := by ring
    rw [e, e', hc]; norm_num
  calc P ρ c * P ρ c = ((1/3 : ℂ) • (1 + c ^ 2 • Z + c • Z ^ 2)) * P ρ c := by rw [← hdef]
    _ = (1/3 : ℂ) • (P ρ c + c ^ 2 • (Z * P ρ c) + c • (Z ^ 2 * P ρ c)) := by
        rw [Matrix.smul_mul, add_mul, add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul]
    _ = ((1/3 : ℂ) * (1 + c ^ 2 * c + c * c ^ 2)) • P ρ c := by
        rw [h0, h1, smul_smul, smul_smul, ← smul_smul (1/3 : ℂ), add_smul, add_smul, one_smul]
    _ = P ρ c := by rw [e3, one_smul]

lemma P_sum (ω : ℂ) (hω : IsPrimitiveRoot ω 3) : P ρ 1 + P ρ ω + P ρ (ω ^ 2) = 1 := by
  unfold P
  set Z := R ρ (heisenbergZeta m)
  have hs : 1 + ω + ω ^ 2 = 0 := by
    have := hω.geom_sum_eq_zero (by norm_num)
    simpa [Finset.sum_range_succ] using this
  have h3 : ω ^ 3 = 1 := hω.pow_eq_one
  have h4 : (ω ^ 2) ^ 2 = ω := by
    rw [← pow_mul, show 2 * 2 = 3 + 1 by norm_num, pow_add, h3, one_mul, pow_one]
  rw [h4, ← smul_add, ← smul_add]
  have : (1 + (1 : ℂ) ^ 2 • Z + (1 : ℂ) • Z ^ 2) + (1 + ω ^ 2 • Z + ω • Z ^ 2) +
      (1 + ω • Z + ω ^ 2 • Z ^ 2) = (3 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
        (1 + ω + ω ^ 2) • Z + (1 + ω + ω ^ 2) • Z ^ 2 := by
    simp only [one_pow, one_smul, add_smul]
    rw [show (3 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = 1 + 1 + 1 by
      rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]]
    abel
  rw [this, hs, zero_smul, zero_smul, add_zero, add_zero, smul_smul]
  norm_num

lemma exists_P (ω : ℂ) (hω : IsPrimitiveRoot ω 3) (hρ : ρ (heisenbergZeta m) ≠ 1) :
    ∃ c : ℂ, c ^ 3 = 1 ∧ c ≠ 1 ∧ P ρ c ≠ 0 := by
  have h3 : ω ^ 3 = 1 := hω.pow_eq_one
  by_contra hcon
  push Not at hcon
  have hP1 : P ρ ω = 0 := hcon ω h3 (hω.ne_one (by norm_num))
  have hP2 : P ρ (ω ^ 2) = 0 := hcon (ω ^ 2) (by rw [← pow_mul, show 2 * 3 = 3 * 2 by norm_num, pow_mul, h3, one_pow])
    (hω.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))
  have hsum := P_sum ρ ω hω
  rw [hP1, hP2, add_zero, add_zero] at hsum
  -- Z = Z * P 1 = 1 • P 1 = 1
  have hZ := Z_P ρ 1 (by norm_num)
  rw [hsum, Matrix.mul_one, one_smul] at hZ
  apply hρ
  ext1
  simpa [R] using hZ

lemma trace_P_ne (c : ℂ) (hc : c ^ 3 = 1) (hP : P ρ c ≠ 0) : (P ρ c).trace ≠ 0 := by
  intro htr
  have hidem : IsIdempotentElem (Matrix.toLin' (P ρ c)) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, P_idem ρ c hc]
  have h0 : LinearMap.trace ℂ (Fin d → ℂ) (Matrix.toLin' (P ρ c)) = 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin d)), LinearMap.toMatrix_eq_toMatrix',
      LinearMap.toMatrix'_toLin']
    exact htr
  have := (LinearMap.IsIdempotentElem.trace_eq_zero_iff hidem).mp h0
  apply hP
  have h2 := congrArg LinearMap.toMatrix' this
  rw [LinearMap.toMatrix'_toLin'] at h2
  rw [h2]; simp


lemma cpow_ne_one (c : ℂ) (hc3 : c ^ 3 = 1) (hc1 : c ≠ 1) (t : ZMod 3) (ht : t ≠ 0) :
    c ^ t.val ≠ 1 := by
  have hv : t.val < 3 := ZMod.val_lt t
  have hv0 : t.val ≠ 0 := by
    intro h; apply ht; rwa [ZMod.val_eq_zero] at h
  intro hcon
  interval_cases hval : t.val
  · exact hv0 rfl
  · exact hc1 (by simpa using hcon)
  · apply hc1
    have : c = c ^ 3 / c ^ 2 := by field_simp [show c ≠ 0 from fun h => by simp [h] at hc3]
    rw [this, hc3, hcon]; norm_num

lemma trace_zero_u (c : ℂ) (hc3 : c ^ 3 = 1) (hc1 : c ≠ 1) (k : Heisenberg m) (i : Fin m)
    (hi : k.u i ≠ 0) : (R ρ k * P ρ c).trace = 0 := by
  set h : Heisenberg m := ⟨0, Pi.single i 1, 0⟩ with hhdef
  set s := (k.u i).val with hsdef
  set Z := R ρ (heisenbergZeta m) with hZdef
  set Q := P ρ c with hQdef
  have hcomm : R ρ k * R ρ h = Z ^ s * (R ρ h * R ρ k) := by
    rw [← R_mul, comm_u k i, R_mul, R_central, R_mul]
  have hcs : c ^ s ≠ 1 := cpow_ne_one c hc3 hc1 _ hi
  have hQh : Q * R ρ h = R ρ h * Q := P_comm ρ c h
  have hZh : R ρ h⁻¹ * Z ^ s = Z ^ s * R ρ h⁻¹ := (Zpow_comm ρ s h⁻¹).symm
  have hQZ : Q * Z ^ s = c ^ s • Q := by
    rw [← R_central, P_comm, R_central, Zpow_P ρ c hc3]
  have key : (R ρ k * Q).trace = c ^ s * (R ρ k * Q).trace := by
    calc (R ρ k * Q).trace = (R ρ k * Q * (R ρ h * R ρ h⁻¹)).trace := by
          rw [R_inv_mul, Matrix.mul_one]
      _ = (R ρ k * R ρ h * Q * R ρ h⁻¹).trace := by
          rw [← Matrix.mul_assoc, Matrix.mul_assoc (R ρ k) Q, hQh, ← Matrix.mul_assoc]
      _ = (Z ^ s * (R ρ h * R ρ k) * Q * R ρ h⁻¹).trace := by rw [hcomm]
      _ = (R ρ h⁻¹ * (Z ^ s * (R ρ h * R ρ k) * Q)).trace := by rw [Matrix.trace_mul_comm]
      _ = (Z ^ s * (R ρ h⁻¹ * R ρ h) * R ρ k * Q).trace := by
          simp only [← Matrix.mul_assoc]; rw [hZh]
      _ = (Z ^ s * R ρ k * Q).trace := by
          rw [← R_mul ρ h⁻¹ h, inv_mul_cancel, R_one, Matrix.mul_one]
      _ = (R ρ k * Q * Z ^ s).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = c ^ s * (R ρ k * Q).trace := by
          rw [Matrix.mul_assoc, hQZ, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have h0 : (1 - c ^ s) * (R ρ k * Q).trace = 0 := by
    rw [sub_mul, one_mul, ← key, sub_self]
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact absurd (sub_eq_zero.mp h1).symm hcs
  · exact h1

lemma trace_zero_v (c : ℂ) (hc3 : c ^ 3 = 1) (hc1 : c ≠ 1) (k : Heisenberg m) (hk : k.u = 0)
    (i : Fin m) (hi : k.v i ≠ 0) : (R ρ k * P ρ c).trace = 0 := by
  set h : Heisenberg m := ⟨Pi.single i 1, 0, 0⟩ with hhdef
  set s := (k.v i).val with hsdef
  set Z := R ρ (heisenbergZeta m) with hZdef
  set Q := P ρ c with hQdef
  have hcomm : R ρ h * R ρ k = Z ^ s * (R ρ k * R ρ h) := by
    rw [← R_mul, comm_v k hk i, R_mul, R_central, R_mul]
  have hcs : c ^ s ≠ 1 := cpow_ne_one c hc3 hc1 _ hi
  have hQh : Q * R ρ h = R ρ h * Q := P_comm ρ c h
  have hZh : R ρ h⁻¹ * Z ^ s = Z ^ s * R ρ h⁻¹ := (Zpow_comm ρ s h⁻¹).symm
  have hZh' : R ρ h * Z ^ s = Z ^ s * R ρ h := (Zpow_comm ρ s h).symm
  have hQZ : Q * Z ^ s = c ^ s • Q := by
    rw [← R_central, P_comm, R_central, Zpow_P ρ c hc3]
  have hinv : R ρ h⁻¹ * R ρ h = 1 := by rw [← R_mul, inv_mul_cancel, R_one]
  have key : (R ρ k * Q).trace = c ^ s * (R ρ k * Q).trace := by
    calc (R ρ k * Q).trace = (R ρ h⁻¹ * R ρ h * R ρ k * Q).trace := by
          rw [hinv, Matrix.one_mul]
      _ = (R ρ h⁻¹ * (Z ^ s * (R ρ k * R ρ h)) * Q).trace := by
          rw [Matrix.mul_assoc (R ρ h⁻¹) (R ρ h), hcomm]
      _ = (Z ^ s * R ρ h⁻¹ * R ρ k * (Q * R ρ h)).trace := by
          rw [hQh]; simp only [← Matrix.mul_assoc]; rw [hZh]
      _ = (R ρ h * (Z ^ s * R ρ h⁻¹ * R ρ k * Q)).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = (Z ^ s * (R ρ h * R ρ h⁻¹) * R ρ k * Q).trace := by
          simp only [← Matrix.mul_assoc]; rw [hZh']
      _ = (Z ^ s * R ρ k * Q).trace := by
          rw [R_inv_mul, Matrix.mul_one]
      _ = (R ρ k * Q * Z ^ s).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = c ^ s * (R ρ k * Q).trace := by
          rw [Matrix.mul_assoc, hQZ, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have h0 : (1 - c ^ s) * (R ρ k * Q).trace = 0 := by
    rw [sub_mul, one_mul, ← key, sub_self]
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact absurd (sub_eq_zero.mp h1).symm hcs
  · exact h1

theorem gap (hρ : ρ (heisenbergZeta m) ≠ 1) : 3 ^ m ≤ d := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)) with hωdef
  have hω : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  obtain ⟨c, hc3, hc1, hP⟩ := exists_P ρ ω hω hρ
  have htr := trace_P_ne ρ c hc3 hP
  have hkey : ∀ k : Heisenberg m, (k.u ≠ 0 ∨ k.v ≠ 0) → (R ρ k * P ρ c).trace = 0 := by
    intro k hk
    by_cases hu : k.u = 0
    · have hv : k.v ≠ 0 := hk.resolve_left (not_not.mpr hu)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      exact trace_zero_v ρ c hc3 hc1 k hu i hi
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
      exact trace_zero_u ρ c hc3 hc1 k i hi
  have hli : LinearIndependent ℂ
      (fun uv : (Fin m → ZMod 3) × (Fin m → ZMod 3) => R ρ (⟨uv.1, uv.2, 0⟩ : Heisenberg m)) := by
    rw [Fintype.linearIndependent_iff]
    intro coef hsum uv0
    set g0 : Heisenberg m := ⟨uv0.1, uv0.2, 0⟩ with hg0
    have h1 := congrArg (fun X => (R ρ g0⁻¹ * X * P ρ c).trace) hsum
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_sum, Matrix.trace_smul, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero,
      smul_eq_mul] at h1
    rw [Finset.sum_eq_single uv0] at h1
    · rw [← R_mul, inv_mul_cancel, R_one, Matrix.one_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_right htr
    · intro uv _ hne
      rw [← R_mul, hkey _ ?_, mul_zero]
      by_contra hcon
      push Not at hcon
      obtain ⟨hc1', hc2'⟩ := hcon
      apply hne
      have e1 : uv.1 = uv0.1 := by
        have := hc1'; simp [hg0] at this
        funext j; have := congrFun this j; simp at this; linear_combination this
      have e2 : uv.2 = uv0.2 := by
        have := hc2'; simp [hg0] at this
        funext j; have := congrFun this j; simp at this; linear_combination this
      exact Prod.ext e1 e2
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcard := hli.fintype_card_le_finrank
  rw [Module.finrank_matrix, Module.finrank_self] at hcard
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, mul_one] at hcard
  exact Nat.mul_self_le_mul_self_iff.mp hcard

end Rep


section Schrodinger

/-- ω = e^{2πi/3} -/
noncomputable def om : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))

lemma om_prim : IsPrimitiveRoot om 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)

/-- the character t ↦ ω^t of ZMod 3 -/
noncomputable def psi (t : ZMod 3) : ℂ := om ^ t.val

lemma om_pow_mod (n : ℕ) : om ^ n = om ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, om_prim.pow_eq_one, one_pow, one_mul]

lemma psi_add (a b : ZMod 3) : psi (a + b) = psi a * psi b := by
  unfold psi
  rw [ZMod.val_add, ← om_pow_mod, pow_add]

lemma psi_zero : psi 0 = 1 := by simp [psi]

lemma psi_one_ne : psi 1 ≠ 1 := by
  unfold psi
  rw [ZMod.val_one]
  simpa using om_prim.ne_one (by norm_num)

variable (m)

/-- the Schrödinger representation on functions `F₃^m → ℂ` -/
noncomputable def schr : Heisenberg m →* Matrix (Fin m → ZMod 3) (Fin m → ZMod 3) ℂ where
  toFun g := Matrix.of fun x y => if y = x + g.u then psi (g.w + ∑ i, g.v i * x i) else 0
  map_one' := by
    ext x y
    simp only [Matrix.of_apply, one_u, add_zero, one_w, one_v, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, psi_zero, Matrix.one_apply]
    by_cases h : y = x
    · simp [h]
    · simp [h, Ne.symm h]
  map_mul' a b := by
    ext x z
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_u, mul_v, mul_w]
    rw [Finset.sum_eq_single (x + a.u)]
    · simp only [if_true]
      by_cases hz : z = x + a.u + b.u
      · rw [if_pos (by rw [hz, add_assoc]), if_pos hz, ← psi_add]
        congr 1
        simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
        have : ∑ i, b.v i * a.u i = ∑ i, a.u i * b.v i := by
          refine Finset.sum_congr rfl (fun i _ => mul_comm _ _)
        rw [this]; ring
      · rw [if_neg (by rw [← add_assoc]; exact hz), if_neg hz, mul_zero]
    · intro y _ hy; rw [if_neg hy, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma card_F : Fintype.card (Fin m → ZMod 3) = 3 ^ m := by
  simp [Fintype.card_fun, ZMod.card]

noncomputable def eF : (Fin m → ZMod 3) ≃ Fin (3 ^ m) := Fintype.equivFinOfCardEq (card_F m)

noncomputable def schrGL : Heisenberg m →* Matrix.GeneralLinearGroup (Fin (3 ^ m)) ℂ :=
  (((Matrix.reindexAlgEquiv ℂ ℂ (eF m)).toMulEquiv.toMonoidHom).comp (schr m)).toHomUnits

lemma schrGL_zeta_ne : schrGL m (heisenbergZeta m) ≠ 1 := by
  intro h
  have h1 := congrArg (fun u : Matrix.GeneralLinearGroup (Fin (3 ^ m)) ℂ => u.val) h
  simp only [schrGL, MonoidHom.coe_toHomUnits, MonoidHom.comp_apply, Units.val_one] at h1
  have h2 : schr m (heisenbergZeta m) = 1 := by
    have := congrArg (fun M => (Matrix.reindexAlgEquiv ℂ ℂ (eF m)).symm M) h1
    simpa using this
  have h3 := congrFun (congrFun h2 0) 0
  simp [schr, psi_one_ne] at h3

end Schrodinger

end L62

theorem solution (m : ℕ) (hm : 1 ≤ m) :
    DimensionGap (heisenbergZeta m) (3 ^ m) ∧
      ∃ ρ : Heisenberg m →* Matrix.GeneralLinearGroup (Fin (3 ^ m)) ℂ,
        ρ (heisenbergZeta m) ≠ 1 := by
  refine ⟨⟨Nat.one_le_pow _ _ (by norm_num), ?_⟩, ⟨L62.schrGL m, L62.schrGL_zeta_ne m⟩⟩
  intro d hd ρ
  by_contra hρ
  have := L62.gap ρ hρ
  omega
