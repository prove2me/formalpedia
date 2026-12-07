-- Prove2me | solution 1 for LabelSymmetricCollision215.Collision.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T13:49:45.880812+00:00
-- url     : https://prove2.me/submissions/96242c1e-bde8-46d7-8895-5c7303476c08

import Definitions.hex_cb.hex_b7.Def_LabelSymmetricCollision215_Collision_Tensor

set_option autoImplicit false

namespace LabelSymmetricCollision215.Collision
attribute [local instance] Classical.propDecidable

theorem lsc33_mat_apply {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ ℂ) (v : H κ)
    (a : ι) : mat m v a = ∑ b, m a b * v b := by
  simp [mat, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

theorem lsc33_mat_basis {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ ℂ) (x : κ)
    (a : ι) : mat m (basis x) a = m a x := by
  rw [lsc33_mat_apply]
  simp [basis]

section
variable {N : ℕ} [NeZero N]

theorem lsc33_S_nn : swapCell N none none = 0 := by
  simp [swapCell, emptyAmplitude, uniformAmplitude]

theorem lsc33_S_ns (z : ZMod N) : swapCell N none (some z) = 1 / (Real.sqrt N : ℂ) := by
  simp [swapCell, emptyAmplitude, uniformAmplitude]

theorem lsc33_S_sn (y : ZMod N) : swapCell N (some y) none = 1 / (Real.sqrt N : ℂ) := by
  simp [swapCell, emptyAmplitude, uniformAmplitude]

theorem lsc33_S_ss (y z : ZMod N) : swapCell N (some y) (some z) =
    (if y = z then 1 else 0) - 1 / (Real.sqrt N : ℂ) * (1 / (Real.sqrt N : ℂ)) := by
  simp [swapCell, emptyAmplitude, uniformAmplitude]

theorem lsc33_cell (p : ZMod N) (a b : Option (ZMod N)) :
    recordingCell N p a b = swapCell N a none * swapCell N none b +
      ∑ y : ZMod N, swapCell N a (some y) * phase p y * swapCell N (some y) b := by
  rw [recordingCell, Matrix.mul_apply, Fintype.sum_option]
  simp [Matrix.mul_diagonal]

theorem lsc33_H1 (φ : ZMod N → ℂ) (y : ZMod N) (k g : ℂ) :
    ∑ c, ((if y = c then 1 else 0) - k) * φ c * g = (φ y - k * ∑ c, φ c) * g := by
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul, mul_assoc]

theorem lsc33_H2 (φ : ZMod N → ℂ) (z : ZMod N) (k g : ℂ) :
    ∑ c, g * φ c * ((if c = z then 1 else 0) - k) = g * (φ z - k * ∑ c, φ c) := by
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun c _ => by ring

theorem lsc33_H3 (φ : ZMod N → ℂ) (y z : ZMod N) (k : ℂ) :
    ∑ c, ((if y = c then 1 else 0) - k) * φ c * ((if c = z then 1 else 0) - k) =
      (if y = z then φ y else 0) - k * φ y - k * φ z + k ^ 2 * ∑ c, φ c := by
  have e : ∀ c, ((if y = c then (1 : ℂ) else 0) - k) * φ c * ((if c = z then 1 else 0) - k) =
      (if y = c then φ c * (if c = z then 1 else 0) else 0) - k * (if y = c then φ c else 0)
        - k * (if c = z then φ c else 0) + k ^ 2 * φ c := by
    intro c; split_ifs <;> ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs with h
  · subst h; simp
  · simp [h]

theorem lsc33_sqrt : (Real.sqrt N : ℂ) ^ 2 = (N : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; simp

theorem lsc33_sqrt_ne : (Real.sqrt N : ℂ) ≠ 0 := by
  have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  exact_mod_cast (Real.sqrt_pos.2 this).ne'

theorem lsc33_N_ne : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N

theorem lsc33_phase_sum (p : ZMod N) (hp : p ≠ 0) : ∑ c : ZMod N, phase p c = 0 := by
  have hN : N ≠ 0 := NeZero.ne N
  have hprim := Complex.isPrimitiveRoot_exp N hN
  set r := omega N ^ p.val with hr
  have hω : omega N = Complex.exp (2 * Real.pi * Complex.I / N) := rfl
  have hrN : r ^ N = 1 := by
    rw [hr, ← pow_mul, mul_comm, pow_mul, hω, hprim.pow_eq_one, one_pow]
  have hr1 : r ≠ 1 := by
    rw [hr, hω, Ne, hprim.pow_eq_one_iff_dvd]
    intro hd
    have hlt := ZMod.val_lt p
    have h0 : p.val = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
    exact hp ((ZMod.val_eq_zero p).1 h0)
  have hsum : ∑ c : ZMod N, phase p c = ∑ k ∈ Finset.range N, r ^ k := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [phase, hr, ← pow_mul]
    rfl
  rw [hsum, geom_sum_eq hr1, hrN, sub_self, zero_div]

theorem lsc33_phase_zero (y : ZMod N) : phase (0 : ZMod N) y = 1 := by
  simp [phase]

/-- General entries of `S D S` for a diagonal with `D none = 1`. -/
theorem lsc33_entries (p : ZMod N) :
    (∀ y, recordingCell N p (some y) none =
      (phase p y - 1 / (Real.sqrt N : ℂ) * (1 / (Real.sqrt N : ℂ)) * ∑ c, phase p c) *
        (1 / (Real.sqrt N : ℂ))) ∧
    recordingCell N p none none =
      (1 / (Real.sqrt N : ℂ)) * (∑ c, phase p c) * (1 / (Real.sqrt N : ℂ)) ∧
    (∀ z, recordingCell N p none (some z) = 1 / (Real.sqrt N : ℂ) *
      (phase p z - 1 / (Real.sqrt N : ℂ) * (1 / (Real.sqrt N : ℂ)) * ∑ c, phase p c)) ∧
    (∀ y z, recordingCell N p (some y) (some z) =
      1 / (Real.sqrt N : ℂ) * (1 / (Real.sqrt N : ℂ)) +
      ((if y = z then phase p y else 0) -
        1 / (Real.sqrt N : ℂ) * (1 / (Real.sqrt N : ℂ)) * phase p y -
        1 / (Real.sqrt N : ℂ) * (1 / (Real.sqrt N : ℂ)) * phase p z +
        (1 / (Real.sqrt N : ℂ) * (1 / (Real.sqrt N : ℂ))) ^ 2 * ∑ c, phase p c)) := by
  refine ⟨fun y => ?_, ?_, fun z => ?_, fun y z => ?_⟩
  · rw [lsc33_cell]; simp only [lsc33_S_nn, lsc33_S_sn, lsc33_S_ss, mul_zero, zero_add]
    exact lsc33_H1 (phase p) y _ _
  · rw [lsc33_cell]; simp only [lsc33_S_nn, lsc33_S_sn, lsc33_S_ns, zero_mul, zero_add]
    rw [Finset.mul_sum, Finset.sum_mul]
  · rw [lsc33_cell]; simp only [lsc33_S_nn, lsc33_S_ns, lsc33_S_ss, zero_mul, zero_add]
    exact lsc33_H2 (phase p) z _ _
  · rw [lsc33_cell]; simp only [lsc33_S_sn, lsc33_S_ns, lsc33_S_ss]
    rw [lsc33_H3]

end

theorem lsc33_oracle_basis {M N : ℕ} {W : Type} [Fintype W] [NeZero N]
    (η : Reg M N W) (d : DB M N) :
    recordingOracle M N W (basis (η,d)) =
      ∑ y : Option (ZMod N), recordingCell N η.1.2 y (d η.1.1) •
        basis (η, Function.update d η.1.1 y) := by
  ext a
  have hL : recordingOracle M N W (basis (η,d)) a =
      (if a.1 = η ∧ ∀ j, j ≠ η.1.1 → a.2 j = d j
        then recordingCell N η.1.2 (a.2 η.1.1) (d η.1.1) else 0) := by
    exact lsc33_mat_basis _ _ _
  rw [hL, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, basis, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (a.2 η.1.1)]
  · by_cases h : a.1 = η ∧ ∀ j, j ≠ η.1.1 → a.2 j = d j
    · rw [if_pos h, if_pos]
      obtain ⟨a1, a2⟩ := a
      obtain ⟨h1, h2⟩ := h
      simp only at h1 h2 ⊢
      subst h1
      congr 1
      funext j
      by_cases hj : j = a1.1.1
      · subst hj; simp
      · rw [Function.update_of_ne hj, h2 j hj]
    · rw [if_neg h, if_neg]
      rintro hEq
      apply h
      refine ⟨by rw [hEq], fun j hj => ?_⟩
      rw [hEq]; simp [Function.update_of_ne hj]
  · intro y _ hy
    rw [if_neg]
    rintro hEq
    apply hy
    rw [hEq]; simp
  · simp

end LabelSymmetricCollision215.Collision

open LabelSymmetricCollision215.Collision in
/-- Magniez–Zur, Lemma 3.3, PDF 17 / printed 15. -/
theorem solution {M N : ℕ} {W : Type} [Fintype W] [NeZero N] (hM : 0 < M) :
    (∀ (p : ZMod N), p ≠ 0 →
      (∀ y, recordingCell N p (some y) none = phase p y / (Real.sqrt N : ℂ)) ∧
      recordingCell N p none none = 0 ∧
      (∀ z, recordingCell N p none (some z) = phase p z / (Real.sqrt N : ℂ)) ∧
      (∀ y z, y ≠ z → recordingCell N p (some y) (some z) =
        (1 - phase p y - phase p z) / (N : ℂ)) ∧
      (∀ y, recordingCell N p (some y) (some y) =
        (1 + phase p y * ((N : ℂ)-2)) / (N : ℂ))) ∧
    (∀ (η : Reg M N W) (d : DB M N),
      recordingOracle M N W (basis (η,d)) =
        ∑ y : Option (ZMod N), recordingCell N η.1.2 y (d η.1.1) •
          basis (η, Function.update d η.1.1 y)) ∧
    (∀ (η : Reg M N W) (d : DB M N), η.1.2 = 0 →
      recordingOracle M N W (basis (η,d)) = basis (η,d)) := by
  have hs := lsc33_sqrt (N := N)
  have hs0 := lsc33_sqrt_ne (N := N)
  have hN0 := lsc33_N_ne (N := N)
  have hk : 1 / (Real.sqrt N : ℂ) * (1 / (Real.sqrt N : ℂ)) = 1 / (N : ℂ) := by
    rw [← hs]; field_simp
  refine ⟨fun p hp => ?_, lsc33_oracle_basis, fun η d h0 => ?_⟩
  · obtain ⟨e1, e2, e3, e4⟩ := lsc33_entries p
    have hS := lsc33_phase_sum p hp
    refine ⟨fun y => ?_, ?_, fun z => ?_, fun y z hyz => ?_, fun y => ?_⟩
    · rw [e1, hS]; ring
    · rw [e2, hS]; ring
    · rw [e3, hS]; ring
    · rw [e4, hS, if_neg hyz, hk]; field_simp; ring
    · rw [e4, hS, if_pos rfl, hk]; field_simp; ring
  · -- with p = 0 the cell is the identity
    have hid : ∀ y b : Option (ZMod N), recordingCell N η.1.2 y b = if y = b then 1 else 0 := by
      obtain ⟨e1, e2, e3, e4⟩ := lsc33_entries (N := N) η.1.2
      have hS : ∑ c : ZMod N, phase η.1.2 c = N := by
        simp [h0, lsc33_phase_zero]
      have hph : ∀ c : ZMod N, phase η.1.2 c = 1 := fun c => by rw [h0, lsc33_phase_zero]
      intro y b
      cases y with
      | none =>
        cases b with
        | none => rw [e2, hS, if_pos rfl, ← hs]; field_simp
        | some z => rw [e3, hS, hph, hk, if_neg (by simp)]; field_simp; ring
      | some y =>
        cases b with
        | none => rw [e1, hS, hph, hk, if_neg (by simp)]; field_simp; ring
        | some z =>
          rw [e4, hS, hph, hph, hk]
          by_cases hyz : y = z
          · rw [if_pos hyz, if_pos (by rw [hyz])]; field_simp; ring
          · rw [if_neg hyz, if_neg (by simpa using hyz)]; field_simp; ring
    rw [lsc33_oracle_basis]
    simp only [hid]
    rw [Finset.sum_eq_single (d η.1.1)]
    · simp
    · intro y _ hy; simp [hy]
    · simp

#print axioms solution
