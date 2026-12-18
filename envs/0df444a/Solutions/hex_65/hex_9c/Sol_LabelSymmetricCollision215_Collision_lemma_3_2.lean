-- Prove2me | solution 1 for LabelSymmetricCollision215.Collision.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:02:03.842948+00:00
-- url     : https://prove2.me/submissions/9ca2006d-9a2c-4839-b234-19f5a8c841d2

import Definitions.hex_cb.hex_b7.Def_LabelSymmetricCollision215_Collision_Tensor

open LabelSymmetricCollision215.Collision
open scoped ComplexConjugate

namespace L32

attribute [local instance] Classical.propDecidable

lemma omega_prim (N : ℕ) [NeZero N] : IsPrimitiveRoot (omega N) N := by
  unfold omega; exact Complex.isPrimitiveRoot_exp N (NeZero.ne N)

lemma omega_pow_mod (N : ℕ) [NeZero N] (k : ℕ) : omega N ^ k = omega N ^ (k % N) := by
  have h := omega_prim N
  conv_lhs => rw [← Nat.mod_add_div k N, pow_add, pow_mul, h.pow_eq_one, one_pow, mul_one]

lemma omega_norm (N : ℕ) [NeZero N] : ‖omega N‖ = 1 :=
  (omega_prim N).norm'_eq_one (NeZero.ne N)

lemma conj_omega_pow (N : ℕ) [NeZero N] (k : ℕ) : conj (omega N ^ k) = (omega N ^ k)⁻¹ := by
  have h : ‖omega N ^ k‖ = 1 := by rw [norm_pow, omega_norm, one_pow]
  have hne : omega N ^ k ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
  rw [Complex.inv_def, ← Complex.sq_norm, h]; simp

lemma phase_add (N : ℕ) [NeZero N] (p z c : ZMod N) :
    phase p (z + c) = phase p z * phase p c := by
  unfold phase
  rw [← pow_add, ← mul_add, omega_pow_mod, omega_pow_mod N (p.val * (z.val + c.val)),
    ZMod.val_add, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

lemma phase_comm (N : ℕ) (p z : ZMod N) : phase p z = phase z p := by
  unfold phase; rw [mul_comm]

/-- Orthogonality of the characters of `ZMod N`. -/
lemma phase_orth (N : ℕ) [NeZero N] (z z' : ZMod N) :
    ∑ p : ZMod N, phase p z' * conj (phase p z) = if z = z' then (N : ℂ) else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := NeZero.ne N; omega⟩
  set ζ : ℂ := omega (n + 1) ^ z'.val * conj (omega (n + 1) ^ z.val) with hζ
  have hterm : ∀ p : ZMod (n + 1), phase p z' * conj (phase p z) = ζ ^ p.val := by
    intro p
    unfold phase
    simp only [hζ, mul_pow, map_pow, ← pow_mul]
    ring_nf
  simp_rw [hterm]
  have hsum : ∑ p : ZMod (n + 1), ζ ^ p.val = ∑ k ∈ Finset.range (n + 1), ζ ^ k :=
    Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) (n + 1)
  rw [hsum]
  have hω := omega_prim (n + 1)
  have hpow : ∀ k : ℕ, omega (n + 1) ^ (k * (n + 1)) = 1 := fun k => by
    rw [mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have hζN : ζ ^ (n + 1) = 1 := by
    rw [hζ, conj_omega_pow, mul_pow, inv_pow, ← pow_mul, ← pow_mul, hpow, hpow, inv_one, mul_one]
  by_cases hzz : z = z'
  · subst hzz
    have : ζ = 1 := by
      rw [hζ, conj_omega_pow, mul_inv_cancel₀]
      exact pow_ne_zero _ (hω.ne_zero (NeZero.ne _))
    rw [this]; simp
  · rw [if_neg hzz]
    have hne : ζ ≠ 1 := by
      intro h1
      rw [hζ, conj_omega_pow, mul_inv_eq_one₀ (pow_ne_zero _ (hω.ne_zero (NeZero.ne _)))] at h1
      have := (hω.pow_inj (ZMod.val_lt z') (ZMod.val_lt z)) h1
      exact hzz (ZMod.val_injective _ this).symm
    rw [geom_sum_eq hne, hζN, sub_self, zero_div]


lemma mat_apply' {ι κ : Type} [Fintype ι] [Fintype κ] (a : Matrix ι κ ℂ) (v : H κ) (i : ι) :
    mat a v i = ∑ j, a i j * v j := by
  simp [mat, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
lemma mat_apply_fun {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → κ → ℂ) (v : H κ) (i : ι) :
    mat a v i = ∑ j, a i j * v j := mat_apply' a v i

lemma mat_mat' {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : Matrix ι κ ℂ) (b : Matrix κ μ ℂ) (v : H μ) :
    mat a (mat b v) = mat (a * b) v := by
  apply PiLp.ext; intro i
  simp only [mat_apply', Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma sqrtN_ne (N : ℕ) [NeZero N] : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 := by
  have : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  exact_mod_cast this.ne'

lemma sqrtN_sq (N : ℕ) : ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ) = N := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N)]; simp

/-- The Fourier sum `Σ_p F(z,p) conj F(z',p)`. -/
lemma fourier_orth (N : ℕ) [NeZero N] (z z' : ZMod N) :
    ∑ p : ZMod N, LabelSymmetricCollision215.Collision.fourier z p *
      conj (LabelSymmetricCollision215.Collision.fourier z' p) = if z = z' then 1 else 0 := by
  have h := phase_orth N z z'
  simp only [LabelSymmetricCollision215.Collision.fourier, map_div₀, Complex.conj_conj,
    Complex.conj_ofReal]
  have e : ∀ p : ZMod N, conj (phase p z) / ((Real.sqrt N : ℝ) : ℂ) *
      (phase p z' / ((Real.sqrt N : ℝ) : ℂ)) = (phase p z' * conj (phase p z)) / N := by
    intro p
    rw [div_mul_div_comm, sqrtN_sq, mul_comm]
  rw [Finset.sum_congr rfl fun p _ => e p, ← Finset.sum_div, h]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  split_ifs <;> simp [hN]

lemma fourierReg_unitary (M N : ℕ) (W : Type) [Fintype W] [DecidableEq W] [NeZero N] :
    fourierReg M N W * star (fourierReg M N W) = 1 := by
  classical
  ext a a'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply, fourierReg]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [ite_and]
  simp [Finset.sum_ite_eq, apply_ite star]
  rw [fourier_orth]
  obtain ⟨⟨x, z⟩, w⟩ := a
  obtain ⟨⟨x', z'⟩, w'⟩ := a'
  by_cases h1 : x = x' <;> by_cases h2 : w = w' <;> by_cases h3 : z = z' <;> simp [h1, h2, h3]

lemma fourier_shift_orth (N : ℕ) [NeZero N] (c p p' : ZMod N) :
    ∑ z : ZMod N, conj (LabelSymmetricCollision215.Collision.fourier (z + c) p) *
      LabelSymmetricCollision215.Collision.fourier z p' = if p = p' then phase p c else 0 := by
  simp only [LabelSymmetricCollision215.Collision.fourier, map_div₀, Complex.conj_conj,
    Complex.conj_ofReal]
  have e : ∀ z : ZMod N, phase p (z + c) / ((Real.sqrt N : ℝ) : ℂ) *
      (conj (phase p' z) / ((Real.sqrt N : ℝ) : ℂ)) =
        phase p c * (phase z p * conj (phase z p')) / N := by
    intro z
    rw [div_mul_div_comm, sqrtN_sq, phase_add, phase_comm N p z, phase_comm N p' z]
    ring
  rw [Finset.sum_congr rfl fun z _ => e z, ← Finset.sum_div, ← Finset.mul_sum, phase_orth]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  by_cases h : p = p'
  · subst h; simp [hN]
  · rw [if_neg (Ne.symm h), if_neg h]; simp

lemma fourier_oracle (M N : ℕ) (W : Type) [Fintype W] [DecidableEq W] [NeZero N]
    (f : Input M N) :
    star (fourierReg M N W) * Matrix.kronecker (QAlgorithms.xorOracle f) (1 : Matrix W W ℂ) *
      fourierReg M N W = Matrix.diagonal (fun r : Reg M N W => phase r.1.2 (f r.1.1)) := by
  classical
  ext a a'
  simp only [Matrix.mul_apply, Matrix.star_apply, fourierReg, Matrix.kronecker,
    Matrix.kroneckerMap_apply, QAlgorithms.xorOracle, Matrix.of_apply, Matrix.one_apply,
    Matrix.diagonal_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, ite_and]
  simp [apply_ite star]
  rw [fourier_shift_orth]
  obtain ⟨⟨x, z⟩, w⟩ := a
  obtain ⟨⟨x', z'⟩, w'⟩ := a'
  by_cases h1 : x = x' <;> by_cases h2 : w = w' <;> by_cases h3 : z = z' <;>
    simp [h1, h2, h3, eq_comm]

lemma swap_none_none (N : ℕ) [NeZero N] : swapCell N none none = 0 := by
  simp [swapCell, emptyAmplitude, uniformAmplitude]
lemma swap_none_some (N : ℕ) [NeZero N] (y : ZMod N) :
    swapCell N none (some y) = 1 / ((Real.sqrt N : ℝ) : ℂ) := by
  simp [swapCell, emptyAmplitude, uniformAmplitude]
lemma swap_some_none (N : ℕ) [NeZero N] (y : ZMod N) :
    swapCell N (some y) none = 1 / ((Real.sqrt N : ℝ) : ℂ) := by
  simp [swapCell, emptyAmplitude, uniformAmplitude]
lemma swap_some_some (N : ℕ) [NeZero N] (y y' : ZMod N) :
    swapCell N (some y) (some y') = (if y = y' then 1 else 0) - 1 / (N : ℂ) := by
  simp only [swapCell, emptyAmplitude, uniformAmplitude, Option.some.injEq, reduceCtorEq,
    if_false, mul_zero, sub_zero, add_zero, zero_mul]
  rw [div_mul_div_comm, one_mul, sqrtN_sq]

lemma swap_sq (N : ℕ) [NeZero N] : swapCell N * swapCell N = 1 := by
  classical
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hs := sqrtN_sq N
  have hsne := sqrtN_ne N
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_option, Matrix.one_apply]
  rcases a with _ | y <;> rcases b with _ | y'
  · simp only [swap_none_none, zero_mul, swap_none_some, swap_some_none, zero_add,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, if_true]
    rw [div_mul_div_comm, one_mul, hs]; field_simp
  · simp only [swap_none_none, zero_mul, swap_none_some, swap_some_some, zero_add,
      reduceCtorEq, if_false, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    field_simp; ring
  · simp only [swap_some_none, swap_none_none, mul_zero, swap_some_some, zero_add,
      reduceCtorEq, if_false, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    field_simp; ring
  · simp only [swap_some_none, swap_none_some, swap_some_some, Option.some.injEq]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [div_mul_div_comm, one_mul, hs]
    split_ifs <;> field_simp <;> ring

lemma compressCell_eq (N : ℕ) [NeZero N] :
    compressCell N = swapCell N *
      (Matrix.of (fun c (y : ZMod N) => if c = some y then (1 : ℂ) else 0)) := by
  classical
  ext a y
  rw [Matrix.mul_apply]
  simp [compressCell]

lemma recording_compress (N : ℕ) [NeZero N] (p : ZMod N) :
    recordingCell N p * compressCell N = compressCell N * Matrix.diagonal (phase p) := by
  classical
  set E : Matrix (Option (ZMod N)) (ZMod N) ℂ :=
    Matrix.of (fun c y => if c = some y then 1 else 0) with hE
  set Dx : Matrix (Option (ZMod N)) (Option (ZMod N)) ℂ := Matrix.diagonal (fun a => match a with
    | none => 1 | some y => phase p y) with hDx
  have hDE : Dx * E = E * Matrix.diagonal (phase p) := by
    ext c y
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    rcases c with _ | c
    · simp [hE]
    · by_cases h : c = y
      · subst h; simp [hE]
      · simp [hE, h]
  rw [compressCell_eq, ← hE]
  show swapCell N * Dx * swapCell N * (swapCell N * E) = swapCell N * E * Matrix.diagonal (phase p)
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (swapCell N) (swapCell N) E, swap_sq, Matrix.one_mul,
    Matrix.mul_assoc, hDE, Matrix.mul_assoc]

lemma compressCell_sum (N : ℕ) [NeZero N] (a : Option (ZMod N)) :
    ∑ y, compressCell N a y = ((Real.sqrt N : ℝ) : ℂ) * emptyAmplitude a := by
  classical
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hs := sqrtN_sq N
  have hsne := sqrtN_ne N
  rcases a with _ | y'
  · simp only [compressCell, swap_none_some, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, emptyAmplitude, if_true, mul_one]
    rw [← hs]; field_simp
  · simp only [compressCell, swap_some_some, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      emptyAmplitude, reduceCtorEq, if_false, mul_zero]
    field_simp; ring

lemma sum_agree {M : ℕ} {α : Type} [Fintype α] [DecidableEq α] (d : Fin M → α) (x0 : Fin M)
    (G : (Fin M → α) → ℂ) :
    ∑ d' : Fin M → α, (if ∀ j, j ≠ x0 → d j = d' j then G d' else 0) =
      ∑ c : α, G (Function.update d x0 c) := by
  classical
  rw [← Finset.sum_filter]
  have himg : Finset.univ.filter (fun d' : Fin M → α => ∀ j, j ≠ x0 → d j = d' j) =
      Finset.univ.image (fun c => Function.update d x0 c) := by
    ext d'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨d' x0, ?_⟩
      funext j
      by_cases hj : j = x0
      · subst hj; simp
      · rw [Function.update_of_ne hj]; exact h j hj
    · rintro ⟨c, rfl⟩ j hj
      rw [Function.update_of_ne hj]
  rw [himg, Finset.sum_image]
  intro c₁ _ c₂ _ h
  exact Function.update_injective d x0 h

lemma compress_apply (M N : ℕ) (W : Type) [Fintype W] [NeZero N]
    (v : H (Reg M N W × Input M N)) (r : Reg M N W) (d : DB M N) :
    compress M N W v (r, d) = ∑ f : Input M N, (∏ x, compressCell N (d x) (f x)) * v (r, f) := by
  classical
  unfold compress
  rw [mat_apply_fun, Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

lemma compress_lift (M N : ℕ) (W : Type) [Fintype W] [NeZero N]
    (G : Matrix (Reg M N W) (Reg M N W) ℂ) (v : H (Reg M N W × Input M N)) :
    compress M N W (WithLp.toLp 2 (fun b => ∑ r', G b.1 r' * v (r', b.2))) =
      mat (fun a b => if a.2 = b.2 then G a.1 b.1 else 0) (compress M N W v) := by
  apply PiLp.ext
  rintro ⟨r, d⟩
  rw [compress_apply, mat_apply_fun, Fintype.sum_prod_type]
  simp only [WithLp.ofLp_toLp, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    compress_apply]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun f _ => ?_
  ring

lemma recording_compress_entry (N : ℕ) [NeZero N] (p : ZMod N) (a : Option (ZMod N)) (y : ZMod N) :
    ∑ c, recordingCell N p a c * compressCell N c y = compressCell N a y * phase p y := by
  have h := congrFun (congrFun (recording_compress N p) a) y
  rw [Matrix.mul_apply, Matrix.mul_diagonal] at h
  exact h

lemma prod_split {M : ℕ} {α β : Type} (g : α → β → ℂ) (d : Fin M → α) (f : Fin M → β)
    (x0 : Fin M) (c : α) :
    ∏ x, g (Function.update d x0 c x) (f x) =
      g c (f x0) * ∏ x ∈ Finset.univ.erase x0, g (d x) (f x) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x0), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun x hx => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]

lemma compress_phase (M N : ℕ) (W : Type) [Fintype W] [NeZero N]
    (v : H (Reg M N W × Input M N)) :
    compress M N W (WithLp.toLp 2 (fun b => phase b.1.1.2 (b.2 b.1.1.1) * v b)) =
      recordingOracle M N W (compress M N W v) := by
  apply PiLp.ext
  rintro ⟨r, d⟩
  rw [compress_apply]
  unfold recordingOracle
  rw [mat_apply_fun, Fintype.sum_prod_type]
  simp only [ite_and, ite_mul, zero_mul]
  rw [Finset.sum_eq_single r (fun r' _ hr' => by simp [Ne.symm hr']) (by simp)]
  simp only [if_true]
  have hs := sum_agree d r.1.1 (fun d' => recordingCell N r.1.2 (d r.1.1) (d' r.1.1) *
    compress M N W v (r, d'))
  simp only at hs
  rw [hs]
  simp only [Function.update_self, compress_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have e1 : ∀ c, recordingCell N r.1.2 (d r.1.1) c *
      ((∏ x, compressCell N (Function.update d r.1.1 c x) (f x)) * v (r, f)) =
      (recordingCell N r.1.2 (d r.1.1) c * compressCell N c (f r.1.1)) *
        ((∏ x ∈ Finset.univ.erase r.1.1, compressCell N (d x) (f x)) * v (r, f)) := by
    intro c
    rw [prod_split (compressCell N) d f r.1.1 c]
    ring
  rw [Finset.sum_congr rfl fun c _ => e1 c, ← Finset.sum_mul, recording_compress_entry]
  rw [← Finset.mul_prod_erase Finset.univ (fun x => compressCell N (d x) (f x))
    (Finset.mem_univ r.1.1)]
  ring

lemma mat_one' {ι : Type} [Fintype ι] {_ : DecidableEq ι} (v : H ι) :
    mat (1 : Matrix ι ι ℂ) v = v := by
  apply PiLp.ext; intro i
  rw [mat_apply']
  simp [Matrix.one_apply]

lemma mat_diag' {ι : Type} [Fintype ι] {_ : DecidableEq ι} (g : ι → ℂ) (v : H ι) (i : ι) :
    mat (Matrix.diagonal g) v i = g i * v i := by
  rw [mat_apply']
  simp [Matrix.diagonal_apply]

lemma sqrt_pow_N (N M : ℕ) : Real.sqrt ((N : ℝ) ^ M) = (Real.sqrt N) ^ M := by
  rw [show ((N : ℝ)) ^ M = ((Real.sqrt N) ^ 2) ^ M by rw [Real.sq_sqrt (Nat.cast_nonneg N)],
    ← pow_mul, mul_comm, pow_mul, Real.sqrt_sq (by positivity)]

end L32

open L32 in
theorem solution {M N T : ℕ} {W : Type} [Fintype W] [DecidableEq W] [NeZero N]
    (hM : 0 < M) (A : Alg M N T W) (t : Fin (T+1)) :
    compress M N W (uniformJoint A t) = recordingState A t := by
  classical
  induction t using Fin.induction with
  | zero =>
    apply PiLp.ext
    rintro ⟨r, d⟩
    rw [compress_apply]
    simp only [recordingState, Fin.induction_zero, uniformJoint, fourierState,
      computationalState, QAlgorithms.QueryAlg.stateAt, WithLp.ofLp_toLp]
    set φ := ((mat (star (fourierReg M N W))) (QAlgorithms.act (↑(A.U 0)) A.start)).ofLp r
    rw [← Finset.sum_mul, ← Fintype.prod_sum]
    simp_rw [compressCell_sum]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [emptyAmplitude, Finset.prod_boole, Finset.mem_univ, true_implies]
    rw [sqrt_pow_N, Complex.ofReal_pow]
    have hne := sqrtN_ne N
    have hpow : ((Real.sqrt N : ℝ) : ℂ) ^ M ≠ 0 := pow_ne_zero _ hne
    by_cases hd : d = fun _ => none
    · have hall : ∀ x, d x = none := fun x => by rw [hd]
      rw [if_pos hall, if_pos hd]
      field_simp
    · have hall : ¬ ∀ x, d x = none := fun h => hd (funext h)
      rw [if_neg hall, if_neg hd]
      simp
  | succ i ih =>
    have hrec : recordingState A i.succ = liftAlgorithm M N W (A.U i.succ : Matrix _ _ ℂ)
        (recordingOracle M N W (recordingState A i.castSucc)) := by
      simp only [recordingState, Fin.induction_succ]
    rw [hrec, ← ih, ← compress_phase]
    unfold liftAlgorithm
    rw [← compress_lift]
    congr 1
    apply PiLp.ext
    rintro ⟨r, f⟩
    simp only [WithLp.ofLp_toLp, uniformJoint]
    have hF := fourierReg_unitary M N W
    have hO := fourier_oracle M N W f
    have hstep : A.stateAt (QAlgorithms.xorOracle f) i.succ =
        QAlgorithms.act (A.U i.succ : Matrix _ _ ℂ)
          (QAlgorithms.act (Matrix.kronecker (QAlgorithms.xorOracle f) 1)
            (A.stateAt (QAlgorithms.xorOracle f) i.castSucc)) := by
      simp only [QAlgorithms.QueryAlg.stateAt, Fin.induction_succ]
    have hs : A.stateAt (QAlgorithms.xorOracle f) i.castSucc =
        mat (fourierReg M N W) (fourierState A f i.castSucc) := by
      simp only [fourierState, computationalState]
      rw [mat_mat', hF, mat_one']
    have hsucc : fourierState A f i.succ =
        mat (star (fourierReg M N W) * (A.U i.succ : Matrix _ _ ℂ) * fourierReg M N W)
          (mat (Matrix.diagonal (fun r : Reg M N W => phase r.1.2 (f r.1.1)))
            (fourierState A f i.castSucc)) := by
      conv_lhs => simp only [fourierState, computationalState]
      rw [hstep, hs]
      show mat _ (mat _ (mat _ (mat _ _))) = _
      rw [mat_mat', mat_mat', mat_mat', ← hO, mat_mat']
      congr 1
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (fourierReg M N W) (star (fourierReg M N W)), hF, Matrix.one_mul]
    rw [hsucc, mat_apply', Finset.sum_div]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [mat_diag']
    ring
