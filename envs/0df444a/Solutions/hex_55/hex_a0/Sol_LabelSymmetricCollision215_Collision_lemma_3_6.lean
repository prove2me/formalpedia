-- Prove2me | solution 1 for LabelSymmetricCollision215.Collision.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:43:54.329335+00:00
-- url     : https://prove2.me/submissions/be29a982-33e1-4382-8eeb-b72a9407e619

import Definitions.hex_cb.hex_b7.Def_LabelSymmetricCollision215_Collision_Tensor
import Theorems.hex_65.hex_9c.Thm_LabelSymmetricCollision215_Collision_lemma_3_2

open LabelSymmetricCollision215.Collision
open scoped ComplexConjugate

namespace L36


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

lemma swap_symm (N : ℕ) [NeZero N] (a b : Option (ZMod N)) : swapCell N a b = swapCell N b a := by
  unfold swapCell
  by_cases h : a = b
  · subst h; ring
  · rw [if_neg h, if_neg (Ne.symm h)]; ring

lemma cc_col_orth (N : ℕ) [NeZero N] (y y' : ZMod N) :
    ∑ a, compressCell N a y * compressCell N a y' = if y = y' then 1 else 0 := by
  have h := congrFun (congrFun (swap_sq N) (some y)) (some y')
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [compressCell]
  rw [show (∑ a, swapCell N a (some y) * swapCell N a (some y')) =
      ∑ a, swapCell N (some y) a * swapCell N a (some y') from
    Finset.sum_congr rfl fun a _ => by rw [swap_symm N a (some y)], h]
  simp

lemma cc_sum_some (N : ℕ) [NeZero N] (v : ZMod N) : ∑ z, compressCell N (some z) v = 0 := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [compressCell, swap_some_some, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp; ring

lemma cc_star (N : ℕ) [NeZero N] (a : Option (ZMod N)) (y : ZMod N) :
    star (compressCell N a y) = compressCell N a y := by
  rcases a with _ | z
  · simp only [compressCell, swap_none_some]
    rw [star_div₀, star_one, Complex.star_def, Complex.conj_ofReal]
  · simp only [compressCell, swap_some_some]
    split_ifs <;> simp [Complex.star_def, map_sub, map_div₀]

/-- The product compression amplitudes. -/
noncomputable def Cp {M N : ℕ} [NeZero N] (f : Input M N) (d : DB M N) : ℂ :=
  ∏ x, compressCell N (d x) (f x)

lemma cp_orth {M N : ℕ} [NeZero N] (f f' : Input M N) :
    ∑ d : DB M N, Cp f d * Cp f' d = if f = f' then 1 else 0 := by
  unfold Cp
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun x a => compressCell N a (f x) * compressCell N a (f' x))]
  simp_rw [cc_col_orth]
  by_cases h : f = f'
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨x, hx⟩ : ∃ x, f x ≠ f' x := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx])

lemma cp_balance {M N : ℕ} [NeZero N] (f : Input M N) (d : DB M N) (x : Fin M) :
    ∑ z : ZMod N, Cp f (Function.update d x (some z)) = 0 := by
  unfold Cp
  simp_rw [prod_split (fun a b => compressCell N a b) d f x]
  rw [← Finset.sum_mul, cc_sum_some, zero_mul]

lemma cp_star {M N : ℕ} [NeZero N] (f : Input M N) (d : DB M N) : star (Cp f d) = Cp f d := by
  unfold Cp
  rw [star_prod]
  exact Finset.prod_congr rfl fun x _ => cc_star N _ _

/-- Overwrite two cells. -/
def upd2 {M N : ℕ} (x₁ x₂ : Fin M) (d : DB M N) (a₁ a₂ : Option (ZMod N)) : DB M N :=
  Function.update (Function.update d x₁ a₁) x₂ a₂

lemma upd2_apply {M N : ℕ} (x₁ x₂ : Fin M) (d : DB M N) (a₁ a₂ : Option (ZMod N)) (x : Fin M) :
    upd2 x₁ x₂ d a₁ a₂ x = if x = x₂ then a₂ else if x = x₁ then a₁ else d x := by
  unfold upd2
  simp only [Function.update_apply]

lemma upd2_upd2 {M N : ℕ} (x₁ x₂ : Fin M) (d : DB M N) (a₁ a₂ b₁ b₂ : Option (ZMod N)) :
    upd2 x₁ x₂ (upd2 x₁ x₂ d a₁ a₂) b₁ b₂ = upd2 x₁ x₂ d b₁ b₂ := by
  funext x
  simp only [upd2_apply]
  split_ifs <;> rfl

lemma split2 {M N : ℕ} [NeZero N] (x₁ x₂ : Fin M) (hne : x₁ ≠ x₂) {β : Type} [AddCommMonoid β]
    (F : DB M N → β) :
    ∑ d, F d = ∑ d0 ∈ Finset.univ.filter (fun d : DB M N => d x₁ = none ∧ d x₂ = none),
      ∑ a₁, ∑ a₂, F (upd2 x₁ x₂ d0 a₁ a₂) := by
  classical
  set s := Finset.univ.filter (fun d : DB M N => d x₁ = none ∧ d x₂ = none) with hs
  have e : (∑ d0 ∈ s, ∑ a₁, ∑ a₂, F (upd2 x₁ x₂ d0 a₁ a₂)) =
      ∑ q ∈ s ×ˢ (Finset.univ ×ˢ Finset.univ), F (upd2 x₁ x₂ q.1 q.2.1 q.2.2) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun d0 _ => ?_
    rw [Finset.sum_product]
  rw [e]
  refine Finset.sum_nbij' (fun d => (upd2 x₁ x₂ d none none, d x₁, d x₂))
    (fun q => upd2 x₁ x₂ q.1 q.2.1 q.2.2) ?_ ?_ ?_ ?_ ?_
  · intro d _
    simp only [hs, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
      upd2_apply, if_true, if_neg hne]
  · intro q _; exact Finset.mem_univ _
  · intro d _
    funext x
    simp only [upd2_apply]
    split_ifs with h1 h2 <;> simp_all
  · rintro ⟨d0, a₁, a₂⟩ hq
    simp only [hs, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true] at hq
    simp only [upd2_upd2, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · funext x
      simp only [upd2_apply]
      split_ifs with h1 h2
      · subst h1; exact hq.2.symm
      · subst h2; exact hq.1.symm
      · rfl
    · simp [upd2_apply, hne]
    · simp [upd2_apply]
  · intro d _
    congr 1
    funext x
    simp only [upd2_apply]
    split_ifs with h1 h2 <;> simp_all

section Core

variable {M N : ℕ} [NeZero N] (x₁ x₂ : Fin M) (y : ZMod N)

noncomputable def eta (ξ : DB M N → ℂ) (d : DB M N) : ℂ :=
  ∑ a₁, ∑ a₂, compressCell N a₁ y * compressCell N a₂ y * ξ (upd2 x₁ x₂ d a₁ a₂)

noncomputable def zeta (ξ : DB M N → ℂ) (d : DB M N) : ℂ :=
  compressCell N (d x₁) y * compressCell N (d x₂) y * eta x₁ x₂ y ξ d

noncomputable def CpR (f : Input M N) (d : DB M N) : ℂ :=
  ∏ x ∈ (Finset.univ.erase x₂).erase x₁, compressCell N (d x) (f x)

lemma eta_upd2 (ξ : DB M N → ℂ) (d : DB M N) (b₁ b₂ : Option (ZMod N)) :
    eta x₁ x₂ y ξ (upd2 x₁ x₂ d b₁ b₂) = eta x₁ x₂ y ξ d := by
  unfold eta
  simp_rw [upd2_upd2]

lemma cp_upd2 (hne : x₁ ≠ x₂) (f : Input M N) (d : DB M N) (a₁ a₂ : Option (ZMod N)) :
    Cp f (upd2 x₁ x₂ d a₁ a₂) =
      compressCell N a₁ (f x₁) * compressCell N a₂ (f x₂) * CpR x₁ x₂ f d := by
  unfold Cp CpR
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x₂),
    ← Finset.mul_prod_erase (Finset.univ.erase x₂) _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x₁⟩)]
  have h2 : upd2 x₁ x₂ d a₁ a₂ x₂ = a₂ := by simp [upd2_apply]
  have h1 : upd2 x₁ x₂ d a₁ a₂ x₁ = a₁ := by simp [upd2_apply, hne]
  rw [h1, h2]
  have hrest : ∏ x ∈ (Finset.univ.erase x₂).erase x₁, compressCell N (upd2 x₁ x₂ d a₁ a₂ x) (f x) =
      ∏ x ∈ (Finset.univ.erase x₂).erase x₁, compressCell N (d x) (f x) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    have hx1 : x ≠ x₁ := Finset.ne_of_mem_erase hx
    have hx2 : x ≠ x₂ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
    simp [upd2_apply, hx1, hx2]
  rw [hrest]; ring

lemma cc_sq_sum (y : ZMod N) : ∑ a, compressCell N a y * compressCell N a y = 1 := by
  rw [cc_col_orth]; simp

lemma core_eq (hne : x₁ ≠ x₂) (ξ : DB M N → ℂ) (f : Input M N) (hf1 : f x₁ = y) (hf2 : f x₂ = y) :
    ∑ d, Cp f d * ξ d = ∑ d, Cp f d * zeta x₁ x₂ y ξ d := by
  rw [split2 x₁ x₂ hne, split2 x₁ x₂ hne]
  refine Finset.sum_congr rfl fun d0 _ => ?_
  simp_rw [cp_upd2 x₁ x₂ hne, hf1, hf2]
  unfold zeta
  have hx1 : ∀ a₁ a₂, upd2 x₁ x₂ d0 a₁ a₂ x₁ = a₁ := fun a₁ a₂ => by simp [upd2_apply, hne]
  have hx2 : ∀ a₁ a₂, upd2 x₁ x₂ d0 a₁ a₂ x₂ = a₂ := fun a₁ a₂ => by simp [upd2_apply]
  simp_rw [hx1, hx2, eta_upd2]
  have lhs : ∑ a₁, ∑ a₂, compressCell N a₁ y * compressCell N a₂ y * CpR x₁ x₂ f d0 *
      ξ (upd2 x₁ x₂ d0 a₁ a₂) = CpR x₁ x₂ f d0 * eta x₁ x₂ y ξ d0 := by
    unfold eta
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    ring
  have rhs : ∑ a₁, ∑ a₂, compressCell N a₁ y * compressCell N a₂ y * CpR x₁ x₂ f d0 *
      (compressCell N a₁ y * compressCell N a₂ y * eta x₁ x₂ y ξ d0) =
        CpR x₁ x₂ f d0 * eta x₁ x₂ y ξ d0 := by
    have e : ∀ a₁ a₂, compressCell N a₁ y * compressCell N a₂ y * CpR x₁ x₂ f d0 *
        (compressCell N a₁ y * compressCell N a₂ y * eta x₁ x₂ y ξ d0) =
          (compressCell N a₁ y * compressCell N a₁ y) * ((compressCell N a₂ y * compressCell N a₂ y) *
            (CpR x₁ x₂ f d0 * eta x₁ x₂ y ξ d0)) := fun a₁ a₂ => by ring
    simp_rw [e, ← Finset.mul_sum, ← Finset.sum_mul, cc_sq_sum, one_mul]
  rw [lhs, rhs]

end Core

lemma bessel_cp {M N : ℕ} [NeZero N] (ζ : DB M N → ℂ) :
    ∑ f : Input M N, ‖∑ d, Cp f d * ζ d‖ ^ 2 ≤ ∑ d, ‖ζ d‖ ^ 2 := by
  classical
  let v : Input M N → H (DB M N) := fun f => WithLp.toLp 2 (fun d => Cp f d)
  have hinner : ∀ f (w : H (DB M N)), inner ℂ (v f) w = ∑ d, Cp f d * w d := by
    intro f w
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [v, RCLike.inner_apply]
    rw [mul_comm, ← Complex.star_def, cp_star]
  have hon : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro f f'
    rw [hinner]
    simp only [v, WithLp.ofLp_toLp]
    exact cp_orth f f'
  have h := hon.sum_inner_products_le (s := Finset.univ) (x := (WithLp.toLp 2 ζ : H (DB M N)))
  simp only [hinner, WithLp.ofLp_toLp] at h
  rw [EuclideanSpace.norm_sq_eq] at h
  simpa using h

lemma cc_norm_sq_sum {N : ℕ} [NeZero N] (y : ZMod N) : ∑ a, ‖compressCell N a y‖ ^ 2 = 1 := by
  have h : ∀ a, (((‖compressCell N a y‖ ^ 2 : ℝ)) : ℂ) = compressCell N a y * compressCell N a y := by
    intro a
    push_cast
    rw [← Complex.mul_conj', ← Complex.star_def, cc_star]
  have hc : (((∑ a, ‖compressCell N a y‖ ^ 2 : ℝ)) : ℂ) = 1 := by
    push_cast
    simp_rw [← Complex.ofReal_pow]
    simp_rw [h]
    exact cc_sq_sum y
  exact_mod_cast hc

lemma zeta_norm {M N : ℕ} [NeZero N] (x₁ x₂ : Fin M) (y : ZMod N) (hne : x₁ ≠ x₂) (ξ : DB M N → ℂ) :
    ∑ d, ‖zeta x₁ x₂ y ξ d‖ ^ 2 =
      ∑ d0 ∈ Finset.univ.filter (fun d : DB M N => d x₁ = none ∧ d x₂ = none),
        ‖eta x₁ x₂ y ξ d0‖ ^ 2 := by
  rw [split2 x₁ x₂ hne]
  refine Finset.sum_congr rfl fun d0 _ => ?_
  unfold zeta
  have hx1 : ∀ a₁ a₂, upd2 x₁ x₂ d0 a₁ a₂ x₁ = a₁ := fun a₁ a₂ => by simp [upd2_apply, hne]
  have hx2 : ∀ a₁ a₂, upd2 x₁ x₂ d0 a₁ a₂ x₂ = a₂ := fun a₁ a₂ => by simp [upd2_apply]
  simp_rw [hx1, hx2, eta_upd2, norm_mul, mul_pow]
  have e : ∀ a₁ a₂, ‖compressCell N a₁ y‖ ^ 2 * ‖compressCell N a₂ y‖ ^ 2 * ‖eta x₁ x₂ y ξ d0‖ ^ 2 =
      ‖compressCell N a₁ y‖ ^ 2 * (‖compressCell N a₂ y‖ ^ 2 * ‖eta x₁ x₂ y ξ d0‖ ^ 2) :=
    fun a₁ a₂ => by ring
  simp_rw [e, ← Finset.mul_sum, ← Finset.sum_mul, cc_norm_sq_sum, one_mul]

lemma balanced_bound {N : ℕ} [NeZero N] (v : ZMod N → ℂ) (hv : ∑ z, v z = 0) (y : ZMod N) :
    (N : ℝ) * ‖v y‖ ^ 2 ≤ ((N : ℝ) - 1) * ∑ z, ‖v z‖ ^ 2 := by
  classical
  have hsplit := Finset.add_sum_erase Finset.univ v (Finset.mem_univ y)
  rw [hv] at hsplit
  have h1 : v y = -∑ z ∈ Finset.univ.erase y, v z := by linear_combination hsplit
  have h2 : ‖v y‖ ≤ ∑ z ∈ Finset.univ.erase y, ‖v z‖ := by
    rw [h1, norm_neg]; exact norm_sum_le _ _
  have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase y) (f := fun z => ‖v z‖)
  have hcard : ((Finset.univ.erase y).card : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, ZMod.card]
    have : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
    push_cast [this]; ring
  have hS := Finset.add_sum_erase Finset.univ (fun z => ‖v z‖ ^ 2) (Finset.mem_univ y)
  have h4 : ‖v y‖ ^ 2 ≤ ((N : ℝ) - 1) * (∑ z, ‖v z‖ ^ 2 - ‖v y‖ ^ 2) := by
    have hy0 : 0 ≤ ‖v y‖ := norm_nonneg _
    calc ‖v y‖ ^ 2 ≤ (∑ z ∈ Finset.univ.erase y, ‖v z‖) ^ 2 := by gcongr
      _ ≤ ((Finset.univ.erase y).card : ℝ) * ∑ z ∈ Finset.univ.erase y, ‖v z‖ ^ 2 := by
          exact_mod_cast h3
      _ = ((N : ℝ) - 1) * (∑ z, ‖v z‖ ^ 2 - ‖v y‖ ^ 2) := by
          rw [hcard, ← hS]; ring
  nlinarith [h4]

lemma real_ineq (t A B C P Q : ℝ) (ht : 1 ≤ t ^ 2) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hBP : t ^ 2 * B ^ 2 ≤ (t ^ 2 - 1) * P)
    (hCQ : t ^ 2 * C ^ 2 ≤ (t ^ 2 - 1) * Q) :
    (A + t * (B + C)) ^ 2 ≤ 2 * t ^ 2 * (A ^ 2 + P + Q) := by
  rcases eq_or_lt_of_le ht with h1 | h1
  · have hB0 : B = 0 := by
      rw [← h1, sub_self, zero_mul] at hBP
      nlinarith [sq_nonneg B]
    have hC0 : C = 0 := by
      rw [← h1, sub_self, zero_mul] at hCQ
      nlinarith [sq_nonneg C]
    subst hB0; subst hC0
    rw [← h1]; nlinarith
  · have hpos : 0 < t ^ 2 - 1 := by linarith
    have key : (t ^ 2 - 1) * (A + t * (B + C)) ^ 2 ≤ (t ^ 2 - 1) * (t ^ 2 * A ^ 2 + 2 * t ^ 2 * (P + Q)) := by
      have sos : 0 ≤ ((t ^ 2 - 1) * A - t * (B + C)) ^ 2 := sq_nonneg _
      have hY : (B + C) ^ 2 ≤ 2 * (B ^ 2 + C ^ 2) := by nlinarith [sq_nonneg (B - C)]
      have hY2 : t ^ 4 * (B + C) ^ 2 ≤ 2 * t ^ 2 * (t ^ 2 - 1) * (P + Q) := by
        have : t ^ 4 * (B + C) ^ 2 ≤ t ^ 4 * (2 * (B ^ 2 + C ^ 2)) :=
          mul_le_mul_of_nonneg_left hY (by positivity)
        nlinarith [hBP, hCQ]
      nlinarith [sos, hY2]
    have := le_of_mul_le_mul_left key hpos
    nlinarith [sq_nonneg A, this]

section Core2

variable {M N : ℕ} [NeZero N] (x₁ x₂ : Fin M) (y : ZMod N)

lemma eta_formula (hne : x₁ ≠ x₂) (ξ : DB M N → ℂ)
    (hbal : ∀ x d, ∑ z : ZMod N, ξ (Function.update d x (some z)) = 0) (d0 : DB M N) :
    eta x₁ x₂ y ξ d0 = ξ (upd2 x₁ x₂ d0 (some y) (some y)) +
      ξ (upd2 x₁ x₂ d0 none none) / (N : ℂ) +
      (ξ (upd2 x₁ x₂ d0 none (some y)) + ξ (upd2 x₁ x₂ d0 (some y) none)) /
        ((Real.sqrt N : ℝ) : ℂ) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hs := sqrtN_sq N
  have hsne := sqrtN_ne N
  set ξ' : Option (ZMod N) → Option (ZMod N) → ℂ := fun a₁ a₂ => ξ (upd2 x₁ x₂ d0 a₁ a₂) with hξ'
  have B2 : ∀ a₁, ∑ z : ZMod N, ξ' a₁ (some z) = 0 := fun a₁ => hbal x₂ (Function.update d0 x₁ a₁)
  have B1 : ∀ a₂, ∑ z : ZMod N, ξ' (some z) a₂ = 0 := by
    intro a₂
    have := hbal x₁ (Function.update d0 x₂ a₂)
    simp only [hξ', upd2]
    rw [← this]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Function.update_comm hne]
  have inner : ∀ a₁, ∑ a₂, compressCell N a₂ y * ξ' a₁ a₂ =
      ξ' a₁ none / ((Real.sqrt N : ℝ) : ℂ) + ξ' a₁ (some y) := by
    intro a₁
    rw [Fintype.sum_option]
    simp only [compressCell, swap_none_some, swap_some_some, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Finset.mul_sum, B2]
    field_simp
    ring
  have outer : ∑ a₁, compressCell N a₁ y *
      (ξ' a₁ none / ((Real.sqrt N : ℝ) : ℂ) + ξ' a₁ (some y)) =
      (ξ' none none / ((Real.sqrt N : ℝ) : ℂ) + ξ' none (some y)) / ((Real.sqrt N : ℝ) : ℂ) +
        (ξ' (some y) none / ((Real.sqrt N : ℝ) : ℂ) + ξ' (some y) (some y)) := by
    rw [Fintype.sum_option]
    simp only [compressCell, swap_none_some, swap_some_some, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hz : ∑ z : ZMod N, 1 / (N : ℂ) * (ξ' (some z) none / ((Real.sqrt N : ℝ) : ℂ) +
        ξ' (some z) (some y)) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, B1, B1]; simp
    rw [hz]
    field_simp
    ring
  have e : eta x₁ x₂ y ξ d0 = ∑ a₁, compressCell N a₁ y * ∑ a₂, compressCell N a₂ y * ξ' a₁ a₂ := by
    unfold eta
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    simp only [hξ']; ring
  rw [e]
  simp_rw [inner]
  rw [outer]
  simp only [hξ']
  rw [show (N : ℂ) = ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ) from hs.symm]
  field_simp
  ring

end Core2

section Core3

variable {M N : ℕ} [NeZero N] (x₁ x₂ : Fin M) (y : ZMod N)

lemma eta_bound (hne : x₁ ≠ x₂) (ξ : DB M N → ℂ)
    (hbal : ∀ x d, ∑ z : ZMod N, ξ (Function.update d x (some z)) = 0) (d0 : DB M N) :
    ‖eta x₁ x₂ y ξ d0‖ ≤ ‖ξ (upd2 x₁ x₂ d0 (some y) (some y))‖ +
      Real.sqrt (2 / (N : ℝ)) * Real.sqrt (∑ a₁, ∑ a₂, ‖ξ (upd2 x₁ x₂ d0 a₁ a₂)‖ ^ 2) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  set t := Real.sqrt (N : ℝ) with ht
  have ht2 : t ^ 2 = N := Real.sq_sqrt hNpos.le
  have htpos : 0 < t := Real.sqrt_pos.mpr hNpos
  have B2 : ∀ a₁, ∑ z : ZMod N, ξ (upd2 x₁ x₂ d0 a₁ (some z)) = 0 :=
    fun a₁ => hbal x₂ (Function.update d0 x₁ a₁)
  have B1 : ∀ a₂, ∑ z : ZMod N, ξ (upd2 x₁ x₂ d0 (some z) a₂) = 0 := by
    intro a₂
    have := hbal x₁ (Function.update d0 x₂ a₂)
    simp only [upd2]
    rw [← this]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Function.update_comm hne]
  set A := ‖ξ (upd2 x₁ x₂ d0 none none)‖ with hA
  set B := ‖ξ (upd2 x₁ x₂ d0 none (some y))‖ with hB
  set C := ‖ξ (upd2 x₁ x₂ d0 (some y) none)‖ with hC
  set P := ∑ z : ZMod N, ‖ξ (upd2 x₁ x₂ d0 none (some z))‖ ^ 2 with hP
  set Q := ∑ z : ZMod N, ‖ξ (upd2 x₁ x₂ d0 (some z) none)‖ ^ 2 with hQ
  set Wt := ∑ a₁, ∑ a₂, ‖ξ (upd2 x₁ x₂ d0 a₁ a₂)‖ ^ 2 with hWt
  have hBP : t ^ 2 * B ^ 2 ≤ (t ^ 2 - 1) * P := by
    rw [ht2]
    exact balanced_bound (fun z => ξ (upd2 x₁ x₂ d0 none (some z))) (B2 none) y
  have hCQ : t ^ 2 * C ^ 2 ≤ (t ^ 2 - 1) * Q := by
    rw [ht2]
    exact balanced_bound (fun z => ξ (upd2 x₁ x₂ d0 (some z) none)) (B1 none) y
  have hW : A ^ 2 + P + Q ≤ Wt := by
    rw [hWt, Fintype.sum_option, Fintype.sum_option]
    have hQle : Q ≤ ∑ z : ZMod N, ∑ a₂, ‖ξ (upd2 x₁ x₂ d0 (some z) a₂)‖ ^ 2 := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [Fintype.sum_option]
      have : 0 ≤ ∑ z' : ZMod N, ‖ξ (upd2 x₁ x₂ d0 (some z) (some z'))‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
    linarith
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => by positivity
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => by positivity
  have hRI := real_ineq t A B C P Q (by rw [ht2]; exact hN1) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) hP0 hQ0 hBP hCQ
  -- the triangle inequality
  rw [eta_formula x₁ x₂ y hne ξ hbal d0]
  have htri : ‖ξ (upd2 x₁ x₂ d0 (some y) (some y)) + ξ (upd2 x₁ x₂ d0 none none) / (N : ℂ) +
      (ξ (upd2 x₁ x₂ d0 none (some y)) + ξ (upd2 x₁ x₂ d0 (some y) none)) / ((t : ℝ) : ℂ)‖ ≤
      ‖ξ (upd2 x₁ x₂ d0 (some y) (some y))‖ + (A / t ^ 2 + (B + C) / t) := by
    have e1 : ‖ξ (upd2 x₁ x₂ d0 none none) / (N : ℂ)‖ = A / t ^ 2 := by
      rw [norm_div, Complex.norm_natCast, ht2]
    have e2 : ‖(ξ (upd2 x₁ x₂ d0 none (some y)) + ξ (upd2 x₁ x₂ d0 (some y) none)) /
        ((t : ℝ) : ℂ)‖ ≤ (B + C) / t := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos]
      exact div_le_div_of_nonneg_right (norm_add_le _ _) htpos.le
    calc _ ≤ ‖ξ (upd2 x₁ x₂ d0 (some y) (some y)) + ξ (upd2 x₁ x₂ d0 none none) / (N : ℂ)‖ +
          ‖(ξ (upd2 x₁ x₂ d0 none (some y)) + ξ (upd2 x₁ x₂ d0 (some y) none)) /
            ((t : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ (‖ξ (upd2 x₁ x₂ d0 (some y) (some y))‖ + A / t ^ 2) + (B + C) / t := by
          gcongr
          · exact (norm_add_le _ _).trans (by rw [e1])
      _ = _ := by ring
  refine htri.trans ?_
  gcongr
  -- A/t² + (B+C)/t ≤ √(2/N) √Wt
  have hL0 : 0 ≤ A / t ^ 2 + (B + C) / t := by positivity
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  have e : A / t ^ 2 + (B + C) / t = (A + t * (B + C)) / t ^ 2 := by
    field_simp
  rw [e, div_pow, ← ht2]
  rw [div_le_iff₀ (by positivity)]
  have h4 : (t ^ 2) ^ 2 = t ^ 2 * t ^ 2 := by ring
  calc (A + t * (B + C)) ^ 2 ≤ 2 * t ^ 2 * (A ^ 2 + P + Q) := hRI
    _ ≤ 2 * t ^ 2 * Wt := by gcongr
    _ = 2 / t ^ 2 * Wt * (t ^ 2) ^ 2 := by field_simp

end Core3

lemma mink {α : Type} (s : Finset α) (u p q : α → ℝ) (hu : ∀ i ∈ s, 0 ≤ u i)
    (hup : ∀ i ∈ s, u i ≤ p i + q i) :
    ∑ i ∈ s, u i ^ 2 ≤ (Real.sqrt (∑ i ∈ s, p i ^ 2) + Real.sqrt (∑ i ∈ s, q i ^ 2)) ^ 2 := by
  have hp2 : 0 ≤ ∑ i ∈ s, p i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq2 : 0 ≤ ∑ i ∈ s, q i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s p q
  calc ∑ i ∈ s, u i ^ 2 ≤ ∑ i ∈ s, (p i + q i) ^ 2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        exact pow_le_pow_left₀ (hu i hi) (hup i hi) 2
    _ = ∑ i ∈ s, p i ^ 2 + 2 * ∑ i ∈ s, p i * q i + ∑ i ∈ s, q i ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_; ring
    _ ≤ ∑ i ∈ s, p i ^ 2 + 2 * (Real.sqrt (∑ i ∈ s, p i ^ 2) * Real.sqrt (∑ i ∈ s, q i ^ 2)) +
        ∑ i ∈ s, q i ^ 2 := by linarith
    _ = _ := by
        rw [add_sq, Real.sq_sqrt hp2, Real.sq_sqrt hq2]; ring

section Core4

variable {M N : ℕ} [NeZero N] (x₁ x₂ : Fin M) (y : ZMod N)

lemma core (hne : x₁ ≠ x₂) (ξ : DB M N → ℂ)
    (hbal : ∀ x d, ∑ z : ZMod N, ξ (Function.update d x (some z)) = 0) :
    ∑ f : Input M N, (if f x₁ = y ∧ f x₂ = y then ‖∑ d, Cp f d * ξ d‖ ^ 2 else 0) ≤
      (Real.sqrt (∑ d : DB M N, if d x₁ = some y ∧ d x₂ = some y then ‖ξ d‖ ^ 2 else 0) +
        Real.sqrt (2 / (N : ℝ)) * Real.sqrt (∑ d, ‖ξ d‖ ^ 2)) ^ 2 := by
  classical
  set D00 := Finset.univ.filter (fun d : DB M N => d x₁ = none ∧ d x₂ = none) with hD00
  have h1 : ∑ f : Input M N, (if f x₁ = y ∧ f x₂ = y then ‖∑ d, Cp f d * ξ d‖ ^ 2 else 0) ≤
      ∑ f : Input M N, ‖∑ d, Cp f d * zeta x₁ x₂ y ξ d‖ ^ 2 := by
    refine Finset.sum_le_sum fun f _ => ?_
    split_ifs with h
    · rw [core_eq x₁ x₂ y hne ξ f h.1 h.2]
    · positivity
  have h2 := bessel_cp (zeta x₁ x₂ y ξ)
  rw [zeta_norm x₁ x₂ y hne] at h2
  have h3 := mink D00 (fun d0 => ‖eta x₁ x₂ y ξ d0‖)
    (fun d0 => ‖ξ (upd2 x₁ x₂ d0 (some y) (some y))‖)
    (fun d0 => Real.sqrt (2 / (N : ℝ)) * Real.sqrt (∑ a₁, ∑ a₂, ‖ξ (upd2 x₁ x₂ d0 a₁ a₂)‖ ^ 2))
    (fun _ _ => norm_nonneg _) (fun d0 _ => eta_bound x₁ x₂ y hne ξ hbal d0)
  have e1 : ∑ d0 ∈ D00, ‖ξ (upd2 x₁ x₂ d0 (some y) (some y))‖ ^ 2 =
      ∑ d : DB M N, if d x₁ = some y ∧ d x₂ = some y then ‖ξ d‖ ^ 2 else 0 := by
    rw [split2 x₁ x₂ hne]
    refine Finset.sum_congr rfl fun d0 _ => ?_
    have hx1 : ∀ a₁ a₂, upd2 x₁ x₂ d0 a₁ a₂ x₁ = a₁ := fun a₁ a₂ => by simp [upd2_apply, hne]
    have hx2 : ∀ a₁ a₂, upd2 x₁ x₂ d0 a₁ a₂ x₂ = a₂ := fun a₁ a₂ => by simp [upd2_apply]
    simp_rw [hx1, hx2, ite_and]
    simp
  have e2 : ∑ d0 ∈ D00, (Real.sqrt (2 / (N : ℝ)) *
      Real.sqrt (∑ a₁, ∑ a₂, ‖ξ (upd2 x₁ x₂ d0 a₁ a₂)‖ ^ 2)) ^ 2 =
      2 / (N : ℝ) * ∑ d, ‖ξ d‖ ^ 2 := by
    rw [split2 x₁ x₂ hne (fun d => ‖ξ d‖ ^ 2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun d0 _ => ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  rw [e1, e2, Real.sqrt_mul (by positivity)] at h3
  exact h1.trans (h2.trans h3)

end Core4

lemma iso_sum {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (hU : star U * U = 1) (v : ι → ℂ) :
    ∑ i, ‖∑ j, U i j * v j‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 := by
  classical
  have key : ((∑ i, ‖∑ j, U i j * v j‖ ^ 2 : ℝ) : ℂ) = ((∑ j, ‖v j‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp_rw [← Complex.mul_conj', map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hS : ∀ j k : ι, ∑ i, U i j * v j * ((starRingEnd ℂ) (U i k) * (starRingEnd ℂ) (v k)) =
        v j * (starRingEnd ℂ) (v k) * (star U * U) k j := by
      intro j k
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.star_apply, Complex.star_def]
      ring
    have : ∀ j, ∑ i, ∑ k, U i j * v j * ((starRingEnd ℂ) (U i k) * (starRingEnd ℂ) (v k)) =
        v j * (starRingEnd ℂ) (v j) := by
      intro j
      rw [Finset.sum_comm]
      simp_rw [hS, hU, Matrix.one_apply]
      simp
    simp_rw [this]
  exact_mod_cast key

open Classical in
lemma mask_apply' {ι : Type} [Fintype ι] (p : ι → Prop) (v : H ι) (a : ι) :
    mask p v a = if p a then v a else 0 := by
  unfold mask
  rw [mat_apply']
  simp [Matrix.diagonal_apply]

open Classical in
lemma norm_sq_mask {ι : Type} [Fintype ι] (p : ι → Prop) (v : H ι) :
    ‖mask p v‖ ^ 2 = ∑ a, (if p a then ‖v a‖ ^ 2 else 0) := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mask_apply']
  split_ifs <;> simp

lemma oracle_unitary (M N : ℕ) (W : Type) [Fintype W] [DecidableEq W] [NeZero N] (f : Input M N) :
    star (Matrix.kronecker (QAlgorithms.xorOracle f) (1 : Matrix W W ℂ)) *
      Matrix.kronecker (QAlgorithms.xorOracle f) (1 : Matrix W W ℂ) = 1 := by
  set O := Matrix.kronecker (QAlgorithms.xorOracle f) (1 : Matrix W W ℂ) with hOdef
  set F := fourierReg M N W
  set D := Matrix.diagonal (fun r : Reg M N W => phase r.1.2 (f r.1.1)) with hD
  have hF : F * star F = 1 := fourierReg_unitary M N W
  have hF' : star F * F = 1 := mul_eq_one_comm.mp hF
  have hO : star F * O * F = D := fourier_oracle M N W f
  have hO2 : O = F * D * star F := by
    rw [← hO]
    simp only [Matrix.mul_assoc]
    rw [hF, Matrix.mul_one, ← Matrix.mul_assoc, hF, Matrix.one_mul]
  have hDD : star D * D = 1 := by
    rw [hD, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext r
    simp only [Pi.star_apply, phase]
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_pow,
      omega_norm, one_pow, one_pow]
    simp
  rw [hO2, star_mul, star_mul, star_star]
  have e : F * (star D * star F) * (F * D * star F) = F * (star D * (star F * F) * D) * star F := by
    simp only [Matrix.mul_assoc]
  rw [e, hF', Matrix.mul_one, hDD, Matrix.mul_one, hF]

lemma act_norm_sq {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (hU : star U * U = 1)
    (ψ : EuclideanSpace ℂ ι) :
    ∑ i, ‖QAlgorithms.act U ψ i‖ ^ 2 = ∑ i, ‖ψ i‖ ^ 2 := by
  simp only [QAlgorithms.act, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  exact iso_sum U hU _

lemma state_norm_sq {M N T : ℕ} {W : Type} [Fintype W] [DecidableEq W] [NeZero N]
    (A : Alg M N T W) (f : Input M N) (t : Fin (T+1)) :
    ∑ r, ‖computationalState A f t r‖ ^ 2 = 1 := by
  induction t using Fin.induction with
  | zero =>
    simp only [computationalState, QAlgorithms.QueryAlg.stateAt, Fin.induction_zero]
    rw [act_norm_sq _ (Matrix.mem_unitaryGroup_iff'.mp (A.U 0).2), ← EuclideanSpace.norm_sq_eq,
      A.start_unit, one_pow]
  | succ i ih =>
    have hstep : A.stateAt (QAlgorithms.xorOracle f) i.succ =
        QAlgorithms.act (A.U i.succ : Matrix _ _ ℂ)
          (QAlgorithms.act (Matrix.kronecker (QAlgorithms.xorOracle f) 1)
            (A.stateAt (QAlgorithms.xorOracle f) i.castSucc)) := by
      simp only [QAlgorithms.QueryAlg.stateAt, Fin.induction_succ]
    simp only [computationalState] at ih ⊢
    rw [hstep, act_norm_sq _ (Matrix.mem_unitaryGroup_iff'.mp (A.U i.succ).2),
      act_norm_sq _ (oracle_unitary M N W f), ih]

lemma cp_iso {M N : ℕ} [NeZero N] (c : Input M N → ℂ) :
    ∑ d : DB M N, ‖∑ f, Cp f d * c f‖ ^ 2 = ∑ f, ‖c f‖ ^ 2 := by
  classical
  have key : ((∑ d : DB M N, ‖∑ f, Cp f d * c f‖ ^ 2 : ℝ) : ℂ) = ((∑ f, ‖c f‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp_rw [← Complex.mul_conj', map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ f, ∑ d : DB M N, ∑ f', Cp f d * c f * ((starRingEnd ℂ) (Cp f' d) * (starRingEnd ℂ) (c f')) =
        c f * (starRingEnd ℂ) (c f) := by
      intro f
      rw [Finset.sum_comm]
      have hS : ∀ f', ∑ d : DB M N, Cp f d * c f * ((starRingEnd ℂ) (Cp f' d) * (starRingEnd ℂ) (c f')) =
          c f * (starRingEnd ℂ) (c f') * (if f = f' then 1 else 0) := by
        intro f'
        rw [← cp_orth f f', Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Complex.star_def, cp_star]
        ring
      simp_rw [hS]
      simp
    simp_rw [this]
  exact_mod_cast key

end L36

open L36 in
theorem solution {M N T : ℕ} {W : Type} [Fintype W] [DecidableEq W] [NeZero N]
    (hM : 0 < M) (A : Alg M N T W) (out : Reg M N W → Output M N) :
    success A out ≤ (progress A (Fin.last T) + Real.sqrt (2 / (N : ℝ)))^2 := by
  classical
  set F := fourierReg M N W with hFdef
  set Ψ := uniformJoint A (Fin.last T) with hΨdef
  set Φ := recordingState A (Fin.last T) with hΦdef
  have hΦ : compress M N W Ψ = Φ := LabelSymmetricCollision215.Collision.lemma_3_2 hM A (Fin.last T)
  have hF : F * star F = 1 := fourierReg_unitary M N W
  have hF' : star F * F = 1 := mul_eq_one_comm.mp hF
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set c : ℝ := Real.sqrt ((N : ℝ) ^ M) with hc
  have hcpos : 0 < c := Real.sqrt_pos.mpr (pow_pos hNpos M)
  have hc2 : c ^ 2 = (N : ℝ) ^ M := Real.sq_sqrt (by positivity)
  set G : Reg M N W → Input M N → ℂ := fun b f => ∑ r, F b r * Ψ (r, f) with hG
  set Φ' : Reg M N W → DB M N → ℂ := fun b d => ∑ r, F b r * Φ (r, d) with hΦ'
  -- (O1) computational amplitudes
  have hfour : ∀ f r, fourierState A f (Fin.last T) r =
      ∑ r', star F r r' * computationalState A f (Fin.last T) r' := by
    intro f r
    simp only [fourierState]
    rw [mat_apply']
  have hcomp : ∀ f b, computationalState A f (Fin.last T) b = (c : ℂ) * G b f := by
    intro f b
    have hcne : (c : ℂ) ≠ 0 := by exact_mod_cast hcpos.ne'
    have e : G b f = (∑ r, F b r * fourierState A f (Fin.last T) r) / (c : ℂ) := by
      simp only [hG, hΨdef, uniformJoint, WithLp.ofLp_toLp]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hc]; push_cast; ring
    rw [e]
    simp_rw [hfour, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ r', ∑ r, F b r * (star F r r' * computationalState A f (Fin.last T) r') =
        (F * star F) b r' * computationalState A f (Fin.last T) r' := by
      intro r'
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_; ring
    simp_rw [this, hF, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    field_simp
  -- (O2) success in terms of G
  have hsucc : success A out = ∑ b, ∑ f : Input M N,
      (if ValidOutput f (out b) then ‖G b f‖ ^ 2 else 0) := by
    unfold success
    rw [Finset.sum_comm]
    have hNM : ((N ^ M : ℕ) : ℝ) = c ^ 2 := by rw [hc2]; push_cast; ring
    rw [hNM, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs
    · rw [hcomp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcpos]
      field_simp
    · simp
  -- (O3) G through the recorded database
  have hΦapp : ∀ r d, Φ (r, d) = ∑ f, Cp f d * Ψ (r, f) := by
    intro r d
    rw [← hΦ, compress_apply]
    rfl
  have hGΦ : ∀ b f, G b f = ∑ d, Cp f d * Φ' b d := by
    intro b f
    simp only [hG, hΦ', hΦapp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    have : ∀ f', ∑ d : DB M N, Cp f d * (F b r * (Cp f' d * Ψ (r, f'))) =
        F b r * Ψ (r, f') * (if f = f' then 1 else 0) := by
      intro f'
      rw [← cp_orth f f', Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_; ring
    simp_rw [this]
    simp
  -- (O4) balance
  have hbal : ∀ b x d, ∑ z : ZMod N, Φ' b (Function.update d x (some z)) = 0 := by
    intro b x d
    simp only [hΦ', hΦapp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun f _ => ?_
    have : ∑ z : ZMod N, F b r * (Cp f (Function.update d x (some z)) * Ψ (r, f)) =
        F b r * Ψ (r, f) * ∑ z : ZMod N, Cp f (Function.update d x (some z)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_; ring
    rw [this, cp_balance, mul_zero]
  -- (O5) norms
  have hFiso : ∀ d, ∑ b, ‖Φ' b d‖ ^ 2 = ∑ r, ‖Φ (r, d)‖ ^ 2 := fun d =>
    iso_sum F hF' (fun r => Φ (r, d))
  have hΨnorm : ∑ r, ∑ f : Input M N, ‖Ψ (r, f)‖ ^ 2 = 1 := by
    rw [Finset.sum_comm]
    have hstarF : star (star F) * star F = 1 := by rw [star_star]; exact hF
    have : ∀ f : Input M N, ∑ r, ‖Ψ (r, f)‖ ^ 2 = 1 / c ^ 2 := by
      intro f
      have e : ∀ r, ‖Ψ (r, f)‖ ^ 2 = ‖fourierState A f (Fin.last T) r‖ ^ 2 / c ^ 2 := by
        intro r
        simp only [hΨdef, uniformJoint, WithLp.ofLp_toLp]
        rw [norm_div, div_pow]
        congr 1
        rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      simp_rw [e, ← Finset.sum_div, hfour]
      rw [iso_sum (star F) hstarF, state_norm_sq]
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc2]
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    field_simp
  have hnormΦ' : ∑ b, ∑ d, ‖Φ' b d‖ ^ 2 ≤ 1 := by
    rw [Finset.sum_comm]
    simp_rw [hFiso]
    rw [Finset.sum_comm]
    simp_rw [hΦapp, cp_iso]
    rw [hΨnorm]
  have hcoll : ∑ b, ∑ d, (if HasCollision d then ‖Φ' b d‖ ^ 2 else 0) =
      progress A (Fin.last T) ^ 2 := by
    have hR : progress A (Fin.last T) ^ 2 = ∑ d : DB M N, ∑ r : Reg M N W,
        (if HasCollision d then ‖Φ (r, d)‖ ^ 2 else 0) := by
      unfold progress collisionProjection
      rw [norm_sq_mask, Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_comm, hR]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : HasCollision d
    · simp only [h, if_true]; exact hFiso d
    · simp [h]
  -- (O6) per register value
  set S : Reg M N W → ℝ := fun b => ∑ f : Input M N,
    (if ValidOutput f (out b) then ‖G b f‖ ^ 2 else 0) with hS
  set p : Reg M N W → ℝ := fun b =>
    Real.sqrt (∑ d, (if HasCollision d then ‖Φ' b d‖ ^ 2 else 0)) with hp
  set q : Reg M N W → ℝ := fun b => Real.sqrt (∑ d, ‖Φ' b d‖ ^ 2) with hq
  have hS0 : ∀ b, 0 ≤ S b := fun b => Finset.sum_nonneg fun f _ => by split_ifs <;> positivity
  have hO6 : ∀ b, S b ≤ (p b + Real.sqrt (2 / (N : ℝ)) * q b) ^ 2 := by
    intro b
    simp only [hS]
    rcases hout : out b with _ | ⟨x₁, x₂, y⟩
    · have hnv : ∀ f : Input M N, ¬ ValidOutput f none := fun f h => h
      rw [Finset.sum_eq_zero (fun f _ => if_neg (hnv f))]
      exact sq_nonneg _
    · by_cases hlt : x₁ < x₂
      · have hne : x₁ ≠ x₂ := ne_of_lt hlt
        have e : ∀ f : Input M N, (if ValidOutput f (some (x₁, x₂, y)) then ‖G b f‖ ^ 2 else 0) =
            (if f x₁ = y ∧ f x₂ = y then ‖∑ d, Cp f d * Φ' b d‖ ^ 2 else 0) := by
          intro f
          simp only [ValidOutput, hlt, true_and, hGΦ]
        simp_rw [e]
        refine (core x₁ x₂ y hne (Φ' b) (hbal b)).trans ?_
        have hle : ∑ d : DB M N, (if d x₁ = some y ∧ d x₂ = some y then ‖Φ' b d‖ ^ 2 else 0) ≤
            ∑ d, (if HasCollision d then ‖Φ' b d‖ ^ 2 else 0) := by
          refine Finset.sum_le_sum fun d _ => ?_
          by_cases h : d x₁ = some y ∧ d x₂ = some y
          · rw [if_pos h, if_pos ⟨x₁, x₂, y, hlt, h.1, h.2⟩]
          · rw [if_neg h]; split_ifs <;> positivity
        have h1 := Real.sqrt_le_sqrt hle
        have h0 : 0 ≤ Real.sqrt (∑ d : DB M N,
            (if d x₁ = some y ∧ d x₂ = some y then ‖Φ' b d‖ ^ 2 else 0)) := Real.sqrt_nonneg _
        have hq0 : 0 ≤ Real.sqrt (2 / (N : ℝ)) * q b := by positivity
        exact pow_le_pow_left₀ (by positivity) (by simp only [hp]; linarith) 2
      · have e : ∀ f : Input M N, (if ValidOutput f (some (x₁, x₂, y)) then ‖G b f‖ ^ 2 else 0) = 0 := by
          intro f
          simp [ValidOutput, hlt]
        simp_rw [e, Finset.sum_const_zero]
        positivity
  -- (O7) assemble
  rw [hsucc]
  have hmink := mink Finset.univ (fun b => Real.sqrt (S b)) p (fun b => Real.sqrt (2 / (N : ℝ)) * q b)
    (fun b _ => Real.sqrt_nonneg _)
    (fun b _ => by
      have := Real.sqrt_le_sqrt (hO6 b)
      rwa [Real.sqrt_sq (by positivity)] at this)
  have e1 : ∑ b, Real.sqrt (S b) ^ 2 = ∑ b, S b :=
    Finset.sum_congr rfl fun b _ => Real.sq_sqrt (hS0 b)
  have e2 : ∑ b, p b ^ 2 = progress A (Fin.last T) ^ 2 := by
    rw [← hcoll]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact Real.sq_sqrt (Finset.sum_nonneg fun d _ => by split_ifs <;> positivity)
  have e3 : ∑ b, (Real.sqrt (2 / (N : ℝ)) * q b) ^ 2 ≤ 2 / (N : ℝ) := by
    have : ∑ b, (Real.sqrt (2 / (N : ℝ)) * q b) ^ 2 = 2 / (N : ℝ) * ∑ b, ∑ d, ‖Φ' b d‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    rw [this]
    calc 2 / (N : ℝ) * ∑ b, ∑ d, ‖Φ' b d‖ ^ 2 ≤ 2 / (N : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hnormΦ' (by positivity)
      _ = 2 / (N : ℝ) := mul_one _
  have hprog0 : 0 ≤ progress A (Fin.last T) := by unfold progress; exact norm_nonneg _
  rw [e1, e2, Real.sqrt_sq hprog0] at hmink
  have hfin : Real.sqrt (∑ b, (Real.sqrt (2 / (N : ℝ)) * q b) ^ 2) ≤ Real.sqrt (2 / (N : ℝ)) :=
    Real.sqrt_le_sqrt e3
  have hS_eq : (∑ b, ∑ f : Input M N, (if ValidOutput f (out b) then ‖G b f‖ ^ 2 else 0)) =
      ∑ b, S b := rfl
  rw [hS_eq]
  refine hmink.trans ?_
  have hprog : 0 ≤ progress A (Fin.last T) := norm_nonneg _
  exact pow_le_pow_left₀ (by positivity) (by unfold progress at hprog ⊢; linarith) 2
