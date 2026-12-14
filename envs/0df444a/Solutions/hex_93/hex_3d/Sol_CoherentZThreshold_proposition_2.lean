-- Prove2me | solution 1 for CoherentZThreshold.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:27:52.168789+00:00
-- url     : https://prove2.me/submissions/f55520cb-7d92-4c9f-ac0f-cd09802332cf

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

open CoherentZThreshold

namespace P2M_933de5da

variable {n mX mZ k : ℕ}

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

lemma one_add_one_zmod2 : (1 : ZMod 2) + 1 = 0 := by decide

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgn, one_add_one_zmod2]

lemma sgn_mul_self (a : ZMod 2) : sgn a * sgn a = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [sgn]

lemma sgn_zero : sgn 0 = 1 := by simp [sgn]

lemma star_sgn (a : ZMod 2) : star (sgn a) = sgn a := by
  rcases zmod2_cases a with rfl | rfl <;> simp [sgn]

/-- injectivity of `(α, y) ↦ α O_X + y H_X`. -/
lemma inj (C : CSSCode n mX mZ k) {α α' : F2Vec k} {y y' : F2Vec mX}
    (h : α ᵥ* C.OX + y ᵥ* C.HX = α' ᵥ* C.OX + y' ᵥ* C.HX) : α = α' ∧ y = y' := by
  have h1 : (α - α') ᵥ* C.OX + (y - y') ᵥ* C.HX = 0 := by
    rw [sub_vecMul, sub_vecMul]
    have : α ᵥ* C.OX - α' ᵥ* C.OX + (y ᵥ* C.HX - y' ᵥ* C.HX) =
      (α ᵥ* C.OX + y ᵥ* C.HX) - (α' ᵥ* C.OX + y' ᵥ* C.HX) := by abel
    rw [this, h, sub_self]
  have hHO : C.HX * C.OZᵀ = 0 := by
    have := congrArg Matrix.transpose C.OZ_HX
    simpa [Matrix.transpose_mul] using this
  have h2 := congrArg (fun v => v ᵥ* C.OZᵀ) h1
  simp only [add_vecMul, vecMul_vecMul, C.OX_OZ, hHO, vecMul_one, vecMul_zero, add_zero,
    zero_vecMul] at h2
  have hα : α = α' := sub_eq_zero.mp h2
  subst hα
  refine ⟨rfl, ?_⟩
  rw [sub_self, zero_vecMul, zero_add] at h1
  have hli := C.HX_indep
  rw [Fintype.linearIndependent_iff] at hli
  have h3 : ∑ i, (y - y') i • C.HX i = 0 := by
    rw [← h1]
    ext j
    simp [vecMul, dotProduct, Finset.sum_apply, mul_comm]
  have := hli _ h3
  exact sub_eq_zero.mp (funext this)

lemma ket_term (a b : ℂ) (x x' : F2Vec n) (d : F2Vec n → ℂ) :
    star (a • ket x) ⬝ᵥ (diagonal d *ᵥ (b • ket x')) =
      star a * b * d x' * (if x = x' then 1 else 0) := by
  simp only [ket, star_smul, Matrix.mulVec_smul, diagonal_mulVec_single, smul_dotProduct,
    dotProduct_smul, ← Pi.single_star, star_one, single_dotProduct, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp_all <;> ring

lemma c_sq (m : ℕ) :
    star (((Real.sqrt 2 ^ m : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 ^ m : ℝ) : ℂ)⁻¹ = ((2 : ℂ) ^ m)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    ← mul_pow, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

lemma sandwich (C : CSSCode n mX mZ k) (s s' : F2Vec mX) (α β : F2Vec k) (d : F2Vec n → ℂ) :
    star (ketSZ C s α) ⬝ᵥ (diagonal d *ᵥ ketSZ C s' β) =
      if α = β then ((2 : ℂ) ^ mX)⁻¹ *
        ∑ y, sgn (s ⬝ᵥ y) * sgn (s' ⬝ᵥ y) * d (α ᵥ* C.OX + y ᵥ* C.HX) else 0 := by
  unfold ketSZ
  rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, star_sum,
    Matrix.mulVec_sum, sum_dotProduct]
  simp_rw [dotProduct_sum, ket_term, star_sgn]
  have key : ∀ y y' : F2Vec mX,
      (if α ᵥ* C.OX + y ᵥ* C.HX = β ᵥ* C.OX + y' ᵥ* C.HX then (1 : ℂ) else 0) =
        if α = β ∧ y = y' then 1 else 0 := by
    intro y y'
    by_cases h : α ᵥ* C.OX + y ᵥ* C.HX = β ᵥ* C.OX + y' ᵥ* C.HX
    · rw [if_pos h, if_pos (inj C h)]
    · rw [if_neg h, if_neg]
      rintro ⟨rfl, rfl⟩
      exact h rfl
  simp_rw [key]
  split_ifs with hαβ
  · subst hαβ
    simp only [true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, smul_eq_mul]
    rw [← mul_assoc, c_sq]
  · simp [hαβ]

lemma card_F2Vec (m : ℕ) : (Fintype.card (F2Vec m) : ℂ) = (2 : ℂ) ^ m := by
  simp [F2Vec, ZMod.card]

lemma sum_one_F2Vec (m : ℕ) : ∑ _y : F2Vec m, (1 : ℂ) = (2 : ℂ) ^ m := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_F2Vec]

lemma two_pow_ne (m : ℕ) : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero

lemma orth (C : CSSCode n mX mZ k) (s : F2Vec mX) (α β : F2Vec k) :
    star (ketSZ C s α) ⬝ᵥ ketSZ C s β = if α = β then 1 else 0 := by
  have h := sandwich C s s α β (fun _ => 1)
  rw [diagonal_one, one_mulVec] at h
  rw [h]
  split_ifs
  · simp only [mul_one, sgn_mul_self, sum_one_F2Vec]
    exact inv_mul_cancel₀ (two_pow_ne mX)
  · rfl

lemma projS_mulVec (C : CSSCode n mX mZ k) (s : F2Vec mX) (w : F2Vec n → ℂ) :
    projS C s *ᵥ w = ∑ β, (star (ketSZ C s β) ⬝ᵥ w) • ketSZ C s β := by
  unfold projS
  rw [sum_mulVec]
  simp_rw [vecMulVec_mulVec, op_smul_eq_smul]

lemma projQ_ket (C : CSSCode n mX mZ k) (α : F2Vec k) :
    projQ C *ᵥ ketSZ C 0 α = ketSZ C 0 α := by
  unfold projQ
  rw [projS_mulVec]
  simp_rw [orth, ite_smul, one_smul, zero_smul]
  simp

/-- `c_s(α) = ⟨s, α| U_θ |0, α⟩`. -/
noncomputable def cs (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (s : F2Vec mX) (α : F2Vec k) : ℂ :=
  star (ketSZ C s α) ⬝ᵥ (Utheta θ *ᵥ ketSZ C 0 α)

lemma U_offdiag (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (s : F2Vec mX) (α β : F2Vec k) :
    star (ketSZ C s α) ⬝ᵥ (Utheta θ *ᵥ ketSZ C 0 β) = if α = β then cs C θ s α else 0 := by
  split_ifs with h
  · subst h; rfl
  · unfold Utheta
    rw [sandwich, if_neg h]

lemma Z_step (C : CSSCode n mX mZ k) (f : F2Vec mX → F2Vec k) (e : F2Vec mX → F2Vec n)
    (he : IsRecoveryFor C f e) (s : F2Vec mX) (α : F2Vec k) :
    star (ketSZ C 0 α) ⬝ᵥ (Zop (e s) *ᵥ ketSZ C s α) = sgn (α ⬝ᵥ f s) := by
  unfold Zop
  rw [sandwich, if_pos rfl]
  have hx : ∀ y : F2Vec mX, e s ⬝ᵥ (α ᵥ* C.OX + y ᵥ* C.HX) = α ⬝ᵥ f s + y ⬝ᵥ s := by
    intro y
    rw [dotProduct_add, dotProduct_comm, dotProduct_comm (e s), ← dotProduct_mulVec,
      ← dotProduct_mulVec, (he s).1, (he s).2]
  simp_rw [hx, sgn_add, zero_dotProduct, dotProduct_comm _ s]
  have : ∀ y : F2Vec mX, sgn 0 * sgn (s ⬝ᵥ y) * (sgn (α ⬝ᵥ f s) * sgn (s ⬝ᵥ y)) =
      sgn (α ⬝ᵥ f s) := by
    intro y
    rw [sgn_zero]
    calc 1 * sgn (s ⬝ᵥ y) * (sgn (α ⬝ᵥ f s) * sgn (s ⬝ᵥ y))
        = sgn (α ⬝ᵥ f s) * (sgn (s ⬝ᵥ y) * sgn (s ⬝ᵥ y)) := by ring
      _ = sgn (α ⬝ᵥ f s) := by rw [sgn_mul_self, mul_one]
  simp_rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_F2Vec]
  field_simp

lemma trace_logicalKraus (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (f : F2Vec mX → F2Vec k)
    (e : F2Vec mX → F2Vec n) (he : IsRecoveryFor C f e) (s : F2Vec mX) :
    ∑ α, logicalKraus C θ e s α α = ∑ α, sgn (α ⬝ᵥ f s) * cs C θ s α := by
  refine Finset.sum_congr rfl fun α _ => ?_
  have h1 : logicalKraus C θ e s α α =
      star (ketSZ C 0 α) ⬝ᵥ (krausOp C θ e s *ᵥ ketSZ C 0 α) := by
    unfold logicalKraus encoder
    simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, dotProduct, mulVec,
      Finset.sum_mul, Finset.mul_sum, Pi.star_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    ring
  rw [h1]
  unfold krausOp
  rw [← mulVec_mulVec, projQ_ket, ← mulVec_mulVec, ← mulVec_mulVec, projS_mulVec]
  simp_rw [U_offdiag, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    mulVec_smul, dotProduct_smul, Z_step C f e he, smul_eq_mul]
  ring

lemma amp_eq (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (s : F2Vec mX) (u : F2Vec k) :
    amp C θ s u = ((2 : ℂ) ^ k)⁻¹ * ∑ α, sgn (α ⬝ᵥ u) * cs C θ s α := by
  unfold amp ketSX
  rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, star_sum,
    Matrix.mulVec_sum, sum_dotProduct]
  simp only [dotProduct_sum, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    star_sgn, U_offdiag, smul_eq_mul]
  rw [← mul_assoc, c_sq]
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [dotProduct_zero, sgn_zero, one_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

lemma chan_apply {ι σ : Type*} [Fintype ι] [Fintype σ] (L : σ → Matrix ι ι ℂ)
    (B : Matrix ι ι ℂ) (r r' : ι) :
    (∑ s, L s * B * (L s)ᴴ) r r' = ∑ s, ∑ a, ∑ a', L s r a * B a a' * star (L s r' a') := by
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]

lemma idTensor_kraus_apply {ι σ : Type*} [Fintype ι] [Fintype σ] (L : σ → Matrix ι ι ℂ)
    (X : Matrix (ι × ι) (ι × ι) ℂ) (p p' : ι × ι) :
    idTensor (fun ρ => ∑ s, L s * ρ * (L s)ᴴ) X p p' =
      ∑ s, ∑ a, ∑ a', L s p.2 a * X (p.1, a) (p'.1, a') * star (L s p'.2 a') := by
  unfold idTensor
  exact chan_apply L (fun a a' => X (p.1, a) (p'.1, a')) p.2 p'.2

lemma entFidelity_kraus {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (L : σ → Matrix ι ι ℂ) :
    entFidelity (fun ρ => ∑ s, L s * ρ * (L s)ᴴ) =
      ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ s, Complex.normSq (∑ r, L s r r) := by
  unfold entFidelity
  simp only [mulVec, dotProduct, idTensor_kraus_apply]
  unfold maxEntVec
  set c : ℂ := ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ with hc_def
  have hcs : star c = c := by
    rw [hc_def, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  simp only [vecMulVec, Fintype.sum_prod_type, Pi.star_apply,
    of_apply, apply_ite star,
    star_zero, hcs, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_const_zero]
  have hcc : star c * c = ((Fintype.card ι : ℝ) : ℂ)⁻¹ := by
    rw [hcs, hc_def, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have : (∑ x, c * ∑ x_1, (∑ x_2, L x_2 x x * (c * c) * star (L x_2 x_1 x_1)) * c) =
      ((((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ s, Complex.normSq (∑ r, L s r r) : ℝ) : ℂ) := by
    have h2' : c * c = ((Fintype.card ι : ℂ))⁻¹ := by
      calc c * c = star c * c := by rw [hcs]
        _ = _ := hcc
        _ = _ := by rw [Complex.ofReal_natCast]
    push_cast
    simp_rw [← Complex.mul_conj, ← Complex.star_def, star_sum, Finset.sum_mul, Finset.mul_sum]
    calc (∑ x, ∑ x_1, ∑ i, c * (L i x x * (c * c) * star (L i x_1 x_1) * c))
        = ∑ x, ∑ i, ∑ x_1, c * (L i x x * (c * c) * star (L i x_1 x_1) * c) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ i, ∑ x, ∑ x_1, c * (L i x x * (c * c) * star (L i x_1 x_1) * c) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ =>
            Finset.sum_congr rfl fun r' _ => ?_
          rw [show c * (L s r r * (c * c) * star (L s r' r') * c) =
            (c * c) * (c * c) * (L s r r * star (L s r' r')) by ring, h2']
          ring
  rw [this, Complex.ofReal_re]

end P2M_933de5da

open P2M_933de5da in
theorem solution {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4) :
    (∀ (f : F2Vec mX → F2Vec k) (e : F2Vec mX → F2Vec n), IsRecoveryFor C f e →
      entFidelity (logicalChannel C θ e) = ∑ s : F2Vec mX, Qprob C θ s (f s)) ∧
    (∀ (uhat : F2Vec mX → F2Vec k) (e : F2Vec mX → F2Vec n), IsMLDecoder C θ uhat →
      IsRecoveryFor C uhat e →
      entFidelity (logicalChannel C θ e) = ∑ s : F2Vec mX, ⨆ u : F2Vec k, Qprob C θ s u) ∧
    (∀ (uhat f : F2Vec mX → F2Vec k) (e e' : F2Vec mX → F2Vec n), IsMLDecoder C θ uhat →
      IsRecoveryFor C uhat e → IsRecoveryFor C f e' →
      entFidelity (logicalChannel C θ e') ≤ entFidelity (logicalChannel C θ e)) := by
  have part1 : ∀ (f : F2Vec mX → F2Vec k) (e : F2Vec mX → F2Vec n), IsRecoveryFor C f e →
      entFidelity (logicalChannel C θ e) = ∑ s : F2Vec mX, Qprob C θ s (f s) := by
    intro f e he
    have hL : logicalChannel C θ e =
        fun ρ => ∑ s, logicalKraus C θ e s * ρ * (logicalKraus C θ e s)ᴴ := rfl
    rw [hL, entFidelity_kraus]
    have htr : ∀ s, ∑ r, logicalKraus C θ e s r r = (2 : ℂ) ^ k * amp C θ s (f s) := by
      intro s
      rw [trace_logicalKraus C θ f e he, amp_eq, ← mul_assoc, mul_inv_cancel₀ (two_pow_ne k),
        one_mul]
    simp_rw [htr]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hcard : (Fintype.card (F2Vec k) : ℝ) = 2 ^ k := by simp [F2Vec, ZMod.card]
    have h2 : Complex.normSq ((2 : ℂ) ^ k) = ((2 : ℝ) ^ k) ^ 2 := by
      rw [map_pow, show Complex.normSq (2 : ℂ) = 4 by norm_num [Complex.normSq_apply], ← pow_mul,
        mul_comm, pow_mul]
      norm_num
    rw [Complex.normSq_mul, Qprob, hcard, h2]
    field_simp
  refine ⟨part1, ?_, ?_⟩
  · intro uhat e hML he
    rw [part1 uhat e he]
    refine Finset.sum_congr rfl fun s _ => ?_
    apply le_antisymm
    · exact le_ciSup (Set.finite_range _).bddAbove (uhat s)
    · exact ciSup_le fun u => hML s u
  · intro uhat f e e' hML he he'
    rw [part1 uhat e he, part1 f e' he']
    exact Finset.sum_le_sum fun s _ => hML s (f s)
