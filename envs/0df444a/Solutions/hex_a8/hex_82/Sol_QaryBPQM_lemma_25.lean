-- Prove2me | solution 1 for QaryBPQM.lemma_25
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:27:38.256359+00:00
-- url     : https://prove2.me/submissions/f0a8ea59-2670-4af2-bd4a-fbcc8228bc7e

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_cd.hex_bf.Def_QaryBPQM_Unitaries

open QaryBPQM
open Finset
open scoped Kronecker Matrix InnerProductSpace ComplexConjugate MatrixOrder ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace L25

section general

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The rank-one matrix `|u⟩⟨v|`. -/
noncomputable def kb (u v : EuclideanSpace ℂ n) : Matrix n n ℂ := fun i j => u i * conj (v j)

lemma kb_mul_kb (u v w z : EuclideanSpace ℂ n) : kb u v * kb w z = ⟪v, w⟫_ℂ • kb u z := by
  ext i j
  simp only [kb, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

lemma kb_psd (u : EuclideanSpace ℂ n) : (kb u u).PosSemidef := by
  have := Matrix.posSemidef_vecMulVec_self_star (WithLp.ofLp u)
  convert this using 1
  ext i j
  simp [kb, Matrix.vecMulVec_apply]

lemma trace_kb (u : EuclideanSpace ℂ n) : (kb u u).trace = ⟪u, u⟫_ℂ := by
  simp only [Matrix.trace, Matrix.diag, kb, PiLp.inner_apply, RCLike.inner_apply]

variable {X : Type} [Fintype X] [DecidableEq X]

lemma blk_mul (A B C D : X → EuclideanSpace ℂ n) (a b : X → ℂ)
    (h : ∀ x y, x ≠ y → ⟪B x, C y⟫_ℂ = 0) :
    (∑ x, a x • kb (A x) (B x)) * (∑ y, b y • kb (C y) (D y)) =
      ∑ x, (a x * b x * ⟪B x, C x⟫_ℂ) • kb (A x) (D x) := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_eq_single x]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, kb_mul_kb, smul_smul]
  · intro y _ hyx
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, kb_mul_kb, h x y (Ne.symm hyx), zero_smul,
      smul_zero]
  · intro hx
    exact absurd (Finset.mem_univ x) hx


lemma og_nonneg (V : X → EuclideanSpace ℂ n) (c : X → ℝ) (hc : ∀ x, 0 ≤ c x) :
    0 ≤ ∑ x, ((c x : ℝ) : ℂ) • kb (V x) (V x) := by
  apply Finset.sum_nonneg
  intro x _
  rw [Matrix.nonneg_iff_posSemidef]
  exact (kb_psd (V x)).smul (by exact_mod_cast hc x)

lemma kb_zero_left (v : EuclideanSpace ℂ n) : kb (0 : EuclideanSpace ℂ n) v = 0 := by
  ext i j
  simp [kb]

lemma og_sqrt (V : X → EuclideanSpace ℂ n) (hV : ∀ x y, x ≠ y → ⟪V x, V y⟫_ℂ = 0)
    (d : X → ℝ) (hd : ∀ x, 0 ≤ d x) :
    CFC.sqrt (∑ x, ((d x : ℝ) : ℂ) • kb (V x) (V x)) =
      ∑ x, ((Real.sqrt (d x) / ‖V x‖ : ℝ) : ℂ) • kb (V x) (V x) := by
  rw [CFC.sqrt_eq_iff _ _ (og_nonneg V d hd)
    (og_nonneg V _ (fun x => div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))]
  rw [blk_mul V V V V _ _ hV]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases h0 : V x = 0
  · rw [h0, kb_zero_left, smul_zero, smul_zero]
  · have hn : ‖V x‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    congr 1
    rw [inner_self_eq_norm_sq_to_K]
    have e : ((Real.sqrt (d x) / ‖V x‖ : ℝ) : ℂ) * ((Real.sqrt (d x) / ‖V x‖ : ℝ) : ℂ) *
        ((‖V x‖ : ℝ) : ℂ) ^ 2 = (((Real.sqrt (d x) * Real.sqrt (d x)) / (‖V x‖ ^ 2) * ‖V x‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    erw [e]
    rw [Real.mul_self_sqrt (hd x), div_mul_cancel₀ _ (pow_ne_zero 2 hn)]

lemma og_trace (V : X → EuclideanSpace ℂ n) (c : X → ℝ) :
    (∑ x, ((c x : ℝ) : ℂ) • kb (V x) (V x)).trace.re = ∑ x, c x * ‖V x‖ ^ 2 := by
  rw [Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, trace_kb, inner_self_eq_norm_sq_to_K, smul_eq_mul]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have e : ((c x : ℝ) : ℂ) * ((‖V x‖ : ℝ) : ℂ) ^ 2 = ((c x * ‖V x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  erw [e]
  exact Complex.ofReal_re _

/-- Root fidelity of two "orthogonally decomposed" states. -/
lemma og_rootFid (V W : X → EuclideanSpace ℂ n) (hV : ∀ x y, x ≠ y → ⟪V x, V y⟫_ℂ = 0)
    (hVW : ∀ x y, x ≠ y → ⟪V x, W y⟫_ℂ = 0) :
    rootFid (∑ x, kb (V x) (V x)) (∑ x, kb (W x) (W x)) = ∑ x, ‖⟪V x, W x⟫_ℂ‖ := by
  have h1 : ∀ (U : X → EuclideanSpace ℂ n), ∑ x, kb (U x) (U x) =
      ∑ x, (((1 : ℝ) : ℝ) : ℂ) • kb (U x) (U x) := by
    intro U
    simp
  unfold rootFid
  rw [h1 V, h1 W, og_sqrt V hV _ (fun x => zero_le_one)]
  rw [blk_mul V V W W _ _ (fun x y hxy => hVW x y hxy)]
  rw [blk_mul V W V V _ _ (fun x y hxy => by
    rw [← inner_conj_symm, hVW y x (Ne.symm hxy), map_zero])]
  have hcoef : ∀ x, ((Real.sqrt 1 / ‖V x‖ : ℝ) : ℂ) * (((1 : ℝ) : ℝ) : ℂ) * ⟪V x, W x⟫_ℂ *
      ((Real.sqrt 1 / ‖V x‖ : ℝ) : ℂ) * ⟪W x, V x⟫_ℂ =
      (((‖⟪V x, W x⟫_ℂ‖ / ‖V x‖) ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [← inner_conj_symm (W x) (V x)]
    have e : ⟪V x, W x⟫_ℂ * conj ⟪V x, W x⟫_ℂ = ((‖⟪V x, W x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc ((Real.sqrt 1 / ‖V x‖ : ℝ) : ℂ) * (((1 : ℝ) : ℝ) : ℂ) * ⟪V x, W x⟫_ℂ *
          ((Real.sqrt 1 / ‖V x‖ : ℝ) : ℂ) * conj ⟪V x, W x⟫_ℂ
        = ((Real.sqrt 1 / ‖V x‖ : ℝ) : ℂ) * ((Real.sqrt 1 / ‖V x‖ : ℝ) : ℂ) *
            (⟪V x, W x⟫_ℂ * conj ⟪V x, W x⟫_ℂ) := by push_cast; ring
      _ = (((‖⟪V x, W x⟫_ℂ‖ / ‖V x‖) ^ 2 : ℝ) : ℂ) := by
        rw [e, Real.sqrt_one]
        push_cast
        ring
  simp_rw [hcoef]
  rw [og_sqrt V hV _ (fun x => sq_nonneg _), og_trace]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Real.sqrt_sq (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  by_cases h0 : V x = 0
  · rw [h0]
    simp
  · have hn : ‖V x‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    field_simp

lemma kb_sum {K L : Type} [Fintype K] [Fintype L]
    (a : K → ℂ) (x : K → EuclideanSpace ℂ n) (b : L → ℂ) (y : L → EuclideanSpace ℂ n) :
    kb (∑ k, a k • x k) (∑ k, b k • y k) = ∑ k, ∑ k', (a k * conj (b k')) • kb (x k) (y k') := by
  ext i j
  simp only [kb, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, map_sum, map_mul, Matrix.sum_apply, Matrix.smul_apply]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun k' _ => ?_))
  ring

lemma pureDM_eq_kb (a : EuclideanSpace ℂ n) : pureDM a = kb a a := rfl

lemma rootFid_pure (a b : EuclideanSpace ℂ n) : rootFid (pureDM a) (pureDM b) = ‖⟪a, b⟫_ℂ‖ := by
  have h := og_rootFid (X := Unit) (fun _ => a) (fun _ => b) (fun x y h => absurd (Subsingleton.elim x y) h)
    (fun x y h => absurd (Subsingleton.elim x y) h)
  simp only [Fintype.sum_unique] at h
  exact h

end general

section fid

variable {q : ℕ} [NeZero q]

lemma rou_eq (q : ℕ) (k : ZMod q) :
    rou q k = Complex.exp (2 * Real.pi * Complex.I / q) ^ k.val := by
  rw [rou, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma prim (q : ℕ) [NeZero q] : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / q)) q :=
  Complex.isPrimitiveRoot_exp q (NeZero.ne q)

lemma rou_add (q : ℕ) [NeZero q] (a b : ZMod q) : rou q (a + b) = rou q a * rou q b := by
  rw [rou_eq, rou_eq, rou_eq, ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ (prim q).pow_eq_one).symm

lemma rou_zero (q : ℕ) [NeZero q] : rou q 0 = 1 := by
  rw [rou_eq, ZMod.val_zero, pow_zero]

lemma rou_ne_one (q : ℕ) [NeZero q] (c : ZMod q) (hc : c ≠ 0) : rou q c ≠ 1 := by
  rw [rou_eq]
  intro h
  have hdvd := (prim q).pow_eq_one_iff_dvd c.val |>.mp h
  have hlt := ZMod.val_lt c
  have hpos : 0 < c.val := by
    rcases Nat.eq_zero_or_pos c.val with h0 | h0
    · exact absurd ((ZMod.val_eq_zero c).mp h0) hc
    · exact h0
  exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)

/-- the additive character `j ↦ ω^{c j}` -/
noncomputable def qbChar (q : ℕ) [NeZero q] (c : ZMod q) : AddChar (ZMod q) ℂ where
  toFun j := rou q (c * j)
  map_zero_eq_one' := by simp [rou_zero]
  map_add_eq_mul' a b := by rw [mul_add, rou_add]

lemma sum_rou (q : ℕ) [NeZero q] (c : ZMod q) :
    ∑ j : ZMod q, rou q (c * j) = if c = 0 then (q : ℂ) else 0 := by
  split_ifs with hc
  · subst hc; simp [rou_zero]
  · have hne : qbChar q c ≠ 1 := by
      intro h
      have := congrArg (fun χ : AddChar (ZMod q) ℂ => χ 1) h
      simp only [qbChar, AddChar.coe_mk, mul_one, AddChar.one_apply] at this
      exact rou_ne_one q c hc this
    have := AddChar.sum_eq_zero_of_ne_one hne
    simpa [qbChar] using this

lemma rou_conj (q : ℕ) [NeZero q] (a : ZMod q) : conj (rou q a) = rou q (-a) := by
  have h1 : rou q a * rou q (-a) = 1 := by rw [← rou_add, add_neg_cancel, rou_zero]
  have hn : ‖rou q a‖ = 1 := by
    rw [rou, show 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ)
      = ((2 * Real.pi * a.val / q : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have h2 : rou q a * conj (rou q a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
  have hne : rou q a ≠ 0 := by intro h; rw [h] at hn; simp at hn
  exact mul_left_cancel₀ hne (h2.trans h1.symm)



lemma chanFid_shift {n : Type} [Fintype n] [DecidableEq n] (W : ZMod q → Matrix n n ℂ)
    (K : ZMod q → ℝ) (h : ∀ u u', rootFid (W u) (W u') = K (u' - u)) :
    chanFid W = (1 / ((q : ℝ) - 1)) * ∑ d ∈ univ.erase (0 : ZMod q), K d := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold chanFid
  simp_rw [h]
  have hin : ∀ u : ZMod q, ∑ u' ∈ univ.erase u, K (u' - u) = ∑ d ∈ univ.erase (0 : ZMod q), K d := by
    intro u
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_erase_eq_sub (Finset.mem_univ _),
      sub_self]
    congr 1
    exact Fintype.sum_equiv (Equiv.subRight u) _ _ (fun _ => rfl)
  simp_rw [hin]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp

lemma inner_tensor {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (a c : EuclideanSpace ℂ ι₁)
    (b d : EuclideanSpace ℂ ι₂) :
    ⟪tensorVec a b, tensorVec c d⟫_ℂ = ⟪a, c⟫_ℂ * ⟪b, d⟫_ℂ := by
  simp only [PiLp.inner_apply, tensorVec, PiLp.toLp_apply, RCLike.inner_apply, map_mul]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

lemma kron_pureDM {ι₁ ι₂ : Type} (a : EuclideanSpace ℂ ι₁) (b : EuclideanSpace ℂ ι₂) :
    pureDM a ⊗ₖ pureDM b = pureDM (tensorVec a b) := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  simp only [pureDM, tensorVec, Matrix.kronecker_apply, Matrix.kroneckerMap_apply,
    PiLp.toLp_apply, map_mul]
  ring

lemma fid_pure {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : ZMod q → EuclideanSpace ℂ ι)
    (hψ : IsSymPSC ψ) :
    chanFid (pureChan ψ) = (1 / ((q : ℝ) - 1)) * ∑ d ∈ univ.erase (0 : ZMod q), ‖gram ψ 0 d‖ := by
  apply chanFid_shift
  intro u u'
  simp only [pureChan]
  rw [rootFid_pure]
  have h := hψ.2 u u'
  exact congrArg norm h

lemma norm_rou (a : ZMod q) : ‖rou q a‖ = 1 := by
  have h : rou q a * conj (rou q a) = 1 := by
    rw [rou_conj, ← rou_add, add_neg_cancel, rou_zero]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  have h2 : ‖rou q a‖ ^ 2 = 1 := by exact_mod_cast h
  have h3 : 0 ≤ ‖rou q a‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖rou q a‖ - 1), sq_nonneg (‖rou q a‖ + 1)]

section comb

variable {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  (ψ₁ : ZMod q → EuclideanSpace ℂ ι₁) (ψ₂ : ZMod q → EuclideanSpace ℂ ι₂)

lemma fid_bit (hψ₁ : IsSymPSC ψ₁) (hψ₂ : IsSymPSC ψ₂) :
    chanFid (bitComb (pureChan ψ₁) (pureChan ψ₂)) = (1 / ((q : ℝ) - 1)) *
      ∑ d ∈ univ.erase (0 : ZMod q), ‖gram ψ₁ 0 d‖ * ‖gram ψ₂ 0 d‖ := by
  apply chanFid_shift
  intro u u'
  simp only [bitComb, pureChan, kron_pureDM]
  rw [rootFid_pure, inner_tensor, norm_mul]
  rw [show ⟪ψ₁ u, ψ₁ u'⟫_ℂ = gram ψ₁ 0 (u' - u) from hψ₁.2 u u',
    show ⟪ψ₂ u, ψ₂ u'⟫_ℂ = gram ψ₂ 0 (u' - u) from hψ₂.2 u u']

/-- The Fourier components of the check-node output. -/
noncomputable def Xc (m l : ZMod q) : EuclideanSpace ℂ (ι₁ × ι₂) :=
  ∑ u, (1 / (q : ℂ) * rou q (u * m)) • tensorVec (ψ₁ u) (ψ₂ (u - l))

lemma check_decomp (l : ZMod q) :
    checkComb (pureChan ψ₁) (pureChan ψ₂) l = ∑ m, kb (Xc ψ₁ ψ₂ m l) (Xc ψ₁ ψ₂ m l) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold Xc
  simp_rw [kb_sum]
  have hc : ∀ m u u' : ZMod q, (1 / (q : ℂ) * rou q (u * m)) * conj (1 / (q : ℂ) * rou q (u' * m)) =
      (1 / (q : ℂ)) ^ 2 * rou q ((u - u') * m) := by
    intro m u u'
    rw [map_mul, rou_conj, map_div₀, map_one, Complex.conj_natCast]
    rw [show (1 / (q : ℂ)) * rou q (u * m) * (1 / q * rou q (-(u' * m))) =
      (1 / (q : ℂ)) ^ 2 * (rou q (u * m) * rou q (-(u' * m))) by ring]
    rw [← rou_add]
    congr 2
    ring
  simp_rw [hc]
  rw [Finset.sum_comm]
  simp only [checkComb, pureChan, kron_pureDM]
  simp only [pureDM_eq_kb]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Finset.mul_sum]
  have hs : ∀ u' : ZMod q, ∑ m : ZMod q, rou q ((u - u') * m) = if u - u' = 0 then (q : ℂ) else 0 :=
    fun u' => sum_rou q (u - u')
  simp_rw [hs]
  rw [Finset.sum_eq_single u]
  · rw [sub_self, if_pos rfl]
    congr 1
    field_simp
  · intro b _ hb
    rw [if_neg (sub_ne_zero.mpr (Ne.symm hb)), mul_zero, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma check_inner (hψ₁ : IsSymPSC ψ₁) (hψ₂ : IsSymPSC ψ₂) (m m' l l' : ZMod q) :
    ⟪Xc ψ₁ ψ₂ m l, Xc ψ₁ ψ₂ m' l'⟫_ℂ = if m = m' then (1 / (q : ℂ)) *
      ∑ a, gram ψ₁ 0 a * gram ψ₂ 0 (a - (l' - l)) * rou q (a * m) else 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold Xc
  rw [sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, inner_tensor]
  have hg1 : ∀ a b, ⟪ψ₁ a, ψ₁ b⟫_ℂ = gram ψ₁ 0 (b - a) := fun a b => hψ₁.2 a b
  have hg2 : ∀ a b, ⟪ψ₂ a, ψ₂ b⟫_ℂ = gram ψ₂ 0 (b - a) := fun a b => hψ₂.2 a b
  simp_rw [hg1, hg2]
  have hre : ∀ u : ZMod q, ∑ u', conj (1 / (q : ℂ) * rou q (u * m)) *
      (1 / q * rou q (u' * m') * (gram ψ₁ 0 (u' - u) * gram ψ₂ 0 (u' - l' - (u - l)))) =
      (1 / (q : ℂ)) ^ 2 * rou q ((m' - m) * u) *
        ∑ a, gram ψ₁ 0 a * gram ψ₂ 0 (a - (l' - l)) * rou q (a * m') := by
    intro u
    rw [(Fintype.sum_equiv (Equiv.addLeft u) (fun a => conj (1 / (q : ℂ) * rou q (u * m)) *
      (1 / q * rou q ((u + a) * m') * (gram ψ₁ 0 ((u + a) - u) *
        gram ψ₂ 0 ((u + a) - l' - (u - l))))) _ (fun a => rfl)).symm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [map_mul, rou_conj, map_div₀, map_one, Complex.conj_natCast]
    rw [show u + a - u = a by ring, show u + a - l' - (u - l) = a - (l' - l) by ring]
    have e : rou q (-(u * m)) * rou q ((u + a) * m') = rou q ((m' - m) * u) * rou q (a * m') := by
      rw [← rou_add, ← rou_add]
      congr 1
      ring
    calc 1 / (q : ℂ) * rou q (-(u * m)) *
          (1 / q * rou q ((u + a) * m') * (gram ψ₁ 0 a * gram ψ₂ 0 (a - (l' - l))))
        = (1 / (q : ℂ)) ^ 2 * (rou q (-(u * m)) * rou q ((u + a) * m')) *
            (gram ψ₁ 0 a * gram ψ₂ 0 (a - (l' - l))) := by ring
      _ = _ := by rw [e]; ring
  simp_rw [hre]
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_rou]
  by_cases hmm : m = m'
  · subst hmm
    rw [sub_self, if_pos rfl, if_pos rfl]
    field_simp
  · rw [if_neg (sub_ne_zero.mpr (Ne.symm hmm)), if_neg hmm]
    ring


lemma check_inner_gen {E₁ E₂ : Type} [Fintype E₁] [Fintype E₂]
    (φ₁ φ₁' : ZMod q → EuclideanSpace ℂ E₁) (φ₂ φ₂' : ZMod q → EuclideanSpace ℂ E₂)
    (c₁ c₂ : ZMod q → ℂ) (h₁ : ∀ a b, ⟪φ₁ a, φ₁' b⟫_ℂ = c₁ (b - a))
    (h₂ : ∀ a b, ⟪φ₂ a, φ₂' b⟫_ℂ = c₂ (b - a)) (m m' l l' : ZMod q) :
    ⟪Xc φ₁ φ₂ m l, Xc φ₁' φ₂' m' l'⟫_ℂ = if m = m' then (1 / (q : ℂ)) *
      ∑ a, c₁ a * c₂ (a - (l' - l)) * rou q (a * m) else 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold Xc
  rw [sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, inner_tensor]
  simp_rw [h₁, h₂]
  have hre : ∀ u : ZMod q, ∑ u', conj (1 / (q : ℂ) * rou q (u * m)) *
      (1 / q * rou q (u' * m') * (c₁ (u' - u) * c₂ (u' - l' - (u - l)))) =
      (1 / (q : ℂ)) ^ 2 * rou q ((m' - m) * u) *
        ∑ a, c₁ a * c₂ (a - (l' - l)) * rou q (a * m') := by
    intro u
    rw [(Fintype.sum_equiv (Equiv.addLeft u) (fun a => conj (1 / (q : ℂ) * rou q (u * m)) *
      (1 / q * rou q ((u + a) * m') * (c₁ ((u + a) - u) *
        c₂ ((u + a) - l' - (u - l))))) _ (fun a => rfl)).symm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [map_mul, rou_conj, map_div₀, map_one, Complex.conj_natCast]
    rw [show u + a - u = a by ring, show u + a - l' - (u - l) = a - (l' - l) by ring]
    have e : rou q (-(u * m)) * rou q ((u + a) * m') = rou q ((m' - m) * u) * rou q (a * m') := by
      rw [← rou_add, ← rou_add]
      congr 1
      ring
    calc 1 / (q : ℂ) * rou q (-(u * m)) *
          (1 / q * rou q ((u + a) * m') * (c₁ a * c₂ (a - (l' - l))))
        = (1 / (q : ℂ)) ^ 2 * (rou q (-(u * m)) * rou q ((u + a) * m')) *
            (c₁ a * c₂ (a - (l' - l))) := by ring
      _ = _ := by rw [e]; ring
  simp_rw [hre]
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_rou]
  by_cases hmm : m = m'
  · subst hmm
    rw [sub_self, if_pos rfl, if_pos rfl]
    field_simp
  · rw [if_neg (sub_ne_zero.mpr (Ne.symm hmm)), if_neg hmm]
    ring

lemma fid_check (hψ₁ : IsSymPSC ψ₁) (hψ₂ : IsSymPSC ψ₂) :
    chanFid (checkComb (pureChan ψ₁) (pureChan ψ₂)) = (1 / ((q : ℝ) - 1)) *
      ∑ d ∈ univ.erase (0 : ZMod q), ∑ m, ‖(1 / (q : ℂ)) *
        ∑ a, gram ψ₁ 0 a * gram ψ₂ 0 (a - d) * rou q (a * m)‖ := by
  apply chanFid_shift
  intro l l'
  rw [check_decomp, check_decomp]
  rw [og_rootFid _ _ (fun m m' h => by rw [check_inner ψ₁ ψ₂ hψ₁ hψ₂, if_neg h])
    (fun m m' h => by rw [check_inner ψ₁ ψ₂ hψ₁ hψ₂, if_neg h])]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [check_inner ψ₁ ψ₂ hψ₁ hψ₂, if_pos rfl]

end comb

lemma bound_B {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (ψ₁ : ZMod q → EuclideanSpace ℂ ι₁) (ψ₂ : ZMod q → EuclideanSpace ℂ ι₂) (d : ZMod q) :
    ∑ m, ‖(1 / (q : ℂ)) * ∑ a, gram ψ₁ 0 a * gram ψ₂ 0 (a - d) * rou q (a * m)‖ ≤
      ∑ a, ‖gram ψ₁ 0 a‖ * ‖gram ψ₂ 0 (a - d)‖ := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hqpos : (0 : ℝ) < q := by
    have := Nat.pos_of_ne_zero (NeZero.ne q)
    exact_mod_cast this
  have h : ∀ m : ZMod q, ‖(1 / (q : ℂ)) * ∑ a, gram ψ₁ 0 a * gram ψ₂ 0 (a - d) * rou q (a * m)‖ ≤
      (1 / (q : ℝ)) * ∑ a, ‖gram ψ₁ 0 a‖ * ‖gram ψ₂ 0 (a - d)‖ := by
    intro m
    rw [norm_mul]
    have e : ‖(1 / (q : ℂ))‖ = 1 / (q : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_natCast]
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [norm_mul, norm_mul, norm_rou, mul_one]
  refine le_trans (Finset.sum_le_sum (fun m _ => h m)) (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp

lemma bound_K (G₁ G₂ : ZMod q → ℝ) (h₁ : G₁ 0 = 1) (h₂ : G₂ 0 = 1) (hn₁ : ∀ a, 0 ≤ G₁ a)
    (hn₂ : ∀ a, 0 ≤ G₂ a) :
    ∑ d ∈ univ.erase (0 : ZMod q), ∑ a, G₁ a * G₂ (a - d) ≤
      ∑ d ∈ univ.erase (0 : ZMod q), G₁ d + ∑ d ∈ univ.erase (0 : ZMod q), G₂ d +
        (∑ d ∈ univ.erase (0 : ZMod q), G₁ d) * (∑ d ∈ univ.erase (0 : ZMod q), G₂ d) := by
  set S₁ := ∑ d ∈ univ.erase (0 : ZMod q), G₁ d
  set S₂ := ∑ d ∈ univ.erase (0 : ZMod q), G₂ d
  have hT₁ : ∑ a, G₁ a = 1 + S₁ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)), h₁]
  have hT₂ : ∑ a, G₂ a = 1 + S₂ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)), h₂]
  rw [Finset.sum_comm]
  have hin : ∀ a : ZMod q, ∑ d ∈ univ.erase (0 : ZMod q), G₁ a * G₂ (a - d) =
      G₁ a * ((1 + S₂) - G₂ a) := by
    intro a
    rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ _), sub_zero]
    congr 2
    rw [← hT₂]
    exact Fintype.sum_equiv (Equiv.subLeft a) _ _ (fun _ => rfl)
  simp_rw [hin]
  have hdiag : 1 ≤ ∑ a, G₁ a * G₂ a := by
    have := Finset.single_le_sum (f := fun a => G₁ a * G₂ a)
      (fun a _ => mul_nonneg (hn₁ a) (hn₂ a)) (Finset.mem_univ (0 : ZMod q))
    simp only [h₁, h₂, mul_one] at this
    exact this
  have e : ∑ a, G₁ a * ((1 + S₂) - G₂ a) = (1 + S₁) * (1 + S₂) - ∑ a, G₁ a * G₂ a := by
    rw [← hT₁, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    ring
  rw [e]
  nlinarith


section herald

variable {κ X : Type} [Fintype κ] [DecidableEq κ] [Fintype X] [DecidableEq X]

/-- The heralded output vectors `√p_x |ψ^x_j⟩ ⊗ |x⟩`. -/
noncomputable def hv (p : X → ℝ) (ψ : X → ZMod q → EuclideanSpace ℂ κ) (x : X) (j : ZMod q) :
    EuclideanSpace ℂ (κ × X) :=
  ((Real.sqrt (p x) : ℝ) : ℂ) • tensorVec (ψ x j) (EuclideanSpace.single x 1)

lemma pureDM_smul' {n : Type} (c : ℂ) (φ : EuclideanSpace ℂ n) :
    pureDM (c • φ) = (c * conj c) • pureDM φ := by
  ext i j
  simp [pureDM]
  ring

lemma pureDM_single (x : X) :
    pureDM (EuclideanSpace.single x (1 : ℂ)) = Matrix.single x x (1 : ℂ) := by
  ext i j
  simp only [pureDM, EuclideanSpace.single_apply, Matrix.single_apply]
  by_cases h1 : i = x <;> by_cases h2 : j = x
  · subst h1; subst h2; simp
  · have h3 : ¬ x = j := fun h => h2 h.symm
    simp [h1, h2, h3]
  · have h3 : ¬ x = i := fun h => h1 h.symm
    simp [h1, h2, h3]
  · have h3 : ¬ x = i := fun h => h1 h.symm
    simp [h1, h2, h3]

lemma heraldOut_eq (p : X → ℝ) (ψ : X → ZMod q → EuclideanSpace ℂ κ) (hp : ∀ x, 0 ≤ p x)
    (j : ZMod q) : heraldOut p ψ j = ∑ x, pureDM (hv p ψ x j) := by
  unfold heraldOut hv
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [pureDM_smul', ← kron_pureDM, pureDM_single, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (hp x)]

lemma inner_hv (p : X → ℝ) (ψ : X → ZMod q → EuclideanSpace ℂ κ) (hp : ∀ x, 0 ≤ p x)
    (x y : X) (j j' : ZMod q) :
    ⟪hv p ψ x j, hv p ψ y j'⟫_ℂ = if x = y then ((p x : ℝ) : ℂ) * ⟪ψ x j, ψ x j'⟫_ℂ else 0 := by
  unfold hv
  rw [inner_smul_left, inner_smul_right, inner_tensor, EuclideanSpace.inner_single_left,
    EuclideanSpace.single_apply]
  by_cases h : x = y
  · subst h
    rw [if_pos rfl, if_pos rfl, Complex.conj_ofReal, map_one, one_mul, mul_one, ← mul_assoc,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (hp x)]
  · rw [if_neg h, if_neg h]
    simp

lemma fid_herald (p : X → ℝ) (ψ : X → ZMod q → EuclideanSpace ℂ κ)
    (hH : IsHeraldedSymMix p ψ) :
    chanFid (heraldOut p ψ) = (1 / ((q : ℝ) - 1)) *
      ∑ d ∈ univ.erase (0 : ZMod q), ∑ x, p x * ‖gram (ψ x) 0 d‖ := by
  have hp := hH.1.1
  apply chanFid_shift
  intro u u'
  rw [heraldOut_eq p ψ hp, heraldOut_eq p ψ hp]
  simp only [pureDM_eq_kb]
  rw [og_rootFid _ _ (fun x y h => by rw [inner_hv p ψ hp, if_neg h])
    (fun x y h => by rw [inner_hv p ψ hp, if_neg h])]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [inner_hv p ψ hp, if_pos rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hp x)]
  congr 1
  exact congrArg norm ((hH.2 x).2 u u')

lemma kron_sum {n₁ n₂ K L : Type} [Fintype K] [Fintype L] (A : K → Matrix n₁ n₁ ℂ)
    (B : L → Matrix n₂ n₂ ℂ) :
    (∑ k, A k) ⊗ₖ (∑ k', B k') = ∑ k, ∑ k', A k ⊗ₖ B k' := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  simp only [Matrix.kronecker_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply]
  rw [Finset.sum_mul_sum]

end herald

section herald2

variable {κ₁ κ₂ X₁ X₂ : Type} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
  [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
  (p₁ : X₁ → ℝ) (ψ₁ : X₁ → ZMod q → EuclideanSpace ℂ κ₁)
  (p₂ : X₂ → ℝ) (ψ₂ : X₂ → ZMod q → EuclideanSpace ℂ κ₂)

lemma fid_bitH (hH₁ : IsHeraldedSymMix p₁ ψ₁) (hH₂ : IsHeraldedSymMix p₂ ψ₂) :
    chanFid (bitComb (heraldOut p₁ ψ₁) (heraldOut p₂ ψ₂)) = (1 / ((q : ℝ) - 1)) *
      ∑ d ∈ univ.erase (0 : ZMod q), ∑ z : X₁ × X₂,
        (p₁ z.1 * ‖gram (ψ₁ z.1) 0 d‖) * (p₂ z.2 * ‖gram (ψ₂ z.2) 0 d‖) := by
  apply chanFid_shift
  intro u u'
  have hb : ∀ l, bitComb (heraldOut p₁ ψ₁) (heraldOut p₂ ψ₂) l = ∑ z : X₁ × X₂,
      kb (tensorVec (hv p₁ ψ₁ z.1 l) (hv p₂ ψ₂ z.2 l)) (tensorVec (hv p₁ ψ₁ z.1 l) (hv p₂ ψ₂ z.2 l)) := by
    intro l
    simp only [bitComb]
    rw [heraldOut_eq p₁ ψ₁ hH₁.1.1, heraldOut_eq p₂ ψ₂ hH₂.1.1, kron_sum, ← Fintype.sum_prod_type']
    simp only [kron_pureDM]
    simp only [pureDM_eq_kb]
  rw [hb, hb]
  have hin : ∀ (z z' : X₁ × X₂) (l l' : ZMod q),
      ⟪tensorVec (hv p₁ ψ₁ z.1 l) (hv p₂ ψ₂ z.2 l), tensorVec (hv p₁ ψ₁ z'.1 l') (hv p₂ ψ₂ z'.2 l')⟫_ℂ =
        (if z.1 = z'.1 then ((p₁ z.1 : ℝ) : ℂ) * ⟪ψ₁ z.1 l, ψ₁ z.1 l'⟫_ℂ else 0) *
        (if z.2 = z'.2 then ((p₂ z.2 : ℝ) : ℂ) * ⟪ψ₂ z.2 l, ψ₂ z.2 l'⟫_ℂ else 0) := by
    intro z z' l l'
    rw [inner_tensor, inner_hv p₁ ψ₁ hH₁.1.1, inner_hv p₂ ψ₂ hH₂.1.1]
  have hz : ∀ (z z' : X₁ × X₂), z ≠ z' → ∀ l l' : ZMod q,
      ⟪tensorVec (hv p₁ ψ₁ z.1 l) (hv p₂ ψ₂ z.2 l), tensorVec (hv p₁ ψ₁ z'.1 l') (hv p₂ ψ₂ z'.2 l')⟫_ℂ = 0 := by
    intro z z' h l l'
    rw [hin]
    by_cases h1 : z.1 = z'.1
    · have h2 : z.2 ≠ z'.2 := fun h2 => h (Prod.ext h1 h2)
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  rw [og_rootFid _ _ (fun z z' h => hz z z' h u u) (fun z z' h => hz z z' h u u')]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [hin, if_pos rfl, if_pos rfl, norm_mul, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hH₁.1.1 _),
    abs_of_nonneg (hH₂.1.1 _)]
  rw [show ⟪ψ₁ z.1 u, ψ₁ z.1 u'⟫_ℂ = gram (ψ₁ z.1) 0 (u' - u) from (hH₁.2 z.1).2 u u',
    show ⟪ψ₂ z.2 u, ψ₂ z.2 u'⟫_ℂ = gram (ψ₂ z.2) 0 (u' - u) from (hH₂.2 z.2).2 u u']

lemma check_eqH (hp₁ : ∀ x, 0 ≤ p₁ x) (hp₂ : ∀ x, 0 ≤ p₂ x) (l : ZMod q) :
    checkComb (heraldOut p₁ ψ₁) (heraldOut p₂ ψ₂) l = ∑ w : (X₁ × X₂) × ZMod q,
      kb (Xc (hv p₁ ψ₁ w.1.1) (hv p₂ ψ₂ w.1.2) w.2 l) (Xc (hv p₁ ψ₁ w.1.1) (hv p₂ ψ₂ w.1.2) w.2 l) := by
  have h1 : checkComb (heraldOut p₁ ψ₁) (heraldOut p₂ ψ₂) l = ∑ z : X₁ × X₂,
      checkComb (pureChan (hv p₁ ψ₁ z.1)) (pureChan (hv p₂ ψ₂ z.2)) l := by
    simp only [checkComb, pureChan]
    simp_rw [heraldOut_eq p₁ ψ₁ hp₁, heraldOut_eq p₂ ψ₂ hp₂, kron_sum]
    simp only [Finset.smul_sum]
    rw [Fintype.sum_prod_type]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x1 _ => ?_)
    rw [Finset.sum_comm]
  rw [h1]
  simp_rw [check_decomp]
  simp only [Fintype.sum_prod_type]

lemma fid_checkH (hH₁ : IsHeraldedSymMix p₁ ψ₁) (hH₂ : IsHeraldedSymMix p₂ ψ₂) :
    chanFid (checkComb (heraldOut p₁ ψ₁) (heraldOut p₂ ψ₂)) = (1 / ((q : ℝ) - 1)) *
      ∑ d ∈ univ.erase (0 : ZMod q), ∑ w : (X₁ × X₂) × ZMod q,
        ‖(1 / (q : ℂ)) * ∑ a, (((p₁ w.1.1 : ℝ) : ℂ) * gram (ψ₁ w.1.1) 0 a) *
          (((p₂ w.1.2 : ℝ) : ℂ) * gram (ψ₂ w.1.2) 0 (a - d)) * rou q (a * w.2)‖ := by
  have hp₁ := hH₁.1.1
  have hp₂ := hH₂.1.1
  apply chanFid_shift
  intro l l'
  rw [check_eqH p₁ ψ₁ p₂ ψ₂ hp₁ hp₂, check_eqH p₁ ψ₁ p₂ ψ₂ hp₁ hp₂]
  have hc₁ : ∀ (x y : X₁) (a b : ZMod q), ⟪hv p₁ ψ₁ x a, hv p₁ ψ₁ y b⟫_ℂ =
      (fun d => if x = y then ((p₁ x : ℝ) : ℂ) * gram (ψ₁ x) 0 d else 0) (b - a) := by
    intro x y a b
    rw [inner_hv p₁ ψ₁ hp₁]
    simp only
    rw [show ⟪ψ₁ x a, ψ₁ x b⟫_ℂ = gram (ψ₁ x) 0 (b - a) from (hH₁.2 x).2 a b]
  have hc₂ : ∀ (x y : X₂) (a b : ZMod q), ⟪hv p₂ ψ₂ x a, hv p₂ ψ₂ y b⟫_ℂ =
      (fun d => if x = y then ((p₂ x : ℝ) : ℂ) * gram (ψ₂ x) 0 d else 0) (b - a) := by
    intro x y a b
    rw [inner_hv p₂ ψ₂ hp₂]
    simp only
    rw [show ⟪ψ₂ x a, ψ₂ x b⟫_ℂ = gram (ψ₂ x) 0 (b - a) from (hH₂.2 x).2 a b]
  have hw : ∀ (w w' : (X₁ × X₂) × ZMod q) (l l' : ZMod q),
      ⟪Xc (hv p₁ ψ₁ w.1.1) (hv p₂ ψ₂ w.1.2) w.2 l, Xc (hv p₁ ψ₁ w'.1.1) (hv p₂ ψ₂ w'.1.2) w'.2 l'⟫_ℂ =
        if w.2 = w'.2 then (1 / (q : ℂ)) * ∑ a,
          (if w.1.1 = w'.1.1 then ((p₁ w.1.1 : ℝ) : ℂ) * gram (ψ₁ w.1.1) 0 a else 0) *
          (if w.1.2 = w'.1.2 then ((p₂ w.1.2 : ℝ) : ℂ) * gram (ψ₂ w.1.2) 0 (a - (l' - l)) else 0) *
          rou q (a * w.2) else 0 := by
    intro w w' l l'
    exact check_inner_gen (hv p₁ ψ₁ w.1.1) (hv p₁ ψ₁ w'.1.1) (hv p₂ ψ₂ w.1.2) (hv p₂ ψ₂ w'.1.2)
      (fun d => if w.1.1 = w'.1.1 then ((p₁ w.1.1 : ℝ) : ℂ) * gram (ψ₁ w.1.1) 0 d else 0)
      (fun d => if w.1.2 = w'.1.2 then ((p₂ w.1.2 : ℝ) : ℂ) * gram (ψ₂ w.1.2) 0 d else 0)
      (hc₁ w.1.1 w'.1.1) (hc₂ w.1.2 w'.1.2) w.2 w'.2 l l'
  have hz : ∀ (w w' : (X₁ × X₂) × ZMod q), w ≠ w' → ∀ l l' : ZMod q,
      ⟪Xc (hv p₁ ψ₁ w.1.1) (hv p₂ ψ₂ w.1.2) w.2 l, Xc (hv p₁ ψ₁ w'.1.1) (hv p₂ ψ₂ w'.1.2) w'.2 l'⟫_ℂ = 0 := by
    intro w w' h l l'
    rw [hw]
    by_cases hm : w.2 = w'.2
    · rw [if_pos hm]
      have hx : w.1 ≠ w'.1 := fun hx => h (Prod.ext hx hm)
      by_cases h1 : w.1.1 = w'.1.1
      · have h2 : w.1.2 ≠ w'.1.2 := fun h2 => hx (Prod.ext h1 h2)
        simp [h2]
      · simp [h1]
    · rw [if_neg hm]
  rw [og_rootFid _ _ (fun w w' h => hz w w' h l l) (fun w w' h => hz w w' h l l')]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [hw, if_pos rfl]
  congr 2
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [if_pos rfl, if_pos rfl]

end herald2

end fid

end L25

open L25 in
/-- arXiv:2601.21330v1, Lemma 25 (Appendix G, PDF pp. 19–20): for two heralded mixtures
`W^{(i)}_H(j) = Σ_{x_i ∈ X_i} p^{(i)}_{x_i} W^{(i)}_{x_i}(j) ⊗ |x_i⟩⟨x_i|` of symmetric q-ary PSCs over
finite alphabets `X₁, X₂`,
`F(W^{(1)}_H ⊛ W^{(2)}_H) ≤ (q − 1) F(W^{(1)}_H) F(W^{(2)}_H)` and
`F(W^{(1)}_H ⊞ W^{(2)}_H) ≤ F(W^{(1)}_H) + F(W^{(2)}_H) + (q − 1) F(W^{(1)}_H) F(W^{(2)}_H)`. -/
theorem solution {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {κ₁ κ₂ X₁ X₂ : Type} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    (p₁ : X₁ → ℝ) (ψ₁ : X₁ → ZMod q → EuclideanSpace ℂ κ₁)
    (p₂ : X₂ → ℝ) (ψ₂ : X₂ → ZMod q → EuclideanSpace ℂ κ₂)
    (hH₁ : IsHeraldedSymMix p₁ ψ₁) (hH₂ : IsHeraldedSymMix p₂ ψ₂) :
    chanFid (bitComb (heraldOut p₁ ψ₁) (heraldOut p₂ ψ₂)) ≤
        ((q : ℝ) - 1) * chanFid (heraldOut p₁ ψ₁) * chanFid (heraldOut p₂ ψ₂) ∧
    chanFid (checkComb (heraldOut p₁ ψ₁) (heraldOut p₂ ψ₂)) ≤
        chanFid (heraldOut p₁ ψ₁) + chanFid (heraldOut p₂ ψ₂) +
          ((q : ℝ) - 1) * chanFid (heraldOut p₁ ψ₁) * chanFid (heraldOut p₂ ψ₂) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hp₁ := hH₁.1.1
  have hp₂ := hH₂.1.1
  have hs₁ := hH₁.1.2
  have hs₂ := hH₂.1.2
  have hG0 : ∀ {ι : Type} [Fintype ι] (ψ : ZMod q → EuclideanSpace ℂ ι), IsSymPSC ψ →
      ‖gram ψ 0 0‖ = 1 := by
    intro ι _ ψ hψ
    simp only [gram]
    rw [inner_self_eq_norm_sq_to_K, hψ.1 0]
    simp
  set A₁ := ∑ d ∈ univ.erase (0 : ZMod q), ∑ x, p₁ x * ‖gram (ψ₁ x) 0 d‖ with hA₁
  set A₂ := ∑ d ∈ univ.erase (0 : ZMod q), ∑ x, p₂ x * ‖gram (ψ₂ x) 0 d‖ with hA₂
  have hA₁0 : 0 ≤ A₁ := Finset.sum_nonneg (fun d _ => Finset.sum_nonneg
    (fun x _ => mul_nonneg (hp₁ x) (norm_nonneg _)))
  have hA₂0 : 0 ≤ A₂ := Finset.sum_nonneg (fun d _ => Finset.sum_nonneg
    (fun x _ => mul_nonneg (hp₂ x) (norm_nonneg _)))
  rw [fid_herald p₁ ψ₁ hH₁, fid_herald p₂ ψ₂ hH₂, ← hA₁, ← hA₂]
  constructor
  · rw [fid_bitH p₁ ψ₁ p₂ ψ₂ hH₁ hH₂]
    have hb : ∑ d ∈ univ.erase (0 : ZMod q), ∑ z : X₁ × X₂,
        (p₁ z.1 * ‖gram (ψ₁ z.1) 0 d‖) * (p₂ z.2 * ‖gram (ψ₂ z.2) 0 d‖) ≤ A₁ * A₂ := by
      have e : ∀ d : ZMod q, ∑ z : X₁ × X₂,
          (p₁ z.1 * ‖gram (ψ₁ z.1) 0 d‖) * (p₂ z.2 * ‖gram (ψ₂ z.2) 0 d‖) =
          (∑ x, p₁ x * ‖gram (ψ₁ x) 0 d‖) * (∑ x, p₂ x * ‖gram (ψ₂ x) 0 d‖) := by
        intro d
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      simp_rw [e]
      rw [hA₁, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg
        (fun x _ => mul_nonneg (hp₁ x) (norm_nonneg _)))
      exact Finset.single_le_sum (f := fun d => ∑ x, p₂ x * ‖gram (ψ₂ x) 0 d‖)
        (fun i _ => Finset.sum_nonneg (fun x _ => mul_nonneg (hp₂ x) (norm_nonneg _))) hd
    have e : ((q : ℝ) - 1) * (1 / ((q : ℝ) - 1) * A₁) * (1 / ((q : ℝ) - 1) * A₂) =
        (1 / ((q : ℝ) - 1)) * (A₁ * A₂) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  · rw [fid_checkH p₁ ψ₁ p₂ ψ₂ hH₁ hH₂]
    -- per-d bound
    have hw : ∀ d : ZMod q, ∑ w : (X₁ × X₂) × ZMod q,
        ‖(1 / (q : ℂ)) * ∑ a, (((p₁ w.1.1 : ℝ) : ℂ) * gram (ψ₁ w.1.1) 0 a) *
          (((p₂ w.1.2 : ℝ) : ℂ) * gram (ψ₂ w.1.2) 0 (a - d)) * rou q (a * w.2)‖ ≤
        ∑ z : X₁ × X₂, (p₁ z.1 * p₂ z.2) *
          ∑ a, ‖gram (ψ₁ z.1) 0 a‖ * ‖gram (ψ₂ z.2) 0 (a - d)‖ := by
      intro d
      rw [Fintype.sum_prod_type (f := fun w : (X₁ × X₂) × ZMod q => ‖(1 / (q : ℂ)) * ∑ a,
        (((p₁ w.1.1 : ℝ) : ℂ) * gram (ψ₁ w.1.1) 0 a) *
          (((p₂ w.1.2 : ℝ) : ℂ) * gram (ψ₂ w.1.2) 0 (a - d)) * rou q (a * w.2)‖)]
      apply Finset.sum_le_sum
      intro z _
      have e : ∀ m : ZMod q, ‖(1 / (q : ℂ)) * ∑ a, (((p₁ z.1 : ℝ) : ℂ) * gram (ψ₁ z.1) 0 a) *
          (((p₂ z.2 : ℝ) : ℂ) * gram (ψ₂ z.2) 0 (a - d)) * rou q (a * m)‖ =
          (p₁ z.1 * p₂ z.2) * ‖(1 / (q : ℂ)) * ∑ a, gram (ψ₁ z.1) 0 a *
            gram (ψ₂ z.2) 0 (a - d) * rou q (a * m)‖ := by
        intro m
        have e2 : (1 / (q : ℂ)) * ∑ a, (((p₁ z.1 : ℝ) : ℂ) * gram (ψ₁ z.1) 0 a) *
            (((p₂ z.2 : ℝ) : ℂ) * gram (ψ₂ z.2) 0 (a - d)) * rou q (a * m) =
            (((p₁ z.1 * p₂ z.2 : ℝ) : ℂ)) * ((1 / (q : ℂ)) * ∑ a, gram (ψ₁ z.1) 0 a *
              gram (ψ₂ z.2) 0 (a - d) * rou q (a * m)) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          push_cast
          ring
        rw [e2, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (hp₁ _) (hp₂ _))]
      simp_rw [e]
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (bound_B (ψ₁ z.1) (ψ₂ z.2) d)
        (mul_nonneg (hp₁ _) (hp₂ _))
    have hK : ∑ d ∈ univ.erase (0 : ZMod q), ∑ z : X₁ × X₂, (p₁ z.1 * p₂ z.2) *
          ∑ a, ‖gram (ψ₁ z.1) 0 a‖ * ‖gram (ψ₂ z.2) 0 (a - d)‖ ≤ A₁ + A₂ + A₁ * A₂ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      have hz : ∀ z : X₁ × X₂, (p₁ z.1 * p₂ z.2) * ∑ d ∈ univ.erase (0 : ZMod q),
          ∑ a, ‖gram (ψ₁ z.1) 0 a‖ * ‖gram (ψ₂ z.2) 0 (a - d)‖ ≤
          (p₁ z.1 * p₂ z.2) * (∑ d ∈ univ.erase (0 : ZMod q), ‖gram (ψ₁ z.1) 0 d‖ +
            ∑ d ∈ univ.erase (0 : ZMod q), ‖gram (ψ₂ z.2) 0 d‖ +
            (∑ d ∈ univ.erase (0 : ZMod q), ‖gram (ψ₁ z.1) 0 d‖) *
              (∑ d ∈ univ.erase (0 : ZMod q), ‖gram (ψ₂ z.2) 0 d‖)) := by
        intro z
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hp₁ _) (hp₂ _))
        exact bound_K (fun a => ‖gram (ψ₁ z.1) 0 a‖) (fun a => ‖gram (ψ₂ z.2) 0 a‖)
          (hG0 _ (hH₁.2 z.1)) (hG0 _ (hH₂.2 z.2)) (fun a => norm_nonneg _) (fun a => norm_nonneg _)
      refine le_trans (Finset.sum_le_sum (fun z _ => hz z)) (le_of_eq ?_)
      have hA₁' : A₁ = ∑ x, p₁ x * ∑ d ∈ univ.erase (0 : ZMod q), ‖gram (ψ₁ x) 0 d‖ := by
        rw [hA₁, Finset.sum_comm]
        simp_rw [Finset.mul_sum]
      have hA₂' : A₂ = ∑ x, p₂ x * ∑ d ∈ univ.erase (0 : ZMod q), ‖gram (ψ₂ x) 0 d‖ := by
        rw [hA₂, Finset.sum_comm]
        simp_rw [Finset.mul_sum]
      rw [hA₁', hA₂', Fintype.sum_prod_type]
      simp only
      have e : ∀ x₁ : X₁, ∀ x₂ : X₂, p₁ x₁ * p₂ x₂ *
          (∑ d ∈ univ.erase (0 : ZMod q), ‖gram (ψ₁ x₁) 0 d‖ +
            ∑ d ∈ univ.erase (0 : ZMod q), ‖gram (ψ₂ x₂) 0 d‖ +
            (∑ d ∈ univ.erase (0 : ZMod q), ‖gram (ψ₁ x₁) 0 d‖) *
              (∑ d ∈ univ.erase (0 : ZMod q), ‖gram (ψ₂ x₂) 0 d‖)) =
          p₂ x₂ * (p₁ x₁ * ∑ d ∈ univ.erase (0 : ZMod q), ‖gram (ψ₁ x₁) 0 d‖) +
          p₁ x₁ * (p₂ x₂ * ∑ d ∈ univ.erase (0 : ZMod q), ‖gram (ψ₂ x₂) 0 d‖) +
          (p₁ x₁ * ∑ d ∈ univ.erase (0 : ZMod q), ‖gram (ψ₁ x₁) 0 d‖) *
            (p₂ x₂ * ∑ d ∈ univ.erase (0 : ZMod q), ‖gram (ψ₂ x₂) 0 d‖) := by
        intro x₁ x₂
        ring
      simp_rw [e]
      set B := ∑ x, p₂ x * ∑ d ∈ univ.erase (0 : ZMod q), ‖gram (ψ₂ x) 0 d‖ with hB
      have key : ∀ x₁ : X₁, ∑ x₂ : X₂,
          (p₂ x₂ * (p₁ x₁ * ∑ d ∈ univ.erase (0 : ZMod q), ‖gram (ψ₁ x₁) 0 d‖) +
          p₁ x₁ * (p₂ x₂ * ∑ d ∈ univ.erase (0 : ZMod q), ‖gram (ψ₂ x₂) 0 d‖) +
          (p₁ x₁ * ∑ d ∈ univ.erase (0 : ZMod q), ‖gram (ψ₁ x₁) 0 d‖) *
            (p₂ x₂ * ∑ d ∈ univ.erase (0 : ZMod q), ‖gram (ψ₂ x₂) 0 d‖)) =
          (p₁ x₁ * ∑ d ∈ univ.erase (0 : ZMod q), ‖gram (ψ₁ x₁) 0 d‖) + p₁ x₁ * B +
            (p₁ x₁ * ∑ d ∈ univ.erase (0 : ZMod q), ‖gram (ψ₁ x₁) 0 d‖) * B := by
        intro x₁
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hs₂,
          ← Finset.mul_sum, ← Finset.mul_sum]
        ring
      simp_rw [key]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hs₁,
        ← Finset.sum_mul]
      ring
    have e : 1 / ((q : ℝ) - 1) * A₁ + 1 / ((q : ℝ) - 1) * A₂ +
        ((q : ℝ) - 1) * (1 / ((q : ℝ) - 1) * A₁) * (1 / ((q : ℝ) - 1) * A₂) =
        (1 / ((q : ℝ) - 1)) * (A₁ + A₂ + A₁ * A₂) := by
      field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_trans (Finset.sum_le_sum (fun d _ => hw d)) hK
