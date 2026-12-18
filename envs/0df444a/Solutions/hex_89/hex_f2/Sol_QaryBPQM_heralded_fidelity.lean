-- Prove2me | solution 1 for QaryBPQM.heralded_fidelity
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:19:41.855985+00:00
-- url     : https://prove2.me/submissions/036f1cd8-abb0-44c7-ae13-9b0ac8249ed4

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining

open QaryBPQM
open Finset
open scoped Kronecker Matrix InnerProductSpace ComplexConjugate MatrixOrder ComplexOrder

namespace HF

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

lemma blk_nonneg (V : X → EuclideanSpace ℂ n) (c : X → ℝ) (hc : ∀ x, 0 ≤ c x) :
    0 ≤ ∑ x, ((c x : ℝ) : ℂ) • kb (V x) (V x) := by
  apply Finset.sum_nonneg
  intro x _
  rw [Matrix.nonneg_iff_posSemidef]
  exact (kb_psd (V x)).smul (by exact_mod_cast hc x)

lemma blk_sqrt (V : X → EuclideanSpace ℂ n)
    (hV : ∀ x y, ⟪V x, V y⟫_ℂ = if x = y then 1 else 0) (c : X → ℝ) (hc : ∀ x, 0 ≤ c x) :
    CFC.sqrt (∑ x, ((c x : ℝ) : ℂ) • kb (V x) (V x)) =
      ∑ x, ((Real.sqrt (c x) : ℝ) : ℂ) • kb (V x) (V x) := by
  rw [CFC.sqrt_eq_iff _ _ (blk_nonneg V c hc) (blk_nonneg V _ (fun x => Real.sqrt_nonneg _))]
  rw [blk_mul V V V V _ _ (fun x y hxy => by rw [hV, if_neg hxy])]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [hV, if_pos rfl, mul_one, ← Complex.ofReal_mul, Real.mul_self_sqrt (hc x)]

lemma trace_blk (V : X → EuclideanSpace ℂ n) (hV1 : ∀ x, ⟪V x, V x⟫_ℂ = 1) (c : X → ℝ) :
    (∑ x, ((c x : ℝ) : ℂ) • kb (V x) (V x)).trace.re = ∑ x, c x := by
  rw [Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, trace_kb, hV1, smul_eq_mul, mul_one]
  rw [Complex.re_sum]
  simp

lemma rootFid_blk (V W : X → EuclideanSpace ℂ n)
    (hV : ∀ x y, ⟪V x, V y⟫_ℂ = if x = y then 1 else 0)
    (hVW : ∀ x y, x ≠ y → ⟪V x, W y⟫_ℂ = 0) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) :
    rootFid (∑ x, ((p x : ℝ) : ℂ) • kb (V x) (V x)) (∑ x, ((p x : ℝ) : ℂ) • kb (W x) (W x)) =
      ∑ x, p x * ‖⟪V x, W x⟫_ℂ‖ := by
  unfold rootFid
  rw [blk_sqrt V hV p hp]
  rw [blk_mul V V W W _ _ (fun x y hxy => hVW x y hxy)]
  rw [blk_mul V W V V _ _ (fun x y hxy => by
    rw [← inner_conj_symm, hVW y x (Ne.symm hxy), map_zero])]
  have hcoef : ∀ x, ((Real.sqrt (p x) : ℝ) : ℂ) * ((p x : ℝ) : ℂ) * ⟪V x, W x⟫_ℂ *
      ((Real.sqrt (p x) : ℝ) : ℂ) * ⟪W x, V x⟫_ℂ =
      (((p x * ‖⟪V x, W x⟫_ℂ‖) ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [← inner_conj_symm (W x) (V x)]
    have e : ⟪V x, W x⟫_ℂ * conj ⟪V x, W x⟫_ℂ = ((‖⟪V x, W x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have e2 : ((Real.sqrt (p x) : ℝ) : ℂ) * ((Real.sqrt (p x) : ℝ) : ℂ) = ((p x : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp x)]
    calc ((Real.sqrt (p x) : ℝ) : ℂ) * ((p x : ℝ) : ℂ) * ⟪V x, W x⟫_ℂ *
          ((Real.sqrt (p x) : ℝ) : ℂ) * conj ⟪V x, W x⟫_ℂ
        = (((Real.sqrt (p x) : ℝ) : ℂ) * ((Real.sqrt (p x) : ℝ) : ℂ)) * ((p x : ℝ) : ℂ) *
            (⟪V x, W x⟫_ℂ * conj ⟪V x, W x⟫_ℂ) := by ring
      _ = (((p x * ‖⟪V x, W x⟫_ℂ‖) ^ 2 : ℝ) : ℂ) := by
        rw [e, e2]
        push_cast
        ring
  simp_rw [hcoef]
  rw [blk_sqrt V hV _ (fun x => sq_nonneg _)]
  simp_rw [Real.sqrt_sq (mul_nonneg (hp _) (norm_nonneg _))]
  exact trace_blk V (fun x => by rw [hV, if_pos rfl]) _

end general

section herald

variable {κ X : Type} [Fintype κ] [DecidableEq κ] [Fintype X] [DecidableEq X]

/-- The vector `|a⟩ ⊗ |x⟩` of `ℂ^κ ⊗ ℂ^X`. -/
noncomputable def tv (a : EuclideanSpace ℂ κ) (x : X) : EuclideanSpace ℂ (κ × X) :=
  WithLp.toLp 2 (fun i => a i.1 * (if i.2 = x then 1 else 0))

lemma inner_tv (a b : EuclideanSpace ℂ κ) (x y : X) :
    ⟪tv a x, tv b y⟫_ℂ = ⟪a, b⟫_ℂ * (if x = y then 1 else 0) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [tv, PiLp.toLp_apply, RCLike.inner_apply, map_mul]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hxy : x = y
  · subst hxy
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ x) h
  · rw [if_neg hxy, mul_zero]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : z = x
    · subst hz; simp [hxy]
    · simp [hz]

lemma pureDM_kron (a : EuclideanSpace ℂ κ) (x : X) :
    pureDM a ⊗ₖ Matrix.single x x (1 : ℂ) = kb (tv a x) (tv a x) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [pureDM, kb, tv, Matrix.kronecker_apply, Matrix.single_apply, PiLp.toLp_apply,
    map_mul]
  by_cases h1 : i₂ = x
  · subst h1
    by_cases h2 : j₂ = i₂
    · subst h2; simp
    · simp [h2, Ne.symm h2]
  · simp [h1, Ne.symm h1]

end herald

end HF

open HF in
/-- arXiv:2601.21330v1, Appendix G: the channel fidelity of a heralded mixture is the average of
the component fidelities. -/
theorem solution {q : ℕ} [NeZero q] (hq : 2 ≤ q) {κ X : Type} [Fintype κ] [DecidableEq κ]
    [Fintype X] [DecidableEq X] (p : X → ℝ) (ψ : X → ZMod q → EuclideanSpace ℂ κ)
    (hH : IsHeraldedSymMix p ψ) :
    chanFid (heraldOut p ψ) = ∑ x : X, p x * chanFid (pureChan (ψ x)) := by
  obtain ⟨⟨hp0, _⟩, hsym⟩ := hH
  have hunit : ∀ x u, ⟪ψ x u, ψ x u⟫_ℂ = 1 := by
    intro x u
    rw [inner_self_eq_norm_sq_to_K, (hsym x).1 u]
    simp
  have hHO : ∀ u, heraldOut p ψ u = ∑ x, ((p x : ℝ) : ℂ) • kb (tv (ψ x u) x) (tv (ψ x u) x) := by
    intro u
    simp only [heraldOut, pureDM_kron]
  have hRF : ∀ u u', rootFid (heraldOut p ψ u) (heraldOut p ψ u') =
      ∑ x, p x * ‖⟪ψ x u, ψ x u'⟫_ℂ‖ := by
    intro u u'
    rw [hHO, hHO, rootFid_blk (fun x => tv (ψ x u) x) (fun x => tv (ψ x u') x)]
    · simp [inner_tv]
    · intro x y
      rw [inner_tv]
      by_cases hxy : x = y
      · subst hxy; rw [if_pos rfl, mul_one, hunit]
      · simp [hxy]
    · intro x y hxy
      rw [inner_tv, if_neg hxy, mul_zero]
    · exact hp0
  have hRFpure : ∀ x u u', rootFid (pureChan (ψ x) u) (pureChan (ψ x) u') =
      ‖⟪ψ x u, ψ x u'⟫_ℂ‖ := by
    intro x u u'
    have e : ∀ v : ZMod q, pureChan (ψ x) v =
        ∑ _i : Unit, ((1 : ℝ) : ℂ) • kb (ψ x v) (ψ x v) := by
      intro v
      simp only [Finset.univ_unique, Finset.sum_singleton, Complex.ofReal_one, one_smul]
      rfl
    rw [e, e, rootFid_blk (fun _ : Unit => ψ x u) (fun _ : Unit => ψ x u')]
    · simp
    · intro i j
      rw [hunit]
      simp
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
    · intro _
      norm_num
  unfold chanFid
  simp_rw [hRF, hRFpure]
  have hswap : ∀ u, ∑ u' ∈ univ.erase u, ∑ x, p x * ‖⟪ψ x u, ψ x u'⟫_ℂ‖ =
      ∑ x, p x * ∑ u' ∈ univ.erase u, ‖⟪ψ x u, ψ x u'⟫_ℂ‖ := by
    intro u
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  simp_rw [hswap]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl
    (fun u _ => Finset.sum_congr rfl (fun u' _ => ?_)))
  ring
