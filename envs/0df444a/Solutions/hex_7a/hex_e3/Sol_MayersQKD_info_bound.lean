-- Prove2me | solution 1 for MayersQKD.info_bound
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T02:13:11.551914+00:00
-- url     : https://prove2.me/submissions/d26ba486-e2f3-4d7c-bbf0-14acd3ac0700

import Mathlib
import Definitions.hex_7f.hex_b7.Def_MayersQKD_Attack
import Definitions.hex_b5.hex_02.Def_MayersQKD_testEffect
import Theorems.hex_09.hex_3d.Thm_MayersQKD_sampling_bound
import Theorems.hex_a0.hex_7e.Thm_MayersQKD_trace_formulas

open MayersQKD MayersBC Classical
open scoped ComplexConjugate
variable {n r m : ℕ}
private lemma orthoBit (t : Bool) (a b : ZMod 2) :
    ∑ x, bb84Amp t b x * conj (bb84Amp t a x) = if a = b then (1:ℂ) else 0 := by
  rw [← (ZMod.finEquiv 2).toEquiv.sum_comp, Fin.sum_univ_two]
  have z : (ZMod.finEquiv 2).toEquiv 0 = 0 := rfl
  have o : (ZMod.finEquiv 2).toEquiv 1 = 1 := rfl
  rw [z,o]
  have sq : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have nz : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  have bit (i : ZMod 2) : i = 0 ∨ i = 1 := by revert i; decide
  rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;> cases t <;>
    simp [bb84Amp] <;> field_simp <;> ring_nf <;> norm_num [sq, show (1 : ZMod 2).val = 1 by rfl]

variable {N : ℕ}

private lemma orthoState (θ : Bases N) (a b : Bits N) :
    inner ℂ (bb84State θ a) (bb84State θ b) = if a = b then (1:ℂ) else 0 := by
  rw [PiLp.inner_apply]
  change ∑ x : Bits N, (∏ i, bb84Amp (θ i) (b i) (x i)) *
    conj (∏ i, bb84Amp (θ i) (a i) (x i)) = _
  simp only [map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => bb84Amp (θ i) (b i) x * conj (bb84Amp (θ i) (a i) x))]
  simp_rw [orthoBit]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

private lemma diagonal (φ : Bases n) (a w : Bits n) (E : Finset (Fin n)) (τ : ℝ) (j : Bool) :
    proj j φ w E τ (bb84State φ a) =
      if ((posDist E a w : ℝ) ≤ τ ↔ j = true) then bb84State φ a else 0 := by
  let K := Lsub j φ w E τ
  change K.starProjection _ = _
  have iff : ((posDist E a w : ℝ) ≤ τ ↔ j = true) ↔
      (if j then (posDist E a w : ℝ) ≤ τ else τ < (posDist E a w : ℝ)) := by
    cases j <;> simp
  split
  · next h =>
      have hm : bb84State φ a ∈ K := Submodule.subset_span ⟨a,rfl,iff.mp h⟩
      exact Submodule.starProjection_eq_self_iff.mpr hm
  next h =>
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K.zero_mem)
    intro x hx
    rw [sub_zero]
    unfold K Lsub at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b,rfl,hb⟩ := hx
      rw [orthoState,if_neg (show a ≠ b from fun he => h (iff.mpr (he.symm ▸ hb)))]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right,hx,hy,add_zero]
    | smul c x _ hx => rw [inner_smul_right,hx,mul_zero]

private noncomputable def projected (A : Attack n r m) (δ ε : ℝ) (s : A.Seed) (c : Bool)
    (θ : Bases n) (R : Finset (Fin n)) (w : Bits n) : ℝ :=
  (1/8:ℝ)^n * ∑ a : Bits n, ‖A.M s w (proj true (A.commit s) w
    (T0 θ (A.commit s) ∩ R) (δ*n) (P0 A ε s w R θ c (bb84State (A.commit s) a)))‖^2

private lemma totalBound (δ ε γ : ℝ) (hδ : 0 ≤ δ) (hδε : δ < ε) (hγ : 0 < γ)
    (h6 : 6*γ ≤ (ε-δ)^2) (A : Attack n r m) (s : A.Seed) (c : Bool) :
    (∑ θ, ∑ R, ∑ w, projected A δ ε s c θ R w) ≤ (2:ℝ)^(-(4*γ*n)) := by
  refine le_trans ?_ (sampling_bound δ ε γ hδ hδε hγ h6 A s c)
  unfold mass
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  apply le_of_eq
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [projected, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [P0,diagonal,alphaWeight,J, Bool.false_eq_true, iff_false]
  by_cases h : (posDist (EcOf A s w R θ c) a w : ℝ) ≤ ε * n
  · simp [h]
  by_cases ht : (posDist (T0 θ (A.commit s) ∩ R) a w : ℝ) ≤ δ*n <;> simp [h,ht,diagonal]
private lemma sandwich (A : Attack n r m) (δ : ℝ) (s : A.Seed) (pass : Bool)
    (θ : Bases n) (R : Finset (Fin n)) (what : Bits n) (Q : Photons n →ₗ[ℂ] Photons n)
    (hs : ∀ x y, inner ℂ (Q x) y = inner ℂ x (Q y)) :
    prepTrace (fun w θ' => Q ∘ₗ testEffect A δ s pass θ R what w θ' ∘ₗ Q) =
      (((1/8:ℝ)^n * ∑ w ∈ Finset.univ.filter
        (fun w => TestAccepted δ θ (A.commit s) w what R ↔ pass = true),
        ‖A.M s what (Q (bb84State θ w))‖^2 : ℝ) : ℂ) := by
  unfold prepTrace
  have hc : ((1/8:ℝ) : ℂ)^n = (1/4:ℂ)^n * (1/2:ℂ)^n := by
    rw [← mul_pow]; norm_num
  rw [Complex.ofReal_mul, Complex.ofReal_pow, hc, mul_assoc, Finset.sum_filter,
    Complex.ofReal_sum]
  apply congrArg (fun z : ℂ => (1/4:ℂ)^n * z)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Fintype.sum_eq_single θ]
  · by_cases h : TestAccepted δ θ (A.commit s) w what R ↔ pass = true
    · simp only [LinearMap.comp_apply, testEffect, h, and_self, if_true, LinearMap.smul_apply]
      rw [← hs, inner_smul_right, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
        Complex.ofReal_pow]
      rfl
    · simp [testEffect,h]
  · intro θ' h
    simp [testEffect,h]

private lemma aliceForm (A : Attack n r m) (δ ε : ℝ) (s : A.Seed) (c : Bool)
    (θ : Bases n) (R : Finset (Fin n)) (w : Bits n) :
    projected A δ ε s c θ R w =
      (1/8:ℝ)^n * ∑ x ∈ Finset.univ.filter (fun x => TestAccepted δ θ (A.commit s) x w R),
        ‖A.M s w (P0 A ε s w R θ c (bb84State θ x))‖^2 := by
  have hs := sandwich A δ s true θ R w (P0 A ε s w R θ c)
    (Submodule.inner_starProjection_left_eq_right
      (Lsub false (A.commit s) w (EcOf A s w R θ c) (ε*n)))
  rw [(trace_formulas A δ ε s c true θ R w).2.2] at hs
  apply Complex.ofReal_injective
  simpa only [projected,iff_true] using hs

private lemma complete (A : Attack n r m) (t : Transcript A.Seed n r m)
    (v : EuclideanSpace ℂ A.Mem) :
    ∑ y, ‖A.K t y v‖^2 = ‖v‖^2 := by
  have h := A.K_complete t
  unfold IsMeasurement at h
  have eq : ∑ y, inner ℂ (A.K t y v) (A.K t y v) = inner ℂ v v := by
    simp_rw [← LinearMap.adjoint_inner_right]
    change ∑ y, inner ℂ v ((LinearMap.adjoint (A.K t y) ∘ₗ A.K t y) v) = _
    rw [← inner_sum, ← LinearMap.sum_apply, h, LinearMap.id_apply]
  have hx (x : EuclideanSpace ℂ A.Mem) : (inner ℂ x x).re = ‖x‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  simpa only [Complex.re_sum,hx] using congrArg Complex.re eq

private abbrev Ordered (A : Attack n r m) :=
  Bases n × Finset (Fin n) × Bits n × Bits n × Bits m × HashMatrix r m (blockLen n) × A.Y

private def reorder (A : Attack n r m) : Ordered A ≃ Run A where
  toFun
    | (θ,R,w,x,b,f,y) => (b,x,θ,R,f,w,y)
  invFun
    | (b,x,θ,R,f,w,y) => (θ,R,w,x,b,f,y)
  left_inv := by rintro ⟨_,_,_,_,_,_,_⟩; rfl
  right_inv := by rintro ⟨_,_,_,_,_,_,_⟩; rfl

private noncomputable def part (A : Attack n r m) (δ ε : ℝ) (prior : WildeQIT.FinDist (Bits m))
    (s : A.Seed) (c : Bool) (θ : Bases n) (R : Finset (Fin n)) (w x : Bits n) (b : Bits m)
    (f : HashMatrix r m (blockLen n)) (y : A.Y) : ℝ :=
  prior.prob b * ((1/8:ℝ)^n * (1/2:ℝ)^((r+m)*blockLen n) *
    ‖A.K (transcript A δ b x θ R f c s w) y
      (A.M s w (P0 A ε s w R θ c (bb84State θ x)))‖^2)

private lemma partSum (A : Attack n r m) (δ ε : ℝ) (prior : WildeQIT.FinDist (Bits m))
    (s : A.Seed) (c : Bool) (θ : Bases n) (R : Finset (Fin n)) (w x : Bits n) :
    (∑ b, ∑ f, ∑ y, part A δ ε prior s c θ R w x b f y) =
    (1/8:ℝ)^n * ‖A.M s w (P0 A ε s w R θ c (bb84State θ x))‖^2 := by
  have hc : (Fintype.card (HashMatrix r m (blockLen n)) : ℝ) = 2^((r+m)*blockLen n) := by
    change (Fintype.card ((Fin r ⊕ Fin m) → Fin (blockLen n) → ZMod 2) : ℝ) = _
    simp [ZMod.card, ← pow_mul, Nat.mul_comm]
  unfold part
  conv_lhs =>
    enter [2,b,2,f]
    rw [← Finset.mul_sum, ← Finset.mul_sum, complete]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc]
  rw [← Finset.mul_sum, ← Finset.sum_mul, prior.sum_eq_one, one_mul]
  rw [div_pow, one_pow]
  field_simp
  rw [← mul_pow]
  norm_num

private lemma joint (A : Attack n r m) (δ ε γ : ℝ) (prior : WildeQIT.FinDist (Bits m))
    (s : A.Seed) (c : Bool) :
    (2:ℝ)^(-(γ*n)) * mass (runWeight A δ prior s c)
      (fun x => InfoOne A δ ε γ s c x ∧ runPass A δ s x) ≤
      ∑ θ, ∑ R, ∑ w, projected A δ ε s c θ R w := by
  unfold mass
  rw [Finset.sum_filter, ← Equiv.sum_comp (reorder A)]
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun θ _ => Finset.sum_le_sum fun R _ =>
    Finset.sum_le_sum fun w _ => ?_
  rw [aliceForm, Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : TestAccepted δ θ (A.commit s) x w R
  swap
  · simp [reorder,runPass,h]
  rw [if_pos h, ← partSum A δ ε prior s c θ R w x]
  refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun f _ =>
    Finset.sum_le_sum fun y _ => ?_
  have hp := prior.nonneg b
  split
  · next hi =>
    have hu := le_of_not_ge hi.1
    simp only [reorder,LinearMap.comp_apply,neg_mul] at hu
    simp only [reorder,runWeight,runKernel,part]
    rw [← mul_pow,show (1/4:ℝ)*(1/2) = 1/8 by norm_num]
    rw [mul_left_comm, mul_left_comm ((2:ℝ)^(-(γ*n)))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by positivity)) hp
  · rw [mul_zero]
    unfold part
    positivity

theorem solution {n r m : ℕ} (δ ε γ : ℝ) (hδ : 0 ≤ δ) (hδε : δ < ε) (hγ : 0 < γ)
    (h6 : 6 * γ ≤ (ε - δ) ^ 2) (A : Attack n r m) (prior : WildeQIT.FinDist (Bits m))
    (s : A.Seed) (c : Bool)
    (hP : (2 : ℝ) ^ (-(γ * n)) < mass (runWeight A δ prior s c) (runPass A δ s)) :
    mass (runWeight A δ prior s c) (fun x => InfoOne A δ ε γ s c x ∧ runPass A δ s x) /
        mass (runWeight A δ prior s c) (runPass A δ s) ≤
      (2 : ℝ) ^ (-(γ * n)) := by
  have ht : 0 < (2:ℝ)^(-(γ*n)) := by positivity
  rw [div_le_iff₀ (ht.trans hP)]
  apply le_of_mul_le_mul_left _ ht
  refine (joint A δ ε γ prior s c).trans ((totalBound δ ε γ hδ hδε hγ h6 A s c).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP.le ht.le) ht.le)
  simp only [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [mul_nonneg hγ.le (Nat.cast_nonneg (α := ℝ) n)]
