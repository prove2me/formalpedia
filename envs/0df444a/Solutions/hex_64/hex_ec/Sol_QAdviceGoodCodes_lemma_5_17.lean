-- Prove2me | solution 1 for QAdviceGoodCodes.lemma_5_17
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:42:47.413949+00:00
-- url     : https://prove2.me/submissions/2f49c107-3f95-4bce-b6b4-cf39ed16daa3

import Mathlib
import Definitions.hex_6c.hex_5f.Def_QAdviceGoodCodes_Fourier

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open QAdviceGoodCodes Matrix
open scoped ComplexConjugate

namespace QAFT3

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem ringChar_neZero : NeZero (ringChar F) := ⟨CharP.char_ne_zero_of_finite F (ringChar F)⟩

theorem chr_eq_std (x : F) :
    chr x = (@ZMod.stdAddChar (ringChar F) ringChar_neZero) (ftr x) := by
  haveI := (ringChar_neZero : NeZero (ringChar F))
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rfl

theorem ftr_add (x y : F) : ftr (x + y) = ftr x + ftr y := by
  unfold ftr
  simp only [map_add]

theorem ftr_zero : ftr (0 : F) = 0 := by
  unfold ftr
  simp only [map_zero]

theorem ftr_neg (x : F) : ftr (-x) = -ftr x := by
  unfold ftr
  simp only [map_neg]

theorem chr_add (x y : F) : chr (x + y) = chr x * chr y := by
  haveI := (ringChar_neZero : NeZero (ringChar F))
  rw [chr_eq_std, chr_eq_std, chr_eq_std, ftr_add, AddChar.map_add_eq_mul]

theorem chr_zero : chr (0 : F) = 1 := by
  haveI := (ringChar_neZero : NeZero (ringChar F))
  rw [chr_eq_std, ftr_zero, AddChar.map_zero_eq_one]

theorem chr_conj (x : F) : conj (chr x) = chr (-x) := by
  haveI := (ringChar_neZero : NeZero (ringChar F))
  rw [chr_eq_std, chr_eq_std, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ftr_neg,
    AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

theorem exists_chr_ne_one : ∃ a : F, chr a ≠ 1 := by
  haveI := (ringChar_neZero : NeZero (ringChar F))
  letI : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate F (one_ne_zero (α := F))
  refine ⟨b, ?_⟩
  rw [chr_eq_std]
  intro h
  rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := ringChar F))] at h
  have h2 := ZMod.injective_stdAddChar h
  apply hb
  rw [one_mul]
  exact h2

theorem chr_sum {ι : Type} (t : Finset ι) (a : ι → F) :
    chr (∑ i ∈ t, a i) = ∏ i ∈ t, chr (a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [chr_zero]
  | insert j t hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, chr_add, ih]

variable {s : ℕ}

theorem sdot_add_left (σ τ e : Fin s → F) : sdot (σ + τ) e = sdot σ e + sdot τ e := by
  unfold sdot; simp [add_mul, Finset.sum_add_distrib]

theorem sdot_sub_right (σ e e' : Fin s → F) : sdot σ (e - e') = sdot σ e - sdot σ e' := by
  unfold sdot; simp [mul_sub, Finset.sum_sub_distrib]

theorem sdot_single (j : Fin s) (a : F) (w : Fin s → F) : sdot (Pi.single j a) w = a * w j := by
  unfold sdot
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp

open Classical in
theorem sum_chr_sdot (w : Fin s → F) :
    ∑ σ : Fin s → F, chr (sdot σ w) = if w = 0 then (Fintype.card (Fin s → F) : ℂ) else 0 := by
  split_ifs with hw
  · subst hw
    have : ∀ σ : Fin s → F, sdot σ 0 = 0 := fun σ => by simp [sdot]
    simp [this, chr_zero]
  · obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hw (funext h)
    obtain ⟨a, ha⟩ := exists_chr_ne_one (F := F)
    set τ : Fin s → F := Pi.single j (a / w j) with hτdef
    have hτ : sdot τ w = a := by rw [hτdef, sdot_single, div_mul_cancel₀ _ hj]
    set S := ∑ σ : Fin s → F, chr (sdot σ w) with hSdef
    have hS : S = S * chr a := by
      have h1 : ∑ σ, chr (sdot (σ + τ) w) = S :=
        Fintype.sum_equiv (Equiv.addRight τ) _ _ (fun σ => rfl)
      have h2 : ∑ σ, chr (sdot (σ + τ) w) = S * chr a := by
        rw [hSdef, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        rw [sdot_add_left, chr_add, hτ]
      exact h1.symm.trans h2
    have h3 : S * (1 - chr a) = 0 := by rw [mul_sub, mul_one, ← hS, sub_self]
    rcases mul_eq_zero.mp h3 with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h).symm ha

theorem mul_conj_eq_norm_sq (z : ℂ) : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Parseval on one symbol `Σ = F^s`. -/
theorem parsevalSym (f : (Fin s → F) → ℂ) :
    ∑ σ, ‖fourierSym f σ‖ ^ 2 = ∑ e, ‖f e‖ ^ 2 := by
  have hQ : (Fintype.card (Fin s → F) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hc : ((Real.sqrt (Fintype.card (Fin s → F)) : ℝ) : ℂ)⁻¹ *
      ((Real.sqrt (Fintype.card (Fin s → F)) : ℝ) : ℂ)⁻¹ =
      ((Fintype.card (Fin s → F) : ℂ))⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast; rfl
  have key : (∑ σ, fourierSym f σ * conj (fourierSym f σ)) = ∑ e, f e * conj (f e) := by
    unfold fourierSym
    simp only [map_mul, map_inv₀, Complex.conj_ofReal, map_sum, chr_conj]
    have h1 : ∀ σ : Fin s → F,
        (((Real.sqrt (Fintype.card (Fin s → F)) : ℝ) : ℂ)⁻¹ * ∑ e, f e * chr (sdot σ e)) *
          (((Real.sqrt (Fintype.card (Fin s → F)) : ℝ) : ℂ)⁻¹ *
            ∑ e, conj (f e) * chr (-sdot σ e)) =
        ((Fintype.card (Fin s → F) : ℂ))⁻¹ *
          ∑ e, ∑ e', f e * conj (f e') * chr (sdot σ (e - e')) := by
      intro σ
      rw [← hc, show ∀ (c A B : ℂ), (c * A) * (c * B) = c * c * (A * B) from
        fun c A B => by ring, Finset.sum_mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun e' _ => ?_))
      rw [sdot_sub_right, sub_eq_add_neg, chr_add]; ring
    simp_rw [h1]
    have h2 : ∀ e e' : Fin s → F, ∑ σ : Fin s → F, f e * conj (f e') * chr (sdot σ (e - e')) =
        if e = e' then f e * conj (f e') * (Fintype.card (Fin s → F) : ℂ) else 0 := by
      intro e e'
      rw [← Finset.mul_sum, sum_chr_sdot]
      by_cases h : e = e'
      · rw [if_pos (sub_eq_zero.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (sub_eq_zero.mp h')), if_neg h, mul_zero]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h3 : ∀ e : Fin s → F, ∑ σ : Fin s → F, ∑ e' : Fin s → F,
        f e * conj (f e') * chr (sdot σ (e - e')) =
        f e * conj (f e) * (Fintype.card (Fin s → F) : ℂ) := by
      intro e
      rw [Finset.sum_comm]
      simp_rw [h2]
      rw [Finset.sum_ite_eq]
      simp
    simp_rw [h3]
    rw [← Finset.sum_mul, mul_comm, mul_assoc, mul_inv_cancel₀ hQ, mul_one]
  have key' : ((∑ σ, ‖fourierSym f σ‖ ^ 2 : ℝ) : ℂ) = ((∑ e, ‖f e‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_sum]
    simp_rw [← mul_conj_eq_norm_sq]
    exact key
  exact_mod_cast key'


theorem sqrt_pow' (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
  rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg x) n), ← pow_mul, mul_comm, pow_mul,
    Real.sq_sqrt hx]

/-- The Fourier transform of a product function is the product of the one-symbol transforms
(Fact 5.6, item 2). -/
theorem fourier_prod {n : ℕ} (f : Fin n → (Fin s → F) → ℂ) (e : Word (Fin n) s F) :
    QAdviceGoodCodes.fourier (fun x : Word (Fin n) s F => ∏ i, f i (x i)) e =
      ∏ i, fourierSym (f i) (e i) := by
  unfold QAdviceGoodCodes.fourier fourierSym
  have hw : ∀ x : Word (Fin n) s F, chr (wdot x e) = ∏ i, chr (sdot (e i) (x i)) := by
    intro x
    rw [← chr_sum]
    congr 1
    unfold wdot sdot
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  simp_rw [hw, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (σ : Fin s → F) => f i σ * chr (sdot (e i) σ)),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, sqrt_pow' _ (Nat.cast_nonneg _)]
  push_cast
  rw [inv_pow]

/-- Independence of the rows of `H ← Bias_{n,p,Σ}`. -/
theorem biasExp_prod {n : ℕ} (p : ℝ) (g : Fin n → ((Fin s → F) → Bool) → ℝ) :
    biasExp p (fun H : Fin n → (Fin s → F) → Bool => ∏ i, g i (H i)) =
      ∏ i, biasExp1 p (g i) := by
  unfold biasExp biasN biasExp1
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (G : (Fin s → F) → Bool) => biasW p G * g i G)]

theorem biasW_nonneg {Sg : Type} [Fintype Sg] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (G : Sg → Bool) : 0 ≤ biasW p G := by
  unfold biasW
  refine Finset.prod_nonneg (fun a _ => ?_)
  split_ifs <;> linarith

theorem sum_biasW {Sg : Type} [Fintype Sg] [DecidableEq Sg] (p : ℝ) :
    ∑ G : Sg → Bool, biasW p G = 1 := by
  unfold biasW
  rw [← Fintype.prod_sum (fun (a : Sg) (v : Bool) => if v then p else 1 - p)]
  simp

theorem biasExp1_mono {Sg : Type} [Fintype Sg] [DecidableEq Sg] (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (g h : (Sg → Bool) → ℝ) (hgh : ∀ G, g G ≤ h G) :
    biasExp1 p g ≤ biasExp1 p h := by
  unfold biasExp1
  exact Finset.sum_le_sum (fun G _ => mul_le_mul_of_nonneg_left (hgh G)
    (biasW_nonneg p hp0 hp1 G))

theorem biasExp1_nonneg {Sg : Type} [Fintype Sg] [DecidableEq Sg] (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (g : (Sg → Bool) → ℝ) (hg : ∀ G, 0 ≤ g G) : 0 ≤ biasExp1 p g := by
  unfold biasExp1
  exact Finset.sum_nonneg (fun G _ => mul_nonneg (biasW_nonneg p hp0 hp1 G) (hg G))

theorem biasExp1_const {Sg : Type} [Fintype Sg] [DecidableEq Sg] (p c : ℝ) :
    biasExp1 p (fun _ : Sg → Bool => c) = c := by
  unfold biasExp1
  rw [← Finset.sum_mul, sum_biasW, one_mul]

theorem biasExp1_sum {Sg ι : Type} [Fintype Sg] [DecidableEq Sg] [Fintype ι] (p : ℝ)
    (g : ι → (Sg → Bool) → ℝ) :
    biasExp1 p (fun G => ∑ k, g k G) = ∑ k, biasExp1 p (g k) := by
  unfold biasExp1
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem sum_norm_Wi_le (H : (Fin s → F) → Bool) (β : Bool) :
    ∑ e, ‖Wi H β e‖ ^ 2 ≤ 1 := by
  unfold Wi
  have : ∀ e : Fin s → F, ‖(if H e = β then ((Real.sqrt ((preimg H β).card : ℝ) : ℝ) : ℂ)⁻¹
      else 0)‖ ^ 2 = if H e = β then ((preimg H β).card : ℝ)⁻¹ else 0 := by
    intro e
    split_ifs
    · rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    · simp
  simp_rw [this]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun e => H e = β) = preimg H β := rfl
  rw [hcard]
  rcases Nat.eq_zero_or_pos (preimg H β).card with h | h
  · rw [h]; simp
  · rw [mul_inv_cancel₀ (by exact_mod_cast h.ne')]

/-- `GL(s, F)` moves any nonzero vector to any other one. -/
theorem exists_linEquiv_map (σ σ' : Fin s → F) (hσ : σ ≠ 0) (hσ' : σ' ≠ 0) :
    ∃ g : (Fin s → F) ≃ₗ[F] (Fin s → F), g σ = σ' := by
  let f : (F ∙ σ) ≃ₗ[F] (F ∙ σ') :=
    (LinearEquiv.toSpanNonzeroSingleton F _ σ hσ).symm ≪≫ₗ
      LinearEquiv.toSpanNonzeroSingleton F _ σ' hσ'
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g, ?_⟩
  have h1 := hg ⟨σ, Submodule.mem_span_singleton_self σ⟩
  have h2 : (LinearEquiv.toSpanNonzeroSingleton F _ σ hσ).symm
      ⟨σ, Submodule.mem_span_singleton_self σ⟩ = 1 := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.toSpanNonzeroSingleton_one]
  have h3 : f ⟨σ, Submodule.mem_span_singleton_self σ⟩ =
      ⟨σ', Submodule.mem_span_singleton_self σ'⟩ := by
    simp only [f, LinearEquiv.trans_apply, h2, LinearEquiv.toSpanNonzeroSingleton_one]
  rw [h3] at h1
  exact h1.symm

/-- A permutation `π` of `F^s` with `σ ⋅ π(z) = σ' ⋅ z` for all `z`. -/
theorem exists_perm_sdot (σ σ' : Fin s → F) (hσ : σ ≠ 0) (hσ' : σ' ≠ 0) :
    ∃ π : Equiv.Perm (Fin s → F), ∀ z, sdot σ (π z) = sdot σ' z := by
  obtain ⟨g, hg⟩ := exists_linEquiv_map σ σ' hσ hσ'
  let M := LinearMap.toMatrix' (g : (Fin s → F) →ₗ[F] (Fin s → F))
  let M' := LinearMap.toMatrix' (g.symm : (Fin s → F) →ₗ[F] (Fin s → F))
  have hMM' : M * M' = 1 := by
    simp only [M, M', ← LinearMap.toMatrix'_comp]
    rw [show ((g : (Fin s → F) →ₗ[F] (Fin s → F)) ∘ₗ (g.symm : (Fin s → F) →ₗ[F] (Fin s → F)))
      = LinearMap.id from by ext x; simp]
    exact LinearMap.toMatrix'_id
  have hM'M : M' * M = 1 := by
    simp only [M, M', ← LinearMap.toMatrix'_comp]
    rw [show ((g.symm : (Fin s → F) →ₗ[F] (Fin s → F)) ∘ₗ (g : (Fin s → F) →ₗ[F] (Fin s → F)))
      = LinearMap.id from by ext x; simp]
    exact LinearMap.toMatrix'_id
  let π : Equiv.Perm (Fin s → F) :=
    { toFun := fun z => M.transpose *ᵥ z
      invFun := fun z => M'.transpose *ᵥ z
      left_inv := fun z => by
        simp only [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hMM', Matrix.transpose_one,
          Matrix.one_mulVec]
      right_inv := fun z => by
        simp only [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hM'M, Matrix.transpose_one,
          Matrix.one_mulVec] }
  refine ⟨π, fun z => ?_⟩
  have hMσ : M *ᵥ σ = σ' := by
    simp only [M, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe, hg]
  show (∑ j, σ j * (M.transpose *ᵥ z) j) = ∑ j, σ' j * z j
  have : (∑ j, σ j * (M.transpose *ᵥ z) j) = σ ⬝ᵥ (M.transpose *ᵥ z) := rfl
  rw [this, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hMσ]
  rfl


/-- `Bias_{p,Σ}` is invariant under precomposition with a permutation (Claim 5.13). -/
theorem biasW_comp {Sg : Type} [Fintype Sg] (p : ℝ) (π : Equiv.Perm Sg) (G : Sg → Bool) :
    biasW p (G ∘ π) = biasW p G := by
  unfold biasW
  exact Equiv.prod_comp π (fun a => if G a then p else 1 - p)

theorem biasExp1_comp {Sg : Type} [Fintype Sg] [DecidableEq Sg] (p : ℝ) (π : Equiv.Perm Sg)
    (g : (Sg → Bool) → ℝ) :
    biasExp1 p (fun G => g (G ∘ π)) = biasExp1 p g := by
  unfold biasExp1
  let e : (Sg → Bool) ≃ (Sg → Bool) :=
    { toFun := fun G => G ∘ π
      invFun := fun G => G ∘ π.symm
      left_inv := fun G => by funext a; simp
      right_inv := fun G => by funext a; simp }
  exact Fintype.sum_equiv e _ _ (fun G => by
    show biasW p G * g (G ∘ π) = biasW p (G ∘ π) * g (G ∘ π)
    rw [biasW_comp])

theorem card_preimg_comp (π : Equiv.Perm (Fin s → F)) (H : (Fin s → F) → Bool) (b : Bool) :
    (preimg (H ∘ π) b).card = (preimg H b).card := by
  unfold preimg
  exact Finset.card_equiv π (fun i => by simp)

theorem Wi_comp (π : Equiv.Perm (Fin s → F)) (H : (Fin s → F) → Bool) (b : Bool)
    (e : Fin s → F) : Wi H b (π e) = Wi (H ∘ π) b e := by
  unfold Wi
  rw [card_preimg_comp]
  rfl

theorem fourierSym_perm (σ σ' : Fin s → F) (π : Equiv.Perm (Fin s → F))
    (hπ : ∀ z, sdot σ (π z) = sdot σ' z) (f : (Fin s → F) → ℂ) :
    fourierSym f σ = fourierSym (fun e => f (π e)) σ' := by
  unfold fourierSym
  congr 1
  exact Fintype.sum_equiv π.symm _ _ (fun e => by
    show f e * chr (sdot σ e) = f (π (π.symm e)) * chr (sdot σ' (π.symm e))
    rw [← hπ (π.symm e), Equiv.apply_symm_apply])

/-- `E_{H ← Bias_{p,Σ}}[𝟙{H(e) = b}] = Pr[H(e) = b]`. -/
theorem biasExp1_indicator {Sg : Type} [Fintype Sg] [DecidableEq Sg] (p : ℝ) (e : Sg) (b : Bool) :
    ∑ G : Sg → Bool, biasW p G * (if G e = b then 1 else 0) = (if b then p else 1 - p) := by
  have h1 : ∀ G : Sg → Bool, biasW p G * (if G e = b then 1 else 0) =
      ∏ a, ((if G a then p else 1 - p) * (if a = e then (if G a = b then 1 else 0) else 1)) := by
    intro G
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ e]
    simp [biasW]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun a (v : Bool) =>
    (if v then p else 1 - p) * (if a = e then (if v = b then 1 else 0) else 1))]
  rw [Finset.prod_eq_single e]
  · cases b <;> simp
  · intro a _ ha; simp [ha]
  · simp

theorem norm_fourierSym_zero (H : (Fin s → F) → Bool) (b : Bool) :
    ‖fourierSym (Wi H b) 0‖ ^ 2 =
      ((preimg H b).card : ℝ) / (Fintype.card (Fin s → F) : ℝ) := by
  unfold fourierSym
  have hsd : ∀ e : Fin s → F, sdot 0 e = 0 := fun e => by simp [sdot]
  simp_rw [hsd, chr_zero, mul_one]
  have hsum : ∑ e, Wi H b e = ((preimg H b).card : ℂ) *
      ((Real.sqrt ((preimg H b).card : ℝ) : ℝ) : ℂ)⁻¹ := by
    unfold Wi
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hsum]
  set t := (preimg H b).card
  set N := Fintype.card (Fin s → F)
  have hN : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  have : ((Real.sqrt (N : ℝ) : ℝ) : ℂ)⁻¹ * ((t : ℂ) * ((Real.sqrt (t : ℝ) : ℝ) : ℂ)⁻¹) =
      (((Real.sqrt (N : ℝ))⁻¹ * (t * (Real.sqrt (t : ℝ))⁻¹) : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rcases Nat.eq_zero_or_pos t with ht | ht
  · rw [ht]; simp
  · have ht' : (0 : ℝ) < t := by exact_mod_cast ht
    rw [mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hN.le, Real.sq_sqrt ht'.le]
    field_simp


theorem claim514_zero (p : ℝ) (β : Bool) :
    biasExp1 p (fun Hi : (Fin s → F) → Bool => ‖fourierSym (Wi Hi β) 0‖ ^ 2) =
      (if β then p else 1 - p) := by
  simp_rw [norm_fourierSym_zero]
  unfold biasExp1
  have hN : (0 : ℝ) < Fintype.card (Fin s → F) := by exact_mod_cast Fintype.card_pos
  have h1 : ∀ G : (Fin s → F) → Bool, biasW p G *
      (((preimg G β).card : ℝ) / (Fintype.card (Fin s → F) : ℝ)) =
      (Fintype.card (Fin s → F) : ℝ)⁻¹ *
        ∑ e, biasW p G * (if G e = β then 1 else 0) := by
    intro G
    rw [← Finset.mul_sum, Finset.sum_boole]
    unfold preimg
    field_simp
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [biasExp1_indicator]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem claim514_sym (p : ℝ) (β : Bool) (σ σ' : Fin s → F) (hσ : σ ≠ 0) (hσ' : σ' ≠ 0) :
    biasExp1 p (fun Hi : (Fin s → F) → Bool => ‖fourierSym (Wi Hi β) σ‖ ^ 2) =
      biasExp1 p (fun Hi : (Fin s → F) → Bool => ‖fourierSym (Wi Hi β) σ'‖ ^ 2) := by
  obtain ⟨π, hπ⟩ := exists_perm_sdot σ σ' hσ hσ'
  have h1 : ∀ H : (Fin s → F) → Bool,
      ‖fourierSym (Wi H β) σ‖ ^ 2 = ‖fourierSym (Wi (H ∘ π) β) σ'‖ ^ 2 := by
    intro H
    rw [fourierSym_perm σ σ' π hπ]
    congr 3
    funext e
    exact Wi_comp π H β e
  simp_rw [h1]
  exact biasExp1_comp p π (fun H => ‖fourierSym (Wi H β) σ'‖ ^ 2)

/-- `E|Ŵ_i(σ)|² ≤ 𝒟_{p,b}(σ)` for every symbol `σ`. -/
theorem coord_bound (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : 1 ≤ s) (β : Bool)
    (σ : Fin s → F) :
    biasExp1 p (fun Hi : (Fin s → F) → Bool => ‖fourierSym (Wi Hi β) σ‖ ^ 2) ≤
      errDens p β σ := by
  by_cases hσ : σ = 0
  · subst hσ
    rw [claim514_zero]
    unfold errDens
    rw [if_pos rfl]
  · set E : (Fin s → F) → ℝ := fun τ =>
      biasExp1 p (fun Hi : (Fin s → F) → Bool => ‖fourierSym (Wi Hi β) τ‖ ^ 2) with hEdef
    have htot : ∑ τ, E τ ≤ 1 := by
      rw [hEdef]
      simp only
      rw [← biasExp1_sum]
      simp_rw [parsevalSym]
      calc biasExp1 p (fun G => ∑ e, ‖Wi G β e‖ ^ 2) ≤ biasExp1 p (fun _ : (Fin s → F) → Bool => 1) :=
            biasExp1_mono p hp0 hp1 _ _ (fun G => sum_norm_Wi_le G β)
        _ = 1 := biasExp1_const p 1
    have hsplit : ∑ τ, E τ = E 0 + ((Fintype.card (Fin s → F) : ℝ) - 1) * E σ := by
      rw [← Finset.add_sum_erase Finset.univ E (Finset.mem_univ 0)]
      congr 1
      rw [Finset.sum_congr rfl (fun τ hτ => claim514_sym p β τ σ (Finset.ne_of_mem_erase hτ) hσ)]
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
        nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    have hE0 : E 0 = if β then p else 1 - p := claim514_zero p β
    have hQ : (1 : ℝ) < Fintype.card (Fin s → F) := by
      have h2 : 2 ≤ Fintype.card (Fin s → F) := by
        rw [Fintype.card_fun, Fintype.card_fin]
        calc 2 ≤ Fintype.card F := by
              have := Fintype.one_lt_card (α := F); omega
          _ = Fintype.card F ^ 1 := (pow_one _).symm
          _ ≤ Fintype.card F ^ s := Nat.pow_le_pow_right Fintype.card_pos hs
      exact_mod_cast h2
    unfold errDens
    rw [if_neg hσ, le_div_iff₀ (by linarith)]
    have : ((Fintype.card (Fin s → F) : ℝ) - 1) * E σ ≤ 1 - (if β then p else 1 - p) := by
      linarith
    calc E σ * ((Fintype.card (Fin s → F) : ℝ) - 1)
        = ((Fintype.card (Fin s → F) : ℝ) - 1) * E σ := by ring
      _ ≤ 1 - (if β then p else 1 - p) := this
      _ = (if β then 1 - p else p) := by split_ifs <;> ring

end QAFT3

open QAFT3 in
open Classical in
theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F] {n s : ℕ} (hs : 1 ≤ s)
    (C : Submodule F (Word (Fin n) s F)) (Dec : Word (Fin n) s F → Word (Fin n) s F)
    (S : Set (Fin n → Bool)) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (μ : ℕ → ℝ)
    (hgood : IsGood (C : Set (Word (Fin n) s F)) Dec p μ S) :
    ∀ lam : ℕ, ∀ b ∈ S,
      biasExp p (fun H : Fin n → (Fin s → F) → Bool =>
        ∑ e, if e ∈ badSet (C : Set (Word (Fin n) s F)) Dec then
          ‖QAdviceGoodCodes.fourier (WHb H b) e‖ ^ 2 else 0)
        ≤ μ lam := by
  intro lam b hb
  have step1 : biasExp p (fun H : Fin n → (Fin s → F) → Bool =>
        ∑ e, if e ∈ badSet (C : Set (Word (Fin n) s F)) Dec then
          ‖QAdviceGoodCodes.fourier (WHb H b) e‖ ^ 2 else 0) =
      ∑ e, if e ∈ badSet (C : Set (Word (Fin n) s F)) Dec then
        ∏ i, biasExp1 p (fun Hi : (Fin s → F) → Bool => ‖fourierSym (Wi Hi (b i)) (e i)‖ ^ 2)
        else 0 := by
    unfold biasExp
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    split_ifs with he
    · have hprod := biasExp_prod p (fun i (Hi : (Fin s → F) → Bool) =>
        ‖fourierSym (Wi Hi (b i)) (e i)‖ ^ 2)
      try simp only at hprod
      rw [← hprod]
      unfold biasExp
      refine Finset.sum_congr rfl (fun H _ => ?_)
      congr 1
      have hW : WHb H b = fun x : Word (Fin n) s F => ∏ i, Wi (H i) (b i) (x i) := rfl
      rw [hW, fourier_prod, norm_prod, ← Finset.prod_pow]
    · simp
  rw [step1]
  calc (∑ e, if e ∈ badSet (C : Set (Word (Fin n) s F)) Dec then
        ∏ i, biasExp1 p (fun Hi : (Fin s → F) → Bool => ‖fourierSym (Wi Hi (b i)) (e i)‖ ^ 2)
        else 0)
      ≤ ∑ e, if e ∈ badSet (C : Set (Word (Fin n) s F)) Dec then
          ∏ i, errDens p (b i) (e i) else 0 := by
        refine Finset.sum_le_sum (fun e _ => ?_)
        split_ifs
        · exact Finset.prod_le_prod
            (fun i _ => biasExp1_nonneg p hp0 hp1 _ (fun G => sq_nonneg _))
            (fun i _ => coord_bound p hp0 hp1 hs (b i) (e i))
        · exact le_rfl
    _ = errPr p b (badSet (C : Set (Word (Fin n) s F)) Dec) := by
        unfold errPr
        rfl
    _ ≤ μ lam := hgood lam b hb
