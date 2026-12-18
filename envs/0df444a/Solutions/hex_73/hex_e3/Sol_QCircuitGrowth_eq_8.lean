-- Prove2me | solution 1 for QCircuitGrowth.eq_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:50:33.191048+00:00
-- url     : https://prove2.me/submissions/6eacc3ee-b919-4799-b95c-592449ad040e

import Mathlib
import Definitions.hex_b3.hex_fc.Def_QCircuitGrowth_Gates
import Definitions.hex_d9.hex_30.Def_QCircuitGrowth_Dimension
import Theorems.hex_53.hex_9e.Thm_QCircuitGrowth_sec2_zero_set_null
import Theorems.hex_7c.hex_95.Thm_Algebra_ringKrullDim_eq_toENat_trdeg_of_finiteType
import Theorems.hex_00.hex_f8.Thm_GlobalTheory_T_unitaryGroup_family_zariski_dense
import Theorems.hex_37.hex_ef.Thm_Ideal_ringKrullDim_quotient_finite_iInf
import Theorems.hex_93.hex_55.Thm_BaconThesis_Universality_lemma_4_3_2
import Theorems.hex_ea.hex_9e.Thm_QCircuitGrowth_sec3_dimB_monotone
import Theorems.hex_2c.hex_ed.Thm_QCircuitGrowth_eq_7

set_option autoImplicit false

open MeasureTheory

open QCircuitGrowth

namespace E2

open Matrix

/-! ### Polynomial maps in real coordinates -/

section Poly

variable {n : ℕ}

/-- `f` is a polynomial map: every real coordinate of `f x` is a real polynomial in the
coordinates `crd x`. -/
def IsPolyMat {X σ : Type} (crd : X → σ → ℝ) (f : X → MatN n) : Prop :=
  ∃ P : Qubits n × Qubits n × Bool → MvPolynomial σ ℝ,
    ∀ x c, MvPolynomial.eval (crd x) (P c) = realCoord (f x) c

lemma isPolyMat_one {X σ : Type} (crd : X → σ → ℝ) : IsPolyMat (n := n) crd (fun _ => 1) :=
  ⟨fun c => MvPolynomial.C (realCoord (1 : MatN n) c), fun x c => by simp⟩

lemma isPolyMat_mul {X σ : Type} {crd : X → σ → ℝ} {f g : X → MatN n}
    (hf : IsPolyMat crd f) (hg : IsPolyMat crd g) :
    IsPolyMat crd (fun x => f x * g x) := by
  obtain ⟨Pf, hPf⟩ := hf
  obtain ⟨Pg, hPg⟩ := hg
  refine ⟨fun c => if c.2.2 then
      ∑ k, (Pf (c.1, k, false) * Pg (k, c.2.1, true) + Pf (c.1, k, true) * Pg (k, c.2.1, false))
    else
      ∑ k, (Pf (c.1, k, false) * Pg (k, c.2.1, false) - Pf (c.1, k, true) * Pg (k, c.2.1, true)),
    fun x c => ?_⟩
  obtain ⟨a, b, s⟩ := c
  cases s
  · simp only [Bool.false_eq_true, if_false, map_sum, map_sub, map_mul, hPf, hPg, realCoord,
      if_true, Matrix.mul_apply, Complex.re_sum, Complex.mul_re]
  · simp only [if_true, map_sum, map_add, map_mul, hPf, hPg, realCoord, Bool.false_eq_true,
      if_false, Matrix.mul_apply, Complex.im_sum, Complex.mul_im]

lemma isPolyMat_prod {X σ : Type} {crd : X → σ → ℝ} {L : ℕ} (f : Fin L → X → MatN n)
    (hf : ∀ l, IsPolyMat crd (f l)) :
    IsPolyMat crd (fun x => (List.ofFn fun l => f l x).prod) := by
  induction L with
  | zero => simpa using isPolyMat_one crd
  | succ L ih =>
    have h := isPolyMat_mul (hf 0) (ih (fun l => f l.succ) (fun l => hf l.succ))
    simpa [List.ofFn_succ, List.prod_cons] using h

lemma isPolyMat_embed {X : Type} {m : ℕ} (crd : X → Fin m × Fin 4 × Fin 4 × Bool → ℝ)
    (M : X → Fin m → Matrix (Fin 4) (Fin 4) ℂ)
    (hM : ∀ x t a b, crd x (t, a, b, false) = (M x t a b).re ∧ crd x (t, a, b, true) = (M x t a b).im)
    (i j : Fin n) (t : Fin m) : IsPolyMat crd (fun x => embed i j (M x t)) := by
  refine ⟨fun c => if ∀ l, l ≠ i → l ≠ j → c.1 l = c.2.1 l then
      MvPolynomial.X (t, enc (c.1 i) (c.1 j), enc (c.2.1 i) (c.2.1 j), c.2.2) else 0,
    fun x c => ?_⟩
  obtain ⟨a, b, s⟩ := c
  simp only [realCoord, embed, Matrix.of_apply]
  cases s <;> split_ifs <;> simp_all

lemma isPolyMat_constructMat {X : Type} (B : Architecture n) (k : ℕ)
    (crd : X → Fin (k * B.size) × Fin 4 × Fin 4 × Bool → ℝ)
    (M : X → Fin (k * B.size) → Matrix (Fin 4) (Fin 4) ℂ)
    (hM : ∀ x t a b, crd x (t, a, b, false) = (M x t a b).re ∧ crd x (t, a, b, true) = (M x t a b).im) :
    IsPolyMat crd (fun x => constructMat B k (M x)) := by
  unfold constructMat blockMat
  apply isPolyMat_prod
  intro j
  apply isPolyMat_prod
  intro t
  exact isPolyMat_embed crd M hM _ _ _

lemma isPolyMat_F (B : Architecture n) (k : ℕ) : IsPolyMat configCoord (F B k) :=
  isPolyMat_constructMat B k configCoord (fun x i => (x i : Matrix (Fin 4) (Fin 4) ℂ))
    (fun x t a b => by simp [configCoord])

lemma eval_bind₁' {σ τ : Type} (g : τ → ℝ) (h : σ → MvPolynomial τ ℝ) (φ : MvPolynomial σ ℝ) :
    MvPolynomial.eval g (MvPolynomial.bind₁ h φ) =
      MvPolynomial.eval (fun i => MvPolynomial.eval g (h i)) φ :=
  MvPolynomial.eval₂Hom_bind₁ _ _ _ _

end Poly

lemma mem_vanishing {n : ℕ} (A : Set (MatN n)) (p : MvPolynomial (Qubits n × Qubits n × Bool) ℝ) :
    p ∈ vanishing A ↔ ∀ a ∈ A, MvPolynomial.eval (realCoord a) p = 0 := by
  unfold vanishing
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  constructor
  · intro h a ha
    exact h _ ⟨a, ha, rfl⟩
  · rintro h _ ⟨a, ha, rfl⟩
    exact h a ha

lemma dimSet_le_of_vanishing_le {n : ℕ} {A A' : Set (MatN n)} (h : vanishing A ≤ vanishing A') :
    dimSet A' ≤ dimSet A :=
  ringKrullDim_le_of_surjective (Ideal.Quotient.factor h) (Ideal.Quotient.factor_surjective h)


instance haarProd_prob (m : ℕ) : IsProbabilityMeasure (haarProd m) := by
  unfold haarProd; infer_instance

/-! ### Vanishing ideals of images of polynomial maps are prime -/

/-- A map `SU(4)^m → ℝ^τ` whose coordinates are real polynomials in the real coordinates. -/
def IsPolyFun {m : ℕ} {τ : Type} (H : Config m → τ → ℝ) : Prop :=
  ∃ Q : τ → MvPolynomial (Fin m × Fin 4 × Fin 4 × Bool) ℝ,
    ∀ x c, H x c = MvPolynomial.eval (configCoord x) (Q c)

lemma vanishingIdeal_range_isPrime {m : ℕ} {τ : Type} (H : Config m → τ → ℝ) (hH : IsPolyFun H) :
    (MvPolynomial.vanishingIdeal ℝ (Set.range H)).IsPrime := by
  obtain ⟨Q, hQ⟩ := hH
  have key : ∀ (p : MvPolynomial τ ℝ) x, MvPolynomial.eval (H x) p =
      MvPolynomial.eval (configCoord x) (MvPolynomial.bind₁ Q p) := by
    intro p x
    rw [eval_bind₁', show (fun c => MvPolynomial.eval (configCoord x) (Q c)) = H x from
      funext fun c => (hQ x c).symm]
  have hmem : ∀ p, p ∈ MvPolynomial.vanishingIdeal ℝ (Set.range H) ↔
      ∀ x, MvPolynomial.eval (H x) p = 0 := by
    intro p
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    constructor
    · intro h x; exact h _ ⟨x, rfl⟩
    · rintro h _ ⟨x, rfl⟩; exact h x
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial τ ℝ) ∈ MvPolynomial.vanishingIdeal ℝ (Set.range H) := by
      rw [htop]; exact Submodule.mem_top
    rw [hmem] at h1
    simpa using h1 (fun _ => 1)
  · intro p q hpq
    by_contra hcon
    push Not at hcon
    obtain ⟨hp, hq⟩ := hcon
    rw [hmem] at hp hq hpq
    push Not at hp hq
    obtain ⟨xp, hxp⟩ := hp
    obtain ⟨xq, hxq⟩ := hq
    have hnp := sec2_zero_set_null m (MvPolynomial.bind₁ Q p) ⟨xp, by rw [← key]; exact hxp⟩
    have hnq := sec2_zero_set_null m (MvPolynomial.bind₁ Q q) ⟨xq, by rw [← key]; exact hxq⟩
    have hcover : (Set.univ : Set (Config m)) ⊆
        {x | MvPolynomial.eval (configCoord x) (MvPolynomial.bind₁ Q p) = 0} ∪
          {x | MvPolynomial.eval (configCoord x) (MvPolynomial.bind₁ Q q) = 0} := by
      intro x _
      have := hpq x
      rw [map_mul, mul_eq_zero, key, key] at this
      exact this
    have h1 := (measure_mono (μ := haarProd m) hcover).trans (measure_union_le _ _)
    rw [measure_univ, hnp, hnq, add_zero] at h1
    exact absurd h1 (by norm_num)

/-! ### Dimension equals transcendence degree for these coordinate rings -/

/-- The coordinate ring `ℝ[X]/I(A)`. -/
abbrev CR {n : ℕ} (A : Set (MatN n)) := MvPolynomial (Qubits n × Qubits n × Bool) ℝ ⧸ vanishing A

lemma dimSet_eq_trdeg {n : ℕ} (A : Set (MatN n)) [(vanishing A).IsPrime] :
    dimSet A = (Cardinal.toENat (Algebra.trdeg ℝ (CR A)) : WithBot ℕ∞) :=
  Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType ℝ (CR A)


/-! ### Real and imaginary parts of complex polynomials at real points -/

section ReIm

variable {σ : Type}

/-- The real part of the coefficients. -/
noncomputable def rePoly (P : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d).re

/-- The imaginary part of the coefficients. -/
noncomputable def imPoly (P : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d).im

/-- Real points as complex points. -/
def castC (x : σ → ℝ) : σ → ℂ := fun c => (x c : ℂ)

lemma eval_re_im (P : MvPolynomial σ ℂ) (x : σ → ℝ) :
    MvPolynomial.eval (castC x) P =
      (MvPolynomial.eval x (rePoly P) : ℂ) + (MvPolynomial.eval x (imPoly P) : ℂ) * Complex.I := by
  conv_lhs => rw [MvPolynomial.as_sum P]
  simp only [rePoly, imPoly, map_sum, MvPolynomial.eval_monomial, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  have hp : (d.prod fun n e => castC x n ^ e) = ((d.prod fun n e => x n ^ e : ℝ) : ℂ) := by
    simp [castC, Finsupp.prod, Complex.ofReal_prod, Complex.ofReal_pow]
  rw [hp]
  conv_lhs => rw [← Complex.re_add_im (P.coeff d)]
  push_cast
  ring

lemma eval_castC_eq_zero_iff (P : MvPolynomial σ ℂ) (x : σ → ℝ) :
    MvPolynomial.eval (castC x) P = 0 ↔
      MvPolynomial.eval x (rePoly P ^ 2 + imPoly P ^ 2) = 0 := by
  rw [eval_re_im]
  simp only [map_add, map_pow]
  constructor
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    rw [h1, h2]; ring
  · intro h
    have h1 : MvPolynomial.eval x (rePoly P) = 0 := by nlinarith [sq_nonneg (MvPolynomial.eval x (rePoly P)), sq_nonneg (MvPolynomial.eval x (imPoly P))]
    have h2 : MvPolynomial.eval x (imPoly P) = 0 := by nlinarith [sq_nonneg (MvPolynomial.eval x (rePoly P)), sq_nonneg (MvPolynomial.eval x (imPoly P))]
    rw [h1, h2]; simp

/-- The complex vanishing ideal of a set of real points. -/
noncomputable def vanC (A : Set (σ → ℝ)) : Ideal (MvPolynomial σ ℂ) :=
  MvPolynomial.vanishingIdeal ℂ (castC '' A)

lemma mem_vanC (A : Set (σ → ℝ)) (P : MvPolynomial σ ℂ) :
    P ∈ vanC A ↔ ∀ x ∈ A, MvPolynomial.eval (castC x) P = 0 := by
  unfold vanC
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  constructor
  · intro h x hx; exact h _ ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩; exact h x hx

lemma mem_vanC_iff_real (A : Set (σ → ℝ)) (P : MvPolynomial σ ℂ) :
    P ∈ vanC A ↔ rePoly P ^ 2 + imPoly P ^ 2 ∈ MvPolynomial.vanishingIdeal ℝ A := by
  rw [mem_vanC, MvPolynomial.mem_vanishingIdeal_iff]
  simp only [eval_castC_eq_zero_iff]
  exact Iff.rfl

lemma vanC_isPrime (A : Set (σ → ℝ)) (hA : (MvPolynomial.vanishingIdeal ℝ A).IsPrime)
    (hne : A.Nonempty) : (vanC A).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial σ ℂ) ∈ vanC A := by rw [htop]; exact Submodule.mem_top
    rw [mem_vanC] at h1
    obtain ⟨x, hx⟩ := hne
    simpa using h1 x hx
  · intro P Q hPQ
    rw [mem_vanC_iff_real, mem_vanC_iff_real]
    apply hA.mem_or_mem
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    show MvPolynomial.eval x _ = 0
    rw [mem_vanC] at hPQ
    have := hPQ x hx
    rw [map_mul, mul_eq_zero, eval_castC_eq_zero_iff, eval_castC_eq_zero_iff] at this
    rw [map_mul, mul_eq_zero]
    exact this

end ReIm

/-! ### Comparing real and complex transcendence degrees -/

section Compare

variable {σ : Type}

/-- Real polynomials as complex polynomials. -/
noncomputable def toC : MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial σ ℂ :=
  MvPolynomial.aeval (fun c => MvPolynomial.X c)

lemma eval_toC (p : MvPolynomial σ ℝ) (x : σ → ℝ) :
    MvPolynomial.eval (castC x) (toC p) = (MvPolynomial.eval x p : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [toC, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p c hp =>
    simp only [map_mul, hp, Complex.ofReal_mul]
    simp [toC, castC]

/-- The real coordinate ring of `A`. -/
abbrev RA (A : Set (σ → ℝ)) := MvPolynomial σ ℝ ⧸ MvPolynomial.vanishingIdeal ℝ A

/-- The ring of complex polynomial functions on `A`. -/
abbrev TA (A : Set (σ → ℝ)) := MvPolynomial σ ℂ ⧸ vanC A

lemma vanR_le (A : Set (σ → ℝ)) :
    MvPolynomial.vanishingIdeal ℝ A ≤ (vanC A).comap (toC : MvPolynomial σ ℝ →ₐ[ℝ] _) := by
  intro p hp
  rw [Ideal.mem_comap, mem_vanC]
  intro x hx
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hp
  have h : MvPolynomial.eval x p = 0 := hp x hx
  rw [eval_toC, h, Complex.ofReal_zero]

/-- `ℝ[A] → ℂ[A]`. -/
noncomputable def ιC (A : Set (σ → ℝ)) : RA A →ₐ[ℝ] TA A :=
  Ideal.quotientMapₐ _ toC (vanR_le A)

lemma ιC_injective (A : Set (σ → ℝ)) : Function.Injective (ιC A) := by
  refine Ideal.quotientMap_injective' (H := vanR_le A) (fun p hp => ?_)
  rw [Ideal.mem_comap, mem_vanC] at hp
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  intro x hx
  have := hp x hx
  rw [show (toC : MvPolynomial σ ℝ →ₐ[ℝ] _).toRingHom p = toC p from rfl, eval_toC] at this
  exact_mod_cast this

lemma trdeg_RA_le (A : Set (σ → ℝ)) (hA : (MvPolynomial.vanishingIdeal ℝ A).IsPrime)
    (hne : A.Nonempty) :
    Algebra.trdeg ℝ (RA A) ≤ Algebra.trdeg ℂ (TA A) := by
  haveI : (vanC A).IsPrime := vanC_isPrime A hA hne
  have : @FaithfulSMul ℂ (TA A) Algebra.toSMul :=
    (faithfulSMul_iff_algebraMap_injective ℂ (TA A)).mpr (algebraMap ℂ (TA A)).injective
  have h1 := trdeg_le_of_injective (ιC A) (ιC_injective A)
  have h2 := trdeg_add_eq ℝ ℂ (A := TA A)
  have h3 : Algebra.trdeg ℝ ℂ = 0 := trdeg_eq_zero
  rw [h3, zero_add] at h2
  rw [h2]
  exact h1

end Compare

/-! ### The complex coordinate ring of `SU(4)^s` -/

section SU4

variable {s : ℕ}

/-- The real points `SU(4)^s ⊆ ℝ^{32 s}`. -/
def As (s : ℕ) : Set (Fin s × Fin 4 × Fin 4 × Bool → ℝ) := Set.range (fun x : Config s => configCoord x)

/-- Evaluation of complex polynomial functions at a point of `SU(4)^s`. -/
noncomputable def evT (x : Config s) : TA (As s) →+* ℂ :=
  Ideal.Quotient.lift (vanC (As s)) (MvPolynomial.eval (castC (configCoord x)))
    (fun P hP => (mem_vanC _ P).1 hP _ ⟨x, rfl⟩)

lemma evT_mk (x : Config s) (P : MvPolynomial (Fin s × Fin 4 × Fin 4 × Bool) ℂ) :
    evT x (Ideal.Quotient.mk _ P) = MvPolynomial.eval (castC (configCoord x)) P := rfl

lemma TA_ext {y y' : TA (As s)} (h : ∀ x, evT x y = evT x y') : y = y' := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective y'
  rw [Ideal.Quotient.eq, mem_vanC]
  rintro _ ⟨x, rfl⟩
  have := h x
  rw [evT_mk, evT_mk] at this
  rw [map_sub, this, sub_self]

/-- The complex entry `(x_t)_{ab}` as a function. -/
noncomputable def zT (t : Fin s) (a b : Fin 4) : TA (As s) :=
  Ideal.Quotient.mk _ (MvPolynomial.X (t, a, b, false) +
    MvPolynomial.C Complex.I * MvPolynomial.X (t, a, b, true))

/-- The conjugate entry `conj (x_t)_{ab}` as a function. -/
noncomputable def wT (t : Fin s) (a b : Fin 4) : TA (As s) :=
  Ideal.Quotient.mk _ (MvPolynomial.X (t, a, b, false) -
    MvPolynomial.C Complex.I * MvPolynomial.X (t, a, b, true))

lemma evT_zT (x : Config s) (t : Fin s) (a b : Fin 4) :
    evT x (zT t a b) = (x t : Matrix (Fin 4) (Fin 4) ℂ) a b := by
  rw [zT, evT_mk]
  simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, castC, configCoord]
  simp only [Bool.false_eq_true, if_false, if_true]
  rw [mul_comm]
  exact Complex.re_add_im _

lemma evT_wT (x : Config s) (t : Fin s) (a b : Fin 4) :
    evT x (wT t a b) = star ((x t : Matrix (Fin 4) (Fin 4) ℂ) a b) := by
  rw [wT, evT_mk]
  simp only [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, castC, configCoord]
  simp only [Bool.false_eq_true, if_false, if_true]
  apply Complex.ext <;> simp

/-- The matrix of complex entry functions of the `t`-th factor. -/
noncomputable def ZT (t : Fin s) : Matrix (Fin 4) (Fin 4) (TA (As s)) := Matrix.of (zT t)

lemma mapMatrix_ZT (x : Config s) (t : Fin s) :
    (evT x).mapMatrix (ZT t) = (x t : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext a b
  simp [ZT, evT_zT]

lemma su4_star_eq_adjugate (U : SU4) :
    star (U : Matrix (Fin 4) (Fin 4) ℂ) = Matrix.adjugate (U : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h1 : star (U : Matrix (Fin 4) (Fin 4) ℂ) * U = 1 := Matrix.mem_unitaryGroup_iff'.1 U.prop.1
  have hdet : (U : Matrix (Fin 4) (Fin 4) ℂ).det = 1 := U.prop.2
  have h2 : Matrix.adjugate (U : Matrix (Fin 4) (Fin 4) ℂ) * U = 1 := by
    rw [Matrix.adjugate_mul, hdet, one_smul]
  exact (Matrix.inv_eq_left_inv h1).symm.trans (Matrix.inv_eq_left_inv h2)

lemma wT_eq_adjugate (t : Fin s) (a b : Fin 4) : wT t b a = Matrix.adjugate (ZT t) a b := by
  apply TA_ext
  intro x
  rw [evT_wT]
  have e : evT x (Matrix.adjugate (ZT t) a b) = ((evT x).mapMatrix (Matrix.adjugate (ZT t))) a b := rfl
  rw [e, RingHom.map_adjugate, mapMatrix_ZT, ← su4_star_eq_adjugate (x t)]
  rfl

lemma det_ZT (t : Fin s) : (ZT t).det = 1 := by
  apply TA_ext
  intro x
  rw [RingHom.map_det, mapMatrix_ZT, map_one]
  exact (x t).prop.2

end SU4

/-! ### Algebraicity over fifteen entries per factor -/

section Alg

variable {s : ℕ}

/-- The entries `(x_t)_{ab}` with `(a,b) ≠ (3,3)`. -/
noncomputable def Sset (s : ℕ) : Set (TA (As s)) :=
  Set.range (fun q : Fin s × {ab : Fin 4 × Fin 4 // ab ≠ (3, 3)} => zT q.1 q.2.1.1 q.2.1.2)

lemma card_Sset (s : ℕ) : Cardinal.mk (Sset s) ≤ ((15 * s : ℕ) : Cardinal) := by
  refine Cardinal.mk_range_le.trans ?_
  rw [Cardinal.mk_fintype]
  have h : Fintype.card {ab : Fin 4 × Fin 4 // ab ≠ (3, 3)} = 15 := by decide
  rw [Fintype.card_prod, Fintype.card_fin, h, mul_comm]

lemma zT_mem (t : Fin s) (a b : Fin 4) (h : (a, b) ≠ (3, 3)) :
    zT t a b ∈ Algebra.adjoin ℂ (Sset s) :=
  Algebra.subset_adjoin ⟨(t, ⟨(a, b), h⟩), rfl⟩

lemma det_mem_of_mem {n : ℕ} (K : Subalgebra ℂ (TA (As s))) (N : Matrix (Fin n) (Fin n) (TA (As s)))
    (hN : ∀ i j, N i j ∈ K) : N.det ∈ K := by
  let N' : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => ⟨N i j, hN i j⟩
  have e : N = (K.val : K →+* TA (As s)).mapMatrix N' := by ext i j; rfl
  rw [e, ← RingHom.map_det]
  exact (N'.det).2

lemma zT33_isAlgebraic (t : Fin s) :
    IsAlgebraic (Algebra.adjoin ℂ (Sset s)) (zT t 3 3) := by
  set K := Algebra.adjoin ℂ (Sset s) with hK
  have hexp := Matrix.det_succ_row (ZT t) (Fin.last 3)
  rw [Fin.sum_univ_castSucc] at hexp
  set M := ((ZT t).submatrix (Fin.last 3).succAbove (Fin.last 3).succAbove).det with hMdef
  set R := ∑ j : Fin 3, (-1 : TA (As s)) ^ ((Fin.last 3 : ℕ) + (Fin.castSucc j : ℕ)) *
      ZT t (Fin.last 3) (Fin.castSucc j) *
      ((ZT t).submatrix (Fin.last 3).succAbove (Fin.castSucc j).succAbove).det with hRdef
  have hrow : ∀ (i : Fin 3) (j : Fin 4), ((Fin.last 3).succAbove i, j) ≠ ((3 : Fin 4), (3 : Fin 4)) := by
    intro i j h
    have h1 := congrArg Prod.fst h
    simp only at h1
    exact (Fin.succAbove_ne (Fin.last 3) i) (h1.trans rfl)
  have hM : M ∈ K := det_mem_of_mem K _ (fun i j => zT_mem t _ _ (hrow i _))
  have hR : R ∈ K := by
    refine Subalgebra.sum_mem _ fun j _ => ?_
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ?_) ?_
    · exact Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _
    · refine zT_mem t _ _ ?_
      intro h
      have h2 := congrArg Prod.snd h
      simp only at h2
      exact (Fin.castSucc_lt_last j).ne (by rw [h2]; rfl)
    · exact det_mem_of_mem K _ (fun i k => zT_mem t _ _ (hrow i _))
  have hsign : (-1 : TA (As s)) ^ ((Fin.last 3 : ℕ) + (Fin.last 3 : ℕ)) = 1 := by
    rw [show ((Fin.last 3 : ℕ) + (Fin.last 3 : ℕ)) = 6 from rfl]
    norm_num
  have hdet := det_ZT (s := s) t
  have hrel : zT t 3 3 * M + R - 1 = 0 := by
    rw [← hdet, hexp, hsign, one_mul]
    simp only [ZT, Matrix.of_apply]
    rw [show (Fin.last 3 : Fin 4) = 3 from rfl]
    ring
  -- `M ≠ 0`: evaluate at the identity configuration
  have hM0 : M ≠ 0 := by
    intro h0
    have h1 := congrArg (evT (1 : Config s)) h0
    rw [map_zero, hMdef, RingHom.map_det, RingHom.mapMatrix_apply] at h1
    have h2 : ((ZT t).submatrix (Fin.last 3).succAbove (Fin.last 3).succAbove).map (evT 1) = 1 := by
      ext i j
      simp only [Matrix.map_apply, Matrix.submatrix_apply, ZT, Matrix.of_apply, evT_zT,
        Pi.one_apply, OneMemClass.coe_one, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have : (Fin.last 3).succAbove i ≠ (Fin.last 3).succAbove j :=
          fun e => hij (Fin.succAbove_right_injective e)
        simp [this, hij]
    rw [h2, Matrix.det_one] at h1
    exact one_ne_zero h1
  refine ⟨Polynomial.X * Polynomial.C ⟨M, hM⟩ + Polynomial.C (⟨R, hR⟩ - 1), ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun f => Polynomial.coeff f 1) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_zero,
      Polynomial.coeff_C, Polynomial.coeff_zero] at h1
    simp at h1
    exact hM0 (congrArg Subtype.val h1)
  · simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, map_sub, map_one]
    simp only [Subalgebra.algebraMap_eq, Subalgebra.coe_val, Algebra.algebraMap_self,
      RingHom.id_apply]
    show zT t 3 3 * M + (R - 1) = 0
    rw [← hrel]; ring

lemma prime_As (s : ℕ) : (MvPolynomial.vanishingIdeal ℝ (As s)).IsPrime :=
  vanishingIdeal_range_isPrime (fun x : Config s => configCoord x)
    ⟨fun c => MvPolynomial.X c, fun x c => by simp⟩

lemma As_nonempty (s : ℕ) : (As s).Nonempty := ⟨_, ⟨fun _ => 1, rfl⟩⟩

instance TA_isDomain (s : ℕ) : IsDomain (TA (As s)) := by
  haveI := vanC_isPrime (As s) (prime_As s) (As_nonempty s)
  infer_instance

lemma evT_algebraMap (x : Config s) (c : ℂ) : evT x (algebraMap ℂ (TA (As s)) c) = c := by
  show evT x (Ideal.Quotient.mk _ (MvPolynomial.C c)) = c
  rw [evT_mk, MvPolynomial.eval_C]

lemma mk_X_re (t : Fin s) (a b : Fin 4) :
    (Ideal.Quotient.mk (vanC (As s)) (MvPolynomial.X (t, a, b, false)) : TA (As s)) =
      algebraMap ℂ (TA (As s)) (1 / 2) * (zT t a b + wT t a b) := by
  apply TA_ext
  intro x
  rw [map_mul, map_add, evT_algebraMap, evT_zT, evT_wT, evT_mk, MvPolynomial.eval_X]
  simp only [castC, configCoord, Bool.false_eq_true, if_false]
  apply Complex.ext <;> simp <;> ring

lemma mk_X_im (t : Fin s) (a b : Fin 4) :
    (Ideal.Quotient.mk (vanC (As s)) (MvPolynomial.X (t, a, b, true)) : TA (As s)) =
      algebraMap ℂ (TA (As s)) (-(Complex.I / 2)) * (zT t a b - wT t a b) := by
  apply TA_ext
  intro x
  rw [map_mul, map_sub, evT_algebraMap, evT_zT, evT_wT, evT_mk, MvPolynomial.eval_X]
  simp only [castC, configCoord, if_true]
  apply Complex.ext <;> simp <;> ring

lemma isAlgebraic_TA (s : ℕ) : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Sset s)) (TA (As s)) := by
  set K := Algebra.adjoin ℂ (Sset s) with hK
  have hz : ∀ (t : Fin s) (a b : Fin 4), IsAlgebraic K (zT t a b) := by
    intro t a b
    by_cases h : (a, b) = (3, 3)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact zT33_isAlgebraic t
    · exact isAlgebraic_algebraMap (⟨zT t a b, zT_mem t a b h⟩ : K)
  have hw : ∀ (t : Fin s) (a b : Fin 4), IsAlgebraic K (wT t a b) := by
    intro t a b
    rw [wT_eq_adjugate]
    let C := Subalgebra.algebraicClosure K (TA (As s))
    let Z' : Matrix (Fin 4) (Fin 4) C := Matrix.of fun i j => ⟨zT t i j, hz t i j⟩
    have e : ZT t = (C.val : C →+* TA (As s)).mapMatrix Z' := by ext i j; rfl
    have h2 := congrFun (congrFun (RingHom.map_adjugate (C.val : C →+* TA (As s)) Z') b) a
    rw [e, ← h2]
    exact (Matrix.adjugate Z' b a).2
  have hc : ∀ c : ℂ, IsAlgebraic K (algebraMap ℂ (TA (As s)) c) := by
    intro c
    rw [IsScalarTower.algebraMap_apply ℂ K (TA (As s)) c]
    exact isAlgebraic_algebraMap _
  refine ⟨fun y => ?_⟩
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction P using MvPolynomial.induction_on with
  | C a =>
    exact hc a
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p v hp =>
    rw [map_mul]
    refine hp.mul ?_
    obtain ⟨t, a, b, r⟩ := v
    cases r
    · rw [mk_X_re]
      exact (hc _).mul ((hz t a b).add (hw t a b))
    · rw [mk_X_im]
      exact (hc _).mul ((hz t a b).sub (hw t a b))

lemma trdeg_TA_le (s : ℕ) : Algebra.trdeg ℂ (TA (As s)) ≤ ((15 * s : ℕ) : Cardinal) := by
  haveI := isAlgebraic_TA s
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ (Sset s)).trans (card_Sset s)

lemma trdeg_RA_As_le (s : ℕ) : Algebra.trdeg ℝ (RA (As s)) ≤ ((15 * s : ℕ) : Cardinal) :=
  (trdeg_RA_le (As s) (prime_As s) (As_nonempty s)).trans (trdeg_TA_le s)

end Alg

/-! ### Part (a): `d(s) ≤ 15 s` -/

section PartA

lemma vanishing_range_isPrime' {n M : ℕ} (G : Config M → MatN n) (hG : IsPolyMat configCoord G) :
    (vanishing (Set.range G)).IsPrime := by
  unfold vanishing
  rw [← Set.range_comp]
  obtain ⟨P, hP⟩ := hG
  exact vanishingIdeal_range_isPrime (fun x => realCoord (G x)) ⟨P, fun x c => (hP x c).symm⟩

/-- The circuit with structure `p` (gate `t` on the pair `p t`). -/
def Gp {n s : ℕ} (p : Fin s → Fin n × Fin n) (x : Config s) : MatN n :=
  (List.ofFn fun t => embed (p t).1 (p t).2 (x t : Matrix (Fin 4) (Fin 4) ℂ)).prod

lemma isPolyMat_Gp {n s : ℕ} (p : Fin s → Fin n × Fin n) : IsPolyMat configCoord (Gp p) := by
  unfold Gp
  apply isPolyMat_prod
  intro t
  exact isPolyMat_embed configCoord (fun x i => (x i : Matrix (Fin 4) (Fin 4) ℂ))
    (fun x i a b => by simp [configCoord]) _ _ t

lemma U_eq_iUnion (n s : ℕ) :
    U n s = ⋃ p : {p : Fin s → Fin n × Fin n // ∀ t, (p t).1 ≠ (p t).2}, Set.range (Gp p.1) := by
  ext g
  simp only [U, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨p, u, hp, rfl⟩
    exact ⟨⟨p, hp⟩, u, rfl⟩
  · rintro ⟨⟨p, hp⟩, u, rfl⟩
    exact ⟨p, u, hp, rfl⟩

lemma vanishing_iUnion {n : ℕ} {ι : Type} (A : ι → Set (MatN n)) :
    vanishing (⋃ i, A i) = ⨅ i, vanishing (A i) := by
  ext p
  rw [Submodule.mem_iInf, mem_vanishing]
  constructor
  · intro h i
    rw [mem_vanishing]
    exact fun a ha => h a (Set.mem_iUnion.2 ⟨i, ha⟩)
  · intro h a ha
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ha
    exact (mem_vanishing _ p).1 (h i) a hi

lemma dim_range_le {n s : ℕ} (G : Config s → MatN n) (hG : IsPolyMat configCoord G) :
    dimSet (Set.range G) ≤ ((15 * s : ℕ) : WithBot ℕ∞) := by
  haveI := vanishing_range_isPrime' G hG
  obtain ⟨P, hP⟩ := hG
  have key : ∀ (q : MvPolynomial (Qubits n × Qubits n × Bool) ℝ) (x : Config s),
      MvPolynomial.eval (configCoord x) (MvPolynomial.bind₁ P q) =
        MvPolynomial.eval (realCoord (G x)) q := by
    intro q x
    rw [eval_bind₁', show (fun c => MvPolynomial.eval (configCoord x) (P c)) = realCoord (G x) from
      funext (hP x)]
  have hle : vanishing (Set.range G) ≤
      (MvPolynomial.vanishingIdeal ℝ (As s)).comap (MvPolynomial.bind₁ P) := by
    intro q hq
    rw [Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_iff]
    rintro _ ⟨x, rfl⟩
    show MvPolynomial.eval (configCoord x) (MvPolynomial.bind₁ P q) = 0
    rw [key]
    exact (mem_vanishing _ q).1 hq _ ⟨x, rfl⟩
  let φ : CR (Set.range G) →ₐ[ℝ] RA (As s) := Ideal.quotientMapₐ _ (MvPolynomial.bind₁ P) hle
  have hφ : Function.Injective φ := by
    refine Ideal.quotientMap_injective' (H := hle) (fun q hq => ?_)
    rw [Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_iff] at hq
    rw [mem_vanishing]
    rintro _ ⟨x, rfl⟩
    have := hq _ ⟨x, rfl⟩
    rw [show (MvPolynomial.bind₁ P).toRingHom q = MvPolynomial.bind₁ P q from rfl] at this
    have h2 : MvPolynomial.eval (configCoord x) (MvPolynomial.bind₁ P q) = 0 := this
    rw [key] at h2
    exact h2
  have h1 := (trdeg_le_of_injective φ hφ).trans (trdeg_RA_As_le s)
  have h2 : Cardinal.toENat (Algebra.trdeg ℝ (CR (Set.range G))) ≤
      Cardinal.toENat (((15 * s : ℕ) : Cardinal)) := Cardinal.toENat.monotone' h1
  rw [Cardinal.toENat_nat] at h2
  rw [dimSet_eq_trdeg]
  calc ((Cardinal.toENat (Algebra.trdeg ℝ (CR (Set.range G))) : ℕ∞) : WithBot ℕ∞)
      ≤ (((15 * s : ℕ) : ℕ∞) : WithBot ℕ∞) := WithBot.coe_le_coe.2 h2
    _ = ((15 * s : ℕ) : WithBot ℕ∞) := WithBot.coe_natCast _

end PartA

/-! ### The reverse comparison `trdeg_ℂ T ≤ trdeg_ℝ R` -/

section Reverse

variable {σ : Type}

lemma decomp (A : Set (σ → ℝ)) (P : MvPolynomial σ ℂ) :
    (Ideal.Quotient.mk (vanC A) P : TA A) =
      ιC A (Ideal.Quotient.mk _ (rePoly P)) +
        algebraMap ℂ (TA A) Complex.I * ιC A (Ideal.Quotient.mk _ (imPoly P)) := by
  show Ideal.Quotient.mk (vanC A) P = Ideal.Quotient.mk (vanC A) (toC (rePoly P)) +
    Ideal.Quotient.mk (vanC A) (MvPolynomial.C Complex.I) *
      Ideal.Quotient.mk (vanC A) (toC (imPoly P))
  rw [← map_mul, ← map_add, Ideal.Quotient.eq, mem_vanC]
  intro x _
  rw [map_sub, map_add, map_mul, eval_toC, eval_toC, MvPolynomial.eval_C, eval_re_im]
  ring

lemma trdeg_TA_le_RA (A : Set (σ → ℝ)) (hA : (MvPolynomial.vanishingIdeal ℝ A).IsPrime)
    (hne : A.Nonempty) : Algebra.trdeg ℂ (TA A) ≤ Algebra.trdeg ℝ (RA A) := by
  haveI : (vanC A).IsPrime := vanC_isPrime A hA hne
  haveI : (MvPolynomial.vanishingIdeal ℝ A).IsPrime := hA
  letI : Algebra (RA A) (TA A) := (ιC A).toRingHom.toAlgebra
  haveI : IsScalarTower ℝ (RA A) (TA A) :=
    IsScalarTower.of_algebraMap_eq (fun r => ((ιC A).commutes r).symm)
  have : @FaithfulSMul (RA A) (TA A) Algebra.toSMul :=
    (faithfulSMul_iff_algebraMap_injective (RA A) (TA A)).mpr (ιC_injective A)
  have : @FaithfulSMul ℝ (RA A) Algebra.toSMul :=
    (faithfulSMul_iff_algebraMap_injective ℝ (RA A)).mpr (algebraMap ℝ (RA A)).injective
  have : @FaithfulSMul ℂ (TA A) Algebra.toSMul :=
    (faithfulSMul_iff_algebraMap_injective ℂ (TA A)).mpr (algebraMap ℂ (TA A)).injective
  have hI : IsAlgebraic (RA A) (algebraMap ℂ (TA A) Complex.I) := by
    refine ⟨Polynomial.X ^ 2 + 1, (Polynomial.monic_X_pow_add_C 1 (by norm_num)).ne_zero, ?_⟩
    simp only [map_add, map_pow, Polynomial.aeval_X, map_one]
    rw [← map_pow, ← map_one (algebraMap ℂ (TA A)), ← map_add]
    simp
  haveI halg : Algebra.IsAlgebraic (RA A) (TA A) := by
    refine ⟨fun y => ?_⟩
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [decomp]
    exact (isAlgebraic_algebraMap _).add (hI.mul (isAlgebraic_algebraMap _))
  have h1 := trdeg_add_eq ℝ (RA A) (A := TA A)
  have h2 : Algebra.trdeg (RA A) (TA A) = 0 := trdeg_eq_zero
  have h3 := trdeg_add_eq ℝ ℂ (A := TA A)
  have h4 : Algebra.trdeg ℝ ℂ = 0 := trdeg_eq_zero
  rw [h2, add_zero] at h1
  rw [h4, zero_add] at h3
  rw [h3, ← h1]

end Reverse

/-! ### Algebraic independence of `4^n - 1` entries on `SU(2^n)` -/

section Dense

variable {n : ℕ}

/-- The fixed basis state `|0…0⟩`. -/
def q0 (n : ℕ) : Qubits n := fun _ => 0

/-- All matrix positions except `(q0, q0)`. -/
abbrev Jn (n : ℕ) := {ab : Qubits n × Qubits n // ab ≠ (q0 n, q0 n)}

/-- The last-column weight of a monomial. -/
def lc (m : Jn n →₀ ℕ) : ℕ := m.sum fun j e => if j.1.2 = q0 n then e else 0

/-- The determinant of the generic matrix. -/
noncomputable def Δ (n : ℕ) : MvPolynomial (Qubits n × Qubits n) ℂ :=
  (Matrix.of fun a b => MvPolynomial.X (a, b)).det

/-- Clearing the denominators `det U` introduced by `V = U · diag(1,…,1, det U⁻¹)`. -/
noncomputable def Qsharp (P : MvPolynomial (Jn n) ℂ) : MvPolynomial (Qubits n × Qubits n) ℂ :=
  ∑ m ∈ P.support, MvPolynomial.C (P.coeff m) * (m.prod fun j e => MvPolynomial.X j.1 ^ e) *
    Δ n ^ (P.totalDegree - lc m)

lemma eval_Δ (M : Matrix (Qubits n) (Qubits n) ℂ) :
    MvPolynomial.eval (fun ab => M ab.1 ab.2) (Δ n) = M.det := by
  rw [Δ, RingHom.map_det]
  congr 1
  ext a b
  simp

lemma eval_Qsharp (P : MvPolynomial (Jn n) ℂ) (M : Matrix (Qubits n) (Qubits n) ℂ) :
    MvPolynomial.eval (fun ab => M ab.1 ab.2) (Qsharp P) =
      ∑ m ∈ P.support, P.coeff m * (m.prod fun j e => M j.1.1 j.1.2 ^ e) *
        M.det ^ (P.totalDegree - lc m) := by
  rw [Qsharp, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, map_mul, MvPolynomial.eval_C, map_pow, eval_Δ, map_finsuppProd]
  simp

lemma eval_P (P : MvPolynomial (Jn n) ℂ) (x : Jn n → ℂ) :
    MvPolynomial.eval x P = ∑ m ∈ P.support, P.coeff m * (m.prod fun j e => x j ^ e) := by
  rw [MvPolynomial.eval_eq]
  rfl

lemma lc_le (P : MvPolynomial (Jn n) ℂ) (m : Jn n →₀ ℕ) (hm : m ∈ P.support) :
    lc m ≤ P.totalDegree := by
  refine le_trans ?_ (MvPolynomial.le_totalDegree hm)
  unfold lc Finsupp.sum
  exact Finset.sum_le_sum fun j _ => by dsimp only; split_ifs <;> simp

lemma prod_split (m : Jn n →₀ ℕ) (U : Matrix (Qubits n) (Qubits n) ℂ) (c : ℂ) :
    (m.prod fun j e => (U j.1.1 j.1.2 * (if j.1.2 = q0 n then c else 1)) ^ e) =
      (m.prod fun j e => U j.1.1 j.1.2 ^ e) * c ^ lc m := by
  have h1 : (m.prod fun j e => (U j.1.1 j.1.2 * (if j.1.2 = q0 n then c else 1)) ^ e) =
      (m.prod fun j e => U j.1.1 j.1.2 ^ e) *
        (m.prod fun j e => c ^ (if j.1.2 = q0 n then e else 0)) := by
    rw [← Finsupp.prod_mul]
    refine Finsupp.prod_congr fun j _ => ?_
    split_ifs <;> simp [mul_pow]
  rw [h1, lc]
  congr 1
  unfold Finsupp.prod Finsupp.sum
  exact Finset.prod_pow_eq_pow_sum _ _ _

/-- `diag(1, …, 1, conj det U)`. -/
noncomputable def sdiag (M : Matrix (Qubits n) (Qubits n) ℂ) : Qubits n → ℂ :=
  fun b => if b = q0 n then star M.det else 1

lemma star_det_mul_det (U : Matrix.unitaryGroup (Qubits n) ℂ) :
    star (U : Matrix (Qubits n) (Qubits n) ℂ).det * (U : Matrix (Qubits n) (Qubits n) ℂ).det = 1 := by
  have h := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff'.1 U.2)
  rw [Matrix.det_mul, Matrix.det_one, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose] at h
  exact h

lemma Vof_mem (U : Matrix.unitaryGroup (Qubits n) ℂ) :
    (U : Matrix (Qubits n) (Qubits n) ℂ) * Matrix.diagonal (sdiag (U : Matrix (Qubits n) (Qubits n) ℂ))
      ∈ SUset n := by
  have hdet := star_det_mul_det U
  show _ ∈ Matrix.specialUnitaryGroup (Qubits n) ℂ
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨Submonoid.mul_mem _ U.2 ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext b
    simp only [sdiag, Pi.star_apply]
    split_ifs
    · rw [star_star, mul_comm]; exact hdet
    · simp
  · rw [Matrix.det_mul, Matrix.det_diagonal, Finset.prod_eq_single (q0 n)]
    · simp only [sdiag, if_true]
      rw [mul_comm]; exact hdet
    · intro b _ hb; simp [sdiag, hb]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma eval_Qsharp_unitary (P : MvPolynomial (Jn n) ℂ)
    (h : ∀ V ∈ SUset n, MvPolynomial.eval (fun j : Jn n => V j.1.1 j.1.2) P = 0)
    (U : Matrix.unitaryGroup (Qubits n) ℂ) :
    MvPolynomial.eval (fun ab => (U : Matrix (Qubits n) (Qubits n) ℂ) ab.1 ab.2) (Qsharp P) = 0 := by
  set M := (U : Matrix (Qubits n) (Qubits n) ℂ) with hMdef
  have hdet : star M.det * M.det = 1 := star_det_mul_det U
  have hV := h _ (Vof_mem U)
  rw [eval_P] at hV
  simp only [Matrix.mul_diagonal] at hV
  rw [eval_Qsharp]
  have key : ∀ m ∈ P.support, P.coeff m * (m.prod fun j e => M j.1.1 j.1.2 ^ e) *
      M.det ^ (P.totalDegree - lc m) = M.det ^ P.totalDegree *
        (P.coeff m * (m.prod fun j e => (M j.1.1 j.1.2 * sdiag M j.1.2) ^ e)) := by
    intro m hm
    have e1 : (m.prod fun j e => (M j.1.1 j.1.2 * sdiag M j.1.2) ^ e) =
        (m.prod fun j e => M j.1.1 j.1.2 ^ e) * star M.det ^ lc m := prod_split m M (star M.det)
    rw [e1]
    have hle := lc_le P m hm
    have e2 : M.det ^ P.totalDegree * star M.det ^ lc m = M.det ^ (P.totalDegree - lc m) := by
      conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, ← mul_pow, mul_comm M.det,
        hdet, one_pow, mul_one]
    rw [← e2]
    ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, hV, mul_zero]

lemma submatrix_unitary {m k : Type} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (M : Matrix m m ℂ) (hM : M ∈ Matrix.unitaryGroup m ℂ) (e : k ≃ m) :
    M.submatrix e e ∈ Matrix.unitaryGroup k ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hM ⊢
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    ← Matrix.star_eq_conjTranspose, hM, Matrix.submatrix_one_equiv]

lemma card_qubits (n : ℕ) : Fintype.card (Qubits n) = 2 ^ n := by simp [Qubits]

lemma Qsharp_eq_zero (P : MvPolynomial (Jn n) ℂ)
    (h : ∀ V ∈ SUset n, MvPolynomial.eval (fun j : Jn n => V j.1.1 j.1.2) P = 0) :
    Qsharp P = 0 := by
  let e : Qubits n ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (card_qubits n)
  let f : Qubits n × Qubits n → Unit × Fin (2 ^ n) × Fin (2 ^ n) := fun ab => ((), e ab.1, e ab.2)
  have hf : Function.Injective f := by
    intro x y hxy
    simp only [f, Prod.mk.injEq, true_and] at hxy
    exact Prod.ext (e.injective hxy.1) (e.injective hxy.2)
  apply MvPolynomial.rename_injective f hf
  rw [map_zero]
  apply GlobalTheory.T.unitaryGroup_family_zariski_dense
  intro g
  rw [MvPolynomial.eval_rename]
  have hU := submatrix_unitary ((g ()) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (g ()).2 e
  exact eval_Qsharp_unitary P h ⟨_, hU⟩

/-- The matrix with entries `w` off `(q0, q0)` and `t` at `(q0, q0)`. -/
def Mw (w : Jn n → ℂ) (t : ℂ) : Matrix (Qubits n) (Qubits n) ℂ :=
  fun a b => if h : (a, b) = (q0 n, q0 n) then t else w ⟨(a, b), h⟩

lemma det_Mw (w : Jn n → ℂ) (t : ℂ) :
    (Mw w t).det = (Mw w 0).det + t * (Matrix.updateRow (Mw w 0) (q0 n) (Pi.single (q0 n) 1)).det := by
  have hrow : Mw w t = Matrix.updateRow (Mw w 0) (q0 n) ((Mw w 0) (q0 n) + t • Pi.single (q0 n) 1) := by
    ext a b
    by_cases ha : a = q0 n
    · subst ha
      rw [Matrix.updateRow_self]
      by_cases hb : b = q0 n
      · subst hb; simp [Mw]
      · simp [Mw, hb, Pi.single_apply]
    · rw [Matrix.updateRow_ne ha]
      simp [Mw, ha]
  rw [hrow, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]

lemma eval_Qsharp_Mw (P : MvPolynomial (Jn n) ℂ) (w : Jn n → ℂ) (t : ℂ) (hdet : (Mw w t).det = 1) :
    MvPolynomial.eval (fun ab => Mw w t ab.1 ab.2) (Qsharp P) = MvPolynomial.eval w P := by
  rw [eval_Qsharp, hdet, eval_P]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [one_pow, mul_one]
  congr 1
  refine Finsupp.prod_congr fun j _ => ?_
  have : Mw w t j.1.1 j.1.2 = w j := by
    simp only [Mw, Prod.mk.eta, dif_neg j.2]
  rw [this]

/-- The cofactor of the `(q0, q0)` entry, as a polynomial in the other entries. -/
noncomputable def cofPoly (n : ℕ) : MvPolynomial (Jn n) ℂ :=
  (Matrix.updateRow (Matrix.of fun a b => if h : (a, b) = (q0 n, q0 n) then (0 : MvPolynomial (Jn n) ℂ)
    else MvPolynomial.X ⟨(a, b), h⟩) (q0 n) (Pi.single (q0 n) 1)).det

lemma eval_cofPoly (w : Jn n → ℂ) :
    MvPolynomial.eval w (cofPoly n) = (Matrix.updateRow (Mw w 0) (q0 n) (Pi.single (q0 n) 1)).det := by
  rw [cofPoly, RingHom.map_det]
  congr 1
  ext a b
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateRow_apply, Matrix.updateRow_apply]
  by_cases ha : a = q0 n
  · rw [if_pos ha, if_pos ha]
    simp only [Pi.single_apply]
    split_ifs <;> simp
  · rw [if_neg ha, if_neg ha]
    simp only [Mw, Matrix.of_apply]
    split_ifs <;> simp

lemma cofPoly_ne_zero (n : ℕ) : cofPoly n ≠ 0 := by
  intro h
  have h2 := congrArg (MvPolynomial.eval (fun j : Jn n => if j.1.1 = j.1.2 then (1 : ℂ) else 0)) h
  rw [eval_cofPoly, map_zero] at h2
  have h1 : Matrix.updateRow (Mw (fun j : Jn n => if j.1.1 = j.1.2 then (1 : ℂ) else 0) 0) (q0 n)
      (Pi.single (q0 n) 1) = 1 := by
    ext a b
    by_cases ha : a = q0 n
    · subst ha
      rw [Matrix.updateRow_self, Matrix.one_apply, Pi.single_apply]
      by_cases hb : b = q0 n
      · simp [hb]
      · simp [hb, Ne.symm hb]
    · rw [Matrix.updateRow_ne ha, Matrix.one_apply]
      simp [Mw, ha]
  rw [h1, Matrix.det_one] at h2
  exact one_ne_zero h2

theorem P_eq_zero (P : MvPolynomial (Jn n) ℂ)
    (h : ∀ V ∈ SUset n, MvPolynomial.eval (fun j : Jn n => V j.1.1 j.1.2) P = 0) : P = 0 := by
  have hQ := Qsharp_eq_zero P h
  have hprod : P * cofPoly n = 0 := by
    apply MvPolynomial.funext
    intro w
    rw [map_mul, map_zero, eval_cofPoly]
    by_cases hc : (Matrix.updateRow (Mw w 0) (q0 n) (Pi.single (q0 n) 1)).det = 0
    · rw [hc, mul_zero]
    · have hdet : (Mw w ((1 - (Mw w 0).det) /
          (Matrix.updateRow (Mw w 0) (q0 n) (Pi.single (q0 n) 1)).det)).det = 1 := by
        rw [det_Mw, div_mul_cancel₀ _ hc]
        ring
      have h3 := eval_Qsharp_Mw P w _ hdet
      rw [hQ, map_zero] at h3
      rw [← h3, zero_mul]
  rcases mul_eq_zero.1 hprod with h0 | h0
  · exact h0
  · exact absurd h0 (cofPoly_ne_zero n)

end Dense

/-! ### Lower bound for sets whose Zariski closure contains `SU(2^n)` -/

section Lower

variable {n : ℕ}

/-- The complex entry `(a, b)` as a complex polynomial in the real coordinates. -/
noncomputable def entC (a b : Qubits n) : MvPolynomial (Qubits n × Qubits n × Bool) ℂ :=
  MvPolynomial.X (a, b, false) + MvPolynomial.C Complex.I * MvPolynomial.X (a, b, true)

lemma eval_entC (V : MatN n) (a b : Qubits n) :
    MvPolynomial.eval (castC (realCoord V)) (entC a b) = V a b := by
  simp only [entC, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, castC, realCoord]
  simp only [Bool.false_eq_true, if_false, if_true]
  rw [mul_comm]
  exact Complex.re_add_im _

/-- `P` composed with the complex entries. -/
noncomputable def Pc (P : MvPolynomial (Jn n) ℂ) : MvPolynomial (Qubits n × Qubits n × Bool) ℂ :=
  MvPolynomial.aeval (fun j : Jn n => entC j.1.1 j.1.2) P

lemma eval_Pc (P : MvPolynomial (Jn n) ℂ) (V : MatN n) :
    MvPolynomial.eval (castC (realCoord V)) (Pc P) = MvPolynomial.eval (fun j : Jn n => V j.1.1 j.1.2) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [Pc]
  | add p q hp hq => simp only [Pc, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p j hp =>
    simp only [Pc, map_mul, MvPolynomial.aeval_X] at hp ⊢
    rw [hp, eval_entC, MvPolynomial.eval_X]

lemma aeval_mk_entC (A : Set (MatN n)) (P : MvPolynomial (Jn n) ℂ) :
    MvPolynomial.aeval (fun j : Jn n =>
        (Ideal.Quotient.mk (vanC (realCoord '' A)) (entC j.1.1 j.1.2) : TA (realCoord '' A))) P =
      Ideal.Quotient.mk (vanC (realCoord '' A)) (Pc P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [Pc, MvPolynomial.aeval_C]; rfl
  | add p q hp hq => simp only [Pc, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p j hp =>
    simp only [Pc, map_mul, MvPolynomial.aeval_X] at hp ⊢
    rw [hp]

theorem algIndep_of_dense (A : Set (MatN n))
    (hA : ∀ p ∈ vanishing A, ∀ g ∈ SUset n, MvPolynomial.eval (realCoord g) p = 0) :
    AlgebraicIndependent ℂ (fun j : Jn n =>
      (Ideal.Quotient.mk (vanC (realCoord '' A)) (entC j.1.1 j.1.2) : TA (realCoord '' A))) := by
  rw [algebraicIndependent_iff]
  intro P hP
  rw [aeval_mk_entC, Ideal.Quotient.eq_zero_iff_mem, mem_vanC_iff_real] at hP
  apply P_eq_zero P
  intro V hV
  rw [← eval_Pc, eval_castC_eq_zero_iff]
  exact hA _ hP V hV

lemma card_Jn (n : ℕ) : Fintype.card (Jn n) = 2 ^ (2 * n) - 1 := by
  have h1 : Fintype.card (Jn n) = Fintype.card (Qubits n × Qubits n) -
      Fintype.card {ab : Qubits n × Qubits n // ab = (q0 n, q0 n)} :=
    Fintype.card_subtype_compl _
  rw [h1, Fintype.card_subtype_eq, Fintype.card_prod, card_qubits, ← pow_add, two_mul]

theorem dim_ge_of_dense (A : Set (MatN n)) [hpr : (vanishing A).IsPrime] (hne : A.Nonempty)
    (hA : ∀ p ∈ vanishing A, ∀ g ∈ SUset n, MvPolynomial.eval (realCoord g) p = 0) :
    ((2 ^ (2 * n) - 1 : ℕ) : WithBot ℕ∞) ≤ dimSet A := by
  have hA' : (MvPolynomial.vanishingIdeal ℝ (realCoord '' A)).IsPrime := hpr
  have hne' : (realCoord '' A).Nonempty := hne.image _
  haveI : (vanC (realCoord '' A)).IsPrime := vanC_isPrime _ hA' hne'
  have h1 := trdeg_TA_le_RA (realCoord '' A) hA' hne'
  have h2 := (algIndep_of_dense A hA).cardinalMk_le_trdeg
  have hJ : Cardinal.mk (Jn n) = ((2 ^ (2 * n) - 1 : ℕ) : Cardinal) := by
    rw [Cardinal.mk_fintype, card_Jn]
  have h3 : ((2 ^ (2 * n) - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg ℝ (CR A) := by
    rw [← hJ]; exact h2.trans h1
  have h4 : Cardinal.toENat (((2 ^ (2 * n) - 1 : ℕ) : Cardinal)) ≤
      Cardinal.toENat (Algebra.trdeg ℝ (CR A)) := Cardinal.toENat.monotone' h3
  rw [Cardinal.toENat_nat] at h4
  rw [dimSet_eq_trdeg]
  calc ((2 ^ (2 * n) - 1 : ℕ) : WithBot ℕ∞) = (((2 ^ (2 * n) - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) :=
        (WithBot.coe_natCast _).symm
    _ ≤ _ := WithBot.coe_le_coe.2 h4

end Lower

/-! ### Part (a) of Eq. (10) -/

section PartA2

theorem partA (n s : ℕ) : dimU n s ≤ ((15 * s : ℕ) : WithBot ℕ∞) := by
  unfold dimU dimSet
  rw [U_eq_iUnion, vanishing_iUnion, Ideal.ringKrullDim_quotient_finite_iInf]
  refine iSup_le fun p => ?_
  exact dim_range_le (Gp p.1) (isPolyMat_Gp p.1)

end PartA2

/-! ### Two-qubit gates are unitary -/

section EmbedUnitary

variable {n : ℕ}

/-- Decoding `Fin 4 → Fin 2 × Fin 2`, inverse to `enc`. -/
def dec (c : Fin 4) : Fin 2 × Fin 2 := (⟨c.val / 2, by omega⟩, ⟨c.val % 2, by omega⟩)

lemma dec_enc (a b : Fin 2) : dec (enc a b) = (a, b) := by
  have ha := a.isLt
  have hb := b.isLt
  ext <;> simp [dec, enc] <;> omega

lemma enc_dec (c : Fin 4) : enc (dec c).1 (dec c).2 = c := by
  ext
  simp [dec, enc]
  omega

/-- `Fin 4 ≃ Fin 2 × Fin 2`. -/
def decE : Fin 4 ≃ Fin 2 × Fin 2 where
  toFun := dec
  invFun p := enc p.1 p.2
  left_inv c := enc_dec c
  right_inv p := by rw [dec_enc]

/-- Splitting a basis state into `(x_a, x_b)` (encoded) and the other qubits. -/
def splitE (a b : Fin n) (hab : a ≠ b) : Qubits n ≃ Fin 4 × ({l // l ≠ a ∧ l ≠ b} → Fin 2) where
  toFun x := (enc (x a) (x b), fun l => x l.1)
  invFun p := fun l => if h : l = a then (dec p.1).1 else if h' : l = b then (dec p.1).2
    else p.2 ⟨l, h, h'⟩
  left_inv x := by
    funext l
    by_cases h : l = a
    · subst h; simp [dec_enc]
    · by_cases h' : l = b
      · subst h'; simp [h, dec_enc]
      · simp [h, h']
  right_inv p := by
    obtain ⟨c, r⟩ := p
    refine Prod.ext ?_ ?_
    · simp [Ne.symm hab, enc_dec]
    · funext l
      simp [l.2.1, l.2.2]

lemma embed_eq_kron (a b : Fin n) (hab : a ≠ b) (u : Matrix (Fin 4) (Fin 4) ℂ) :
    embed a b u = (Matrix.kroneckerMap (· * ·) u (1 : Matrix ({l // l ≠ a ∧ l ≠ b} → Fin 2)
      ({l // l ≠ a ∧ l ≠ b} → Fin 2) ℂ)).submatrix (splitE a b hab) (splitE a b hab) := by
  ext x y
  simp only [embed, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    splitE, Equiv.coe_fn_mk, Matrix.one_apply]
  by_cases h : ∀ l, l ≠ a → l ≠ b → x l = y l
  · have e : (fun l : {l // l ≠ a ∧ l ≠ b} => x l.1) = fun l => y l.1 :=
      funext fun l => h l.1 l.2.1 l.2.2
    rw [if_pos h, if_pos e, mul_one]
  · have e : (fun l : {l // l ≠ a ∧ l ≠ b} => x l.1) ≠ fun l => y l.1 := by
      intro e
      apply h
      intro l hla hlb
      exact congrFun e ⟨l, hla, hlb⟩
    rw [if_neg h, if_neg e, mul_zero]

lemma embed_mem_unitary (a b : Fin n) (hab : a ≠ b) (u : Matrix (Fin 4) (Fin 4) ℂ)
    (hu : u ∈ Matrix.unitaryGroup (Fin 4) ℂ) : embed a b u ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [embed_eq_kron a b hab u]
  apply submatrix_unitary
  rw [Matrix.mem_unitaryGroup_iff'] at hu ⊢
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.star_eq_conjTranspose, hu, Matrix.mul_one,
    Matrix.one_kronecker_one]

end EmbedUnitary

/-! ### Algebra of the sets `U^B(k)` -/

section UBalg

variable {n : ℕ}

/-- The first `k₁` blocks of a `(k₁ + k₂)`-block configuration. -/
def cfgL {n : ℕ} (B : Architecture n) (k₁ k₂ : ℕ) (x : Config ((k₁ + k₂) * B.size)) :
    Config (k₁ * B.size) :=
  fun i => x (finProdFinEquiv (Fin.castAdd k₂ (finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2))

/-- The last `k₂` blocks of a `(k₁ + k₂)`-block configuration. -/
def cfgR {n : ℕ} (B : Architecture n) (k₁ k₂ : ℕ) (x : Config ((k₁ + k₂) * B.size)) :
    Config (k₂ * B.size) :=
  fun i => x (finProdFinEquiv (Fin.natAdd k₁ (finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2))

lemma F_add {n : ℕ} (B : Architecture n) (k₁ k₂ : ℕ) (x : Config ((k₁ + k₂) * B.size)) :
    F B (k₁ + k₂) x = F B k₁ (cfgL B k₁ k₂ x) * F B k₂ (cfgR B k₁ k₂ x) := by
  simp only [F, constructMat]
  rw [List.ofFn_add, List.prod_append]
  congr 2
  · refine congrArg List.ofFn (funext fun j => ?_)
    refine congrArg (blockMat B) (funext fun t => ?_)
    simp only [cfgL, Equiv.symm_apply_apply]
    rfl
  · refine congrArg List.ofFn (funext fun j => ?_)
    refine congrArg (blockMat B) (funext fun t => ?_)
    simp only [cfgR, Equiv.symm_apply_apply]

lemma UB_add_subset {n : ℕ} (B : Architecture n) (k₁ k₂ : ℕ) :
    UB B (k₁ + k₂) ⊆ Set.image2 (· * ·) (UB B k₁) (UB B k₂) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, ⟨cfgL B k₁ k₂ x, rfl⟩, _, ⟨cfgR B k₁ k₂ x, rfl⟩, (F_add B k₁ k₂ x).symm⟩


/-- Joining a `k₁`-block and a `k₂`-block configuration. -/
def cfgJoin (B : Architecture n) (k₁ k₂ : ℕ) (x₁ : Config (k₁ * B.size)) (x₂ : Config (k₂ * B.size)) :
    Config ((k₁ + k₂) * B.size) :=
  fun i => Fin.addCases (motive := fun _ => SU4)
    (fun j => x₁ (finProdFinEquiv (j, (finProdFinEquiv.symm i).2)))
    (fun j => x₂ (finProdFinEquiv (j, (finProdFinEquiv.symm i).2))) (finProdFinEquiv.symm i).1

lemma cfgL_join (B : Architecture n) (k₁ k₂ : ℕ) (x₁ : Config (k₁ * B.size))
    (x₂ : Config (k₂ * B.size)) : cfgL B k₁ k₂ (cfgJoin B k₁ k₂ x₁ x₂) = x₁ := by
  funext i
  simp only [cfgL, cfgJoin, Equiv.symm_apply_apply, Fin.addCases_left, Prod.mk.eta,
    Equiv.apply_symm_apply]

lemma cfgR_join (B : Architecture n) (k₁ k₂ : ℕ) (x₁ : Config (k₁ * B.size))
    (x₂ : Config (k₂ * B.size)) : cfgR B k₁ k₂ (cfgJoin B k₁ k₂ x₁ x₂) = x₂ := by
  funext i
  simp only [cfgR, cfgJoin, Equiv.symm_apply_apply, Fin.addCases_right, Prod.mk.eta,
    Equiv.apply_symm_apply]

lemma UB_mul_subset (B : Architecture n) (k₁ k₂ : ℕ) :
    Set.image2 (· * ·) (UB B k₁) (UB B k₂) ⊆ UB B (k₁ + k₂) := by
  rintro _ ⟨_, ⟨x₁, rfl⟩, _, ⟨x₂, rfl⟩, rfl⟩
  exact ⟨cfgJoin B k₁ k₂ x₁ x₂, by rw [F_add, cfgL_join, cfgR_join]⟩

lemma one_mem_UB_zero (B : Architecture n) : (1 : MatN n) ∈ UB B 0 :=
  ⟨fun _ => 1, by simp [F, constructMat]⟩

/-- Right multiplication by a fixed matrix is polynomial in the real coordinates. -/
lemma isPolyMat_rmul (g : MatN n) : IsPolyMat (n := n) (realCoord (n := n)) (fun h : MatN n => h * g) := by
  have hid : IsPolyMat (n := n) (realCoord (n := n)) (fun h : MatN n => h) :=
    ⟨fun c => MvPolynomial.X c, fun x c => by simp⟩
  have hc : IsPolyMat (n := n) (realCoord (n := n)) (fun _ : MatN n => g) :=
    ⟨fun c => MvPolynomial.C (realCoord g c), fun x c => by simp⟩
  exact isPolyMat_mul hid hc

end UBalg

/-! ### Growth of `d^B(k)` until stabilization -/

section Growth

variable {n : ℕ}

lemma embed_one (a b : Fin n) (hab : a ≠ b) : embed a b (1 : Matrix (Fin 4) (Fin 4) ℂ) = 1 := by
  rw [embed_eq_kron a b hab, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

lemma UB_mono_succ (B : Architecture n) (h1 : (1 : MatN n) ∈ UB B 1) (m : ℕ) :
    UB B m ⊆ UB B (m + 1) := by
  intro g hg
  exact UB_mul_subset B m 1 ⟨g, hg, 1, h1, mul_one g⟩

lemma UB_mono (B : Architecture n) (h1 : (1 : MatN n) ∈ UB B 1) {m m' : ℕ} (h : m ≤ m') :
    UB B m ⊆ UB B m' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (UB_mono_succ B h1 _)

lemma van_succ_le (B : Architecture n) (h1 : (1 : MatN n) ∈ UB B 1) (m : ℕ) :
    vanishing (UB B (m + 1)) ≤ vanishing (UB B m) := by
  intro p hp
  rw [mem_vanishing] at hp ⊢
  exact fun g hg => hp g (UB_mono_succ B h1 m hg)

lemma van_stab_step (B : Architecture n) (h1 : (1 : MatN n) ∈ UB B 1) (m : ℕ)
    (h : vanishing (UB B (m + 1)) = vanishing (UB B m)) :
    vanishing (UB B (m + 1 + 1)) = vanishing (UB B (m + 1)) := by
  refine le_antisymm (van_succ_le B h1 (m + 1)) ?_
  intro p hp
  rw [mem_vanishing] at hp ⊢
  intro g hg
  obtain ⟨h₁, hh₁, g₁, hg₁, rfl⟩ := UB_add_subset B (m + 1) 1 hg
  obtain ⟨P, hP⟩ := isPolyMat_rmul (n := n) g₁
  have hq : ∀ h : MatN n, MvPolynomial.eval (realCoord h) (MvPolynomial.bind₁ P p) =
      MvPolynomial.eval (realCoord (h * g₁)) p := by
    intro h
    rw [eval_bind₁', show (fun c => MvPolynomial.eval (realCoord h) (P c)) = realCoord (h * g₁) from
      funext (hP h)]
  have hq0 : MvPolynomial.bind₁ P p ∈ vanishing (UB B m) := by
    rw [mem_vanishing]
    intro h hh
    rw [hq]
    exact hp _ (UB_mul_subset B m 1 ⟨h, hh, g₁, hg₁, rfl⟩)
  rw [← h] at hq0
  have := (mem_vanishing _ _).1 hq0 h₁ hh₁
  rw [hq] at this
  exact this

lemma van_stab (B : Architecture n) (h1 : (1 : MatN n) ∈ UB B 1) (m : ℕ)
    (h : vanishing (UB B (m + 1)) = vanishing (UB B m)) (j : ℕ) :
    vanishing (UB B (m + j)) = vanishing (UB B m) := by
  have key : ∀ i, vanishing (UB B (m + i + 1)) = vanishing (UB B (m + i)) := by
    intro i
    induction i with
    | zero => simpa using h
    | succ i ihi => exact van_stab_step B h1 (m + i) ihi
  induction j with
  | zero => rfl
  | succ j ih => rw [← Nat.add_assoc, key j, ih]

lemma dim_succ_le_of_ne {A A' : Set (MatN n)} [(vanishing A).IsPrime]
    (hle : vanishing A ≤ vanishing A') (hne : vanishing A ≠ vanishing A') :
    dimSet A' + 1 ≤ dimSet A := by
  obtain ⟨p, hpA', hpA⟩ : ∃ p, p ∈ vanishing A' ∧ p ∉ vanishing A := by
    by_contra hcon
    push_neg at hcon
    exact hne (le_antisymm hle hcon)
  set r : MvPolynomial (Qubits n × Qubits n × Bool) ℝ ⧸ vanishing A :=
    Ideal.Quotient.mk _ p with hr
  have hr0 : r ∈ nonZeroDivisors _ := by
    apply mem_nonZeroDivisors_of_ne_zero
    rw [hr, Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact hpA
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hr0
  have hf : ∀ x ∈ Ideal.span {r}, Ideal.Quotient.factor hle x = 0 := by
    intro x hx
    rw [Ideal.mem_span_singleton'] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [map_mul, hr, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.2 hpA', mul_zero]
  have h2 : ringKrullDim (MvPolynomial (Qubits n × Qubits n × Bool) ℝ ⧸ vanishing A') ≤
      ringKrullDim ((MvPolynomial (Qubits n × Qubits n × Bool) ℝ ⧸ vanishing A) ⧸ Ideal.span {r}) := by
    refine ringKrullDim_le_of_surjective (Ideal.Quotient.lift (Ideal.span {r})
      (Ideal.Quotient.factor hle) hf) ?_
    intro z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.factor_surjective hle z
    exact ⟨Ideal.Quotient.mk _ w, rfl⟩
  calc dimSet A' + 1 ≤ ringKrullDim ((MvPolynomial (Qubits n × Qubits n × Bool) ℝ ⧸ vanishing A) ⧸
        Ideal.span {r}) + 1 := by
        unfold dimSet
        exact add_le_add h2 le_rfl
    _ ≤ dimSet A := h1

lemma dimSet_le_card (A : Set (MatN n)) [(vanishing A).IsPrime] :
    dimSet A ≤ ((Fintype.card (Qubits n × Qubits n × Bool) : ℕ) : WithBot ℕ∞) := by
  set S : Set (CR A) := Set.range (fun c => Ideal.Quotient.mk (vanishing A) (MvPolynomial.X c))
  have hadj : ∀ y : CR A, y ∈ Algebra.adjoin ℝ S := by
    intro y
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [show Ideal.Quotient.mk (vanishing A) (MvPolynomial.C a) = algebraMap ℝ (CR A) a from rfl]
      exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X p c hp => rw [map_mul]; exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨c, rfl⟩)
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℝ S) (CR A) :=
    ⟨fun y => isAlgebraic_algebraMap (⟨y, hadj y⟩ : Algebra.adjoin ℝ S)⟩
  have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℝ S
  have h2 : Cardinal.mk S ≤ ((Fintype.card (Qubits n × Qubits n × Bool) : ℕ) : Cardinal) := by
    refine Cardinal.mk_range_le.trans ?_
    rw [Cardinal.mk_fintype]
  have h3 : Cardinal.toENat (Algebra.trdeg ℝ (CR A)) ≤
      Cardinal.toENat (((Fintype.card (Qubits n × Qubits n × Bool) : ℕ)) : Cardinal) :=
    Cardinal.toENat.monotone' (h1.trans h2)
  rw [Cardinal.toENat_nat] at h3
  rw [dimSet_eq_trdeg]
  calc ((Cardinal.toENat (Algebra.trdeg ℝ (CR A)) : ℕ∞) : WithBot ℕ∞)
      ≤ (((Fintype.card (Qubits n × Qubits n × Bool) : ℕ) : ℕ∞) : WithBot ℕ∞) :=
        WithBot.coe_le_coe.2 h3
    _ = ((Fintype.card (Qubits n × Qubits n × Bool) : ℕ) : WithBot ℕ∞) := WithBot.coe_natCast _

lemma dimSet_nonneg (A : Set (MatN n)) [(vanishing A).IsPrime] : (0 : WithBot ℕ∞) ≤ dimSet A := by
  unfold dimSet
  exact ringKrullDim_nonneg_of_nontrivial

end Growth

/-! ### Density of the stabilized closure (Bacon's universality lemma) -/

section Bacon

variable {n : ℕ}

/-- All subsystems are qubits. -/
abbrev d₂ (n : ℕ) : Fin n → ℕ := fun _ => 2

lemma embedPair_eq (a b : Fin n) (V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (BaconThesis.Universality.embedPair (d₂ n) a b V : MatN n) = embed a b (V.submatrix decE decE) := by
  ext x y
  simp only [BaconThesis.Universality.embedPair, embed, Matrix.of_apply, Matrix.submatrix_apply]
  show _ = if _ then V (dec (enc (x a) (x b))) (dec (enc (y a) (y b))) else 0
  rw [dec_enc, dec_enc]

lemma realCoord_continuous : Continuous (fun M : MatN n => realCoord M) := by
  apply continuous_pi
  intro c
  by_cases h : c.2.2
  · simp only [realCoord, h, if_true]
    exact Complex.continuous_im.comp (continuous_id.matrix_elem c.1 c.2.1)
  · simp only [realCoord, h, Bool.false_eq_true, if_false]
    exact Complex.continuous_re.comp (continuous_id.matrix_elem c.1 c.2.1)

theorem dense_of_stab (hn : 2 ≤ n) (B : Architecture n) (hB : TwoQubitGates n ⊆ UB B 1)
    (I : Ideal (MvPolynomial (Qubits n × Qubits n × Bool) ℝ))
    (hI : ∀ m, ∀ p ∈ I, ∀ g ∈ UB B m, MvPolynomial.eval (realCoord g) p = 0) :
    ∀ p ∈ I, ∀ g ∈ SUset n, MvPolynomial.eval (realCoord g) p = 0 := by
  let G : Set (Matrix.unitaryGroup ((i : Fin n) → Fin (d₂ n i)) ℂ) :=
    {g | (g.1 : MatN n) ∈ TwoQubitGates n}
  have hconn : (BaconThesis.Universality.compGraph (d₂ n) G).Connected := by
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    rw [SimpleGraph.connected_iff]
    refine ⟨fun u v => ?_, inferInstance⟩
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl _
    · apply SimpleGraph.Adj.reachable
      rw [BaconThesis.Universality.compGraph, SimpleGraph.fromRel_adj]
      refine ⟨huv, Or.inl ⟨huv, fun V hV => ?_⟩⟩
      have hV' : V ∈ Matrix.specialUnitaryGroup (Fin 2 × Fin 2) ℂ := hV
      rw [Matrix.mem_specialUnitaryGroup_iff] at hV'
      have hu4 : V.submatrix decE decE ∈ Matrix.specialUnitaryGroup (Fin 4) ℂ := by
        rw [Matrix.mem_specialUnitaryGroup_iff]
        exact ⟨submatrix_unitary V hV'.1 decE, by rw [Matrix.det_submatrix_equiv_self]; exact hV'.2⟩
      have hU : embed u v (V.submatrix decE decE) ∈ Matrix.unitaryGroup (Qubits n) ℂ :=
        embed_mem_unitary u v huv _ (Matrix.mem_specialUnitaryGroup_iff.1 hu4).1
      let gU : Matrix.unitaryGroup ((i : Fin n) → Fin (d₂ n i)) ℂ := ⟨embed u v (V.submatrix decE decE), hU⟩
      have hgU : gU ∈ G := ⟨u, v, ⟨V.submatrix decE decE, hu4⟩, huv, rfl⟩
      have hval : BaconThesis.Universality.embedPair (d₂ n) u v V = gU.1 := embedPair_eq u v V
      rw [hval]
      exact subset_closure ⟨gU, Submonoid.subset_closure hgU, rfl⟩
  have hBac := BaconThesis.Universality.lemma_4_3_2 hn (d₂ n) (fun _ => le_rfl) G hconn
  let Z : Set (MatN n) := {M | ∀ p ∈ I, MvPolynomial.eval (realCoord M) p = 0}
  have hZ : IsClosed Z := by
    have e : Z = ⋂ p ∈ I, {M : MatN n | MvPolynomial.eval (realCoord M) p = 0} := by
      ext M; simp [Z]
    rw [e]
    refine isClosed_biInter fun p _ => isClosed_eq ?_ continuous_const
    exact (MvPolynomial.continuous_eval p).comp realCoord_continuous
  let S' : Submonoid (Matrix.unitaryGroup ((i : Fin n) → Fin (d₂ n i)) ℂ) :=
    { carrier := {g | ∃ m, (g.1 : MatN n) ∈ UB B m}
      one_mem' := ⟨0, one_mem_UB_zero B⟩
      mul_mem' := by
        rintro a b ⟨m₁, h₁⟩ ⟨m₂, h₂⟩
        exact ⟨m₁ + m₂, UB_mul_subset B m₁ m₂ ⟨_, h₁, _, h₂, rfl⟩⟩ }
  have hcl : Submonoid.closure G ≤ S' := Submonoid.closure_le.2 (fun g hg => ⟨1, hB hg⟩)
  have hsub : Subtype.val '' (Submonoid.closure G :
      Set (Matrix.unitaryGroup ((i : Fin n) → Fin (d₂ n i)) ℂ)) ⊆ Z := by
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨m, hm⟩ := hcl hg
    exact fun p hp => hI m p hp _ hm
  intro p hp g hg
  have hg' : g ∈ BaconThesis.Universality.denseGen G := hBac hg
  exact (closure_minimal hsub hZ) hg' p hp

end Bacon

/-! ### `d^B(k) ≥ min(k, 4^n - 1)` -/

section Lower2

variable {n : ℕ}

theorem dimB_ge_min (hn : 2 ≤ n) (B : Architecture n) (hB : TwoQubitGates n ⊆ UB B 1) (k : ℕ) :
    ((min k (2 ^ (2 * n) - 1) : ℕ) : WithBot ℕ∞) ≤ dimB B k := by
  have h1 : (1 : MatN n) ∈ UB B 1 := by
    have hab : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h; simp [Fin.ext_iff] at h
    refine hB ⟨⟨0, by omega⟩, ⟨1, by omega⟩, 1, hab, ?_⟩
    rw [show ((1 : SU4) : Matrix (Fin 4) (Fin 4) ℂ) = 1 from rfl, embed_one _ _ hab]
  have hprime : ∀ m, (vanishing (UB B m)).IsPrime := fun m =>
    vanishing_range_isPrime' (F B m) (isPolyMat_F B m)
  have hex : ∃ K, vanishing (UB B (K + 1)) = vanishing (UB B K) := by
    by_contra hcon
    push_neg at hcon
    have hgrow : ∀ m : ℕ, ((m : ℕ) : WithBot ℕ∞) ≤ dimB B m := by
      intro m
      induction m with
      | zero =>
        haveI := hprime 0
        rw [Nat.cast_zero]
        exact dimSet_nonneg (UB B 0)
      | succ m ih =>
        haveI := hprime (m + 1)
        have hs := dim_succ_le_of_ne (A := UB B (m + 1)) (A' := UB B m) (van_succ_le B h1 m) (hcon m)
        calc ((m + 1 : ℕ) : WithBot ℕ∞) = (m : WithBot ℕ∞) + 1 := by push_cast; rfl
          _ ≤ dimB B m + 1 := add_le_add ih le_rfl
          _ ≤ dimB B (m + 1) := hs
    set Nb := Fintype.card (Qubits n × Qubits n × Bool)
    haveI := hprime (Nb + 1)
    have hb := dimSet_le_card (UB B (Nb + 1))
    have h2 : ((Nb + 1 : ℕ) : WithBot ℕ∞) ≤ (Nb : WithBot ℕ∞) := (hgrow (Nb + 1)).trans hb
    have h3 : Nb + 1 ≤ Nb := by exact_mod_cast h2
    omega
  classical
  set K := Nat.find hex with hK
  have hKspec : vanishing (UB B (K + 1)) = vanishing (UB B K) := Nat.find_spec hex
  have hKmin : ∀ m < K, vanishing (UB B (m + 1)) ≠ vanishing (UB B m) :=
    fun m hm => Nat.find_min hex hm
  have hgrowK : ∀ m : ℕ, m ≤ K → ((m : ℕ) : WithBot ℕ∞) ≤ dimB B m := by
    intro m
    induction m with
    | zero =>
      intro _
      haveI := hprime 0
      rw [Nat.cast_zero]
      exact dimSet_nonneg (UB B 0)
    | succ m ih =>
      intro hm
      haveI := hprime (m + 1)
      have hs := dim_succ_le_of_ne (A := UB B (m + 1)) (A' := UB B m) (van_succ_le B h1 m)
        (hKmin m (by omega))
      calc ((m + 1 : ℕ) : WithBot ℕ∞) = (m : WithBot ℕ∞) + 1 := by push_cast; rfl
        _ ≤ dimB B m + 1 := add_le_add (ih (by omega)) le_rfl
        _ ≤ dimB B (m + 1) := hs
  have hstab : ∀ m, K ≤ m → vanishing (UB B m) = vanishing (UB B K) := by
    intro m hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact van_stab B h1 K hKspec j
  have hI : ∀ m, ∀ p ∈ vanishing (UB B K), ∀ g ∈ UB B m, MvPolynomial.eval (realCoord g) p = 0 := by
    intro m p hp g hg
    rcases le_total m K with hmK | hKm
    · exact (mem_vanishing _ _).1 hp g (UB_mono B h1 hmK hg)
    · rw [← hstab m hKm] at hp
      exact (mem_vanishing _ _).1 hp g hg
  have hdense := dense_of_stab hn B hB (vanishing (UB B K)) hI
  haveI := hprime K
  have hK1 : ((2 ^ (2 * n) - 1 : ℕ) : WithBot ℕ∞) ≤ dimB B K :=
    dim_ge_of_dense (UB B K) ⟨_, ⟨fun _ => 1, rfl⟩⟩ hdense
  rcases le_total k K with hkK | hKk
  · calc ((min k (2 ^ (2 * n) - 1) : ℕ) : WithBot ℕ∞) ≤ (k : WithBot ℕ∞) := by
          exact_mod_cast min_le_left _ _
      _ ≤ dimB B k := hgrowK k hkK
  · have hd : dimB B k = dimB B K := by
      unfold dimB dimSet
      rw [hstab k hKk]
    calc ((min k (2 ^ (2 * n) - 1) : ℕ) : WithBot ℕ∞) ≤ ((2 ^ (2 * n) - 1 : ℕ) : WithBot ℕ∞) := by
          exact_mod_cast min_le_right _ _
      _ ≤ dimB B K := hK1
      _ = dimB B k := hd.symm

end Lower2

end E2

namespace E2

lemma dimB_eq_nat {n : ℕ} (B : Architecture n) (k : ℕ) : ∃ d : ℕ, dimB B k = (d : WithBot ℕ∞) := by
  haveI : (vanishing (UB B k)).IsPrime := vanishing_range_isPrime' (F B k) (isPolyMat_F B k)
  have hb := dimSet_le_card (UB B k)
  have he := dimSet_eq_trdeg (UB B k)
  set t := Cardinal.toENat (Algebra.trdeg ℝ (CR (UB B k)))
  have ht : t ≠ ⊤ := by
    intro h
    rw [he, h, ← WithBot.coe_natCast, WithBot.coe_le_coe] at hb
    exact absurd hb (not_le.2 (ENat.coe_lt_top _))
  refine ⟨t.toNat, ?_⟩
  show dimSet (UB B k) = _
  rw [he, ← ENat.natCast_toNat ht]
  exact WithBot.coe_natCast _

lemma dimB_pow_chain {n : ℕ} (B : Architecture n) (L t : ℕ) :
    dimB B (2 ^ (L + t)) ≤ 2 ^ t • dimB B (2 ^ L) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : dimB B (2 ^ (L + t + 1)) ≤ 2 • dimB B (2 ^ (L + t)) := by
      have := QCircuitGrowth.eq_7 B (2 ^ (L + t)) (2 ^ (L + t))
      rw [← two_mul, ← pow_succ'] at this
      rw [two_nsmul]
      exact this
    calc dimB B (2 ^ (L + (t + 1))) = dimB B (2 ^ (L + t + 1)) := by rw [Nat.add_assoc]
      _ ≤ 2 • dimB B (2 ^ (L + t)) := h1
      _ ≤ 2 • (2 ^ t • dimB B (2 ^ L)) := nsmul_le_nsmul_right ih 2
      _ = 2 ^ (t + 1) • dimB B (2 ^ L) := by rw [← mul_nsmul, pow_succ, mul_comm]

/-! ### `U^B(k) ⊆ SU(2^n)`, a universal architecture, and stabilization data -/

section Eq8a

variable {n : ℕ}

lemma embed_mem_SU (a b : Fin n) (hab : a ≠ b) (u : Matrix (Fin 4) (Fin 4) ℂ)
    (hu : u ∈ Matrix.specialUnitaryGroup (Fin 4) ℂ) : embed a b u ∈ SUset n := by
  rw [Matrix.mem_specialUnitaryGroup_iff] at hu
  show _ ∈ Matrix.specialUnitaryGroup (Qubits n) ℂ
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨embed_mem_unitary a b hab u hu.1, ?_⟩
  rw [embed_eq_kron a b hab u, Matrix.det_submatrix_equiv_self, Matrix.det_kronecker, hu.2,
    Matrix.det_one]
  simp

lemma F_mem_SU (B : Architecture n) (k : ℕ) (x : Config (k * B.size)) : F B k x ∈ SUset n := by
  show _ ∈ (Matrix.specialUnitaryGroup (Qubits n) ℂ : Set (MatN n))
  unfold F constructMat
  refine Submonoid.list_prod_mem _ fun g hg => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hg
  unfold blockMat
  refine Submonoid.list_prod_mem _ fun g' hg' => ?_
  obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hg'
  exact embed_mem_SU _ _ (B.distinct _ (List.get_mem _ _)) _ (x _).2

lemma UB_sub_SU (B : Architecture n) (k : ℕ) : UB B k ⊆ SUset n := by
  rintro _ ⟨x, rfl⟩
  exact F_mem_SU B k x

/-- All ordered pairs of distinct qubits. -/
def allPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n ×ˢ List.finRange n).filter (fun p => decide (p.1 ≠ p.2))

/-- The architecture with one slot for every ordered pair of distinct qubits. -/
def Ball (n : ℕ) : Architecture n :=
  ⟨allPairs n, by
    intro p hp
    simp only [allPairs, List.mem_filter, decide_eq_true_eq] at hp
    exact hp.2⟩

lemma prod_ofFn_single {M : Type} [Monoid M] : ∀ {L : ℕ} (f : Fin L → M) (t : Fin L),
    (∀ s, s ≠ t → f s = 1) → (List.ofFn f).prod = f t
  | 0, _, t, _ => t.elim0
  | L + 1, f, t, h => by
    rw [List.ofFn_succ, List.prod_cons]
    by_cases ht : t = 0
    · subst ht
      rw [List.prod_eq_one, mul_one]
      intro x hx
      obtain ⟨s, rfl⟩ := List.mem_ofFn.1 hx
      exact h _ (Fin.succ_ne_zero s)
    · obtain ⟨t', rfl⟩ := Fin.exists_succ_eq.2 ht
      rw [h 0 (Ne.symm ht), one_mul]
      exact prod_ofFn_single (fun s => f s.succ) t' (fun s hs => h _ (fun e => hs (Fin.succ_injective _ e)))

lemma twoQubit_sub_Ball (n : ℕ) : TwoQubitGates n ⊆ UB (Ball n) 1 := by
  classical
  rintro _ ⟨i, j, u, hij, rfl⟩
  have hmem : (i, j) ∈ (Ball n).slots := by
    simp only [Ball, allPairs, List.mem_filter, List.mem_product, List.mem_finRange, true_and,
      decide_eq_true_eq]
    exact hij
  obtain ⟨t, ht⟩ := List.get_of_mem hmem
  let x : Config (1 * (Ball n).size) := fun i' => if i' = finProdFinEquiv ((0 : Fin 1), t) then u else 1
  refine ⟨x, ?_⟩
  simp only [F, constructMat]
  rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  unfold blockMat
  rw [prod_ofFn_single (L := (Ball n).size) _ t]
  · simp only [x]
    rw [ht]
    split_ifs with h
    · rfl
    · exact absurd rfl h
  · intro s hs
    have hne : finProdFinEquiv ((0 : Fin 1), s) ≠ finProdFinEquiv ((0 : Fin 1), t) := by
      intro e
      exact hs (congrArg Prod.snd (finProdFinEquiv.injective e))
    simp only [x, if_neg hne]
    exact embed_one _ _ ((Ball n).distinct _ (List.get_mem _ _))

lemma card_coords (n : ℕ) : Fintype.card (Qubits n × Qubits n × Bool) = 2 ^ (2 * n + 1) := by
  rw [Fintype.card_prod, Fintype.card_prod, card_qubits, Fintype.card_bool, pow_succ, two_mul,
    pow_add]
  ring

theorem stab_exists (hn : 2 ≤ n) (B : Architecture n) (hB : TwoQubitGates n ⊆ UB B 1) :
    ∃ K, K ≤ Fintype.card (Qubits n × Qubits n × Bool) ∧
      (∀ m, K ≤ m → vanishing (UB B m) = vanishing (UB B K)) ∧
      (∀ p ∈ vanishing (UB B K), ∀ g ∈ SUset n, MvPolynomial.eval (realCoord g) p = 0) := by
  have h1 : (1 : MatN n) ∈ UB B 1 := by
    have hab : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h; simp [Fin.ext_iff] at h
    refine hB ⟨⟨0, by omega⟩, ⟨1, by omega⟩, 1, hab, ?_⟩
    rw [show ((1 : SU4) : Matrix (Fin 4) (Fin 4) ℂ) = 1 from rfl, embed_one _ _ hab]
  have hprime : ∀ m, (vanishing (UB B m)).IsPrime := fun m =>
    vanishing_range_isPrime' (F B m) (isPolyMat_F B m)
  have hex : ∃ K, vanishing (UB B (K + 1)) = vanishing (UB B K) := by
    by_contra hcon
    push_neg at hcon
    have hgrow : ∀ m : ℕ, ((m : ℕ) : WithBot ℕ∞) ≤ dimB B m := by
      intro m
      induction m with
      | zero =>
        haveI := hprime 0
        rw [Nat.cast_zero]
        exact dimSet_nonneg (UB B 0)
      | succ m ih =>
        haveI := hprime (m + 1)
        have hs := dim_succ_le_of_ne (A := UB B (m + 1)) (A' := UB B m) (van_succ_le B h1 m) (hcon m)
        calc ((m + 1 : ℕ) : WithBot ℕ∞) = (m : WithBot ℕ∞) + 1 := by push_cast; rfl
          _ ≤ dimB B m + 1 := add_le_add ih le_rfl
          _ ≤ dimB B (m + 1) := hs
    set Nb := Fintype.card (Qubits n × Qubits n × Bool)
    haveI := hprime (Nb + 1)
    have hb := dimSet_le_card (UB B (Nb + 1))
    have h2 : ((Nb + 1 : ℕ) : WithBot ℕ∞) ≤ (Nb : WithBot ℕ∞) := (hgrow (Nb + 1)).trans hb
    have h3 : Nb + 1 ≤ Nb := by exact_mod_cast h2
    omega
  classical
  set K := Nat.find hex with hK
  have hKspec : vanishing (UB B (K + 1)) = vanishing (UB B K) := Nat.find_spec hex
  have hKmin : ∀ m < K, vanishing (UB B (m + 1)) ≠ vanishing (UB B m) :=
    fun m hm => Nat.find_min hex hm
  have hgrowK : ∀ m : ℕ, m ≤ K → ((m : ℕ) : WithBot ℕ∞) ≤ dimB B m := by
    intro m
    induction m with
    | zero =>
      intro _
      haveI := hprime 0
      rw [Nat.cast_zero]
      exact dimSet_nonneg (UB B 0)
    | succ m ih =>
      intro hm
      haveI := hprime (m + 1)
      have hs := dim_succ_le_of_ne (A := UB B (m + 1)) (A' := UB B m) (van_succ_le B h1 m)
        (hKmin m (by omega))
      calc ((m + 1 : ℕ) : WithBot ℕ∞) = (m : WithBot ℕ∞) + 1 := by push_cast; rfl
        _ ≤ dimB B m + 1 := add_le_add (ih (by omega)) le_rfl
        _ ≤ dimB B (m + 1) := hs
  have hstab : ∀ m, K ≤ m → vanishing (UB B m) = vanishing (UB B K) := by
    intro m hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact van_stab B h1 K hKspec j
  have hI : ∀ m, ∀ p ∈ vanishing (UB B K), ∀ g ∈ UB B m, MvPolynomial.eval (realCoord g) p = 0 := by
    intro m p hp g hg
    rcases le_total m K with hmK | hKm
    · exact (mem_vanishing _ _).1 hp g (UB_mono B h1 hmK hg)
    · rw [← hstab m hKm] at hp
      exact (mem_vanishing _ _).1 hp g hg
  have hdense := dense_of_stab hn B hB (vanishing (UB B K)) hI
  refine ⟨K, ?_, hstab, hdense⟩
  haveI := hprime K
  have hb := (hgrowK K le_rfl).trans (dimSet_le_card (UB B K))
  exact_mod_cast hb

theorem van_SU_eq (hn : 2 ≤ n) : ∃ K, vanishing (SUset n) = vanishing (UB (Ball n) K) := by
  obtain ⟨K, -, -, hdense⟩ := stab_exists hn (Ball n) (twoQubit_sub_Ball n)
  refine ⟨K, le_antisymm ?_ ?_⟩
  · intro p hp
    rw [mem_vanishing] at hp ⊢
    exact fun g hg => hp g (UB_sub_SU _ K hg)
  · intro p hp
    rw [mem_vanishing]
    exact fun g hg => hdense p hp g hg

theorem part1 (hn : 2 ≤ n) (B : Architecture n) (hB : TwoQubitGates n ⊆ UB B 1) :
    dimSet (SUset n) ≤ dimB B (2 ^ (2 * n + 1)) := by
  obtain ⟨K, hKle, -, hdense⟩ := stab_exists hn B hB
  have hle : vanishing (UB B K) ≤ vanishing (SUset n) := by
    intro p hp
    rw [mem_vanishing]
    exact fun g hg => hdense p hp g hg
  have h1 : dimSet (SUset n) ≤ dimB B K := dimSet_le_of_vanishing_le hle
  rw [card_coords] at hKle
  exact h1.trans (QCircuitGrowth.sec3_dimB_monotone B hKle)

end Eq8a

/-! ### Upper bound `dim SU(2^n) ≤ 4^n - 1` (complexification) -/

section UpperSU

variable {n : ℕ}

/-- Evaluation of complex polynomial functions at a point of `SU(2^n)`. -/
noncomputable def evU (V : MatN n) (hV : V ∈ SUset n) : TA (realCoord '' SUset n) →+* ℂ :=
  Ideal.Quotient.lift (vanC (realCoord '' SUset n)) (MvPolynomial.eval (castC (realCoord V)))
    (fun P hP => (mem_vanC _ P).1 hP _ ⟨V, hV, rfl⟩)

lemma evU_mk (V : MatN n) (hV : V ∈ SUset n) (P : MvPolynomial (Qubits n × Qubits n × Bool) ℂ) :
    evU V hV (Ideal.Quotient.mk _ P) = MvPolynomial.eval (castC (realCoord V)) P := rfl

lemma TU_ext {y y' : TA (realCoord '' SUset n)} (h : ∀ V (hV : V ∈ SUset n), evU V hV y = evU V hV y') :
    y = y' := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective y'
  rw [Ideal.Quotient.eq, mem_vanC]
  rintro _ ⟨V, hV, rfl⟩
  have := h V hV
  rw [evU_mk, evU_mk] at this
  rw [map_sub, this, sub_self]

/-- The complex entry function. -/
noncomputable def zU (a b : Qubits n) : TA (realCoord '' SUset n) := Ideal.Quotient.mk _ (entC a b)

/-- The conjugate entry function. -/
noncomputable def wU (a b : Qubits n) : TA (realCoord '' SUset n) :=
  Ideal.Quotient.mk _ (MvPolynomial.X (a, b, false) - MvPolynomial.C Complex.I * MvPolynomial.X (a, b, true))

lemma evU_zU (V : MatN n) (hV : V ∈ SUset n) (a b : Qubits n) : evU V hV (zU a b) = V a b := by
  rw [zU, evU_mk, eval_entC]

lemma evU_wU (V : MatN n) (hV : V ∈ SUset n) (a b : Qubits n) : evU V hV (wU a b) = star (V a b) := by
  rw [wU, evU_mk]
  simp only [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, castC, realCoord]
  simp only [Bool.false_eq_true, if_false, if_true]
  apply Complex.ext <;> simp

lemma evU_algebraMap (V : MatN n) (hV : V ∈ SUset n) (c : ℂ) :
    evU V hV (algebraMap ℂ (TA (realCoord '' SUset n)) c) = c := by
  show evU V hV (Ideal.Quotient.mk _ (MvPolynomial.C c)) = c
  rw [evU_mk, MvPolynomial.eval_C]

/-- The matrix of entry functions. -/
noncomputable def ZU (n : ℕ) : Matrix (Qubits n) (Qubits n) (TA (realCoord '' SUset n)) := Matrix.of zU

lemma mapMatrix_ZU (V : MatN n) (hV : V ∈ SUset n) : (evU V hV).mapMatrix (ZU n) = V := by
  ext a b
  simp [ZU, evU_zU]

lemma su_star_eq_adjugate (V : MatN n) (hV : V ∈ SUset n) : star V = Matrix.adjugate V := by
  have hV' : V ∈ Matrix.specialUnitaryGroup (Qubits n) ℂ := hV
  rw [Matrix.mem_specialUnitaryGroup_iff] at hV'
  have h1 : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.1 hV'.1
  have h2 : Matrix.adjugate V * V = 1 := by rw [Matrix.adjugate_mul, hV'.2, one_smul]
  exact (Matrix.inv_eq_left_inv h1).symm.trans (Matrix.inv_eq_left_inv h2)

lemma wU_eq_adjugate (a b : Qubits n) : wU b a = Matrix.adjugate (ZU n) a b := by
  apply TU_ext
  intro V hV
  rw [evU_wU]
  have e : evU V hV (Matrix.adjugate (ZU n) a b) = ((evU V hV).mapMatrix (Matrix.adjugate (ZU n))) a b := rfl
  rw [e, RingHom.map_adjugate, mapMatrix_ZU, ← su_star_eq_adjugate V hV]
  rfl

lemma det_ZU : (ZU n).det = 1 := by
  apply TU_ext
  intro V hV
  rw [RingHom.map_det, mapMatrix_ZU, map_one]
  have hV' : V ∈ Matrix.specialUnitaryGroup (Qubits n) ℂ := hV
  exact (Matrix.mem_specialUnitaryGroup_iff.1 hV').2

/-- The `4^n - 1` free entries. -/
noncomputable def SU_S (n : ℕ) : Set (TA (realCoord '' SUset n)) :=
  Set.range (fun j : Jn n => zU j.1.1 j.1.2)

lemma zU_mem (a b : Qubits n) (h : (a, b) ≠ (q0 n, q0 n)) : zU a b ∈ Algebra.adjoin ℂ (SU_S n) :=
  Algebra.subset_adjoin ⟨⟨(a, b), h⟩, rfl⟩

lemma det_mem_of_mem' {ι : Type} [Fintype ι] [DecidableEq ι] (K : Subalgebra ℂ (TA (realCoord '' SUset n)))
    (N : Matrix ι ι (TA (realCoord '' SUset n))) (hN : ∀ i j, N i j ∈ K) : N.det ∈ K := by
  let N' : Matrix ι ι K := Matrix.of fun i j => ⟨N i j, hN i j⟩
  have e : N = (K.val : K →+* TA (realCoord '' SUset n)).mapMatrix N' := by ext i j; rfl
  rw [e, ← RingHom.map_det]
  exact (N'.det).2

/-- `Z` with the `(q0, q0)` entry replaced by `0`. -/
noncomputable def Z0 (n : ℕ) : Matrix (Qubits n) (Qubits n) (TA (realCoord '' SUset n)) :=
  Matrix.of fun a b => if (a, b) = (q0 n, q0 n) then 0 else zU a b

lemma ZU_eq_update : ZU n = Matrix.updateRow (Z0 n) (q0 n)
    ((Z0 n) (q0 n) + zU (q0 n) (q0 n) • Pi.single (q0 n) 1) := by
  ext a b
  by_cases ha : a = q0 n
  · subst ha
    rw [Matrix.updateRow_self]
    by_cases hb : b = q0 n
    · subst hb; simp [Z0, ZU]
    · simp [Z0, ZU, hb, Pi.single_apply]
  · rw [Matrix.updateRow_ne ha]
    simp [Z0, ZU, ha]

lemma zU00_isAlgebraic : IsAlgebraic (Algebra.adjoin ℂ (SU_S n)) (zU (q0 n) (q0 n)) := by
  set K := Algebra.adjoin ℂ (SU_S n) with hK
  have hdet : (ZU n).det = (Z0 n).det + zU (q0 n) (q0 n) *
      (Matrix.updateRow (Z0 n) (q0 n) (Pi.single (q0 n) 1)).det := by
    rw [ZU_eq_update, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  have hZ0 : ∀ a b, Z0 n a b ∈ K := by
    intro a b
    simp only [Z0, Matrix.of_apply]
    split_ifs with h
    · exact Subalgebra.zero_mem _
    · exact zU_mem a b h
  have hM : (Z0 n).det ∈ K := det_mem_of_mem' K _ hZ0
  have hC : (Matrix.updateRow (Z0 n) (q0 n) (Pi.single (q0 n) 1)).det ∈ K := by
    refine det_mem_of_mem' K _ fun a b => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · simp only [Pi.single_apply]
      split_ifs
      · exact Subalgebra.one_mem _
      · exact Subalgebra.zero_mem _
    · exact hZ0 a b
  have hC0 : (Matrix.updateRow (Z0 n) (q0 n) (Pi.single (q0 n) 1)).det ≠ 0 := by
    intro h0
    have h1 := congrArg (evU 1 (by show (1 : MatN n) ∈ Matrix.specialUnitaryGroup (Qubits n) ℂ; exact one_mem _)) h0
    rw [map_zero, RingHom.map_det] at h1
    have h2 : (evU 1 (by show (1 : MatN n) ∈ Matrix.specialUnitaryGroup (Qubits n) ℂ; exact one_mem _)).mapMatrix
        (Matrix.updateRow (Z0 n) (q0 n) (Pi.single (q0 n) 1)) = 1 := by
      ext a b
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateRow_apply]
      by_cases ha : a = q0 n
      · rw [if_pos ha, Matrix.one_apply]
        subst ha
        simp only [Pi.single_apply]
        by_cases hb : b = q0 n
        · simp [hb]
        · simp [hb, Ne.symm hb]
      · rw [if_neg ha, Matrix.one_apply]
        simp only [Z0, Matrix.of_apply, Prod.mk.injEq, ha, false_and, if_false, evU_zU,
          Matrix.one_apply]
    rw [h2, Matrix.det_one] at h1
    exact one_ne_zero h1
  refine ⟨Polynomial.X * Polynomial.C ⟨_, hC⟩ + Polynomial.C (⟨_, hM⟩ - 1), ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun f => Polynomial.coeff f 1) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_zero,
      Polynomial.coeff_C, Polynomial.coeff_zero] at h1
    simp at h1
    exact hC0 (congrArg Subtype.val h1)
  · simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, map_sub, map_one]
    simp only [Subalgebra.algebraMap_eq, Subalgebra.coe_val, Algebra.algebraMap_self,
      RingHom.id_apply]
    show zU (q0 n) (q0 n) * (Matrix.updateRow (Z0 n) (q0 n) (Pi.single (q0 n) 1)).det +
      ((Z0 n).det - 1) = 0
    have := hdet
    rw [det_ZU] at this
    rw [show zU (q0 n) (q0 n) * (Matrix.updateRow (Z0 n) (q0 n) (Pi.single (q0 n) 1)).det +
      ((Z0 n).det - 1) = ((Z0 n).det + zU (q0 n) (q0 n) *
      (Matrix.updateRow (Z0 n) (q0 n) (Pi.single (q0 n) 1)).det) - 1 by ring, ← this, sub_self]

lemma mk_X_reU (a b : Qubits n) :
    (Ideal.Quotient.mk (vanC (realCoord '' SUset n)) (MvPolynomial.X (a, b, false)) :
      TA (realCoord '' SUset n)) = algebraMap ℂ (TA (realCoord '' SUset n)) (1 / 2) * (zU a b + wU a b) := by
  apply TU_ext
  intro V hV
  rw [map_mul, map_add, evU_algebraMap, evU_zU, evU_wU, evU_mk, MvPolynomial.eval_X]
  simp only [castC, realCoord, Bool.false_eq_true, if_false]
  apply Complex.ext <;> simp <;> ring

lemma mk_X_imU (a b : Qubits n) :
    (Ideal.Quotient.mk (vanC (realCoord '' SUset n)) (MvPolynomial.X (a, b, true)) :
      TA (realCoord '' SUset n)) =
      algebraMap ℂ (TA (realCoord '' SUset n)) (-(Complex.I / 2)) * (zU a b - wU a b) := by
  apply TU_ext
  intro V hV
  rw [map_mul, map_sub, evU_algebraMap, evU_zU, evU_wU, evU_mk, MvPolynomial.eval_X]
  simp only [castC, realCoord, if_true]
  apply Complex.ext <;> simp <;> ring

lemma isAlgebraic_TU [(vanC (realCoord '' SUset n)).IsPrime] :
    Algebra.IsAlgebraic (Algebra.adjoin ℂ (SU_S n)) (TA (realCoord '' SUset n)) := by
  set K := Algebra.adjoin ℂ (SU_S n) with hK
  have hz : ∀ (a b : Qubits n), IsAlgebraic K (zU a b) := by
    intro a b
    by_cases h : (a, b) = (q0 n, q0 n)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact zU00_isAlgebraic
    · exact isAlgebraic_algebraMap (⟨zU a b, zU_mem a b h⟩ : K)
  have hw : ∀ (a b : Qubits n), IsAlgebraic K (wU a b) := by
    intro a b
    rw [wU_eq_adjugate]
    let C := Subalgebra.algebraicClosure K (TA (realCoord '' SUset n))
    let Z' : Matrix (Qubits n) (Qubits n) C := Matrix.of fun i j => ⟨zU i j, hz i j⟩
    have e : ZU n = (C.val : C →+* TA (realCoord '' SUset n)).mapMatrix Z' := by ext i j; rfl
    have h2 := congrFun (congrFun (RingHom.map_adjugate (C.val : C →+* TA (realCoord '' SUset n)) Z') b) a
    rw [e, ← h2]
    exact (Matrix.adjugate Z' b a).2
  have hc : ∀ c : ℂ, IsAlgebraic K (algebraMap ℂ (TA (realCoord '' SUset n)) c) := by
    intro c
    rw [IsScalarTower.algebraMap_apply ℂ K (TA (realCoord '' SUset n)) c]
    exact isAlgebraic_algebraMap _
  refine ⟨fun y => ?_⟩
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction P using MvPolynomial.induction_on with
  | C a => exact hc a
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p v hp =>
    rw [map_mul]
    refine hp.mul ?_
    obtain ⟨a, b, r⟩ := v
    cases r
    · rw [mk_X_reU]
      exact (hc _).mul ((hz a b).add (hw a b))
    · rw [mk_X_imU]
      exact (hc _).mul ((hz a b).sub (hw a b))

theorem dim_SU_eq (hP : (vanishing (SUset n)).IsPrime) :
    dimSet (SUset n) = ((2 ^ (2 * n) - 1 : ℕ) : WithBot ℕ∞) := by
  have hA' : (MvPolynomial.vanishingIdeal ℝ (realCoord '' SUset n)).IsPrime := hP
  have hone : (1 : MatN n) ∈ SUset n := by
    show (1 : MatN n) ∈ Matrix.specialUnitaryGroup (Qubits n) ℂ
    exact one_mem _
  have hne : (realCoord '' SUset n).Nonempty := ⟨_, 1, hone, rfl⟩
  haveI : (vanC (realCoord '' SUset n)).IsPrime := vanC_isPrime _ hA' hne
  haveI := isAlgebraic_TU (n := n)
  have h1 := trdeg_RA_le (realCoord '' SUset n) hA' hne
  have h2 := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ (SU_S n)
  have h3 : Cardinal.mk (SU_S n) ≤ ((2 ^ (2 * n) - 1 : ℕ) : Cardinal) := by
    refine Cardinal.mk_range_le.trans ?_
    rw [Cardinal.mk_fintype, card_Jn]
  haveI : (vanishing (SUset n)).IsPrime := hP
  apply le_antisymm
  · have h4 : Cardinal.toENat (Algebra.trdeg ℝ (CR (SUset n))) ≤
        Cardinal.toENat (((2 ^ (2 * n) - 1 : ℕ)) : Cardinal) :=
      Cardinal.toENat.monotone' ((h1.trans h2).trans h3)
    rw [Cardinal.toENat_nat] at h4
    rw [dimSet_eq_trdeg]
    calc ((Cardinal.toENat (Algebra.trdeg ℝ (CR (SUset n))) : ℕ∞) : WithBot ℕ∞)
        ≤ (((2 ^ (2 * n) - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := WithBot.coe_le_coe.2 h4
      _ = ((2 ^ (2 * n) - 1 : ℕ) : WithBot ℕ∞) := WithBot.coe_natCast _
  · exact dim_ge_of_dense (SUset n) ⟨1, hone⟩ (fun p hp g hg => (mem_vanishing _ _).1 hp g hg)

theorem prime_SU_ge2 (hn : 2 ≤ n) : (vanishing (SUset n)).IsPrime := by
  obtain ⟨K, hK⟩ := van_SU_eq hn
  rw [hK]
  exact vanishing_range_isPrime' (F (Ball n) K) (isPolyMat_F (Ball n) K)

theorem prime_SU_zero : (vanishing (SUset 0)).IsPrime := by
  have hSU : ∀ V ∈ SUset 0, V = 1 := by
    intro V hV
    have hV' : V ∈ Matrix.specialUnitaryGroup (Qubits 0) ℂ := hV
    have hd := (Matrix.mem_specialUnitaryGroup_iff.1 hV').2
    rw [Matrix.det_unique] at hd
    ext x y
    have hx : x = default := Subsingleton.elim _ _
    have hy : y = default := Subsingleton.elim _ _
    subst hx hy
    rw [Matrix.one_apply_eq]
    convert hd
  have e : vanishing (SUset 0) = RingHom.ker (MvPolynomial.eval (realCoord (1 : MatN 0))) := by
    ext p
    rw [mem_vanishing, RingHom.mem_ker]
    constructor
    · intro h
      exact h 1 (by show (1 : MatN 0) ∈ Matrix.specialUnitaryGroup (Qubits 0) ℂ; exact one_mem _)
    · intro h V hV
      rw [hSU V hV]
      exact h
  rw [e]
  exact RingHom.ker_isPrime _

end UpperSU

/-! ### `SU(2)`: primality via the stereographic parametrization -/

namespace SU2

/-! ### Rational functions of `u ∈ ℝ³` with denominator a power of `1 + |u|²` -/

/-- The common denominator `1 + |u|²`. -/
noncomputable def den (u : Fin 3 → ℝ) : ℝ := 1 + u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2

lemma den_pos (u : Fin 3 → ℝ) : 0 < den u := by
  unfold den; positivity

/-- `den` as a polynomial. -/
noncomputable def denP : MvPolynomial (Fin 3) ℝ :=
  1 + MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2

lemma eval_denP (u : Fin 3 → ℝ) : MvPolynomial.eval u denP = den u := by
  simp [denP, den]

/-- `f` is a polynomial divided by a power of `den`. -/
def IsRP (f : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∃ (R : MvPolynomial (Fin 3) ℝ) (N : ℕ), ∀ u, f u * den u ^ N = MvPolynomial.eval u R

lemma IsRP.const (c : ℝ) : IsRP (fun _ => c) := ⟨MvPolynomial.C c, 0, fun u => by simp⟩

lemma IsRP.add {f g : (Fin 3 → ℝ) → ℝ} (hf : IsRP f) (hg : IsRP g) :
    IsRP (fun u => f u + g u) := by
  obtain ⟨R, N, hR⟩ := hf
  obtain ⟨S, M, hS⟩ := hg
  refine ⟨R * denP ^ M + S * denP ^ N, N + M, fun u => ?_⟩
  simp only [map_add, map_mul, map_pow, eval_denP, ← hR u, ← hS u]
  ring

lemma IsRP.mul {f g : (Fin 3 → ℝ) → ℝ} (hf : IsRP f) (hg : IsRP g) :
    IsRP (fun u => f u * g u) := by
  obtain ⟨R, N, hR⟩ := hf
  obtain ⟨S, M, hS⟩ := hg
  refine ⟨R * S, N + M, fun u => ?_⟩
  simp only [map_mul, ← hR u, ← hS u]
  ring

lemma IsRP.neg {f : (Fin 3 → ℝ) → ℝ} (hf : IsRP f) : IsRP (fun u => -f u) := by
  have := (IsRP.const (-1)).mul hf
  simpa using this

lemma IsRP.sub {f g : (Fin 3 → ℝ) → ℝ} (hf : IsRP f) (hg : IsRP g) :
    IsRP (fun u => f u - g u) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma IsRP.div_den (R : MvPolynomial (Fin 3) ℝ) :
    IsRP (fun u => MvPolynomial.eval u R / den u) :=
  ⟨R, 1, fun u => by rw [pow_one, div_mul_cancel₀ _ (den_pos u).ne']⟩

lemma IsRP.sum {ι : Type} (s : Finset ι) (f : ι → (Fin 3 → ℝ) → ℝ) (hf : ∀ i, IsRP (f i)) :
    IsRP (fun u => ∑ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsRP.const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

lemma IsRP.eval {σ : Type} (g : σ → (Fin 3 → ℝ) → ℝ) (hg : ∀ c, IsRP (g c))
    (p : MvPolynomial σ ℝ) : IsRP (fun u => MvPolynomial.eval (fun c => g c u) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using IsRP.const a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p c hp => simpa using hp.mul (hg c)

/-- Complex-valued version: real and imaginary parts are in `IsRP`. -/
def IsRPC (f : (Fin 3 → ℝ) → ℂ) : Prop :=
  IsRP (fun u => (f u).re) ∧ IsRP (fun u => (f u).im)

lemma IsRPC.const (c : ℂ) : IsRPC (fun _ => c) := ⟨IsRP.const _, IsRP.const _⟩

lemma IsRPC.add {f g : (Fin 3 → ℝ) → ℂ} (hf : IsRPC f) (hg : IsRPC g) :
    IsRPC (fun u => f u + g u) :=
  ⟨by simpa using hf.1.add hg.1, by simpa using hf.2.add hg.2⟩

lemma IsRPC.mul {f g : (Fin 3 → ℝ) → ℂ} (hf : IsRPC f) (hg : IsRPC g) :
    IsRPC (fun u => f u * g u) :=
  ⟨by simpa [Complex.mul_re] using (hf.1.mul hg.1).sub (hf.2.mul hg.2),
   by simpa [Complex.mul_im] using (hf.1.mul hg.2).add (hf.2.mul hg.1)⟩

lemma IsRPC.neg {f : (Fin 3 → ℝ) → ℂ} (hf : IsRPC f) : IsRPC (fun u => -f u) :=
  ⟨by simpa using hf.1.neg, by simpa using hf.2.neg⟩

lemma IsRPC.star {f : (Fin 3 → ℝ) → ℂ} (hf : IsRPC f) : IsRPC (fun u => star (f u)) :=
  ⟨by simpa using hf.1, by simpa using hf.2.neg⟩

lemma IsRPC.sum {ι : Type} (s : Finset ι) (f : ι → (Fin 3 → ℝ) → ℂ) (hf : ∀ i, IsRPC (f i)) :
    IsRPC (fun u => ∑ i ∈ s, f i u) :=
  ⟨by simpa [Complex.re_sum] using IsRP.sum s (fun i u => (f i u).re) (fun i => (hf i).1),
   by simpa [Complex.im_sum] using IsRP.sum s (fun i u => (f i u).im) (fun i => (hf i).2)⟩

/-! ### A rational parametrization of `SU(2)` (inverse stereographic projection) -/

/-- Real part of the `(0,0)` entry. -/
noncomputable def aRe (u : Fin 3 → ℝ) : ℝ := (1 - u 0 ^ 2 - u 1 ^ 2 - u 2 ^ 2) / den u

noncomputable def aIm (u : Fin 3 → ℝ) : ℝ := 2 * u 0 / den u

noncomputable def bRe (u : Fin 3 → ℝ) : ℝ := 2 * u 1 / den u

noncomputable def bIm (u : Fin 3 → ℝ) : ℝ := 2 * u 2 / den u

noncomputable def aC (u : Fin 3 → ℝ) : ℂ := (aRe u : ℂ) + (aIm u : ℂ) * Complex.I

noncomputable def bC (u : Fin 3 → ℝ) : ℂ := (bRe u : ℂ) + (bIm u : ℂ) * Complex.I

@[simp] lemma aC_re (u : Fin 3 → ℝ) : (aC u).re = aRe u := by simp [aC]
@[simp] lemma aC_im (u : Fin 3 → ℝ) : (aC u).im = aIm u := by simp [aC]
@[simp] lemma bC_re (u : Fin 3 → ℝ) : (bC u).re = bRe u := by simp [bC]
@[simp] lemma bC_im (u : Fin 3 → ℝ) : (bC u).im = bIm u := by simp [bC]

lemma isRPC_aC : IsRPC aC := by
  constructor
  · have := IsRP.div_den (1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 2)
    simpa [aRe] using this
  · have := IsRP.div_den (2 * MvPolynomial.X 0)
    simpa [aIm] using this

lemma isRPC_bC : IsRPC bC := by
  constructor
  · have := IsRP.div_den (2 * MvPolynomial.X 1)
    simpa [bRe] using this
  · have := IsRP.div_den (2 * MvPolynomial.X 2)
    simpa [bIm] using this

lemma normSq_sum (u : Fin 3 → ℝ) : aRe u ^ 2 + aIm u ^ 2 + bRe u ^ 2 + bIm u ^ 2 = 1 := by
  have h := (den_pos u).ne'
  simp only [aRe, aIm, bRe, bIm, div_pow]
  field_simp
  unfold den
  ring

/-- The matrix `[[a, -b̄], [b, ā]]`. -/
noncomputable def S2mat (u : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![aC u, -star (bC u); bC u, star (aC u)]

lemma S2mat_mem (u : Fin 3 → ℝ) : S2mat u ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have h := normSq_sum u
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S2mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.ext_iff] <;>
      constructor <;> nlinarith [h]
  · simp [S2mat, Matrix.det_fin_two, Complex.ext_iff]
    constructor <;> nlinarith [h]

/-! ### Structure of `SU(2)` and surjectivity of the parametrization (up to `-1`) -/

lemma su2_struct (W : Matrix (Fin 2) (Fin 2) ℂ) (hW : W ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    W 1 1 = star (W 0 0) ∧ W 0 1 = -star (W 1 0) ∧
      (W 0 0).re ^ 2 + (W 0 0).im ^ 2 + (W 1 0).re ^ 2 + (W 1 0).im ^ 2 = 1 := by
  rw [Matrix.mem_specialUnitaryGroup_iff] at hW
  obtain ⟨hU, hdet⟩ := hW
  have h1 : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hinv : W⁻¹ = star W := Matrix.inv_eq_left_inv h1
  have hadj : W⁻¹ = W.adjugate := by
    rw [Matrix.inv_def, hdet]; simp
  have hstar : star W = W.adjugate := hinv.symm.trans hadj
  rw [Matrix.adjugate_fin_two] at hstar
  have e00 := congrFun (congrFun hstar 0) 0
  have e01 := congrFun (congrFun hstar 0) 1
  simp [Matrix.star_apply] at e00 e01
  have h00 := congrFun (congrFun h1 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.ext_iff] at h00
  have e01' : star (W 1 0) = -W 0 1 := e01
  refine ⟨e00.symm, ?_, ?_⟩
  · rw [e01', neg_neg]
  · nlinarith [h00.1]

/-- The point `e₁ = (1,0,0)`. -/
def e1 : Fin 3 → ℝ := ![1, 0, 0]

lemma S2mat_e1_sq : S2mat e1 * S2mat e1 = -1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [S2mat, aC, bC, aRe, aIm, bRe, bIm, den, e1, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.ext_iff] <;> norm_num

lemma eq_S2mat_e1_sq (W : Matrix (Fin 2) (Fin 2) ℂ) (hW : W ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hre : (W 0 0).re = -1) : W = S2mat e1 * S2mat e1 := by
  obtain ⟨h11, h01, hn⟩ := su2_struct W hW
  rw [hre] at hn
  have hi : (W 0 0).im = 0 := by nlinarith [sq_nonneg (W 0 0).im, sq_nonneg (W 1 0).re, sq_nonneg (W 1 0).im]
  have hp : (W 1 0).re = 0 := by nlinarith [sq_nonneg (W 0 0).im, sq_nonneg (W 1 0).re, sq_nonneg (W 1 0).im]
  have hq : (W 1 0).im = 0 := by nlinarith [sq_nonneg (W 0 0).im, sq_nonneg (W 1 0).re, sq_nonneg (W 1 0).im]
  have h00 : W 0 0 = -1 := Complex.ext (by simp [hre]) (by simp [hi])
  have h10 : W 1 0 = 0 := Complex.ext (by simp [hp]) (by simp [hq])
  rw [S2mat_e1_sq]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [h00, h10, h11, h01]

lemma S2_inverse (r i p q : ℝ) (hn : r ^ 2 + i ^ 2 + p ^ 2 + q ^ 2 = 1) (hpos : 0 < 1 + r) :
    aRe ![i / (1 + r), p / (1 + r), q / (1 + r)] = r ∧
    aIm ![i / (1 + r), p / (1 + r), q / (1 + r)] = i ∧
    bRe ![i / (1 + r), p / (1 + r), q / (1 + r)] = p ∧
    bIm ![i / (1 + r), p / (1 + r), q / (1 + r)] = q := by
  set v : Fin 3 → ℝ := ![i / (1 + r), p / (1 + r), q / (1 + r)] with hv
  have hv0 : v 0 = i / (1 + r) := rfl
  have hv1 : v 1 = p / (1 + r) := rfl
  have hv2 : v 2 = q / (1 + r) := rfl
  have hd0 : (1 + r) ≠ 0 := hpos.ne'
  have hden : den v = 2 / (1 + r) := by
    rw [den, hv0, hv1, hv2]
    field_simp
    nlinarith [hn]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [aRe, hden, hv0, hv1, hv2]
    field_simp
    nlinarith [hn]
  · rw [aIm, hden, hv0]
    field_simp
  · rw [bRe, hden, hv1]
    field_simp
  · rw [bIm, hden, hv2]
    field_simp

lemma exists_S2mat (W : Matrix (Fin 2) (Fin 2) ℂ) (hW : W ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hre : (W 0 0).re ≠ -1) : ∃ v, S2mat v = W := by
  obtain ⟨h11, h01, hn⟩ := su2_struct W hW
  have hr1 : -1 ≤ (W 0 0).re := by
    nlinarith [sq_nonneg (W 0 0).im, sq_nonneg (W 1 0).re, sq_nonneg (W 1 0).im,
      sq_nonneg ((W 0 0).re + 1)]
  have hpos : 0 < 1 + (W 0 0).re := by
    rcases lt_or_eq_of_le hr1 with h | h
    · linarith
    · exact absurd h.symm hre
  obtain ⟨h1, h2, h3, h4⟩ := S2_inverse _ _ _ _ hn hpos
  have ha : aC ![(W 0 0).im / (1 + (W 0 0).re), (W 1 0).re / (1 + (W 0 0).re),
      (W 1 0).im / (1 + (W 0 0).re)] = W 0 0 := Complex.ext (by simp [h1]) (by simp [h2])
  have hb : bC ![(W 0 0).im / (1 + (W 0 0).re), (W 1 0).re / (1 + (W 0 0).re),
      (W 1 0).im / (1 + (W 0 0).re)] = W 1 0 := Complex.ext (by simp [h3]) (by simp [h4])
  refine ⟨![(W 0 0).im / (1 + (W 0 0).re), (W 1 0).re / (1 + (W 0 0).re),
      (W 1 0).im / (1 + (W 0 0).re)], ?_⟩
  ext a b
  fin_cases a <;> fin_cases b <;> simp [S2mat, ha, hb, h11, h01]

/-! ### Two-level embedding into `SU(4)` and the families of group elements -/

/-- `W ↦ reindex e e (fromBlocks W 0 0 1)`: `W` acting on the two levels picked by `e`. -/

lemma S2mat_zero : S2mat 0 = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [S2mat, aC, bC, aRe, aIm, bRe, bIm, den]


end SU2

section SU2prime

open SU2

/-- `Qubits 1 ≃ Fin 2`. -/
def e2 : Qubits 1 ≃ Fin 2 := Equiv.funUnique (Fin 1) (Fin 2)

/-- The parametrization `ℝ³ → SU(2)` in the qubit indexing. -/
noncomputable def S2' (u : Fin 3 → ℝ) : MatN 1 := (S2mat u).submatrix e2 e2

lemma S2'_mem (u : Fin 3 → ℝ) : S2' u ∈ SUset 1 := by
  have h := S2mat_mem u
  rw [Matrix.mem_specialUnitaryGroup_iff] at h
  show _ ∈ Matrix.specialUnitaryGroup (Qubits 1) ℂ
  rw [Matrix.mem_specialUnitaryGroup_iff]
  exact ⟨submatrix_unitary _ h.1 e2, by rw [S2', Matrix.det_submatrix_equiv_self]; exact h.2⟩

lemma neg_S2'_mem (u : Fin 3 → ℝ) : -S2' u ∈ SUset 1 := by
  have h := S2'_mem u
  have h' : S2' u ∈ Matrix.specialUnitaryGroup (Qubits 1) ℂ := h
  rw [Matrix.mem_specialUnitaryGroup_iff] at h'
  show _ ∈ Matrix.specialUnitaryGroup (Qubits 1) ℂ
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff'] at h' ⊢
    rw [star_neg, neg_mul_neg]
    exact h'.1
  · rw [Matrix.det_neg, h'.2]
    simp [card_qubits]

lemma isRPC_S2mat_entry (i j : Fin 2) : IsRPC (fun u => S2mat u i j) := by
  fin_cases i <;> fin_cases j
  · exact isRPC_aC
  · exact isRPC_bC.star.neg
  · exact isRPC_bC
  · exact isRPC_aC.star

lemma isRP_coord (sgn : Bool) (c : Qubits 1 × Qubits 1 × Bool) :
    IsRP (fun u => realCoord (if sgn then -S2' u else S2' u) c) := by
  obtain ⟨a, b, r⟩ := c
  have hE : IsRPC (fun u => (if sgn then -S2' u else S2' u) a b) := by
    cases sgn
    · show IsRPC fun u => S2mat u (e2 a) (e2 b)
      exact isRPC_S2mat_entry (e2 a) (e2 b)
    · show IsRPC fun u => -(S2mat u (e2 a) (e2 b))
      exact (isRPC_S2mat_entry (e2 a) (e2 b)).neg
  cases r
  · simpa [realCoord] using hE.1
  · simpa [realCoord] using hE.2

lemma isRP_pull (sgn : Bool) (p : MvPolynomial (Qubits 1 × Qubits 1 × Bool) ℝ) :
    IsRP (fun u => MvPolynomial.eval (realCoord (if sgn then -S2' u else S2' u)) p) :=
  IsRP.eval (fun c u => realCoord (if sgn then -S2' u else S2' u) c) (fun c => isRP_coord sgn c) p

lemma S2'_zero : S2' 0 = 1 := by
  rw [S2', S2mat_zero, Matrix.submatrix_one_equiv]

lemma S2'_ne_one (u : Fin 3 → ℝ) (hu : u ≠ 0) : S2' u ≠ 1 := by
  intro h
  have h' : S2mat u = 1 := by
    have := congrArg (fun M : MatN 1 => M.submatrix e2.symm e2.symm) h
    simpa [S2', Matrix.submatrix_submatrix, Matrix.submatrix_one_equiv] using this
  have hd := den_pos u
  have h00 := congrArg (fun M => (M 0 0).im) h'
  have h10 := congrArg (fun M => (M 1 0).re) h'
  have h10' := congrArg (fun M => (M 1 0).im) h'
  simp [S2mat, aC, bC, aIm, bRe, bIm] at h00 h10 h10'
  apply hu
  funext k
  fin_cases k
  · rcases h00 with h | h
    · simpa using h
    · linarith
  · rcases h10 with h | h
    · simpa using h
    · linarith
  · rcases h10' with h | h
    · simpa using h
    · linarith

lemma SU2_cover (W : MatN 1) (hW : W ∈ SUset 1) (hne : W ≠ -1) : ∃ u, S2' u = W := by
  have hW' : W ∈ Matrix.specialUnitaryGroup (Qubits 1) ℂ := hW
  rw [Matrix.mem_specialUnitaryGroup_iff] at hW'
  set W' := W.submatrix e2.symm e2.symm with hW'def
  have hmem : W' ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    exact ⟨submatrix_unitary _ hW'.1 e2.symm, by rw [Matrix.det_submatrix_equiv_self]; exact hW'.2⟩
  have hback : W = W'.submatrix e2 e2 := by
    rw [hW'def, Matrix.submatrix_submatrix]
    simp
  by_cases hre : (W' 0 0).re = -1
  · exfalso
    apply hne
    have h1 := eq_S2mat_e1_sq W' hmem hre
    rw [S2mat_e1_sq] at h1
    rw [hback, h1]
    ext a b
    simp [Matrix.one_apply, e2.injective.eq_iff]
  · obtain ⟨v, hv⟩ := exists_S2mat W' hmem hre
    exact ⟨v, by rw [S2', hv, ← hback]⟩

theorem prime_SU_one : (vanishing (SUset 1)).IsPrime := by
  have hone : (1 : MatN 1) ∈ SUset 1 := by
    show (1 : MatN 1) ∈ Matrix.specialUnitaryGroup (Qubits 1) ℂ
    exact one_mem _
  -- vanishing on the image of `S2'` implies vanishing on `SU(2)`
  have key : ∀ p : MvPolynomial (Qubits 1 × Qubits 1 × Bool) ℝ,
      (∀ u, MvPolynomial.eval (realCoord (S2' u)) p = 0) → p ∈ vanishing (SUset 1) := by
    intro p hp
    rw [mem_vanishing]
    intro W hW
    by_cases hne : W = -1
    · -- the point `-1`: use the parametrization `-S2'`
      obtain ⟨R, N, hR⟩ := isRP_pull true p
      have hRz : ∀ u, u ≠ 0 → MvPolynomial.eval u R = 0 := by
        intro u hu
        rw [← hR u]
        simp only [if_true]
        have hneg : -S2' u ≠ -1 := fun h => S2'_ne_one u hu (neg_inj.1 h)
        obtain ⟨v, hv⟩ := SU2_cover _ (neg_S2'_mem u) hneg
        rw [← hv, hp v, zero_mul]
      let Q : MvPolynomial (Fin 3) ℝ := ∑ k, MvPolynomial.X k ^ 2
      have hQ : ∀ u, MvPolynomial.eval u Q = ∑ k, u k ^ 2 := by intro u; simp [Q]
      have hRQ : R * Q = 0 := by
        apply MvPolynomial.funext
        intro u
        rw [map_mul, map_zero, hQ]
        by_cases hu : u = 0
        · subst hu; simp
        · rw [hRz u hu, zero_mul]
      have hQ0 : Q ≠ 0 := by
        intro h0
        have := congrArg (MvPolynomial.eval (fun _ => (1 : ℝ))) h0
        rw [hQ, map_zero] at this
        simp at this
      have hR0 : R = 0 := (mul_eq_zero.1 hRQ).resolve_right hQ0
      have h0 := hR 0
      rw [hR0, map_zero] at h0
      simp only [if_true, S2'_zero] at h0
      rw [hne]
      have hd : (0 : ℝ) < den 0 ^ N := pow_pos (den_pos 0) N
      rcases mul_eq_zero.1 h0 with h | h
      · exact h
      · exact absurd h hd.ne'
    · obtain ⟨u, rfl⟩ := SU2_cover W hW hne
      exact hp u
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (Qubits 1 × Qubits 1 × Bool) ℝ) ∈ vanishing (SUset 1) := by
      rw [htop]; exact Submodule.mem_top
    rw [mem_vanishing] at h1
    simpa using h1 1 hone
  · intro p q hpq
    rw [mem_vanishing] at hpq
    obtain ⟨Rp, Np, hRp⟩ := isRP_pull false p
    obtain ⟨Rq, Nq, hRq⟩ := isRP_pull false q
    have hprod : Rp * Rq = 0 := by
      apply MvPolynomial.funext
      intro u
      rw [map_mul, map_zero, ← hRp u, ← hRq u]
      simp only [Bool.false_eq_true, if_false]
      have := hpq (S2' u) (S2'_mem u)
      rw [map_mul] at this
      rcases mul_eq_zero.1 this with h | h
      · rw [h]; ring
      · rw [h]; ring
    rcases mul_eq_zero.1 hprod with h | h
    · left
      apply key
      intro u
      have h1 := hRp u
      rw [h, map_zero] at h1
      simp only [Bool.false_eq_true, if_false] at h1
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact h2
      · exact absurd h2 (pow_pos (den_pos u) Np).ne'
    · right
      apply key
      intro u
      have h1 := hRq u
      rw [h, map_zero] at h1
      simp only [Bool.false_eq_true, if_false] at h1
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact h2
      · exact absurd h2 (pow_pos (den_pos u) Nq).ne'

end SU2prime

end E2

open E2 in
/-- Eq. (8) (arXiv:2205.05668v1, p. 2): `dim SU(2^n) ≤ d^B(2^{2n+c₁})` for every architecture whose
one-block set contains all two-qubit gates, and `dim SU(2^n) = 2^{2n} - 1`. -/
theorem solution :
    (∃ c₁ : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ B : Architecture n, TwoQubitGates n ⊆ UB B 1 →
      dimSet (SUset n) ≤ dimB B (2 ^ (2 * n + c₁))) ∧
    (∀ n : ℕ, dimSet (SUset n) = ((2 ^ (2 * n) - 1 : ℕ) : WithBot ℕ∞)) := by
  refine ⟨⟨1, fun n hn B hB => E2.part1 hn B hB⟩, fun n => ?_⟩
  apply E2.dim_SU_eq
  rcases n with _ | _ | n
  · exact E2.prime_SU_zero
  · exact E2.prime_SU_one
  · exact E2.prime_SU_ge2 (by omega)
