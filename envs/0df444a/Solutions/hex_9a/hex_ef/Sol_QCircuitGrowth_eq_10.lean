-- Prove2me | solution 1 for QCircuitGrowth.eq_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:57:31.970177+00:00
-- url     : https://prove2.me/submissions/620686b9-2f80-4fd1-8f25-1eec7fbd2409

import Mathlib
import Definitions.hex_b3.hex_fc.Def_QCircuitGrowth_Gates
import Definitions.hex_d9.hex_30.Def_QCircuitGrowth_Dimension
import Theorems.hex_53.hex_9e.Thm_QCircuitGrowth_sec2_zero_set_null
import Theorems.hex_7c.hex_95.Thm_Algebra_ringKrullDim_eq_toENat_trdeg_of_finiteType
import Theorems.hex_37.hex_ef.Thm_Ideal_ringKrullDim_quotient_finite_iInf
import Theorems.hex_70.hex_bb.Thm_QCircuitGrowth_eq_9

set_option autoImplicit false

open MeasureTheory

open QCircuitGrowth

namespace E10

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

theorem partA (n s : ℕ) : dimU n s ≤ ((15 * s : ℕ) : WithBot ℕ∞) := by
  unfold dimU dimSet
  rw [U_eq_iUnion, vanishing_iUnion, Ideal.ringKrullDim_quotient_finite_iInf]
  refine iSup_le fun p => ?_
  exact dim_range_le (Gp p.1) (isPolyMat_Gp p.1)

end PartA

end E10

open E10 in
/-- Eq. (10) (arXiv:2205.05668v1, p. 2). (a) `d(s) ≤ 15 s` for every `s`; (b) there is a constant
`c > 0` such that for every `n ≥ 2`, every architecture `B` with all two-qubit gates in `U^B(1)`
and every `1 ≤ k ≤ 2^{2n}`, `d(⌊c k⌋) < d^B(k)`. -/
theorem solution :
    (∀ n s : ℕ, dimU n s ≤ ((15 * s : ℕ) : WithBot ℕ∞)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ B : Architecture n, TwoQubitGates n ⊆ UB B 1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ (2 * n) → dimU n ⌊c * k⌋₊ < dimB B k) := by
  refine ⟨E10.partA, ?_⟩
  obtain ⟨_, c₂, hc₂, h9⟩ := eq_9
  refine ⟨c₂ / 15, by positivity, fun n hn B hB k hk1 hk2 => ?_⟩
  obtain ⟨d, hd, hlt⟩ := h9 n hn B hB k hk1 hk2
  rw [hd]
  refine lt_of_le_of_lt (E10.partA n _) ?_
  have hfl : ((⌊c₂ / 15 * k⌋₊ : ℕ) : ℝ) ≤ c₂ / 15 * k :=
    Nat.floor_le (by positivity)
  have h15 : ((15 * ⌊c₂ / 15 * k⌋₊ : ℕ) : ℝ) < d := by
    push_cast
    nlinarith
  have h15' : 15 * ⌊c₂ / 15 * k⌋₊ < d := by exact_mod_cast h15
  exact_mod_cast h15'
