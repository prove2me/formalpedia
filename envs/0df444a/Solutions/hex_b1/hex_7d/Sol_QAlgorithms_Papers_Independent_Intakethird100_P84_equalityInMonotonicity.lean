-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P84.equalityInMonotonicity
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T21:13:05.893257+00:00
-- url     : https://prove2.me/submissions/34953d44-e51d-444b-959a-2c38f58f60bb

import Definitions.hex_03.hex_a5.Def_QAlgorithms_Papers_Independent_Intakethird100_P84
noncomputable section
open Matrix QAlgorithms
open scoped Matrix ComplexOrder ComplexConjugate MatrixOrder Matrix.Norms.L2Operator
open QAlgorithms.Papers.Independent.Intakethird100.P84
open QAlgorithms.Papers.Independent.Dependency50.P21 (imaginaryPower spectralFunction imaginaryScalar)
open QAlgorithms.Papers.Independent.Renew46.P35 (traceAdjoint)
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace PetzEquality
variable {I J : Type*} [Fintype I] [Fintype J]
local notation "M" X => Matrix X X ℂ

-- The computed trace adjoint and its bilinear trace pairing.
private def pull (T : (M I) →ₗ[ℂ] (M J)) : (M J) →ₗ[ℂ] (M I) where
  toFun := traceAdjoint T
  map_add' X Y := by ext; simp [traceAdjoint, Matrix.add_mul]
  map_smul' z X := by ext; simp [traceAdjoint]

private lemma dual (T : (M I) →ₗ[ℂ] (M J)) (X : M I) (B : M J) :
    (X * pull T B).trace = (T X * B).trace := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hx hy => simp only [map_add, Matrix.add_mul, trace_add, hx, hy]
  | h_std_basis i j z =>
    have hs : Matrix.single i j z = z • (Matrix.single i j 1 : M I) := by
      ext; simp [single_apply]
    rw [trace_single_mul, hs, map_smul, Matrix.smul_mul, trace_smul, trace_mul_comm]
    rfl

-- Apply T to the positive 2 by 2 block matrix with first row X, X Z.
private lemma blocks {T : (M I) →ₗ[ℂ] (M J)} (hT : IsTwoPositive T)
    {X : M I} (hx : X.PosSemidef) (B : M J) (A : M I) :
    (T (Aᴴ * X))ᴴ = T (X * A) ∧
    (Bᴴ * T X * B - Bᴴ * T (X * A) - T (Aᴴ * X) * B + T (Aᴴ * X * A)).PosSemidef := by
  let W : Matrix I (Fin 2 × I) ℂ :=
    of fun i p => if p.1 = 0 then (1 : M I) i p.2 else A i p.2
  let G := idTensorSuperop (R := Fin 2) T (Wᴴ * X * W)
  have hp : G.PosSemidef := hT _ (hx.conjTranspose_mul_mul_same W)
  have gb (i j : Fin 2) (a b : J) :
      G (i,a) (j,b) = T ((if i = 0 then 1 else A)ᴴ * X * (if j = 0 then 1 else A)) a b := by
    change T (Matrix.of fun k l => (Wᴴ * X * W) (i,k) (j,l)) a b = _
    refine congrArg (fun L : M I => T L a b) ?_
    ext k l
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp only [Matrix.mul_apply, W, of_apply, conjTranspose_apply, hi, hj,
        ↓reduceIte]
  have g00 (a b : J) : G (0,a) (0,b) = T X a b := by simp [gb]
  have g01 (a b : J) : G (0,a) (1,b) = T (X * A) a b := by simp [gb]
  have g10 (a b : J) : G (1,a) (0,b) = T (Aᴴ * X) a b := by simp [gb]
  have g11 (a b : J) : G (1,a) (1,b) = T (Aᴴ * X * A) a b := by simp [gb]
  constructor
  · ext i j
    simpa only [g10, g01, conjTranspose_apply] using hp.1.apply (0,i) (1,j)
  let N : Matrix (Fin 2 × J) J ℂ :=
    of fun p j => if p.1 = 0 then B p.2 j else -(1 : M J) p.2 j
  have en : Nᴴ * G * N =
      Bᴴ * T X * B - Bᴴ * T (X * A) - T (Aᴴ * X) * B + T (Aᴴ * X * A) := by
    ext i j
    simp [N, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, g00, g01, g10, g11,
      one_apply, Finset.sum_add_distrib, add_mul, ite_mul, mul_ite]
    abel
  rw [← en]
  exact hp.conjTranspose_mul_mul_same N

private def energy (X A : M I) := (Aᴴ * X * A).trace.re

private lemma energy_pos {X : M I} (hx : X.PosDef) (A : M I) : 0 ≤ energy X A :=
  (Complex.nonneg_iff.mp (hx.posSemidef.conjTranspose_mul_mul_same A).trace_nonneg).1

private lemma energy_zero {X A : M I} (hx : X.PosDef) (h : energy X A = 0) : A = 0 := by
  have hp := hx.posSemidef.conjTranspose_mul_mul_same A
  have hz : (Aᴴ * X * A).trace = 0 :=
    Complex.ext h (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm
  have he := hp.trace_eq_zero_iff.mp hz
  ext i j
  by_contra hn
  have nv : (fun k => A k j) ≠ 0 := fun hh => hn (congrFun hh i)
  have pos := hx.dotProduct_mulVec_pos nv
  have z := congrArg (fun U : M I => U j j) he
  rw [Matrix.mul_assoc] at z
  exact pos.ne' (by simpa [dotProduct, mulVec, Matrix.mul_apply] using z)

private lemma contraction {T : (M I) →ₗ[ℂ] (M J)} (hT : IsTwoPositive T)
    (ht : ∀ X, (T X).trace = X.trace) {X : M I} (hx : X.PosDef) (B : M J) :
    energy X (pull T B) ≤ energy (T X) B ∧
    energy X (pull T B)ᴴ ≤ energy (T X) Bᴴ := by
  have both (A : M I) (C : M J) :
      (Cᴴ * T (X * A)).trace.re = (T (Aᴴ * X) * C).trace.re ∧
      0 ≤ energy (T X) C - (Cᴴ * T (X * A)).trace.re -
        (T (Aᴴ * X) * C).trace.re + energy X A := by
    obtain ⟨he,hp⟩ := blocks hT hx.posSemidef C A
    constructor
    · rw [← he, ← conjTranspose_mul, trace_conjTranspose]; rfl
    have z := (Complex.nonneg_iff.mp hp.trace_nonneg).1
    rwa [trace_add, trace_sub, trace_sub, ht, Complex.add_re, Complex.sub_re, Complex.sub_re] at z
  constructor
  · obtain ⟨he,hp⟩ := both (pull T B) B
    rw [he, ← dual] at hp
    unfold energy at *
    linarith
  · obtain ⟨he,hp⟩ := both (pull T B)ᴴ Bᴴ
    rw [← he, conjTranspose_conjTranspose, trace_mul_comm B, ← dual,
      trace_mul_comm _ (pull T B), ← Matrix.mul_assoc] at hp
    unfold energy at *
    simp only [conjTranspose_conjTranspose] at *
    linarith

private def cost (X Y : M I) (t : ℝ) (A : M I) :=
  (1-t) * energy X A + t * energy Y Aᴴ

private def score (X A : M I) := (X * A).trace.re

private def Resolves (X Y : M I) (t : ℝ) (W : M I) : Prop :=
  (1-t) • (X * W) + t • (W * Y) = X

private lemma flip (X : M I) : Xᴴ.trace.re = X.trace.re := by rw [trace_conjTranspose]; rfl

private lemma switch {X : M I} (h : X.PosDef) (A W : M I) :
    (Wᴴ * X * A).trace.re = (Aᴴ * X * W).trace.re := by
  rw [← flip, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h.1.eq,
    Matrix.mul_assoc]

private lemma esub {X : M I} (h : X.PosDef) (A W : M I) :
    energy X (A-W) = energy X A - 2*(Aᴴ * X * W).trace.re + energy X W := by
  unfold energy
  simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub, Complex.sub_re]
  rw [switch h A W]
  ring

private lemma score_eq {X Y W : M I} {t : ℝ} (hx : X.PosDef) (hy : Y.PosDef)
    (hw : Resolves X Y t W) (A : M I) :
    score X A = (1-t) * (Aᴴ * X * W).trace.re + t * (Aᴴᴴ * Y * Wᴴ).trace.re := by
  have eq : (Aᴴᴴ * Y * Wᴴ).trace.re = (Aᴴ * (W * Y)).trace.re := by
    rw [switch hy Wᴴ Aᴴ, conjTranspose_conjTranspose, trace_mul_comm]
  have e := congrArg (fun Z : M I => (Aᴴ * Z).trace.re) hw
  simp only [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, Complex.add_re,
    Complex.real_smul, Complex.re_ofReal_mul] at e
  rw [eq, Matrix.mul_assoc, e, ← flip (Aᴴ * X), conjTranspose_mul, hx.1.eq, conjTranspose_conjTranspose]
  rfl

private lemma optimal {X Y W : M I} {t : ℝ} (hx : X.PosDef) (hy : Y.PosDef)
    (hw : Resolves X Y t W) (A : M I) :
    cost X Y t (A-W) = cost X Y t A - 2 * score X A + score X W := by
  have e := score_eq hx hy hw W
  unfold cost
  rw [conjTranspose_sub, esub hx, esub hy, score_eq hx hy hw A, e]
  unfold energy
  ring

private lemma compare {T : (M I) →ₗ[ℂ] (M J)} (hT : IsTwoPositive T)
    (ht : ∀ X, (T X).trace = X.trace) {X Y W : M I} {V : M J}
    (hx : X.PosDef) (hy : Y.PosDef) (hr : (T X).PosDef) (hs : (T Y).PosDef)
    {t : ℝ} (ho : t ∈ Set.Ioo (0:ℝ) 1)
    (hw : Resolves X Y t W) (hv : Resolves (T X) (T Y) t V) :
    score (T X) V ≤ score X W ∧ (score X W = score (T X) V → pull T V = W) := by
  have ec : cost X Y t (pull T V) ≤ cost (T X) (T Y) t V :=
    add_le_add (mul_le_mul_of_nonneg_left (contraction hT ht hx V).1 (sub_nonneg.mpr ho.2.le))
      (mul_le_mul_of_nonneg_left (contraction hT ht hy V).2 ho.1.le)
  have cv : score (T X) V = cost (T X) (T Y) t V := score_eq hr hs hv V
  have eq : score X (pull T V) = score (T X) V := congrArg Complex.re (dual T X V)
  have gap := optimal hx hy hw (pull T V)
  rw [eq] at gap
  have le : (1-t) * energy X (pull T V - W) ≤ score X W - score (T X) V := by
    have nn := mul_nonneg ho.1.le (energy_pos hy (pull T V - W)ᴴ)
    unfold cost at *
    linarith
  have h := sub_pos.mpr ho.2
  have nn := energy_pos hx (pull T V - W)
  refine ⟨sub_nonneg.mp ((mul_nonneg h.le nn).trans le), fun he => ?_⟩
  apply sub_eq_zero.mp
  apply energy_zero hx
  rw [he, sub_self] at le
  exact le_antisymm (nonpos_of_mul_nonpos_right le h) nn

-- Mixed eigenbasis calculus. The (i,j) coordinate depends on y_j / x_i.
section
variable {X Y : M I} (hx : X.PosDef) (hy : Y.PosDef)

private def U := (hx.1.eigenvectorUnitary : M I)
private def x := hx.1.eigenvalues
private def ratio (i j : I) := x hy j / x hx i
private lemma xpos (i : I) : 0 < x hx i := hx.eigenvalues_pos i
private lemma rpos (i j : I) : 0 < ratio hx hy i j := div_pos (xpos hy j) (xpos hx i)
private lemma uu : U hx * (U hx)ᴴ = 1 := Unitary.coe_mul_star_self hx.1.eigenvectorUnitary
private lemma uu' : (U hx)ᴴ * U hx = 1 := Unitary.coe_star_mul_self hx.1.eigenvectorUnitary

private def build : (I → I → ℂ) →ₗ[ℂ] (M I) where
  toFun A := U hx * Matrix.of (fun i j => A i j * ((U hx)ᴴ * U hy) i j) * (U hy)ᴴ
  map_add' A B := by
    simp only [Pi.add_apply, add_mul]
    rw [← Matrix.add_mul, ← Matrix.mul_add]; rfl
  map_smul' z A := by
    simp only [Pi.smul_apply, smul_mul_assoc]
    rw [RingHom.id_apply, ← Matrix.smul_mul, ← Matrix.mul_smul]; rfl

private def op : (ℝ → ℂ) →ₗ[ℂ] (M I) where
  toFun f := build hx hy fun i j => f (ratio hx hy i j)
  map_add' _ _ := map_add (build hx hy) _ _
  map_smul' z _ := map_smul (build hx hy) z _

private lemma mixed (f : ℝ → ℂ) (i j : I) :
    ((U hx)ᴴ * op hx hy f * U hy) i j = f (ratio hx hy i j) * ((U hx)ᴴ * U hy) i j := by
  change ((U hx)ᴴ * (U hx * Matrix.of (fun i j => f (ratio hx hy i j) * ((U hx)ᴴ * U hy) i j) * (U hy)ᴴ) * U hy) i j = _
  simp only [Matrix.mul_assoc, uu', Matrix.mul_one]
  rw [← Matrix.mul_assoc, uu', Matrix.one_mul]
  rfl

private lemma inj (A B : M I)
    (he : ∀ i j, ((U hx)ᴴ * A * U hy) i j = ((U hx)ᴴ * B * U hy) i j) : A = B := by
  have eq := congrArg (fun C : M I => U hx * C * (U hy)ᴴ) (Matrix.ext he)
  simp only [← Matrix.mul_assoc, uu, Matrix.one_mul] at eq
  simpa only [Matrix.mul_assoc, uu, Matrix.mul_one] using eq

private lemma left (A : M I) (i j : I) :
    ((U hx)ᴴ * (X * A) * U hy) i j =
      (x hx i : ℂ) * ((U hx)ᴴ * A * U hy) i j := by
  have eq : X = U hx * diagonal (fun i => (x hx i : ℂ)) * (U hx)ᴴ := hx.1.spectral_theorem
  rw [congrArg (fun Z => Z * A) eq]
  simp only [← Matrix.mul_assoc, uu', Matrix.one_mul]
  simp only [Matrix.mul_assoc, diagonal_mul]

private lemma right (A : M I) (i j : I) :
    ((U hx)ᴴ * (A * Y) * U hy) i j =
      ((U hx)ᴴ * A * U hy) i j * (x hy j : ℂ) := by
  have eq : Y = U hy * diagonal (fun j => (x hy j : ℂ)) * (U hy)ᴴ := hy.1.spectral_theorem
  rw [congrArg (fun Z => A * Z) eq]
  simp only [Matrix.mul_assoc, uu', Matrix.mul_one]
  simp only [← Matrix.mul_assoc, mul_diagonal]

private lemma op_one : op hx hy (fun _ => 1) = 1 := by
  apply inj hx hy
  intro i j
  rw [mixed, one_mul, Matrix.mul_one]

private def ell (u : ℝ) : ℂ := -(Real.log u : ℂ)
private def phase (s u : ℝ) : ℂ := Complex.exp ((s : ℂ) * ell u * Complex.I)

private lemma ratio_log (i j : I) : ell (ratio hx hy i j) =
    (Real.log (x hx i) : ℂ) - (Real.log (x hy j) : ℂ) := by
  rw [ell, ratio, Real.log_div (xpos hy j).ne' (xpos hx i).ne', Complex.ofReal_sub, neg_sub]

private lemma log_diag :
    cfc Real.log X = U hx * diagonal (fun i => (Real.log (x hx i) : ℂ)) * (U hx)ᴴ := by
  rw [hx.1.cfc_eq]
  rfl

private lemma op_log : op hx hy ell = cfc Real.log X - cfc Real.log Y := by
  apply inj hx hy
  intro i j
  rw [mixed, ratio_log, log_diag hx, log_diag hy, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
  simp only [Matrix.mul_assoc, uu', Matrix.mul_one]
  simp only [← Matrix.mul_assoc, uu', Matrix.one_mul, mul_diagonal]
  simp only [Matrix.mul_assoc, diagonal_mul]
  ring

private lemma pow_diag (s : ℝ) :
    imaginaryPower X s = U hx * diagonal (fun i => imaginaryScalar s (x hx i)) * (U hx)ᴴ := by
  rw [imaginaryPower, spectralFunction, dif_pos hx.1]; rfl

private lemma op_phase (s : ℝ) :
    op hx hy (phase s) = imaginaryPower X s * imaginaryPower Y (-s) := by
  apply inj hx hy
  intro i j
  rw [mixed, pow_diag hx, pow_diag hy]
  simp only [Matrix.mul_assoc, uu', Matrix.mul_one]
  simp only [← Matrix.mul_assoc, uu', Matrix.one_mul, mul_diagonal]
  simp only [Matrix.mul_assoc, diagonal_mul]
  have e : phase s (ratio hx hy i j) = imaginaryScalar s (x hx i) * imaginaryScalar (-s) (x hy j) := by
    simp only [phase, ratio_log, imaginaryScalar, if_neg (xpos hx i).ne',
      if_neg (xpos hy j).ne', ← Complex.exp_add, Complex.ofReal_neg, Complex.ofReal_mul]
    congr 1; ring
  rw [e]
  ring

private def den (t u : ℝ) := 1-t+t*u
private def rv (t u : ℝ) : ℂ := (den t u : ℂ)⁻¹
private def path (t u : ℝ) : ℂ := -(Real.log (den t u) : ℂ)
private def slope (t u : ℝ) : ℂ := -(((u-1) / den t u : ℝ) : ℂ)

private lemma den_pos {t u : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : 0 < u) : 0 < den t u := by
  unfold den
  rcases ht.1.eq_or_lt with h|h
  · rw [← h]; simp
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos h hu)

private lemma resolves {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (1-t) • (X * op hx hy (rv t)) + t • (op hx hy (rv t) * Y) = X := by
  apply inj hx hy
  intro i j
  have hh := left hx hy 1 i j
  rw [Matrix.mul_one, Matrix.mul_one] at hh
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul,
    Complex.real_smul, left, right, mixed, hh]
  have hn : (den t (ratio hx hy i j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (den_pos ht (rpos hx hy i j)).ne'
  have he : (den t (ratio hx hy i j) : ℂ) * x hx i =
      ((1-t : ℝ) : ℂ) * x hx i + (t : ℂ) * x hy j := by
    have ne := Complex.ofReal_ne_zero.mpr (xpos hx i).ne'
    simp only [den, ratio, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div]
    field_simp
  unfold rv
  field_simp
  linear_combination -((U hx)ᴴ * U hy) i j * he

private lemma op_deriv {f : ℝ → ℝ → ℂ} {g : ℝ → ℂ} {t : ℝ}
    (h : ∀ u, 0 < u → HasDerivAt (fun s => f s u) (g u) t) :
    HasDerivAt (fun s => op hx hy (f s)) (op hx hy g) t := by
  have d : HasDerivAt (fun s i j => f s (ratio hx hy i j)) (fun i j => g (ratio hx hy i j)) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => h _ (rpos hx hy i j)
  exact ((build hx hy).restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t d

private lemma phase_deriv : HasDerivAt (fun s => op hx hy (phase s))
    (Complex.I • op hx hy ell) (0:ℝ) := by
  rw [← map_smul]
  apply op_deriv
  intro u _
  have e := ((((hasDerivAt_id' (0:ℝ)).ofReal_comp).mul_const (ell u)).mul_const Complex.I).cexp
  simpa [phase, mul_comm] using e

private lemma path_deriv {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (fun s => op hx hy (path s)) (op hx hy (slope t)) t := by
  apply op_deriv
  intro u hu
  have e : HasDerivAt (fun s => den s u) (u-1) t := by
    have de := (((hasDerivAt_id' t).const_sub 1).add ((hasDerivAt_id' t).mul_const u))
    rw [one_mul, show -1 + u = u - 1 by ring] at de
    exact de
  exact ((e.log (den_pos ht hu).ne').ofReal_comp).neg

private lemma op_congr {f g : ℝ → ℂ} (h : ∀ i j, f (ratio hx hy i j) = g (ratio hx hy i j)) :
    op hx hy f = op hx hy g := by
  apply inj hx hy
  intro i j
  rw [mixed, mixed, h]

private def functional (X : M I) : (M I) →ₗ[ℝ] ℝ where
  toFun := score X
  map_add' A B := by simp [score, Matrix.mul_add]
  map_smul' z A := by simp [score, Complex.real_smul]

private def potential (t : ℝ) := score X (op hx hy (path t))
private def speed (t : ℝ) := score X (op hx hy (slope t))

private lemma potential_deriv {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (potential hx hy) (speed hx hy t) t :=
  (functional X).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (path_deriv hx hy ht)

private lemma speed_eq {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    t * speed hx hy t = score X (op hx hy (rv t)) - X.trace.re := by
  have eq : op hx hy ((t:ℂ) • slope t) = op hx hy (rv t - (fun _ => 1)) := by
    apply op_congr
    intro i j
    have hn := Complex.ofReal_ne_zero.mpr (den_pos ht (rpos hx hy i j)).ne'
    simp only [Pi.smul_apply, smul_eq_mul, slope, Pi.sub_apply, rv, Complex.ofReal_div]
    field_simp
    simp only [den, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [map_smul, map_sub, op_one] at eq
  have e := congrArg (score X) eq
  simp only [score, Matrix.mul_smul, Matrix.mul_sub, trace_smul, trace_sub, Matrix.mul_one,
    Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at e
  exact e

private lemma at_zero : potential hx hy 0 = 0 := by
  have eq : path 0 = 0 := by funext u; simp [path, den]
  simp [potential, eq, score]

private lemma entropy (h : X.trace = Y.trace) :
    qRelEntropy X Y = score X (op hx hy ell) := by
  have xx : cfc (fun x : ℝ => x * Real.log x) X = X * cfc Real.log X := by
    rw [hx.1.cfc_eq, hx.1.cfc_eq]
    conv => rhs; lhs; rw [hx.1.spectral_theorem]
    simp only [Matrix.IsHermitian.cfc, ← map_mul, diagonal_mul_diagonal]
    congr 2
    ext i
    simp
  rw [qRelEntropy, xx, trace_add, trace_sub, h, sub_add_cancel, score, op_log, Matrix.mul_sub]

private lemma at_one (h : X.trace = Y.trace) : potential hx hy 1 = qRelEntropy X Y := by
  have eq : path 1 = ell := by funext u; simp [path, den, ell]
  rw [potential, eq, entropy hx hy h]

end

-- Partial fractions separate any finite set of positive eigenvalue ratios.
private def kernel (a u : ℝ) : ℂ := ((a : ℂ) + (u : ℂ))⁻¹

private lemma separate {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Finset ℝ) (pos : ∀ u ∈ S, 0 < u) (L : (ℝ → ℂ) →ₗ[ℂ] V)
    (dep : ∀ f g, (∀ u ∈ S, f u = g u) → L f = L g)
    (m : ℝ) (pm : 0 ≤ m) (van : ∀ a, m < a → L (kernel a) = 0) :
    ∀ f, L f = 0 := by
  classical
  induction S using Finset.induction_on generalizing L m with
  | empty =>
    intro f
    rw [dep f 0 (by simp), map_zero]
  | @insert s S ns ih =>
    have ps : 0 < s := pos s (Finset.mem_insert_self _ _)
    have pp : ∀ u ∈ S, 0 < u := fun u h => pos u (Finset.mem_insert_of_mem h)
    let b := m + 1
    have mb : m < b := by unfold b; linarith
    have pb := lt_of_le_of_lt pm mb
    let d := fun u : ℝ => ((u:ℂ) - s) / ((b:ℂ) + u)
    let F : (ℝ → ℂ) →ₗ[ℂ] V :=
      { toFun := fun f => L (d * f)
        map_add' := fun f g => by rw [mul_add, map_add]
        map_smul' := fun z f => by rw [mul_smul_comm, map_smul]; rfl }
    have df : ∀ f g, (∀ u ∈ S, f u = g u) → F f = F g := by
      intro f g h
      apply dep
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl|hu
      · simp [d]
      · simp only [Pi.mul_apply, h u hu]
    have vf (a : ℝ) (ha : b < a) : F (kernel a) = 0 := by
      have ne : (a:ℂ) - b ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne ha.ne')
      apply (smul_eq_zero.mp (show ((a:ℂ) - b) • F (kernel a) = 0 from ?_)).resolve_left ne
      change ((a:ℂ) - b) • L (d * kernel a) = 0
      rw [← map_smul]
      have e := dep (((a:ℂ) - b) • (d * kernel a))
        (((a:ℂ) + s) • kernel a - ((b:ℂ) + s) • kernel b) (by
          intro u hu
          have hu' := pos u hu
          have na : (a:ℂ) + u ≠ 0 := by
            rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (by linarith)
          have nb : (b:ℂ) + u ≠ 0 := by
            rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (by linarith)
          simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.sub_apply, d, kernel]
          field_simp
          ring)
      rw [e, map_sub, map_smul, map_smul, van a (mb.trans ha), van b mb]
      simp
    intro f
    let c := f s * ((b:ℂ) + s)
    let g := f - c • kernel b
    have gs : g s = 0 := by
      have nb : (b:ℂ) + s ≠ 0 := by
        rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (by linarith)
      simp [g, c, kernel, nb]
    have zg : L g = 0 := by
      refine (dep g (d * (g / d)) ?_).trans (ih pp F df b pb.le vf (g / d))
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl|hu
      · simp [gs]
      have n : u ≠ s := fun h => ns (h ▸ hu)
      have nb : (b:ℂ) + u ≠ 0 := by
        rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt (add_pos pb (pp u hu)))
      have nd : d u ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Complex.ofReal_injective.ne n)) nb
      simp only [Pi.mul_apply, Pi.div_apply]; field_simp
    simpa [g, map_sub, van b mb] using zg

private lemma const_deriv {f g : ℝ → ℝ} (h : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (hn : ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 ≤ g t) (he : f 0 = f 1)
    (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) : g t = 0 := by
  have hm : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun x hx => (h x hx).continuousAt.continuousWithinAt) (f' := g) ?_ ?_
    · intro x hx
      exact (h x (interior_subset hx)).hasDerivWithinAt
    · rwa [interior_Icc]
  have hc : f =ᶠ[nhds t] (fun _ => f 0) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with z hz
    have hz' := Set.Ioo_subset_Icc_self hz
    exact le_antisymm ((hm hz' (Set.right_mem_Icc.mpr zero_le_one) hz'.2).trans_eq he.symm)
      (hm (Set.left_mem_Icc.mpr zero_le_one) hz' hz'.1)
  exact (h t (Set.Ioo_subset_Icc_self ht)).unique
    ((hasDerivAt_const t (f 0)).congr_of_eventuallyEq hc)

section
variable {T : (M I) →ₗ[ℂ] (M J)} {X Y : M I}
  (hx : X.PosDef) (hy : Y.PosDef) (hr : (T X).PosDef) (hs : (T Y).PosDef)

private lemma same_resolvents (hT : IsTwoPositive T) (ht : ∀ A, (T A).trace = A.trace)
    (hxy : X.trace = Y.trace) (he : qRelEntropy X Y = qRelEntropy (T X) (T Y)) :
    ∀ t ∈ Set.Ioo (0:ℝ) 1, pull T (op hr hs (rv t)) = op hx hy (rv t) := by
  let f := fun t => potential hx hy t - potential hr hs t
  let g := fun t => speed hx hy t - speed hr hs t
  have d (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt f (g t) t :=
    (potential_deriv hx hy h).sub (potential_deriv hr hs h)
  have endpoints : f 0 = f 1 := by
    have e : (T X).trace = (T Y).trace := by rw [ht, ht, hxy]
    unfold f
    rw [at_zero, at_zero, at_one hx hy hxy, at_one hr hs e, he, sub_self, sub_self]
  have cmp (t : ℝ) (h : t ∈ Set.Ioo (0:ℝ) 1) :=
    compare hT ht hx hy hr hs h (resolves hx hy (Set.Ioo_subset_Icc_self h))
      (resolves hr hs (Set.Ioo_subset_Icc_self h))
  have diff (t : ℝ) (h : t ∈ Set.Ioo (0:ℝ) 1) :
      t * g t = score X (op hx hy (rv t)) - score (T X) (op hr hs (rv t)) := by
    have hh := Set.Ioo_subset_Icc_self h
    unfold g
    rw [mul_sub, speed_eq hx hy hh, speed_eq hr hs hh, ht]
    ring
  have nn (t : ℝ) (h : t ∈ Set.Ioo (0:ℝ) 1) : 0 ≤ g t :=
    nonneg_of_mul_nonneg_right ((diff t h).symm ▸ sub_nonneg.mpr (cmp t h).1) h.1
  intro t h
  apply (cmp t h).2
  exact sub_eq_zero.mp ((diff t h).symm.trans (by rw [const_deriv d nn endpoints t h, mul_zero]))

private lemma ker_eq {a : ℝ} (ha : 0 < a) :
    kernel a = (((1+a)⁻¹ : ℝ) : ℂ) • rv ((1+a)⁻¹) := by
  funext u
  have hb : 1+a ≠ 0 := by linarith
  have h : den ((1+a)⁻¹) u = (1+a)⁻¹ * (a+u) := by
    unfold den
    field_simp
    ring
  have ne := Complex.ofReal_ne_zero.mpr (inv_ne_zero hb)
  simp only [Pi.smul_apply, smul_eq_mul, kernel, rv, h, Complex.ofReal_mul, Complex.ofReal_add,
    mul_inv, mul_inv_cancel_left₀ ne]

private def ratios {Z W : M I} (hz : Z.PosDef) (hw : W.PosDef) :=
  Finset.univ.image (fun ij : I × I => ratio hz hw ij.1 ij.2)

private lemma mem_ratios (i j : I) : ratio hx hy i j ∈ ratios hx hy :=
  Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩

private lemma positive_ratios {u : ℝ} (hu : u ∈ ratios hx hy) : 0 < u := by
  obtain ⟨⟨i,j⟩, _, rfl⟩ := Finset.mem_image.mp hu
  exact rpos hx hy i j

private lemma same_functions (hT : IsTwoPositive T) (ht : ∀ A, (T A).trace = A.trace)
    (hxy : X.trace = Y.trace) (he : qRelEntropy X Y = qRelEntropy (T X) (T Y)) (f : ℝ → ℂ) :
    pull T (op hr hs f) = op hx hy f := by
  let S := ratios hx hy ∪ ratios hr hs
  let L := (pull T).comp (op hr hs) - op hx hy
  have sp (u : ℝ) (h : u ∈ S) : 0 < u := (Finset.mem_union.mp h).elim
    (positive_ratios hx hy) (positive_ratios hr hs)
  have dep : ∀ f g, (∀ u ∈ S, f u = g u) → L f = L g := by
    intro f g h
    have e := op_congr hx hy (f := f) (g := g) fun i j =>
      h _ (Finset.mem_union_left _ (mem_ratios hx hy i j))
    have e' := op_congr hr hs (f := f) (g := g) fun i j =>
      h _ (Finset.mem_union_right _ (mem_ratios hr hs i j))
    simp only [L, LinearMap.sub_apply, LinearMap.comp_apply, e, e']
  have zero (a : ℝ) (ha : 0 < a) : L (kernel a) = 0 := by
    have h : (1+a)⁻¹ ∈ Set.Ioo (0:ℝ) 1 :=
      ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩
    have e := same_resolvents hx hy hr hs hT ht hxy he _ h
    simp only [ker_eq ha, L, LinearMap.sub_apply, LinearMap.comp_apply, map_smul, e, sub_self, smul_zero]
  exact sub_eq_zero.mp (separate S sp L dep 0 le_rfl zero f)

private lemma phase_log (hp : ∀ t, pull T (op hr hs (phase t)) = op hx hy (phase t)) :
    pull T (op hr hs ell) = op hx hy ell := by
  have d : HasDerivAt (fun t => pull T (op hr hs (phase t)))
      (pull T (Complex.I • op hr hs ell)) (0:ℝ) :=
    ((pull T).restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      (phase_deriv hr hs)
  have d' := (phase_deriv hx hy).congr_of_eventuallyEq (Filter.Eventually.of_forall hp)
  have e := d.unique d'
  rw [map_smul] at e
  exact smul_right_injective _ Complex.I_ne_zero e

end
end PetzEquality

open PetzEquality
theorem solution {I J : Type*}
    [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (T : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ)
    (hT : IsTwoPositive T) (htrace : ∀ B, (T B).trace = B.trace)
    (D1 D2 : Matrix I I ℂ)
    (hD1 : IsDensityMatrix D1) (hD2 : IsDensityMatrix D2)
    (hTD1 : IsDensityMatrix (T D1)) (hTD2 : IsDensityMatrix (T D2))
    (hInvD1 : IsUnit D1) (hInvD2 : IsUnit D2)
    (hInvTD1 : IsUnit (T D1)) (hInvTD2 : IsUnit (T D2)) :
    ((qRelEntropy D1 D2 = qRelEntropy (T D1) (T D2)) ↔
      ∀ t : ℝ, traceAdjoint T (imaginaryPower (T D1) t * imaginaryPower (T D2) (-t)) =
        imaginaryPower D1 t * imaginaryPower D2 (-t)) ∧
    ((qRelEntropy D1 D2 = qRelEntropy (T D1) (T D2)) ↔
      traceAdjoint T (cfc Real.log (T D1) - cfc Real.log (T D2)) =
        cfc Real.log D1 - cfc Real.log D2) := by
  have hx := hD1.1.posDef_iff_isUnit.mpr hInvD1
  have hy := hD2.1.posDef_iff_isUnit.mpr hInvD2
  have hr := hTD1.1.posDef_iff_isUnit.mpr hInvTD1
  have hs := hTD2.1.posDef_iff_isUnit.mpr hInvTD2
  have eq := hD1.2.trans hD2.2.symm
  have eq' := hTD1.2.trans hTD2.2.symm
  have forward := same_functions hx hy hr hs hT htrace eq
  have backward (p : pull T (op hr hs ell) = op hx hy ell) :
      qRelEntropy D1 D2 = qRelEntropy (T D1) (T D2) := by
    rw [entropy hx hy eq, entropy hr hs eq', ← p, score, score, dual]
  constructor
  · constructor
    · intro he t
      rw [← op_phase hr hs, ← op_phase hx hy]
      exact forward he (phase t)
    · intro hp
      apply backward
      apply phase_log hx hy hr hs
      intro t
      rw [op_phase, op_phase]
      exact hp t
  · rw [← op_log hr hs, ← op_log hx hy]
    exact ⟨fun he => forward he ell, backward⟩

end
