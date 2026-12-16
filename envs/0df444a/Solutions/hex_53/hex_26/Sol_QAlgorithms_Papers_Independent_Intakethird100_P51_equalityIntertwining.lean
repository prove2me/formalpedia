-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P51.equalityIntertwining
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T22:27:57.564901+00:00
-- url     : https://prove2.me/submissions/4e855b93-0891-48b9-b41f-12783c8599cf

import Definitions.hex_ff.hex_41.Def_QAlgorithms_Papers_Independent_Intakethird100_P51
import Definitions.hex_03.hex_a5.Def_QAlgorithms_Papers_Independent_Intakethird100_P84
noncomputable section
open Matrix QAlgorithms
open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator MatrixOrder Kronecker
open QAlgorithms.Papers.Independent.Intakethird100.P51
open QAlgorithms.Papers.Independent.Information100.P63 (Mat)
open QAlgorithms.Papers.Independent.Information100.P56 (entropy holevo IsLaw)
open QAlgorithms.Papers.Independent.Information100.P27 (average shannon)
open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy marginalAB channelAdjoint IsSupported)
open QAlgorithms.Papers.Independent.Dependency50.P35 (marginalAC)
open QAlgorithms.Papers.Independent.Gap48.P19 (shannonNats)
open QAlgorithms.Papers.Independent.Gap48.P33 (measurementInformation)
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false

open QAlgorithms.Papers.Independent.Intakethird100.P84
open QAlgorithms.Papers.Independent.Dependency50.P21 (imaginaryPower spectralFunction imaginaryScalar)
open QAlgorithms.Papers.Independent.Renew46.P35 (traceAdjoint)
namespace PetzEquality
attribute [local instance] Classical.propDecidable Classical.decEq
variable {I J : Type*} [Fintype I] [Fintype J]
local notation "M" X => Matrix X X ℂ

-- The computed trace adjoint and its bilinear trace pairing.
private def pull (T : (M I) →ₗ[ℂ] (M J)) : (M J) →ₗ[ℂ] (M I) where
  toFun := traceAdjoint T
  map_add' X Y := by ext; simp [traceAdjoint, Matrix.add_mul]
  map_smul' z X := by ext; simp [traceAdjoint]

private lemma dual (T : (M I) →ₗ[ℂ] (M J)) (X : M I) (B : M J) :
    (X * pull T B).trace = (T X * B).trace := by
  classical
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

private lemma energy_pos {X : M I} (hx : X.PosSemidef) (A : M I) : 0 ≤ energy X A :=
  (Complex.nonneg_iff.mp (hx.conjTranspose_mul_mul_same A).trace_nonneg).1

private lemma contraction {T : (M I) →ₗ[ℂ] (M J)} (hT : IsTwoPositive T)
    (ht : ∀ X, (T X).trace = X.trace) {X : M I} (hx : X.PosSemidef) (B : M J) :
    energy X (pull T B) ≤ energy (T X) B ∧
    energy X (pull T B)ᴴ ≤ energy (T X) Bᴴ := by
  have both (A : M I) (C : M J) :
      (Cᴴ * T (X * A)).trace.re = (T (Aᴴ * X) * C).trace.re ∧
      0 ≤ energy (T X) C - (Cᴴ * T (X * A)).trace.re -
        (T (Aᴴ * X) * C).trace.re + energy X A := by
    obtain ⟨he,hp⟩ := blocks hT hx C A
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

private lemma switch {X : M I} (h : X.PosSemidef) (A W : M I) :
    (Wᴴ * X * A).trace.re = (Aᴴ * X * W).trace.re := by
  rw [← flip, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h.1.eq,
    Matrix.mul_assoc]

private lemma esub {X : M I} (h : X.PosSemidef) (A W : M I) :
    energy X (A-W) = energy X A - 2*(Aᴴ * X * W).trace.re + energy X W := by
  unfold energy
  simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub, Complex.sub_re]
  rw [switch h A W]
  ring

private lemma score_eq {X Y W : M I} {t : ℝ} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hw : Resolves X Y t W) (A : M I) :
    score X A = (1-t) * (Aᴴ * X * W).trace.re + t * (Aᴴᴴ * Y * Wᴴ).trace.re := by
  have eq : (Aᴴᴴ * Y * Wᴴ).trace.re = (Aᴴ * (W * Y)).trace.re := by
    rw [switch hy Wᴴ Aᴴ, conjTranspose_conjTranspose, trace_mul_comm]
  have e := congrArg (fun Z : M I => (Aᴴ * Z).trace.re) hw
  simp only [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, Complex.add_re,
    Complex.real_smul, Complex.re_ofReal_mul] at e
  rw [eq, Matrix.mul_assoc, e, ← flip (Aᴴ * X), conjTranspose_mul, hx.1.eq, conjTranspose_conjTranspose]
  rfl

private lemma optimal {X Y W : M I} {t : ℝ} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hw : Resolves X Y t W) (A : M I) :
    cost X Y t (A-W) = cost X Y t A - 2 * score X A + score X W := by
  have e := score_eq hx hy hw W
  unfold cost
  rw [conjTranspose_sub, esub hx, esub hy, score_eq hx hy hw A, e]
  unfold energy
  ring

private lemma compare {T : (M I) →ₗ[ℂ] (M J)} (hT : IsTwoPositive T)
    (ht : ∀ X, (T X).trace = X.trace) {X Y W : M I} {V : M J}
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (hr : (T X).PosSemidef) (hs : (T Y).PosSemidef)
    {t : ℝ} (ho : t ∈ Set.Ioo (0:ℝ) 1)
    (hw : Resolves X Y t W) (hv : Resolves (T X) (T Y) t V) :
    score (T X) V ≤ score X W := by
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
  exact sub_nonneg.mp ((mul_nonneg h.le nn).trans le)
variable [DecidableEq I] [DecidableEq J]
-- Mixed eigenbasis calculus. The (i,j) coordinate depends on y_j / x_i.
section
variable {X Y : M I} (hx : X.PosSemidef) (hy : Y.PosSemidef)

private def U := (hx.1.eigenvectorUnitary : M I)
private def x := hx.1.eigenvalues

private def ratio (i j : I) := if x hx i = 0 ∨ x hy j = 0 then 1 else x hy j / x hx i
private def weight (i j : I) := if x hx i = 0 then (0 : ℂ) else ((U hx)ᴴ * U hy) i j
private lemma rpos (i j : I) : 0 < ratio hx hy i j := by
  unfold ratio
  split
  · exact one_pos
  next h =>
    push Not at h
    exact div_pos (lt_of_le_of_ne (hy.eigenvalues_nonneg j) h.2.symm)
      (lt_of_le_of_ne (hx.eigenvalues_nonneg i) h.1.symm)
private lemma uu : U hx * (U hx)ᴴ = 1 := Unitary.coe_mul_star_self hx.1.eigenvectorUnitary
private lemma uu' : (U hx)ᴴ * U hx = 1 := Unitary.coe_star_mul_self hx.1.eigenvectorUnitary

private def build : (I → I → ℂ) →ₗ[ℂ] (M I) where
  toFun A := U hx * Matrix.of (fun i j => A i j * weight hx hy i j) * (U hy)ᴴ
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
    ((U hx)ᴴ * op hx hy f * U hy) i j = f (ratio hx hy i j) * weight hx hy i j := by
  change ((U hx)ᴴ * (U hx * Matrix.of (fun i j => f (ratio hx hy i j) * weight hx hy i j) * (U hy)ᴴ) * U hy) i j = _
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


private lemma off (h : IsSupported X Y) {i j : I} (hi : x hx i ≠ 0) (hj : x hy j = 0) :
    ((U hx)ᴴ * U hy) i j = 0 := by
  have yy : Y * U hy = U hy * diagonal (fun j => (x hy j : ℂ)) := by
    have eq : Y = U hy * diagonal (fun j => (x hy j : ℂ)) * (U hy)ᴴ := hy.1.spectral_theorem
    rw [congrArg (fun Z => Z * U hy) eq, Matrix.mul_assoc, uu', Matrix.mul_one]
  have hz : (fun a => U hy a j) ∈ LinearMap.ker Y.mulVecLin := by
    change Y *ᵥ (fun a => U hy a j) = 0
    funext a
    change (Y * U hy) a j = 0
    rw [yy,mul_diagonal,hj,Complex.ofReal_zero,mul_zero]
  have null : X *ᵥ (fun a => U hy a j) = 0 := h hz
  have eq := left hx hy 1 i j
  rw [Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc] at eq
  have z : ((U hx)ᴴ * (X * U hy)) i j = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (congrFun null k)
  exact (mul_eq_zero.mp (eq.symm.trans z)).resolve_left (Complex.ofReal_ne_zero.mpr hi)

private lemma op_one : X * op hx hy (fun _ => 1) = X := by
  apply inj hx hy
  intro i j
  have hh := left hx hy 1 i j
  rw [Matrix.mul_one, Matrix.mul_one] at hh
  rw [left, mixed, one_mul, hh]
  by_cases hz : x hx i = 0 <;> simp [weight,hz]
private def ell (u : ℝ) : ℂ := -(Real.log u : ℂ)
private def phase (s u : ℝ) : ℂ := Complex.exp ((s : ℂ) * ell u * Complex.I)

private lemma log_diag :
    cfc Real.log X = U hx * diagonal (fun i => (Real.log (x hx i) : ℂ)) * (U hx)ᴴ := by
  rw [hx.1.cfc_eq]
  rfl


private lemma op_log (h : IsSupported X Y) :
    X * op hx hy ell = X * (cfc Real.log X - cfc Real.log Y) := by
  apply inj hx hy
  intro i j
  rw [left,left,mixed,log_diag hx, log_diag hy, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
  simp only [Matrix.mul_assoc, uu', Matrix.mul_one]
  simp only [← Matrix.mul_assoc, uu', Matrix.one_mul, mul_diagonal]
  simp only [Matrix.mul_assoc, diagonal_mul]
  by_cases hi : x hx i = 0
  · simp [hi]
  by_cases hj : x hy j = 0
  · simp [weight,hi,off hx hy h hi hj]
  simp only [weight,hi,if_false,ell,ratio,hj,or_self,Real.log_div hj hi,Complex.ofReal_sub]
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

private lemma resolves (h : IsSupported X Y) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (1-t) • (X * op hx hy (rv t)) + t • (op hx hy (rv t) * Y) = X := by
  apply inj hx hy
  intro i j
  have hh := left hx hy 1 i j
  rw [Matrix.mul_one, Matrix.mul_one] at hh
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul,
    Complex.real_smul, left, right, mixed, hh]

  by_cases hi : x hx i = 0
  · simp [weight,hi]
  by_cases hj : x hy j = 0
  · simp [weight,hi,off hx hy h hi hj]
  rw [weight,if_neg hi]
  have hn : (den t (ratio hx hy i j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (den_pos ht (rpos hx hy i j)).ne'
  have he : (den t (ratio hx hy i j) : ℂ) * x hx i =
      ((1-t : ℝ) : ℂ) * x hx i + (t : ℂ) * x hy j := by
    have ne := Complex.ofReal_ne_zero.mpr hi
    simp only [den, ratio, hi,hj,or_self,if_false, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div]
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
  rw [map_smul, map_sub] at eq
  have e := congrArg (score X) eq
  simp only [score, Matrix.mul_smul, Matrix.mul_sub, op_one, trace_smul, trace_sub, Matrix.mul_one,
    Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at e
  exact e

private lemma at_zero : potential hx hy 0 = 0 := by
  have eq : path 0 = 0 := by funext u; simp [path, den]
  simp [potential, eq, score]


private lemma score_end (h : IsSupported X Y) :
    (relativeEntropy X Y).toReal = score X (op hx hy ell) := by
  have xx : cfc (fun x : ℝ => x * Real.log x) X = X * cfc Real.log X := by
    rw [hx.1.cfc_eq, hx.1.cfc_eq]
    conv => rhs; lhs; rw [hx.1.spectral_theorem]
    simp only [Matrix.IsHermitian.cfc, ← map_mul, diagonal_mul_diagonal]
    congr 2
    ext i
    simp

  rw [relativeEntropy, if_pos h, EReal.toReal_coe, xx, score, op_log hx hy h, Matrix.mul_sub]

private lemma at_one (h : IsSupported X Y) : potential hx hy 1 = (relativeEntropy X Y).toReal := by
  have eq : path 1 = ell := by funext u; simp [path, den, ell]
  rw [potential, eq, score_end hx hy h]

end

section
variable {T : (M I) →ₗ[ℂ] (M J)} {X Y : M I}
  (hx : X.PosSemidef) (hy : Y.PosSemidef) (hr : (T X).PosSemidef) (hs : (T Y).PosSemidef)


include hx hy hr hs in
private lemma dpi2 (hT : IsTwoPositive T) (ht : ∀ A, (T A).trace = A.trace)
    (hxy : IsSupported X Y) (hrs : IsSupported (T X) (T Y)) :
    (relativeEntropy (T X) (T Y)).toReal ≤ (relativeEntropy X Y).toReal := by
  let f := fun t => potential hx hy t - potential hr hs t
  let g := fun t => speed hx hy t - speed hr hs t
  have d (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt f (g t) t :=
    (potential_deriv hx hy h).sub (potential_deriv hr hs h)
  have cmp (t : ℝ) (h : t ∈ Set.Ioo (0:ℝ) 1) :=
    compare hT ht hx hy hr hs h (resolves hx hy hxy (Set.Ioo_subset_Icc_self h))
      (resolves hr hs hrs (Set.Ioo_subset_Icc_self h))
  have diff (t : ℝ) (h : t ∈ Set.Ioo (0:ℝ) 1) :
      t * g t = score X (op hx hy (rv t)) - score (T X) (op hr hs (rv t)) := by
    have hh := Set.Ioo_subset_Icc_self h
    unfold g
    rw [mul_sub, speed_eq hx hy hh, speed_eq hr hs hh, ht]
    ring
  have nn (t : ℝ) (h : t ∈ Set.Ioo (0:ℝ) 1) : 0 ≤ g t :=
    nonneg_of_mul_nonneg_right ((diff t h).symm ▸ sub_nonneg.mpr (cmp t h)) h.1

  have hm : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun x hx => (d x hx).continuousAt.continuousWithinAt) (f' := g) ?_ ?_
    · intro x hx
      exact (d x (interior_subset hx)).hasDerivWithinAt
    · rwa [interior_Icc]
  have e := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  rw [show f 0 = 0 by simp [f,at_zero], show f 1 = _ - _ from rfl, at_one hx hy hxy,
    at_one hr hs hrs] at e
  exact sub_nonneg.mp e
end
variable {A B C K : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype K]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]
-- A Kraus map as a linear map, including its two-dimensional amplification.
private def channel (E : K → Matrix B A ℂ) : Mat A →ₗ[ℂ] Mat B where
  toFun := krausApply E
  map_add' X Y := by simp [krausApply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' z X := by simp [krausApply, Finset.smul_sum]

private lemma tp {E : K → Matrix B A ℂ} (he : IsKrausFamily E) (X : Mat A) :
    (channel E X).trace = X.trace := by
  change (∑ k, E k * X * (E k)ᴴ).trace = _
  simp only [Matrix.trace_sum, trace_mul_cycle (E _) X _]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, he, Matrix.one_mul]

private lemma psd (E : K → Matrix B A ℂ) {X : Mat A} (h : X.PosSemidef) :
    (channel E X).PosSemidef :=
  posSemidef_sum _ (fun k _ => h.mul_mul_conjTranspose_same (E k))

private lemma two (E : K → Matrix B A ℂ) : IsTwoPositive (channel E) := by
  intro X hx
  let F (k : K) : Matrix (Fin 2 × B) (Fin 2 × A) ℂ :=
    of fun i j => if i.1 = j.1 then E k i.2 j.2 else 0
  have eq : idTensorSuperop (R := Fin 2) (channel E) X = ∑ k, F k * X * (F k)ᴴ := by
    ext ⟨a,i⟩ ⟨b,j⟩
    change krausApply E (Matrix.of (fun i j => X (a,i) (b,j))) i j = _
    fin_cases b <;>
      simp [krausApply, Matrix.mul_apply, Matrix.sum_apply,
      Fintype.sum_prod_type, F, ite_mul]
  rw [eq]
  exact posSemidef_sum _ fun k _ => hx.mul_mul_conjTranspose_same (F k)
private lemma null (E : K → Matrix B A ℂ) {X : Mat A} (h : X.PosSemidef) (v : B → ℂ) :
    channel E X *ᵥ v = 0 ↔ ∀ k, X *ᵥ ((E k)ᴴ *ᵥ v) = 0 := by
  have e : star v ⬝ᵥ (channel E X *ᵥ v) =
      ∑ k, star ((E k)ᴴ *ᵥ v) ⬝ᵥ (X *ᵥ ((E k)ᴴ *ᵥ v)) := by
    change star v ⬝ᵥ ((∑ k, E k * X * (E k)ᴴ) *ᵥ v) = _
    rw [Matrix.sum_mulVec, dotProduct_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec, vecMul_vecMul]
  rw [← (psd E h).dotProduct_mulVec_zero_iff, e,
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ => h.dotProduct_mulVec_nonneg _)]

  simp only [h.dotProduct_mulVec_zero_iff, Finset.mem_univ, forall_true_left]

private lemma dpi {E : K → Matrix B A ℂ} (he : IsKrausFamily E)
    {X Y : Mat A} (hx : X.PosSemidef) (hy : Y.PosSemidef) (h : IsSupported X Y) :
    IsSupported (channel E X) (channel E Y) ∧
    (relativeEntropy (channel E X) (channel E Y)).toReal ≤ (relativeEntropy X Y).toReal := by
  have m : IsSupported (channel E X) (channel E Y) := by
    intro v hv
    exact (null E hx v).mpr (fun k => h ((null E hy v).mp hv k))
  exact ⟨m, dpi2 hx hy (psd E hx) (psd E hy) (two E) (tp he) h m⟩
end PetzEquality
open PetzEquality


namespace PetzEquality
open Filter Topology
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "M" X => Matrix X X ℂ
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
  (hx : X.PosSemidef) (hy : Y.PosSemidef) (hr : (T X).PosSemidef) (hs : (T Y).PosSemidef)


include hx hy hr hs in
private lemma opt_eq (hT : IsTwoPositive T) (ht : ∀ A, (T A).trace = A.trace)
    (hxy : IsSupported X Y) (hrs : IsSupported (T X) (T Y))

    (he : (relativeEntropy (T X) (T Y)).toReal = (relativeEntropy X Y).toReal) :
    ∀ t ∈ Set.Ioo (0:ℝ) 1, score X (op hx hy (rv t)) = score (T X) (op hr hs (rv t)) := by
  let f := fun t => potential hx hy t - potential hr hs t
  let g := fun t => speed hx hy t - speed hr hs t
  have d (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt f (g t) t :=
    (potential_deriv hx hy h).sub (potential_deriv hr hs h)
  have cmp (t : ℝ) (h : t ∈ Set.Ioo (0:ℝ) 1) :=
    compare hT ht hx hy hr hs h (resolves hx hy hxy (Set.Ioo_subset_Icc_self h))
      (resolves hr hs hrs (Set.Ioo_subset_Icc_self h))
  have diff (t : ℝ) (h : t ∈ Set.Ioo (0:ℝ) 1) :
      t * g t = score X (op hx hy (rv t)) - score (T X) (op hr hs (rv t)) := by
    have hh := Set.Ioo_subset_Icc_self h
    unfold g
    rw [mul_sub, speed_eq hx hy hh, speed_eq hr hs hh, ht]
    ring
  have nn (t : ℝ) (h : t ∈ Set.Ioo (0:ℝ) 1) : 0 ≤ g t :=
    nonneg_of_mul_nonneg_right ((diff t h).symm ▸ sub_nonneg.mpr (cmp t h)) h.1

  have endpoints : f 0 = f 1 := by
    unfold f
    rw [at_zero, at_zero, at_one hx hy hxy, at_one hr hs hrs, he, sub_self, sub_self]
  intro t h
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

private def ratios {Z W : M I} (hz : Z.PosSemidef) (hw : W.PosSemidef) :=
  Finset.univ.image (fun ij : I × I => ratio hz hw ij.1 ij.2)

private lemma mem_ratios (i j : I) : ratio hx hy i j ∈ ratios hx hy :=
  Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩

private lemma positive_ratios {u : ℝ} (hu : u ∈ ratios hx hy) : 0 < u := by
  obtain ⟨⟨i,j⟩, _, rfl⟩ := Finset.mem_image.mp hu
  exact rpos hx hy i j


end

variable {A B K : Type} [Fintype A] [Fintype B] [Fintype K]
  [DecidableEq A] [DecidableEq B]

private lemma each_zero {Y : Mat A} (hy : Y.PosSemidef) (D : K → Matrix B A ℂ)
    (hz : (∑ k, D k * Y * (D k)ᴴ).trace.re = 0) (k : K) : D k * Y = 0 := by
  have p k := hy.mul_mul_conjTranspose_same (D k)
  rw [trace_sum,Complex.re_sum, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => (Complex.nonneg_iff.mp (p i).trace_nonneg).1)] at hz
  have z := (p k).trace_eq_zero_iff.mp (Complex.ext (hz k (Finset.mem_univ _))
    (Complex.nonneg_iff.mp (p k).trace_nonneg).2.symm)
  have u : Y * (D k)ᴴ = 0 := by
    ext i j
    let a := fun i => (D k)ᴴ i j
    have e : star a ⬝ᵥ (Y *ᵥ a) = 0 := by
      rw [dotProduct_mulVec]
      have h : star a = D k j := by ext; simp [a]
      rw [h]
      exact congrArg (fun Z : Mat B => Z j j) z
    exact congrFun ((hy.dotProduct_mulVec_zero_iff a).mp e) i
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose,hy.1.eq,conjTranspose_zero]
    using congrArg conjTranspose u

private lemma align {E : K → Matrix B A ℂ} (he : IsKrausFamily E)
    {X Y W : Mat A} {V : Mat B} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    {t : ℝ} (ho : t ∈ Set.Ioo (0:ℝ) 1) (hw : Resolves X Y t W)
    (hv : Resolves (channel E X) (channel E Y) t V)
    (same : score X W = score (channel E X) V) (k : K) :
    V * E k * Y = E k * W * Y := by
  let T := channel E
  let P := pull T V
  let D i := V * E i - E i * W
  have expand : ∑ i, D i * Y * (D i)ᴴ =
      V * T Y * Vᴴ - V * T (Y * Wᴴ) - T (W * Y) * Vᴴ + T (W * Y * Wᴴ) := by
    change _ = V * krausApply E Y * Vᴴ - V * krausApply E (Y * Wᴴ) -
      krausApply E (W * Y) * Vᴴ + krausApply E (W * Y * Wᴴ)
    simp only [D,krausApply,Matrix.mul_sum,Matrix.sum_mul,← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib,conjTranspose_sub,conjTranspose_mul,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.mul_assoc]
    apply Finset.sum_congr rfl
    intro i _
    abel
  have starT (Z : Mat A) : (T Z)ᴴ = T Zᴴ := by
    change (krausApply E Z)ᴴ = krausApply E Zᴴ
    simp [krausApply,conjTranspose_sum,Matrix.mul_assoc]
  have b : (T (W * Y) * Vᴴ).trace.re = (V * T (Y * Wᴴ)).trace.re := by
    rw [← flip,conjTranspose_mul,starT,conjTranspose_mul,hy.1.eq,conjTranspose_conjTranspose]
  have a : (V * T (Y * Wᴴ)).trace.re = (P * Y * Wᴴ).trace.re := by
    rw [trace_mul_comm,← dual,trace_mul_comm,← Matrix.mul_assoc]
  have e : score X P = score (T X) V := congrArg Complex.re (dual T X V)
  have c : score (T X) V = cost (T X) (T Y) t V := score_eq (psd E hx) (psd E hy) hv V
  have u := optimal hx hy hw P
  rw [e] at u
  have f := mul_le_mul_of_nonneg_left (contraction (two E) (tp he) hx V).1 (sub_nonneg.mpr ho.2.le)
  have g := mul_nonneg (sub_nonneg.mpr ho.2.le) (energy_pos hx (P-W))
  have z : (∑ i, D i * Y * (D i)ᴴ).trace.re = 0 := by
    rw [expand, trace_add,trace_sub,trace_sub,Complex.add_re,Complex.sub_re,Complex.sub_re,
      b,a,show (T (W*Y*Wᴴ)).trace = _ from tp he _]
    have n : 0 ≤ (∑ i, D i * Y * (D i)ᴴ).trace.re :=
      (Complex.nonneg_iff.mp (posSemidef_sum _ (fun i _ =>
        hy.mul_mul_conjTranspose_same (D i))).trace_nonneg).1
    rw [expand, trace_add,trace_sub,trace_sub,Complex.add_re,Complex.sub_re,Complex.sub_re,
      b,a,show (T (W*Y*Wᴴ)).trace = _ from tp he _] at n
    refine le_antisymm (le_of_mul_le_mul_left ?_ ho.1) n
    unfold cost at u c
    rw [conjTranspose_sub, esub hy] at u
    change (1-t) * energy X P ≤ (1-t) * energy (T X) V at f
    change score X W = score (T X) V at same
    unfold energy at *
    simp only [conjTranspose_conjTranspose] at *
    linarith
  have q := each_zero hy D z k
  exact sub_eq_zero.mp ((Matrix.sub_mul _ _ _).symm.trans q)
private lemma inter {E : K → Matrix B A ℂ} (he : IsKrausFamily E)
    {X Y : Mat A} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hxy : IsSupported X Y)
    (same : (relativeEntropy (channel E X) (channel E Y)).toReal = (relativeEntropy X Y).toReal)
    (k : K) (f : ℝ → ℂ) :
    op (psd E hx) (psd E hy) f * E k * Y = E k * op hx hy f * Y := by
  have hr := psd E hx
  have hs := psd E hy
  have hrs := (dpi he hx hy hxy).1
  let S := ratios hx hy ∪ ratios hr hs
  let L : (ℝ → ℂ) →ₗ[ℂ] Matrix B A ℂ := {
    toFun := fun g => op hr hs g * E k * Y - E k * op hx hy g * Y
    map_add' := by intros; simp only [map_add,Matrix.add_mul,Matrix.mul_add]; abel
    map_smul' := by intros; simp [smul_sub] }
  have sp (u : ℝ) (h : u ∈ S) : 0 < u := (Finset.mem_union.mp h).elim
    (positive_ratios hx hy) (positive_ratios hr hs)
  have dep : ∀ f g, (∀ u ∈ S, f u = g u) → L f = L g := by
    intro f g h
    have a := op_congr hx hy (f := f) (g := g) fun i j =>
      h _ (Finset.mem_union_left _ (mem_ratios hx hy i j))
    have b := op_congr hr hs (f := f) (g := g) fun i j =>
      h _ (Finset.mem_union_right _ (mem_ratios hr hs i j))
    change op hr hs f * E k * Y - E k * op hx hy f * Y = op hr hs g * E k * Y - E k * op hx hy g * Y
    rw [a,b]
  have zero (a : ℝ) (ha : 0 < a) : L (kernel a) = 0 := by
    have h : (1+a)⁻¹ ∈ Set.Ioo (0:ℝ) 1 :=
      ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩
    have e := opt_eq hx hy hr hs (two E) (tp he) hxy hrs same _ h
    have hh := Set.Ioo_subset_Icc_self h
    have y := align he hx hy h (resolves hx hy hxy hh) (resolves hr hs hrs hh) e k
    rw [ker_eq ha,map_smul, show L (rv ((1+a)⁻¹)) = 0 from sub_eq_zero.mpr y,smul_zero]
  exact sub_eq_zero.mp (separate S sp L dep 0 le_rfl zero f)

end PetzEquality
namespace PetzEquality
variable {A B K : Type} [Fintype A] [Fintype B] [Fintype K]
  [DecidableEq A] [DecidableEq B]

private lemma full_log {X Y : Mat A} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (h : IsSupported X Y) (h' : IsSupported Y X) :
    op hx hy ell = logMatrix X - logMatrix Y := by
  unfold logMatrix
  apply inj hx hy
  intro i j
  rw [mixed,log_diag hx, log_diag hy, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
  simp only [Matrix.mul_assoc, uu', Matrix.mul_one]
  simp only [← Matrix.mul_assoc, uu', Matrix.one_mul, mul_diagonal]
  simp only [Matrix.mul_assoc, diagonal_mul]
  by_cases hi : x hx i = 0
  · by_cases hj : x hy j = 0
    · simp [weight,hi,hj]
    have eq := off hy hx h' hj hi
    have e : ((U hx)ᴴ * U hy) i j = 0 := by
      have u := congrArg star eq
      simpa only [← conjTranspose_apply,conjTranspose_mul,conjTranspose_conjTranspose,star_zero] using u
    simp [weight,hi,e]
  by_cases hj : x hy j = 0
  · simp [weight,hi,off hx hy h hi hj]
  simp only [weight,hi,if_false,ell,ratio,hj,or_self,Real.log_div hj hi,Complex.ofReal_sub]
  ring

private lemma inter_log {E : K → Matrix B A ℂ} (he : IsKrausFamily E)
    {X Y : Mat A} (hx : X.PosDef) (hy : Y.PosDef)
    (same : (relativeEntropy (channel E X) (channel E Y)).toReal = (relativeEntropy X Y).toReal)
    (k : K) :
    (logMatrix (channel E X) - logMatrix (channel E Y)) * E k = E k * (logMatrix X - logMatrix Y) := by
  have sup {R S : Mat A} (hs : S.PosDef) : IsSupported R S := by
    unfold IsSupported
    rw [LinearMap.ker_eq_bot.mpr (mulVec_injective_iff_isUnit.mpr hs.isUnit)]
    exact bot_le
  have h := inter he hx.posSemidef hy.posSemidef (sup hy) same k ell
  rw [full_log _ _ (sup hy) (sup hx),full_log _ _ (dpi he hx.posSemidef hy.posSemidef (sup hy)).1
    (dpi he hy.posSemidef hx.posSemidef (sup hx)).1] at h
  have e := congrArg (fun T : Matrix B A ℂ => T * Y⁻¹) h
  simpa only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hy.isUnit),Matrix.mul_one] using e

private lemma log_sub (X Y : Mat A) : (logMatrix X - logMatrix Y)ᴴ = logMatrix X - logMatrix Y := by
  have h (Z : Mat A) : (logMatrix Z).IsHermitian := cfc_predicate _ _
  rw [conjTranspose_sub,(h _).eq,(h _).eq]
end PetzEquality
theorem solution {A B K : Type}
    [Fintype A] [Fintype B] [Fintype K]
    [DecidableEq A] [DecidableEq B] [DecidableEq K]
    [Nonempty A] [Nonempty B] [Nonempty K] (Phi : Superop A B) (hPhi : IsChannel Phi) (rho gamma : Mat A)
    (hr : FaithfulDensity rho) (hg : FaithfulDensity gamma)
    (he : (relativeEntropy (Phi rho) (Phi gamma)).toReal = (relativeEntropy rho gamma).toReal) :
    let D := logMatrix rho - logMatrix gamma
    let L := logMatrix (Phi rho) - logMatrix (Phi gamma)
    Phi D = Phi 1 * L ∧ Phi D = L * Phi 1 ∧
    ∀ F : K → Matrix B A ℂ, IsKrausFamily F → (∀ X, Phi X = krausApply F X) →
      (krausV F * (krausV F)ᴴ) * Matrix.kronecker L (1 : Mat K) =
        Matrix.kronecker L (1 : Mat K) * (krausV F * (krausV F)ᴴ) := by
  let D := logMatrix rho - logMatrix gamma
  let L := logMatrix (Phi rho) - logMatrix (Phi gamma)
  have alg {J : Type} [Fintype J] {F : J → Matrix B A ℂ}
      (hf : IsKrausFamily F) (hp : ∀ X, Phi X = krausApply F X) (k : J) :
      L * F k = F k * D := by
    have ep : Phi = (channel F : Superop A B) := funext hp
    unfold L
    rw [ep]
    rw [ep] at he
    exact inter_log hf hr.1 hg.1 he k
  have alg' {J : Type} [Fintype J] {F : J → Matrix B A ℂ}
      (hf : IsKrausFamily F) (hp : ∀ X, Phi X = krausApply F X) (k : J) :
      (F k)ᴴ * L = D * (F k)ᴴ := by
    have t := congrArg conjTranspose (alg hf hp k)
    simpa only [conjTranspose_mul, L,D,log_sub] using t
  obtain ⟨m,E,h,hp⟩ := hPhi
  change Phi D = Phi 1 * L ∧ Phi D = L * Phi 1 ∧ _
  refine ⟨?_,?_,?_⟩
  · rw [hp,hp]
    simp only [krausApply, Matrix.mul_one, Matrix.sum_mul,Matrix.mul_assoc, alg' h hp]
  · rw [hp,hp]
    simp only [krausApply,Matrix.mul_one,Matrix.mul_sum,← Matrix.mul_assoc,alg h hp]
  intro F hf he'
  let V := krausV F
  let P := L ⊗ₖ (1 : Mat K)
  have v : P * V = V * D := by
    ext ⟨b,k⟩ i
    have e := congrArg (fun Z : Matrix B A ℂ => Z b i) (alg hf he' k)
    simpa [P,V,krausV,Matrix.mul_apply, Fintype.sum_prod_type,Matrix.one_apply] using e
  have ph : Pᴴ = P := by simp only [P,conjTranspose_kronecker,conjTranspose_one,L,log_sub]
  have u := congrArg conjTranspose v
  rw [conjTranspose_mul,conjTranspose_mul,ph,show Dᴴ = D from log_sub _ _] at u
  change V * Vᴴ * P = P * (V * Vᴴ)
  rw [Matrix.mul_assoc,u,← Matrix.mul_assoc,← v,Matrix.mul_assoc]

end
