-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P51.inequalityEquivalences
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T22:23:52.50703+00:00
-- url     : https://prove2.me/submissions/b270a3f9-9d89-49e4-ba71-e5103f3777d2

import Definitions.hex_ff.hex_41.Def_QAlgorithms_Papers_Independent_Intakethird100_P51
import Definitions.hex_03.hex_a5.Def_QAlgorithms_Papers_Independent_Intakethird100_P84
import Theorems.hex_84.hex_6b.Thm_QAlgorithms_Papers_Independent_Claimed50_P12_backgroundSSA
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

open QAlgorithms.Papers.Independent.Claimed50.P12 (cmi backgroundSSA)

private lemma bits {I : Type} [Fintype I] [DecidableEq I] (X : Mat I) :
    entropy X = vnEntropy X * Real.log 2 := by
  have hn : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have eq : cfc (fun x : ℝ => x * Real.log x) X =
      (Real.log 2 : ℂ) • cfc (fun x : ℝ => x * Real.logb 2 x) X := by
    by_cases h : X.IsHermitian
    · rw [h.cfc_eq, h.cfc_eq]
      change (_ * diagonal (fun i => ((h.eigenvalues i * Real.log (h.eigenvalues i) : ℝ) : ℂ)) * _ : Mat I) =
        _ • (_ * diagonal (fun i => ((h.eigenvalues i * Real.logb 2 (h.eigenvalues i) : ℝ) : ℂ)) * _ : Mat I)
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst j
        simp only [diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, Real.logb, ← Complex.ofReal_mul]
        apply congrArg Complex.ofReal
        field_simp
      simp [hij]
    have hh : ¬ IsSelfAdjoint X := h
    rw [cfc_apply_of_not_predicate _ hh, cfc_apply_of_not_predicate _ hh, smul_zero]
  rw [entropy, eq, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, vnEntropy, mul_comm, neg_mul]

private lemma generalSSA {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [Nonempty A] [Nonempty B] [Nonempty C]
    (X : Mat (A × B × C)) (h : IsDensityMatrix X) : 0 ≤ ssaGap X := by
  have k := mul_nonneg (backgroundSSA X h) (Real.log_pos (show (1:ℝ) < 2 by norm_num)).le
  unfold cmi at k
  simp only [ssaGap,bits]
  linarith
variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
  [DecidableEq A] [DecidableEq B]

private lemma mix_pos {w : J → ℝ} (hw : IsLaw w) {X : J → Mat A}
    (hx : ∀ j, (X j).PosSemidef) : (average w X).PosSemidef :=
  posSemidef_sum _ fun j _ => (hx j).smul
    (show 0 ≤ (w j : ℂ) from Complex.nonneg_iff.mpr ⟨hw.1 j,rfl⟩)

private lemma mix_null {w : J → ℝ} (hw : IsLaw w) {X : J → Mat A}
    (hx : ∀ j, (X j).PosSemidef) (v : A → ℂ) :
    average w X *ᵥ v = 0 ↔ ∀ j, 0 < w j → X j *ᵥ v = 0 := by
  have cn (j) : 0 ≤ (w j : ℂ) := Complex.nonneg_iff.mpr ⟨hw.1 j,rfl⟩
  rw [← (mix_pos hw hx).dotProduct_mulVec_zero_iff, average, Matrix.sum_mulVec, dotProduct_sum]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (cn j) ((hx j).dotProduct_mulVec_nonneg _))]
  constructor
  · intro e j hj
    exact ((hx j).dotProduct_mulVec_zero_iff v).mp
      ((mul_eq_zero.mp (e j (Finset.mem_univ _))).resolve_left (Complex.ofReal_ne_zero.mpr hj.ne'))
  intro h j _
  rcases (hw.1 j).eq_or_lt with e|e
  · simp [← e]
  simp [h j e]

private lemma mix_sup {w : J → ℝ} (hw : IsLaw w) {X : J → Mat A}
    (hx : ∀ j, (X j).PosSemidef) (j : J) (hj : 0 < w j) :
    IsSupported (X j) (average w X) := by
  intro v hv
  exact (mix_null hw hx v).mp hv j hj

private lemma mix_rel {w : J → ℝ} (hw : IsLaw w) {X : J → Mat A}
    (hx : ∀ j, (X j).PosSemidef) :
    entropy (average w X) - ∑ j, w j * entropy (X j) =
    ∑ j, w j * (relativeEntropy (X j) (average w X)).toReal := by
  let R := average w X
  let L := cfc Real.log R
  have ee : cfc (fun x : ℝ => x * Real.log x) R = R * L := by
    have h := mix_pos hw hx
    unfold L R
    rw [h.1.cfc_eq, h.1.cfc_eq]
    conv => rhs; lhs; rw [h.1.spectral_theorem]
    simp only [Matrix.IsHermitian.cfc, ← map_mul, diagonal_mul_diagonal]
    congr 2
    ext i
    simp
  have e (j) : w j * (relativeEntropy (X j) R).toReal =
      -(w j * entropy (X j)) - w j * (X j * L).trace.re := by
    rcases (hw.1 j).eq_or_lt with hj|hj
    · simp [← hj]
    rw [relativeEntropy, if_pos (mix_sup hw hx j hj), EReal.toReal_coe, trace_sub, Complex.sub_re]
    unfold entropy L
    ring
  have t : entropy R = -∑ j, w j * (X j * L).trace.re := by
    rw [entropy, ee]
    simp only [R, average, Matrix.sum_mul, Matrix.smul_mul, trace_sum, Complex.re_sum,
      trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  change entropy R - _ = ∑ j, w j * (relativeEntropy (X j) R).toReal
  simp only [e, Finset.sum_sub_distrib, Finset.sum_neg_distrib, t]
  ring

private lemma xc {X Y : Mat A} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (h : IsSupported X Y) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (Z : Mat A) :
    2 * score X Z - cost X Y t Z ≤ score X (op hx hy (rv t)) := by
  let W := op hx hy (rv t)
  have p : 0 ≤ cost X Y t (Z-W) := add_nonneg
    (mul_nonneg (sub_nonneg.mpr ht.2) (energy_pos hx _))
    (mul_nonneg ht.1 (energy_pos hy _))
  rw [optimal hx hy (resolves hx hy h ht)] at p
  linarith

private lemma mix_score (w : J → ℝ) (X Y : J → Mat A) (Z : Mat A) (t : ℝ) :
    2 * score (average w X) Z - cost (average w X) (average w Y) t Z =
      ∑ j, w j * (2 * score (X j) Z - cost (X j) (Y j) t Z) := by
  simp only [cost,energy,score,average,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,
    Matrix.smul_mul,trace_sum,Complex.re_sum,trace_smul,smul_eq_mul,Complex.re_ofReal_mul,
    Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma mixJC (w : J → ℝ) (hw : IsLaw w) (X Y : J → Mat A)
    (hx : ∀ j, (X j).PosSemidef) (hy : ∀ j, (Y j).PosSemidef)
    (h : ∀ j, IsSupported (X j) (Y j)) :
    IsSupported (average w X) (average w Y) ∧
    (relativeEntropy (average w X) (average w Y)).toReal ≤
      ∑ j, w j * (relativeEntropy (X j) (Y j)).toReal := by
  have hab : IsSupported (average w X) (average w Y) := by
    intro v hv
    exact (mix_null hw hx v).mpr fun j hj => h j ((mix_null hw hy v).mp hv j hj)
  refine ⟨hab,?_⟩
  have a := mix_pos hw hx
  have b := mix_pos hw hy
  let f := fun t => (∑ j, w j * potential (hx j) (hy j) t) - potential a b t
  let g := fun t => (∑ j, w j * speed (hx j) (hy j) t) - speed a b t
  have d (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt f (g t) t := by
    refine HasDerivAt.sub ?_ (potential_deriv a b ht)
    exact HasDerivAt.fun_sum (fun j _ => (potential_deriv (hx j) (hy j) ht).const_mul (w j))
  have nn (t : ℝ) (ho : t ∈ Set.Ioo (0:ℝ) 1) : 0 ≤ g t := by
    have ht := Set.Ioo_subset_Icc_self ho
    let Z := op a b (rv t)
    have eq : score (average w X) Z = cost (average w X) (average w Y) t Z :=
      score_eq a b (resolves a b hab ht) Z
    have le : score (average w X) Z ≤ ∑ j, w j * score (X j) (op (hx j) (hy j) (rv t)) := by
      calc
        _ = 2 * score (average w X) Z - cost (average w X) (average w Y) t Z := by linarith
        _ = _ := mix_score w X Y Z t
        _ ≤ _ := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (xc (hx j) (hy j) (h j) ht Z) (hw.1 j)
    apply nonneg_of_mul_nonneg_right _ ho.1
    have tr : (average w X).trace.re = ∑ j, w j * (X j).trace.re := by
      simp [average,Matrix.trace_sum,Complex.re_sum,Complex.re_ofReal_mul]
    unfold g
    rw [mul_sub,Finset.mul_sum,speed_eq a b ht,tr]
    simp_rw [mul_left_comm t (w _), speed_eq _ _ ht, mul_sub, Finset.sum_sub_distrib]
    unfold Z at le
    linarith
  have hm : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun x hx => (d x hx).continuousAt.continuousWithinAt) (f' := g) ?_ ?_
    · intro x hx
      exact (d x (interior_subset hx)).hasDerivWithinAt
    · rwa [interior_Icc]
  have e := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have en (j) := at_one (hx j) (hy j) (h j)
  simpa only [f,at_zero,mul_zero,Finset.sum_const_zero,sub_zero,at_one a b hab,en,
    sub_nonneg] using e

private def discardLeft (A B : Type) [DecidableEq A] [DecidableEq B] (a : A) : Matrix B (A × B) ℂ :=
  of fun i p => if (a,i) = p then 1 else 0

private lemma left_tp : IsKrausFamily (discardLeft A B) := by
  unfold IsKrausFamily
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases e : i = k <;> by_cases f : j = l <;>
    simp [Matrix.sum_apply, Matrix.mul_apply, discardLeft, Matrix.one_apply, ite_mul, ite_and, e, f] <;> grind

private lemma left_val (X : Mat (A × B)) : channel (discardLeft A B) X = traceLeft X := by
  ext i j
  change krausApply (discardLeft A B) X i j = _
  simp [krausApply,traceLeft,Matrix.sum_apply,Matrix.mul_apply,discardLeft,
    Fintype.sum_prod_type,ite_mul,ite_and]

theorem solution :
    (MONO → MPT) ∧ (MPT ↔ SSA) ∧ (SSA ↔ JC) ∧ (MPT → MONO) := by
  have mo : MONO := by
    intro n m T ht X Y hx hy hs
    obtain ⟨k,E,he,hphi⟩ := ht
    rw [hphi,hphi]
    exact dpi he hx hy hs
  have mp : MPT := by
    intro n m X Y hx hy hs
    rw [← left_val, ← left_val]
    exact dpi left_tp hx hy hs
  have sa : SSA := fun _ _ _ X h => generalSSA X h
  have jc : JC := fun _ _ w hw X Y h =>
    mixJC w hw X Y (fun j => (h j).1) (fun j => (h j).2.1) (fun j => (h j).2.2)
  exact ⟨fun _ => mp,iff_of_true mp sa,iff_of_true sa jc,fun _ => mo⟩

end
