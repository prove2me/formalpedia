-- Prove2me | solution 1 for PurifMetrology.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:05:34.902709+00:00
-- url     : https://prove2.me/submissions/e2c754c6-ac0c-4968-90de-803a6ed2b006

import Mathlib
import Definitions.hex_15.hex_ee.Def_PurifMetrology_hcrb
import Definitions.hex_ad.hex_ee.Def_PurifMetrology_Regularity
import Definitions.hex_32.hex_60.Def_PurifMetrology_paramC

namespace ZhouTrace
open Matrix
variable {m d r : ℕ}

/-- Summing over the environment contracts the two columns of the unitary. -/
theorem traceColumns (U : Matrix.unitaryGroup (Fin r) ℂ) (X Y : Fin r → ℂ) :
    (∑ c, (∑ j, X j * U.val c j) * star (∑ k, Y k * U.val c k)) =
    ∑ j, X j * star (Y j) := by
  simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun j => ?_
  rw [Finset.sum_comm]
  trans ∑ k, (X k * star (Y j)) * ((1 : Matrix (Fin r) (Fin r) ℂ) j k)
  · rw [← Matrix.UnitaryGroup.star_mul_self U]
    refine Fintype.sum_congr _ _ fun k => ?_
    simp only [Matrix.mul_apply, Matrix.star_apply, Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun c => ?_
    ring
  · simp [Matrix.one_apply]

open PurifMetrology
variable {S : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {θ : EuclideanSpace ℝ (Fin m)}

/-- The marginal of the purification is independent of the environmental unitary. -/
theorem partialTrace (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (U : Matrix.unitaryGroup (Fin r) ℂ) (a b : Fin d) :
    (∑ c, purU hrd lam e θ U (a,c) * star (purU hrd lam e θ U (b,c))) = ρ θ a b := by
  let X (x : Fin d) (j : Fin r) :=
    (Real.sqrt (lam (Fin.castLE hrd j) θ) : ℂ) * e (Fin.castLE hrd j) θ x
  refine (traceColumns U (X a) (X b)).trans ?_
  rw [hS.decomp θ hθ, Matrix.sum_apply]
  apply Fintype.sum_of_injective (Fin.castLE hrd) (Fin.castLE_injective hrd)
  · intro i hi
    have hz : r ≤ i.val := by
      by_contra! h
      exact hi ⟨⟨i.val,h⟩,rfl⟩
    simp [hS.zero θ hθ i hz]
  · intro j
    have hpos := hS.pos θ hθ (Fin.castLE hrd j) j.isLt
    have hs : (Real.sqrt (lam (Fin.castLE hrd j) θ) : ℂ) ^ 2 = lam (Fin.castLE hrd j) θ := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le]
    simp only [X, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
      star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [← hs]
    ring

/-- Project onto one eigenvector on the system side to isolate a column of the
environmental coefficient matrix. -/
theorem recover (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (U : Matrix (Fin r) (Fin r) ℂ) (c j : Fin r) :
    (∑ a, star (e (Fin.castLE hrd j) θ a) * purU hrd lam e θ U (a,c)) =
      (Real.sqrt (lam (Fin.castLE hrd j) θ) : ℂ) * U c j := by
  simp only [purU, Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ k : Fin r, (Real.sqrt (lam (Fin.castLE hrd k) θ) : ℂ) * U c k *
      (star (e (Fin.castLE hrd j) θ) ⬝ᵥ e (Fin.castLE hrd k) θ)
  · refine Fintype.sum_congr _ _ fun k => ?_
    simp only [dotProduct, Finset.mul_sum, Pi.star_apply]
    refine Fintype.sum_congr _ _ fun a => ?_
    ring
  · simp [hS.orthonormal θ hθ, (Fin.castLE_injective hrd).eq_iff]

/-- The trace condition normalizes the purified vector. -/
theorem norm (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    star (purU hrd lam e θ U) ⬝ᵥ purU hrd lam e θ U = 1 := by
  rw [dotProduct, Fintype.sum_prod_type]
  refine Eq.trans ?_ (hS.trace_one θ hθ)
  refine Fintype.sum_congr _ _ fun a => ?_
  refine Eq.trans ?_ (partialTrace hrd hS hθ U a a)
  refine Fintype.sum_congr _ _ fun c => ?_
  exact mul_comm _ _

end ZhouTrace

namespace ZhouQfi
open Matrix PurifMetrology

/-- In the spectral basis the differentiated projector equation forces every
nonzero entry of the first derivative to have eigenvalue sum exactly one. -/
theorem qfim_eq {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    {A : EuclideanSpace ℝ ι → Matrix n n ℂ} {x : EuclideanSpace ℝ ι}
    (h : (A x).IsHermitian) (i j : ι)
    (hi : pderiv A x i * A x + A x * pderiv A x i = pderiv A x i) :
    qfim A x i j = 2 * (pderiv A x i * pderiv A x j).trace.re := by
  let T := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) (star h.eigenvectorUnitary)
  have he (M : Matrix n n ℂ) (k l : n) :
      star (WithLp.ofLp (h.eigenvectorBasis k)) ⬝ᵥ (M *ᵥ WithLp.ofLp (h.eigenvectorBasis l)) =
        T M k l := by
    unfold T
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.mul_assoc]
    rfl
  have ht (M : Matrix n n ℂ) : (T M).trace = M.trace := by
    unfold T
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.trace_mul_cycle, h.eigenvectorUnitary.2.2,
      Matrix.one_mul]
  have hd : T (A x) = diagonal (RCLike.ofReal ∘ h.eigenvalues) :=
    h.conjStarAlgAut_star_eigenvectorUnitary
  have ha := congrArg (fun M => T M) hi
  simp only [map_add, map_mul, hd] at ha
  rw [qfim, dif_pos h, of_apply, ← ht (pderiv A x i * pderiv A x j), map_mul]
  simp only [he, trace, diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply congrArg (fun t : ℝ => 2 * t)
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hz : T (pderiv A x i) k l = 0
  · simp [hz]
  have hb := congrArg (fun M => M k l) ha
  simp only [Matrix.add_apply, mul_diagonal, diagonal_mul, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal] at hb
  have hs : h.eigenvalues k + h.eigenvalues l = 1 := by
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ hz
    rw [Complex.ofReal_add, Complex.ofReal_one, one_mul, add_mul, add_comm,
      mul_comm (h.eigenvalues l : ℂ)]
    exact hb
  simp [hs]

end ZhouQfi

namespace ZhouQfi
open Matrix PurifMetrology
open scoped ComplexOrder

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    {A : EuclideanSpace ℝ ι → Matrix n n ℂ} {x : EuclideanSpace ℝ ι}

/-- For a projector model the Fisher quadratic form is a squared Frobenius
norm. Linear independence of the derivative matrices makes it positive. -/
theorem posDef (h : (A x).IsHermitian)
    (hi : ∀ i, pderiv A x i * A x + A x * pderiv A x i = pderiv A x i)
    (hD : ∀ i, (pderiv A x i).IsHermitian)
    (hinj : ∀ c : ι → ℝ, (∑ i, c i • pderiv A x i) = 0 → c = 0) :
    (qfim A x).PosDef := by
  have hq (i j : ι) := qfim_eq h i j (hi i)
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.IsHermitian.ext ?_, ?_⟩
  · intro i j
    rw [hq, hq, star_trivial, trace_mul_comm]
  intro c hc
  let D := ∑ i, c i • pderiv A x i
  have hDne : D ≠ 0 := fun hz => hc (hinj c hz)
  have hDs : Dᴴ = D := by
    simp [D, Matrix.conjTranspose_sum, fun i => (hD i).eq]
  have htr : 0 < (Dᴴ * D).trace :=
    lt_of_le_of_ne (Matrix.posSemidef_conjTranspose_mul_self D).trace_nonneg
      (Ne.symm (mt Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hDne))
  have hpos := Complex.pos_iff.mp htr |>.1
  rw [hDs] at hpos
  suffices he : star c ⬝ᵥ qfim A x *ᵥ c = 2 * (D * D).trace.re by
    rw [he]
    exact mul_pos (by norm_num) hpos
  simp only [D, dotProduct, mulVec, Pi.star_apply, star_trivial, hq, Finset.sum_mul,
    Finset.mul_sum, smul_mul_assoc, mul_smul_comm, trace_sum, trace_smul, Complex.re_sum,
    Complex.smul_re, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [trace_mul_comm]
  ring

/-- No rank condition is needed in this direction. A linear dependence of
the state derivatives is also a dependence of the columns of the QFIM. -/
theorem injective (hp : (qfim A x).PosDef) (c : ι → ℝ)
    (hc : (∑ i, c i • pderiv A x i) = 0) : c = 0 := by
  by_contra hn
  apply (hp.dotProduct_mulVec_pos hn).ne'
  suffices hz : qfim A x *ᵥ c = 0 by rw [hz, dotProduct_zero]
  by_cases h : (A x).IsHermitian
  · let v := fun k => WithLp.ofLp (h.eigenvectorBasis k)
    have he (k l : n) :
        (∑ j, c j • (star (v l) ⬝ᵥ (pderiv A x j *ᵥ v k))) = 0 := by
      have heq := congrArg (fun M => star (v l) ⬝ᵥ (M *ᵥ v k)) hc
      simpa only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
        zero_mulVec, dotProduct_zero] using heq
    ext i
    rw [qfim, dif_pos h, mulVec, dotProduct]
    simp only [of_apply, Pi.zero_apply,
      mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hs : 0 < h.eigenvalues k + h.eigenvalues l
    · simp only [if_pos hs, div_mul_eq_mul_div, ← Finset.sum_div]
      refine div_eq_zero_iff.mpr (Or.inl ?_)
      have hz := congrArg (fun z => ((star (v k) ⬝ᵥ (pderiv A x i *ᵥ v l)) * z).re) (he k l)
      simp only [Finset.mul_sum, mul_smul_comm, Complex.re_sum, Complex.smul_re,
        smul_eq_mul, mul_zero, Complex.zero_re] at hz
      simpa only [v, mul_comm] using hz
    · simp [hs]
  · simp [qfim, h]

end ZhouQfi

open PurifMetrology Matrix

/-- The environment is orthonormal in a neighborhood. Only at the chosen
point do we require the derivative and basis identities. -/
structure ZhouAt {r : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (r ^ 2 - 1))))
    (f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ))
    (H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ)
    (φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))) : Prop where
  isOpen : IsOpen Ω
  orthonormal : ∀ ψ ∈ Ω, ∀ j l, star (f j ψ) ⬝ᵥ f l ψ = if j = l then 1 else 0
  deriv_eq : ∀ i j a,
    HasLineDerivAt ℝ (fun φ' => f j φ' a) ((-Complex.I • (H i φ *ᵥ f j φ)) a) φ
      (EuclideanSpace.single i 1)
  traceless : ∀ i, (H i φ).trace = 0
  linearIndependent : LinearIndependent ℝ (fun i => H i φ)

namespace ZhouDer
open Matrix PurifMetrology Filter
open scoped Topology

variable {m d r : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {Ω : Set (EuclideanSpace ℝ (Fin (r ^ 2 - 1)))}
    {f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ)}
    {H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ}
    {θ : EuclideanSpace ℝ (Fin m)} {φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))}

/-- Environmental orthonormality makes the matrix with columns `f` unitary. -/
noncomputable def U
    {ψ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))} (hE : ZhouAt Ω f H ψ) (hφ : φ ∈ Ω) : Matrix.unitaryGroup (Fin r) ℂ :=
  ⟨Matrix.of fun a j => f j φ a, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j : 1
    rw [Matrix.one_apply]
    exact hE.orthonormal φ hφ i j⟩

lemma U_apply
    {ψ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))} (hE : ZhouAt Ω f H ψ) (hφ : φ ∈ Ω) (a j : Fin r) :
    (U hE hφ).val a j = f j φ a := rfl

lemma herm (hrd : r ≤ d) :
    (purFamily hrd lam e f (joinParam θ φ)).IsHermitian := by
  simp only [purFamily, proj, IsHermitian, conjTranspose_vecMulVec, star_star]

lemma idemp (hrd : r ≤ d) (hS : SpectralOn Θ ρ r lam e)
    {ψ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))} (hE : ZhouAt Ω f H ψ)
    (hθ : θ ∈ Θ) (hφ : φ ∈ Ω) :
    purFamily hrd lam e f (joinParam θ φ) * purFamily hrd lam e f (joinParam θ φ) =
      purFamily hrd lam e f (joinParam θ φ) := by
  have hn := ZhouTrace.norm hrd hS hθ (U hE hφ)
  change star (purVec hrd lam e f θ φ) ⬝ᵥ purVec hrd lam e f θ φ = 1 at hn
  change proj (purVec hrd lam e f θ φ) * proj (purVec hrd lam e f θ φ) = _
  unfold proj
  rw [vecMulVec_mul_vecMulVec, hn, one_smul]
  rfl

section Lines
variable {k : ℕ}
lemma inr_line (θ : EuclideanSpace ℝ (Fin m)) (φ : EuclideanSpace ℝ (Fin k))
    (i : Fin k) (t : ℝ) :
    joinParam θ φ + t • EuclideanSpace.single (Sum.inr i) 1 =
      joinParam θ (φ + t • EuclideanSpace.single i 1) := by
  ext j
  cases j <;> simp [joinParam, Pi.single_apply]

lemma inl_line (θ : EuclideanSpace ℝ (Fin m)) (φ : EuclideanSpace ℝ (Fin k))
    (i : Fin m) (t : ℝ) :
    joinParam θ φ + t • EuclideanSpace.single (Sum.inl i) 1 =
      joinParam (θ + t • EuclideanSpace.single i 1) φ := by
  ext j
  cases j <;> simp [joinParam, Pi.single_apply]
end Lines

/-- Joint state vector in the parameter space with system and environment coordinates. -/
noncomputable def V (hrd : r ≤ d)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ))
    (z : EuclideanSpace ℝ (Fin m ⊕ Fin (r ^ 2 - 1))) :=
  purVec hrd lam e f (thetaPart z) (phiPart z)

lemma d_inr (hrd : r ≤ d) (hE : ZhouAt Ω f H φ) (_hφ : φ ∈ Ω)
    (θ : EuclideanSpace ℝ (Fin m)) (i : Fin (r ^ 2 - 1)) (a : Fin d × Fin r) :
    HasLineDerivAt ℝ (fun z => V hrd lam e f z a)
      (purVec hrd lam e (fun j t => -Complex.I • (H i t *ᵥ f j t)) θ φ a)
      (joinParam θ φ) (EuclideanSpace.single (Sum.inr i) 1) := by
  simp only [HasLineDerivAt, inr_line]
  change HasDerivAt (fun t : ℝ =>
    purVec hrd lam e f θ (φ + t • EuclideanSpace.single i 1) a) _ 0
  unfold purVec
  apply HasDerivAt.fun_sum
  intro j _
  exact HasDerivAt.const_mul _ (hE.deriv_eq i j a.2)

lemma d_proj {ι n : Type*} [Fintype ι] [DecidableEq ι]
    {v : EuclideanSpace ℝ ι → n → ℂ} {w : n → ℂ} {z : EuclideanSpace ℝ ι} {i : ι}
    (hd : ∀ a, HasLineDerivAt ℝ (fun x => v x a) (w a) z (EuclideanSpace.single i 1))
    (a b : n) :
    HasLineDerivAt ℝ (fun x => proj (v x) a b)
      ((vecMulVec w (star (v z)) + vecMulVec (v z) (star w)) a b)
      z (EuclideanSpace.single i 1) := by
  unfold HasLineDerivAt at *
  simpa only [zero_smul, add_zero] using! (hd a).fun_mul (hd b).star

lemma pderiv_inr (hrd : r ≤ d) (hE : ZhouAt Ω f H φ) (hφ : φ ∈ Ω)
    (θ : EuclideanSpace ℝ (Fin m)) (i : Fin (r ^ 2 - 1)) :
    pderiv (purFamily hrd lam e f) (joinParam θ φ) (Sum.inr i) =
      vecMulVec (purVec hrd lam e (fun j t => -Complex.I • (H i t *ᵥ f j t)) θ φ)
        (star (purVec hrd lam e f θ φ)) +
      vecMulVec (purVec hrd lam e f θ φ)
        (star (purVec hrd lam e (fun j t => -Complex.I • (H i t *ᵥ f j t)) θ φ)) := by
  ext a b : 1
  exact (d_proj (d_inr (lam := lam) (e := e) hrd hE hφ θ i) a b).lineDeriv


lemma d_V (hrd : r ≤ d) (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    (hE : ZhouAt Ω f H φ) (hθ : θ ∈ Θ) (hφ : φ ∈ Ω)
    (i : Fin m ⊕ Fin (r ^ 2 - 1)) (a : Fin d × Fin r) :
    HasLineDerivAt ℝ (fun z => V hrd lam e f z a)
      (pderivVec (V hrd lam e f) (joinParam θ φ) i a) (joinParam θ φ)
      (EuclideanSpace.single i 1) := by
  refine LineDifferentiableAt.hasLineDerivAt ?_
  cases i with
  | inr i => exact (d_inr hrd hE hφ θ i a).lineDifferentiableAt
  | inl i =>
    simp only [LineDifferentiableAt, inl_line]
    have hd : DifferentiableAt ℝ (fun y => purVec hrd lam e f y φ a) θ := by
      unfold purVec
      apply DifferentiableAt.fun_sum
      intro j _
      let k := Fin.castLE hrd j
      have hl := ((hS.smooth_lam k).contDiffAt (hΘo.mem_nhds hθ)).differentiableAt (by norm_num)
      have he := ((hS.smooth_e k a.1).contDiffAt (hΘo.mem_nhds hθ)).differentiableAt (by norm_num)
      exact ((Complex.ofRealCLM.differentiableAt.comp θ
        (hl.sqrt (hS.pos _ hθ k j.isLt).ne')).mul he).mul_const _
    exact (hd.lineDifferentiableAt (v := EuclideanSpace.single i 1))

lemma d_purFamily (hrd : r ≤ d) (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    (hE : ZhouAt Ω f H φ) (hθ : θ ∈ Θ) (hφ : φ ∈ Ω)
    (i : Fin m ⊕ Fin (r ^ 2 - 1)) (a b : Fin d × Fin r) :
    HasLineDerivAt ℝ (fun z => purFamily hrd lam e f z a b)
      (pderiv (purFamily hrd lam e f) (joinParam θ φ) i a b)
      (joinParam θ φ) (EuclideanSpace.single i 1) :=
  (d_proj (d_V hrd hΘo hS hE hθ hφ i) a b).lineDifferentiableAt.hasLineDerivAt

lemma pderiv_eq (hrd : r ≤ d) (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    (hE : ZhouAt Ω f H φ) (hθ : θ ∈ Θ) (hφ : φ ∈ Ω)
    (i : Fin m ⊕ Fin (r ^ 2 - 1)) :
    pderiv (purFamily hrd lam e f) (joinParam θ φ) i =
      vecMulVec (pderivVec (V hrd lam e f) (joinParam θ φ) i)
        (star (purVec hrd lam e f θ φ)) +
      vecMulVec (purVec hrd lam e f θ φ)
        (star (pderivVec (V hrd lam e f) (joinParam θ φ) i)) := by
  ext a b : 1
  exact (d_proj (d_V hrd hΘo hS hE hθ hφ i) a b).lineDeriv

lemma hermD (hrd : r ≤ d) (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    (hE : ZhouAt Ω f H φ) (hθ : θ ∈ Θ) (hφ : φ ∈ Ω)
    (i : Fin m ⊕ Fin (r ^ 2 - 1)) :
    (pderiv (purFamily hrd lam e f) (joinParam θ φ) i).IsHermitian := by
  rw [pderiv_eq hrd hΘo hS hE hθ hφ i]
  simp only [IsHermitian, conjTranspose_add, conjTranspose_vecMulVec, star_star, add_comm]

/-- Differentiate the projection identity entrywise. The identity need only hold
locally on the line itself, so joint differentiability is unnecessary. -/
lemma diff_idempotent {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    {P : EuclideanSpace ℝ ι → Matrix n n ℂ} {z : EuclideanSpace ℝ ι} {i : ι}
    (hd : ∀ a b, HasLineDerivAt ℝ (fun x => P x a b)
      (pderiv P z i a b) z (EuclideanSpace.single i 1))
    (hp : ∀ᶠ t : ℝ in 𝓝 0, P (z + t • EuclideanSpace.single i 1) *
      P (z + t • EuclideanSpace.single i 1) = P (z + t • EuclideanSpace.single i 1)) :
    pderiv P z i * P z + P z * pderiv P z i = pderiv P z i := by
  unfold HasLineDerivAt at hd
  ext a b : 1
  have hmul : HasDerivAt (fun t : ℝ => (P (z + t • EuclideanSpace.single i 1) *
      P (z + t • EuclideanSpace.single i 1)) a b)
      ((pderiv P z i * P z + P z * pderiv P z i) a b) 0 := by
    simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    apply HasDerivAt.fun_sum
    intro j _
    simpa only [zero_smul, add_zero] using (hd a j).fun_mul (hd j b)
  apply hmul.unique
  apply (hd a b).congr_of_eventuallyEq
  filter_upwards [hp] with t ht
  exact congrArg (fun M => M a b) ht

lemma idempD (hrd : r ≤ d) (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    (hE : ZhouAt Ω f H φ) (hθ : θ ∈ Θ) (hφ : φ ∈ Ω)
    (i : Fin m ⊕ Fin (r ^ 2 - 1)) :
    pderiv (purFamily hrd lam e f) (joinParam θ φ) i * purFamily hrd lam e f (joinParam θ φ) +
      purFamily hrd lam e f (joinParam θ φ) * pderiv (purFamily hrd lam e f) (joinParam θ φ) i =
      pderiv (purFamily hrd lam e f) (joinParam θ φ) i := by
  apply diff_idempotent (d_purFamily hrd hΘo hS hE hθ hφ i)
  cases i with
  | inl j =>
    have ho : ∀ᶠ t : ℝ in 𝓝 0, θ + t • EuclideanSpace.single j 1 ∈ Θ :=
      (show Continuous (fun t : ℝ => θ + t • EuclideanSpace.single j 1) by fun_prop).continuousAt
        (hΘo.mem_nhds (by simpa using hθ))
    filter_upwards [ho] with t ht
    rw [inl_line]
    exact idemp hrd hS hE ht hφ
  | inr j =>
    have ho : ∀ᶠ t : ℝ in 𝓝 0, φ + t • EuclideanSpace.single j 1 ∈ Ω :=
      (show Continuous (fun t : ℝ => φ + t • EuclideanSpace.single j 1) by fun_prop).continuousAt
        (hE.isOpen.mem_nhds (by simpa using hφ))
    filter_upwards [ho] with t ht
    rw [inr_line]
    exact idemp hrd hS hE hθ ht

end ZhouDer

namespace ZhouEnv
open Matrix PurifMetrology

variable {m d r : ℕ}
variable {S : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {θ : EuclideanSpace ℝ (Fin m)}
    {Ω : Set (EuclideanSpace ℝ (Fin (r ^ 2 - 1)))}
    {f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ)}
    {H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ}
    {φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))}

lemma outer_times {n : Type*} [Fintype n] (u v w : n → ℂ) :
    vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [vecMulVec_mulVec]
  funext j
  exact mul_comm _ _

/-- A real linear combination of vector variations which kills the projector
is parallel to the original normalized vector. -/
lemma parallel {n ι : Type*} [Fintype n] [Fintype ι] (v : n → ℂ)
    (hn : star v ⬝ᵥ v = 1) (w : ι → n → ℂ) (c : ι → ℝ)
    (h : (∑ i, c i • (vecMulVec (w i) (star v) + vecMulVec v (star (w i)))) = 0) :
    ∃ z : ℂ, (∑ i, c i • w i) = z • v := by
  have he := congrArg (fun M => M *ᵥ v) h
  simp only [sum_mulVec, smul_mulVec, add_mulVec, outer_times, hn, one_smul,
    smul_add, Finset.sum_add_distrib, zero_mulVec] at he
  refine ⟨-(∑ i, c i • (star (w i) ⬝ᵥ v)), ?_⟩
  rw [neg_smul, Finset.sum_smul]
  simp_rw [smul_assoc]
  exact eq_neg_of_add_eq_zero_left he

lemma recover_scalar (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    {U V : Matrix (Fin r) (Fin r) ℂ} {z : ℂ}
    (h : purU hrd lam e θ U = z • purU hrd lam e θ V) : U = z • V := by
  apply Matrix.ext
  intro a j
  have hpos := hS.pos θ hθ (Fin.castLE hrd j) j.isLt
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hpos).ne')
  rw [← ZhouTrace.recover hrd hS hθ U a j, h, Matrix.smul_apply, smul_eq_mul,
    mul_left_comm, ← ZhouTrace.recover hrd hS hθ V a j]
  simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  refine Fintype.sum_congr _ _ fun x => ?_
  ring

lemma columns_unitary (hE : ZhouAt Ω f H φ) (hφ : φ ∈ Ω) :
    (Matrix.of fun a j => f j φ a) ∈ Matrix.unitaryGroup (Fin r) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  apply Matrix.ext
  intro j k
  rw [Matrix.one_apply]
  exact hE.orthonormal φ hφ j k

lemma sum_variation (hrd : r ≤ d) (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (θ : EuclideanSpace ℝ (Fin m))
    (f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ))
    (H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ)
    (φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))) (c : Fin (r ^ 2 - 1) → ℝ) :
    (∑ i, c i • purVec hrd lam e (fun j x => -Complex.I • (H i x *ᵥ f j x)) θ φ) =
      purU hrd lam e θ ((-Complex.I • (∑ i, c i • H i φ)) * (Matrix.of fun a j => f j φ a)) := by
  funext p
  simp only [Matrix.smul_mul, Matrix.sum_mul]
  simp only [purVec, purU, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply, Pi.smul_apply,
    Finset.sum_apply, Complex.real_smul, smul_eq_mul, Finset.mul_sum, mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun j => ?_
  refine Fintype.sum_congr _ _ fun i => ?_
  refine Fintype.sum_congr _ _ fun a => ?_
  ring

lemma traceless_scalar {A : Matrix (Fin r) (Fin r) ℂ} (ht : A.trace = 0)
    {U : Matrix (Fin r) (Fin r) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin r) ℂ)
    {z : ℂ} (h : (-Complex.I • A) * U = z • U) : A = 0 := by
  by_cases hr : r = 0
  · subst r
    ext i
    exact Fin.elim0 i
  have he := congrArg (fun M => M * star U) h
  have hmul : U * star U = 1 := hU.2
  simp only [Matrix.mul_assoc, Matrix.smul_mul, hmul, Matrix.mul_one] at he
  have htr := congrArg Matrix.trace he
  rw [Matrix.trace_smul, ht, smul_zero, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul] at htr
  have hz := (mul_eq_zero.mp htr.symm).resolve_right (by exact_mod_cast hr)
  rw [hz, zero_smul] at he
  exact (smul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)

lemma inj_of_inr (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (hE : ZhouAt Ω f H φ) (hφ : φ ∈ Ω)
    (c : Fin (r ^ 2 - 1) → ℝ)
    (h : (∑ i, c i • (vecMulVec
        (purVec hrd lam e (fun j x => -Complex.I • (H i x *ᵥ f j x)) θ φ)
        (star (purVec hrd lam e f θ φ)) +
      vecMulVec (purVec hrd lam e f θ φ) (star
        (purVec hrd lam e (fun j x => -Complex.I • (H i x *ᵥ f j x)) θ φ)))) = 0) : c = 0 := by
  have hu := columns_unitary hE hφ
  have hn : star (purVec hrd lam e f θ φ) ⬝ᵥ purVec hrd lam e f θ φ = 1 :=
    ZhouTrace.norm hrd hS hθ ⟨_, hu⟩
  obtain ⟨z, hz⟩ := parallel _ hn
    (fun i => purVec hrd lam e (fun j x => -Complex.I • (H i x *ᵥ f j x)) θ φ) c h
  rw [sum_variation hrd lam e θ f H φ c] at hz
  have ht : (∑ i, c i • H i φ).trace = 0 := by
    simp [Matrix.trace_sum, Matrix.trace_smul, hE.traceless]
  have he := traceless_scalar ht hu (z := z) (recover_scalar hrd hS hθ hz)
  exact funext (Fintype.linearIndependent_iff.mp (hE.linearIndependent) c he)

/-- The traceless environmental generators have independent projector derivatives. -/
theorem injective (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (hE : ZhouAt Ω f H φ) (hφ : φ ∈ Ω) (c : Fin (r ^ 2 - 1) → ℝ)
    (h : (∑ i, c i • pderiv (purFamily hrd lam e f) (joinParam θ φ) (Sum.inr i)) = 0) :
    c = 0 := by
  apply inj_of_inr hrd hS hθ hE hφ c
  simp only [ZhouDer.pderiv_inr hrd hE hφ θ] at h
  exact h

end ZhouEnv

namespace ZhouMarginal
open Matrix PurifMetrology Topology Filter

variable {m d r : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {Ω : Set (EuclideanSpace ℝ (Fin (r ^ 2 - 1)))}
    {f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ)}
    {H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ}
    {θ : EuclideanSpace ℝ (Fin m)}
    {φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))}

/-- The derivative of the reduced state in a coordinate of the joint model.
Only the system coordinates survive the partial trace. -/
theorem derivative (hrd : r ≤ d) (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    (hE : ZhouAt Ω f H φ) (hθ : θ ∈ Θ) (hφ : φ ∈ Ω)
    (hD : ∀ (i : Fin m ⊕ Fin (r ^ 2 - 1)) (a b : Fin d × Fin r),
      HasLineDerivAt ℝ (fun x => purFamily hrd lam e f x a b)
        (pderiv (purFamily hrd lam e f) (joinParam θ φ) i a b)
        (joinParam θ φ) (EuclideanSpace.single i 1))
    (i : Fin m ⊕ Fin (r ^ 2 - 1)) (a b : Fin d) :
    (∑ j, pderiv (purFamily hrd lam e f) (joinParam θ φ) i (a,j) (b,j)) =
      Sum.elim (fun k => pderiv ρ θ k a b) (fun _ => (0 : ℂ)) i := by
  let z (t : ℝ) := joinParam θ φ + t • EuclideanSpace.single i 1
  have hz : Tendsto z (𝓝 0) (𝓝 (joinParam θ φ)) := by
    simpa [z] using (show Continuous z by unfold z; fun_prop).tendsto 0
  have hsys : Tendsto (fun t => thetaPart (z t)) (𝓝 0) (𝓝 θ) := by
    have h : Continuous (thetaPart (m := m) (k := r ^ 2 - 1)) := by
      unfold thetaPart
      fun_prop
    exact (h.tendsto _).comp hz
  have henv : Tendsto (fun t => phiPart (z t)) (𝓝 0) (𝓝 φ) := by
    have h : Continuous (phiPart (m := m) (k := r ^ 2 - 1)) := by
      unfold phiPart
      fun_prop
    exact (h.tendsto _).comp hz
  have hsum : HasDerivAt (fun t => ∑ j, purFamily hrd lam e f (z t) (a,j) (b,j))
      (∑ j, pderiv (purFamily hrd lam e f) (joinParam θ φ) i (a,j) (b,j)) 0 :=
    HasDerivAt.fun_sum (fun j _ => hD i (a,j) (b,j))
  have heq : (fun t => ρ (thetaPart (z t)) a b) =ᶠ[𝓝 (0 : ℝ)]
      fun t => ∑ j, purFamily hrd lam e f (z t) (a,j) (b,j) := by
    filter_upwards [hsys.eventually (hΘo.eventually_mem hθ),
      henv.eventually (hE.isOpen.eventually_mem hφ)] with t ht hu
    let U : Matrix.unitaryGroup (Fin r) ℂ := ⟨Matrix.of (fun a j => f j (phiPart (z t)) a), by
      apply Matrix.mem_unitaryGroup_iff'.mpr
      ext j l : 1
      rw [Matrix.one_apply]
      exact hE.orthonormal _ hu j l⟩
    exact (ZhouTrace.partialTrace hrd hS ht U a b).symm
  refine (hsum.congr_of_eventuallyEq heq).deriv.symm.trans ?_
  dsimp only [z]
  cases i with
  | inl i =>
    have he (t : ℝ) :
        thetaPart (joinParam θ φ + t • EuclideanSpace.single (.inl i) 1) =
          θ + t • EuclideanSpace.single i 1 := by
      ext j
      simp [thetaPart, joinParam]
    simp only [he]
    rfl
  | inr i =>
    have he (t : ℝ) :
        thetaPart (joinParam θ φ + t • EuclideanSpace.single (.inr i) 1) = θ := by
      ext j
      simp [thetaPart, joinParam]
    simp only [he]
    exact (hasDerivAt_const (0 : ℝ) (ρ θ a b)).deriv

theorem mixed (hrd : r ≤ d) (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    (hE : ZhouAt Ω f H φ) (hθ : θ ∈ Θ) (hφ : φ ∈ Ω)
    (hD : ∀ (i : Fin m ⊕ Fin (r ^ 2 - 1)) (a b : Fin d × Fin r),
      HasLineDerivAt ℝ (fun x => purFamily hrd lam e f x a b)
        (pderiv (purFamily hrd lam e f) (joinParam θ φ) i a b)
        (joinParam θ φ) (EuclideanSpace.single i 1))
    (c : (Fin m ⊕ Fin (r ^ 2 - 1)) → ℝ)
    (hc : (∑ i, c i • pderiv (purFamily hrd lam e f) (joinParam θ φ) i) = 0) :
    (∑ i, c (.inl i) • pderiv ρ θ i) = 0 := by
  ext a b : 1
  have h := congrArg (fun A : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ =>
    ∑ j : Fin r, A (a,j) (b,j)) hc
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, Finset.sum_const_zero] at h
  rw [Finset.sum_comm] at h
  simp only [← Finset.smul_sum, derivative hrd hΘo hS hE hθ hφ hD] at h
  rw [Fintype.sum_sum_type] at h
  simpa [Matrix.sum_apply] using h

end ZhouMarginal

namespace ZhouPoint

/-- The reduced derivative kills the system coefficients first. The remaining
environmental coefficients vanish because a traceless scalar is zero. -/
theorem positive {m d r : ℕ} (hrd : r ≤ d)
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    {Ω : Set (EuclideanSpace ℝ (Fin (r ^ 2 - 1)))}
    {f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ)}
    {H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ}
    {θ : EuclideanSpace ℝ (Fin m)} {φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))}
    (hE : ZhouAt Ω f H φ) (hθ : θ ∈ Θ) (hφ : φ ∈ Ω) (hp : (qfim ρ θ).PosDef) :
    (qfim (purFamily hrd lam e f) (joinParam θ φ)).PosDef := by
  apply ZhouQfi.posDef (ZhouDer.herm hrd) (ZhouDer.idempD hrd hΘo hS hE hθ hφ)
    (ZhouDer.hermD hrd hΘo hS hE hθ hφ)
  intro c hc
  have hleft := ZhouQfi.injective hp (fun i => c (.inl i))
    (ZhouMarginal.mixed hrd hΘo hS hE hθ hφ (ZhouDer.d_purFamily hrd hΘo hS hE hθ hφ) c hc)
  have hl (i) : c (.inl i) = 0 := congrFun hleft i
  rw [Fintype.sum_sum_type] at hc
  simp only [hl, zero_smul, Finset.sum_const_zero, zero_add] at hc
  have hr := ZhouEnv.injective hrd hS hθ hE hφ (fun i => c (.inr i)) hc
  funext i
  cases i with
  | inl j => exact hl j
  | inr j => exact congrFun hr j

end ZhouPoint

namespace ZhouBasis
open Matrix PurifMetrology

/-- Extend a traceless Hermitian basis by the identity. Taking a real and an
imaginary copy yields coordinates for *all* complex matrices. On traceless
Hermitian inputs only the original real coordinates can be nonzero. -/
theorem span {r : ℕ} {H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ}
    (hH : IsTracelessHermitianBasis H) :
    ∃ f : Matrix (Fin r) (Fin r) ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin (r ^ 2 - 1)),
    ∀ A : Matrix (Fin r) (Fin r) ℂ, A.IsHermitian → A.trace = 0 →
      (∑ i, (f A i : ℂ) • H i) = A := by
  by_cases hr : r = 0
  · subst r
    exact ⟨0, fun _ _ _ => Subsingleton.elim _ _⟩
  let E := ℝ × (Fin (r ^ 2 - 1) → ℝ)
  let M := Matrix (Fin r) (Fin r) ℂ
  let S : E →ₗ[ℝ] M :=
    { toFun := fun x => x.1 • (1 : Matrix (Fin r) (Fin r) ℂ) + ∑ i, x.2 i • H i
      map_add' := by
        intro x y
        simp only [E, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := by
        intro a x
        simp only [E, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply,
          smul_add, Finset.smul_sum, smul_eq_mul, mul_smul] }
  have hh (x : E) : (S x).IsHermitian := by
    have hb (i) := (hH.1 i).eq
    simp [S, IsHermitian, conjTranspose_sum, hb]
  have hz (x : E) (hx : (S x).trace = 0) : x.1 = 0 := by
    have htr : (r : ℂ) ≠ 0 := by exact_mod_cast hr
    simpa [S, trace_sum, trace_smul, hH.2.1, Complex.real_smul, htr] using hx
  have hker (x : E) (hx : S x = 0) : x = 0 := by
    have h₁ := hz x (by rw [hx, trace_zero])
    have h₂ : ∑ i, x.2 i • H i = 0 := by simpa [S, h₁] using hx
    exact Prod.ext h₁ (funext (Fintype.linearIndependent_iff.mp hH.2.2 x.2 h₂))
  let T : E × E →ₗ[ℝ] M := S.comp (LinearMap.fst ℝ E E) +
    Complex.I • S.comp (LinearMap.snd ℝ E E)
  have hreal (x : E × E) (hx : (T x).IsHermitian) : S x.1 = T x ∧ S x.2 = 0 := by
    have hs : S x.1 + -(Complex.I • S x.2) = S x.1 + Complex.I • S x.2 := by
      change (S x.1 + Complex.I • S x.2)ᴴ = S x.1 + Complex.I • S x.2 at hx
      rwa [conjTranspose_add, conjTranspose_smul, (hh _).eq, (hh _).eq,
        Complex.star_def, Complex.conj_I, neg_smul] at hx
    have hzero : Complex.I • S x.2 = 0 := by
      ext i j : 1
      exact neg_eq_self.mp (congrArg (fun A => A i j) (add_left_cancel hs))
    exact ⟨(add_eq_left.mpr hzero).symm, (smul_eq_zero.mp hzero).resolve_left Complex.I_ne_zero⟩
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr ?_
    intro x hx
    obtain ⟨ha,hb⟩ := hreal x (by rw [hx]; exact isHermitian_zero)
    exact Prod.ext (hker _ (ha.trans hx)) (hker _ hb)
  have hdim : Module.finrank ℝ (E × E) = Module.finrank ℝ M := by
    have hr2 : 0 < r * r := Nat.mul_pos (Nat.pos_of_ne_zero hr) (Nat.pos_of_ne_zero hr)
    simp [E, M, Module.finrank_prod, Module.finrank_matrix, Complex.finrank_real_complex, sq]
    omega
  let e := LinearEquiv.ofBijective T
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
  let f := (LinearMap.snd ℝ ℝ (Fin (r ^ 2 - 1) → ℝ)).comp
    ((LinearMap.fst ℝ E E).comp e.symm.toLinearMap)
  refine ⟨(WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp f, ?_⟩
  intro A hA htrace
  have he : T (e.symm A) = A := e.apply_symm_apply A
  have hre := (hreal (e.symm A) (by rw [he]; exact hA)).1.trans he
  have hscalar := hz (e.symm A).1 (by rw [hre]; exact htrace)
  change (∑ i, (((e.symm A).1.2 i) : ℂ) • H i) = A
  simpa only [S, LinearMap.coe_mk, AddHom.coe_mk, hscalar, zero_smul, zero_add,
    Complex.coe_smul] using hre

end ZhouBasis

namespace ZhouKernel
open Matrix PurifMetrology Filter
open scoped Topology ComplexOrder

/-- Every vector in the kernel of a positive sum of rank-one operators is
orthogonal to each of the generating vectors. -/
lemma orth {n κ : Type*} [Fintype n] [Fintype κ] (V : κ → n → ℂ) (u : n → ℂ)
    (hu : (∑ k, proj (V k)) *ᵥ u = 0) (k : κ) : star (V k) ⬝ᵥ u = 0 := by
  have hz : (∑ j, star u ⬝ᵥ (proj (V j) *ᵥ u)) = 0 := by
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, hu, dotProduct_zero]
  have hnn (j : κ) (_ : j ∈ Finset.univ) : 0 ≤ star u ⬝ᵥ (proj (V j) *ᵥ u) :=
    (Matrix.posSemidef_vecMulVec_self_star (V j)).dotProduct_mulVec_nonneg _
  have he := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz k (Finset.mem_univ k)
  rw [proj, ZhouEnv.outer_times, dotProduct_smul, smul_eq_mul, Matrix.star_dotProduct u] at he
  exact (mul_eq_zero.mp he).elim id (fun h => star_eq_zero.mp h)

/-- Differentiating a local Gram factorization gives a Hermitian variation
whose compression to the kernel vanishes. -/
lemma local_gram {ι n κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [Fintype κ]
    {A : EuclideanSpace ℝ ι → Matrix n n ℂ} {x : EuclideanSpace ℝ ι}
    (V : κ → EuclideanSpace ℝ ι → n → ℂ)
    (heq : ∀ᶠ y in 𝓝 x, A y = ∑ k, proj (V k y))
    (hd : ∀ k a, DifferentiableAt ℝ (fun y => V k y a) x) :
    (A x).PosSemidef ∧ (∀ i, (pderiv A x i).IsHermitian) ∧
      (∀ i (u v : n → ℂ), A x *ᵥ u = 0 → A x *ᵥ v = 0 →
        star u ⬝ᵥ (pderiv A x i *ᵥ v) = 0) := by
  have he := heq.self_of_nhds
  let W (i : ι) (k : κ) := pderivVec (V k) x i
  have hD (i : ι) : pderiv A x i = ∑ k,
      (vecMulVec (W i k) (star (V k x)) + vecMulVec (V k x) (star (W i k))) := by
    ext a b : 1
    rw [Matrix.sum_apply, pderiv, Matrix.of_apply]
    apply HasLineDerivAt.lineDeriv
    have hsum : HasLineDerivAt ℝ (fun y => ∑ k, proj (V k y) a b)
        (∑ k, (vecMulVec (W i k) (star (V k x)) + vecMulVec (V k x) (star (W i k))) a b)
        x (EuclideanSpace.single i 1) := by
      unfold HasLineDerivAt
      apply HasDerivAt.fun_sum
      intro k _
      exact ZhouDer.d_proj (v := V k) (w := W i k) (i := i) (z := x)
        (fun c => (hd k c).lineDifferentiableAt.hasLineDerivAt) a b
    apply hsum.congr_of_eventuallyEq
    filter_upwards [heq] with y hy
    rw [hy, Matrix.sum_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [he]
    exact Matrix.posSemidef_sum _ fun k _ => posSemidef_vecMulVec_self_star (V k x)
  · intro i
    rw [hD, IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [conjTranspose_add, conjTranspose_vecMulVec, star_star, add_comm]
  · intro i u v hu hv
    rw [he] at hu hv
    rw [hD, sum_mulVec, dotProduct_sum]
    apply Finset.sum_eq_zero
    intro k _
    have h₁ := orth (fun j => V j x) u hu k
    have h₂ := orth (fun j => V j x) v hv k
    rw [add_mulVec, ZhouEnv.outer_times, ZhouEnv.outer_times, h₂, zero_smul, zero_add,
      dotProduct_smul, Matrix.star_dotProduct u, h₁, star_zero, smul_zero]

variable {m d r : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {Ω : Set (EuclideanSpace ℝ (Fin (r ^ 2 - 1)))}
    {f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ)}
    {H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ}
    {θ : EuclideanSpace ℝ (Fin m)} {φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))}

theorem mixed (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e) (hθ : θ ∈ Θ) :
    (ρ θ).PosSemidef ∧ (∀ i, (pderiv ρ θ i).IsHermitian) ∧
      (∀ i (u v : Fin d → ℂ), ρ θ *ᵥ u = 0 → ρ θ *ᵥ v = 0 →
        star u ⬝ᵥ (pderiv ρ θ i *ᵥ v) = 0) := by
  let V (k : Fin d) (x : EuclideanSpace ℝ (Fin m)) :=
    if k.val < r then (Real.sqrt (lam k x) : ℂ) • e k x else 0
  apply local_gram V
  · filter_upwards [hΘo.eventually_mem hθ] with y hy
    rw [hS.decomp y hy]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.val < r
    · have hsq : (Real.sqrt (lam k y) : ℂ) ^ 2 = lam k y := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (hS.pos y hy k hk).le]
      simp only [V, if_pos hk, proj, star_smul, Complex.star_def, Complex.conj_ofReal,
        smul_vecMulVec, vecMulVec_smul, smul_smul, ← sq, hsq]
    · simp [V, hk, proj, hS.zero y hy k (le_of_not_gt hk)]
  · intro k a
    by_cases hk : k.val < r
    · have hl := ((hS.smooth_lam k).contDiffAt (hΘo.mem_nhds hθ)).differentiableAt (by norm_num)
      have he := ((hS.smooth_e k a).contDiffAt (hΘo.mem_nhds hθ)).differentiableAt (by norm_num)
      simp only [V, if_pos hk]
      exact (Complex.ofRealCLM.differentiableAt.comp θ (hl.sqrt (hS.pos θ hθ k hk).ne')).mul he
    · simp only [V, if_neg hk]
      exact differentiableAt_const _

theorem pure (hrd : r ≤ d) (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    (hE : ZhouAt Ω f H φ) (hθ : θ ∈ Θ) (hφ : φ ∈ Ω) :
    (purFamily hrd lam e f (joinParam θ φ)).PosSemidef ∧
    (∀ i, (pderiv (purFamily hrd lam e f) (joinParam θ φ) i).IsHermitian) ∧
    (∀ i (u v : Fin d × Fin r → ℂ), purFamily hrd lam e f (joinParam θ φ) *ᵥ u = 0 →
      purFamily hrd lam e f (joinParam θ φ) *ᵥ v = 0 →
      star u ⬝ᵥ (pderiv (purFamily hrd lam e f) (joinParam θ φ) i *ᵥ v) = 0) := by
  refine ⟨posSemidef_vecMulVec_self_star (purVec hrd lam e f θ φ),
    ZhouDer.hermD hrd hΘo hS hE hθ hφ, ?_⟩
  intro i u v hu hv
  have hp := ZhouDer.herm (lam := lam) (e := e) (f := f) (θ := θ) (φ := φ) hrd
  rw [← ZhouDer.idempD hrd hΘo hS hE hθ hφ i, add_mulVec, ← mulVec_mulVec, hv,
    mulVec_zero, zero_add, ← mulVec_mulVec, dotProduct_mulVec, ← hp.eq, ← Matrix.star_mulVec,
    hu, star_zero, zero_dotProduct]

end ZhouKernel

namespace ZhouLift
open Matrix PurifMetrology
variable {m d r : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {θ : EuclideanSpace ℝ (Fin m)}
    {Ω : Set (EuclideanSpace ℝ (Fin (r ^ 2 - 1)))}
    {f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ)}
    {H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ}
    {φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))}

/-- Act on the system and leave the environment untouched. -/
noncomputable def lift (X : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ :=
  Matrix.kronecker X (1 : Matrix (Fin r) (Fin r) ℂ)

theorem herm {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) :
    (lift (r := r) X).IsHermitian := by
  rw [IsHermitian, lift, Matrix.kronecker, Matrix.conjTranspose_kronecker, hX.eq, Matrix.conjTranspose_one]

theorem mulVec (X : Matrix (Fin d) (Fin d) ℂ) (v : Fin d × Fin r → ℂ)
    (a : Fin d) (b : Fin r) :
    (lift X *ᵥ v) (a,b) = ∑ j, X a j * v (j,b) := by
  simp [lift, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply,
    mul_ite, ite_mul]

theorem mul (X Y : Matrix (Fin d) (Fin d) ℂ) :
    lift (r := r) X * lift Y = lift (X * Y) := by
  unfold lift Matrix.kronecker
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- Pairing a lifted observable against a bipartite matrix only needs the
partial trace over the second register. -/
theorem contract (X : Matrix (Fin d) (Fin d) ℂ)
    (A : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ) :
    (lift X * A).trace = ∑ i, ∑ j, X i j * ∑ k, A (j,k) (i,k) := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun i => ?_
  trans ∑ k, ∑ j, X i j * A (j,k) (i,k)
  · refine Fintype.sum_congr _ _ fun k => ?_
    exact mulVec X (fun p => A p (i,k)) i k
  · rw [Finset.sum_comm]
    simp only [Finset.mul_sum]

theorem derivative (hrd : r ≤ d) (hΘo : IsOpen S) (hS : SpectralOn S ρ r lam e)
    (hE : ZhouAt Ω f H φ) (hθ : θ ∈ S) (hφ : φ ∈ Ω)
    (X : Matrix (Fin d) (Fin d) ℂ) (i : Fin m ⊕ Fin (r ^ 2 - 1)) :
    (lift X * pderiv (purFamily hrd lam e f) (joinParam θ φ) i).trace =
      Sum.elim (fun j => (X * pderiv ρ θ j).trace) (fun _ => 0) i := by
  rw [contract]
  have h := ZhouMarginal.derivative hrd hΘo hS hE hθ hφ
    (ZhouDer.d_purFamily hrd hΘo hS hE hθ hφ) i
  simp only [h]
  cases i with
  | inl j => rfl
  | inr j => simp

theorem product (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e)
    (hE : ZhouAt Ω f H φ) (hθ : θ ∈ S) (hφ : φ ∈ Ω)
    (X Y : Matrix (Fin d) (Fin d) ℂ) :
    (purFamily hrd lam e f (joinParam θ φ) * lift X * lift Y).trace =
      (ρ θ * X * Y).trace := by
  rw [Matrix.mul_assoc, mul, Matrix.trace_mul_comm, contract,
    Matrix.mul_assoc, Matrix.trace_mul_comm (ρ θ)]
  have h (a b : Fin d) :
      (∑ c, purFamily hrd lam e f (joinParam θ φ) (a,c) (b,c)) = ρ θ a b :=
    ZhouTrace.partialTrace hrd hS hθ (ZhouDer.U hE hφ) a b
  simp only [h]
  rfl

end ZhouLift

namespace ZhouExtend
open Matrix PurifMetrology
variable {m d r : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {θ : EuclideanSpace ℝ (Fin m)}
    {Ω : Set (EuclideanSpace ℝ (Fin (r ^ 2 - 1)))}
    {f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ)}
    {H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ}
    {φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))}

/-- Project each column onto the support eigenvectors and remove its Schmidt
factors. The resulting coefficient matrix is a transposed unitary. -/
theorem leftInverse (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (hE : IsEnvBasis Ω f H) (hφ : φ ∈ Ω) :
    ∃ B : Matrix (Fin r) (Fin d) ℂ,
      B * (Matrix.of (fun a b => purVec hrd lam e f θ φ (a,b))) = 1 := by
  let U : Matrix (Fin r) (Fin r) ℂ := Matrix.of (fun b j => f j φ b)
  have hU : U ∈ Matrix.unitaryGroup (Fin r) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j : 1
    rw [Matrix.one_apply]
    exact hE.orthonormal φ hφ i j
  let C : Matrix (Fin r) (Fin d) ℂ := Matrix.of fun j a =>
    (Real.sqrt (lam (Fin.castLE hrd j) θ) : ℂ)⁻¹ * star (e (Fin.castLE hrd j) θ a)
  have hC : C * (Matrix.of (fun a b => purVec hrd lam e f θ φ (a,b))) = Uᵀ := by
    ext j b : 1
    simp only [C, Matrix.mul_apply, Matrix.of_apply, mul_assoc, ← Finset.mul_sum,
      Matrix.transpose_apply]
    change (Real.sqrt (lam (Fin.castLE hrd j) θ) : ℂ)⁻¹ *
      (∑ a, star (e (Fin.castLE hrd j) θ a) * purU hrd lam e θ U (a,b)) = U b j
    have hpos := hS.pos θ hθ (Fin.castLE hrd j) j.isLt
    rw [ZhouTrace.recover hrd hS hθ U b j,
      inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hpos).ne')]
  refine ⟨(star U)ᵀ * C, ?_⟩
  rw [Matrix.mul_assoc, hC, ← Matrix.transpose_mul, Matrix.mem_unitaryGroup_iff.mp hU,
    Matrix.transpose_one]

/-- Given a left inverse of P, symmetrize the interpolant V B and subtract
the extra Hermitian term on the image of P. -/
theorem interpolate {P V : Matrix (Fin d) (Fin r) ℂ} {B : Matrix (Fin r) (Fin d) ℂ}
    (hB : B * P = 1) (h : (Pᴴ * V).IsHermitian) :
    ∃ Y : Matrix (Fin d) (Fin d) ℂ, Y.IsHermitian ∧ Y * P = V := by
  refine ⟨V * B + (V * B)ᴴ - Bᴴ * (Pᴴ * V) * B, ?_, ?_⟩
  · have hcorr : (Bᴴ * (Pᴴ * V) * B).IsHermitian := by
      rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        h.eq, ← Matrix.mul_assoc]
    rw [IsHermitian, conjTranspose_sub, hcorr.eq, conjTranspose_add,
      conjTranspose_conjTranspose, add_comm]
  · have he : Vᴴ * P = Pᴴ * V := by
      simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using h.eq
    rw [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc, hB, Matrix.mul_one, conjTranspose_mul,
      Matrix.mul_assoc, he, Matrix.mul_assoc (Bᴴ * (Pᴴ * V)), hB, Matrix.mul_one,
      add_sub_cancel_right]

theorem extend (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (hE : IsEnvBasis Ω f H) (hφ : φ ∈ Ω) (V : Matrix (Fin d) (Fin r) ℂ)
    (h : ((Matrix.of (fun a b => purVec hrd lam e f θ φ (a,b)))ᴴ * V).IsHermitian) :
    ∃ Y : Matrix (Fin d) (Fin d) ℂ, Y.IsHermitian ∧
      Y * (Matrix.of (fun a b => purVec hrd lam e f θ φ (a,b))) = V := by
  obtain ⟨_, hB⟩ := leftInverse hrd hS hθ hE hφ
  exact interpolate hB h

end ZhouExtend

namespace ZhouRev
open Matrix PurifMetrology
open scoped ComplexOrder
noncomputable section

variable {m d r : ℕ}
variable {S : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {θ : EuclideanSpace ℝ (Fin m)}
    {Ω : Set (EuclideanSpace ℝ (Fin (r ^ 2 - 1)))}
    {f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ)}
    {H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ}
    {φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))}

def mat (v : Fin d × Fin r → ℂ) : Matrix (Fin d) (Fin r) ℂ := Matrix.of (fun a b => v (a,b))

lemma inner (v w : Fin d × Fin r → ℂ) :
    star v ⬝ᵥ w = ((mat v)ᴴ * mat w).trace := by
  simp only [dotProduct, Fintype.sum_prod_type, trace, diag_apply, Matrix.mul_apply,
    mat, Matrix.conjTranspose_apply, Matrix.of_apply, Pi.star_apply]
  exact Finset.sum_comm

lemma adjoint {n : Type*} [Fintype n] {X : Matrix n n ℂ} (hX : X.IsHermitian)
    (v w : n → ℂ) : star v ⬝ᵥ (X *ᵥ w) = star (X *ᵥ v) ⬝ᵥ w := by
  rw [star_mulVec, hX.eq, dotProduct_mulVec]

lemma zero_trace {X : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ} (hX : X.IsHermitian)
    (v : Fin d × Fin r → ℂ) :
    (Complex.I • ((mat v)ᴴ * mat (X *ᵥ v) - (mat (X *ᵥ v))ᴴ * mat v)).trace = 0 := by
  rw [trace_smul, trace_sub, ← inner, ← inner, adjoint hX v v, sub_self, smul_zero]

lemma constraint {X : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ} (hX : X.IsHermitian)
    {v w : Fin d × Fin r → ℂ}
    (hz : (X * (vecMulVec w (star v) + vecMulVec v (star w))).trace = 0)
    {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian)
    (hw : mat w = -Complex.I • (mat v * Aᵀ)) :
    ((Complex.I • ((mat v)ᴴ * mat (X *ᵥ v) - (mat (X *ᵥ v))ᴴ * mat v)) * Aᵀ).trace = 0 := by
  rw [Matrix.mul_add, trace_add, mul_vecMulVec, mul_vecMulVec, trace_vecMulVec, trace_vecMulVec,
    dotProduct_comm _ (star v), dotProduct_comm _ (star w), adjoint hX, inner, inner] at hz
  rw [hw, Matrix.mul_smul, ← Matrix.mul_assoc, trace_smul, conjTranspose_smul, star_neg,
    Complex.star_def, Complex.conj_I, neg_neg, conjTranspose_mul, hA.transpose.eq,
    Matrix.smul_mul, trace_smul, Matrix.mul_assoc Aᵀ, trace_mul_comm Aᵀ] at hz
  rw [Matrix.smul_mul, Matrix.sub_mul, trace_smul, trace_sub]
  simp only [smul_eq_mul] at hz ⊢
  linear_combination hz

lemma dual {G : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ}
    (hG : IsTracelessHermitianBasis G) {C : Matrix (Fin r) (Fin r) ℂ}
    (hc : C.IsHermitian) (ht : C.trace = 0)
    (hz : ∀ i, (C * (G i)ᵀ).trace = 0) : C = 0 := by
  obtain ⟨g, hg⟩ := ZhouBasis.span hG
  have h := hg Cᵀ hc.transpose (by rwa [Matrix.trace_transpose])
  have h' := congrArg Matrix.transpose h
  simp only [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_transpose] at h'
  have h0 := congrArg (fun A => (C * A).trace) h'
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, hz,
    smul_zero, Finset.sum_const_zero] at h0
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [hc.eq]
  exact h0.symm

lemma deriv_mat (hrd : r ≤ d) (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ))
    (H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ)
    (θ : EuclideanSpace ℝ (Fin m)) (φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1)))
    (i : Fin (r ^ 2 - 1)) :
    mat (purVec hrd lam e (fun j t => -Complex.I • (H i t *ᵥ f j t)) θ φ) =
      -Complex.I • (mat (purVec hrd lam e f θ φ) * (H i φ)ᵀ) := by
  apply Matrix.ext
  intro a b
  simp only [mat, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply,
    purVec, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun j => Fintype.sum_congr _ _ fun k => ?_
  ring

/-- The environmental unbiasedness conditions force the skew-Hermitian part
of the overlap matrix to vanish. -/
lemma herm (hrd : r ≤ d) (hE : IsEnvBasis Ω f H) (hφ : φ ∈ Ω)
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {θ : EuclideanSpace ℝ (Fin m)}
    (X : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ) (hX : X.IsHermitian)
    (hz : ∀ i, (X * pderiv (purFamily hrd lam e f) (joinParam θ φ) (Sum.inr i)).trace = 0) :
    ((mat (purVec hrd lam e f θ φ))ᴴ * mat (X *ᵥ purVec hrd lam e f θ φ)).IsHermitian := by
  have he : ZhouAt Ω f H φ :=
    ⟨hE.isOpen, hE.orthonormal, hE.deriv_eq φ hφ, hE.traceless φ hφ,
      hE.linearIndependent φ hφ⟩
  let v := purVec hrd lam e f θ φ
  let C := Complex.I • ((mat v)ᴴ * mat (X *ᵥ v) - (mat (X *ᵥ v))ᴴ * mat v)
  have hC : C.IsHermitian := by
    unfold C IsHermitian
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_I, conjTranspose_sub,
      conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose,
      neg_smul, ← smul_neg, neg_sub]
  have hG : IsTracelessHermitianBasis (fun i => H i φ) :=
    ⟨hE.hermitian φ hφ, hE.traceless φ hφ, hE.linearIndependent φ hφ⟩
  have h0 : C = 0 := by
    apply dual hG hC (zero_trace hX v)
    intro i
    have h := hz i
    rw [ZhouDer.pderiv_inr hrd he hφ θ i] at h
    exact constraint hX h (hE.hermitian φ hφ i) (deriv_mat hrd lam e f H θ φ i)
  unfold C at h0
  unfold IsHermitian
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  exact (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left Complex.I_ne_zero)).symm

/-- Any Hermitian observable with vanishing environmental responses has
the same action at the purified state as a Hermitian system observable. -/
theorem reverse (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (hE : IsEnvBasis Ω f H) (hφ : φ ∈ Ω)
    (X : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ) (hX : X.IsHermitian)
    (hz : ∀ i, (X * pderiv (purFamily hrd lam e f) (joinParam θ φ) (Sum.inr i)).trace = 0) :
    ∃ Y : Matrix (Fin d) (Fin d) ℂ, Y.IsHermitian ∧
      ∀ a b, (X *ᵥ purVec hrd lam e f θ φ) (a,b) =
        ∑ j, Y a j * purVec hrd lam e f θ φ (j,b) := by
  obtain ⟨Y, hY, h⟩ := ZhouExtend.extend hrd hS hθ hE hφ (mat (X *ᵥ purVec hrd lam e f θ φ))
    (herm hrd hE hφ X hX hz)
  exact ⟨Y, hY, fun a b => congrArg (fun A => A a b) h.symm⟩

end
end ZhouRev

namespace ZhouSLD
open Matrix PurifMetrology
open scoped ComplexOrder

set_option maxHeartbeats 800000 in
/-- A Hermitian tangent with zero kernel-kernel block admits a symmetric
logarithmic derivative. Its pairing with any other derivative recovers
the corresponding spectral QFIM entry. -/
theorem exists_sld {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    {A : EuclideanSpace ℝ ι → Matrix n n ℂ} {x : EuclideanSpace ℝ ι}
    (hpos : (A x).PosSemidef) (hD : ∀ i, (pderiv A x i).IsHermitian)
    (hker : ∀ i (u v : n → ℂ), A x *ᵥ u = 0 → A x *ᵥ v = 0 →
      star u ⬝ᵥ (pderiv A x i *ᵥ v) = 0) :
    ∃ L : ι → Matrix n n ℂ, (∀ i, (L i).IsHermitian) ∧
      (∀ i, A x * L i + L i * A x = (2 : ℕ) • pderiv A x i) ∧
      (∀ i j, (L i * pderiv A x j).trace = (qfim A x i j : ℂ)) := by
  let h := hpos.isHermitian
  let T := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) (star h.eigenvectorUnitary)
  have he (M : Matrix n n ℂ) (k l : n) :
      star (WithLp.ofLp (h.eigenvectorBasis k)) ⬝ᵥ (M *ᵥ WithLp.ofLp (h.eigenvectorBasis l)) =
        T M k l := by
    unfold T
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.mul_assoc]
    rfl
  have ht (M : Matrix n n ℂ) : (T M).trace = M.trace := by
    unfold T
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.trace_mul_cycle, h.eigenvectorUnitary.2.2,
      Matrix.one_mul]
  have hd : T (A x) = diagonal (RCLike.ofReal ∘ h.eigenvalues) :=
    h.conjStarAlgAut_star_eigenvectorUnitary
  have hn (k : n) : 0 ≤ h.eigenvalues k := hpos.eigenvalues_nonneg k
  have hz (i : ι) (k l : n) (heq : h.eigenvalues k + h.eigenvalues l = 0) :
      T (pderiv A x i) k l = 0 := by
    have hk : h.eigenvalues k = 0 := by linarith [hn k, hn l]
    have hl : h.eigenvalues l = 0 := by linarith [hn k, hn l]
    rw [← he]
    exact hker i _ _ (by rw [h.mulVec_eigenvectorBasis, hk, zero_smul])
      (by rw [h.mulVec_eigenvectorBasis, hl, zero_smul])
  let B (i : ι) := Matrix.of fun k l =>
    2 * T (pderiv A x i) k l / ((h.eigenvalues k + h.eigenvalues l : ℝ) : ℂ)
  let L (i : ι) := T.symm (B i)
  have hL (i : ι) : (L i).IsHermitian := by
    have hTD : (T (pderiv A x i)).IsHermitian := by
      change star (T (pderiv A x i)) = _
      rw [← map_star, Matrix.star_eq_conjTranspose, (hD i).eq]
    have hB : (B i).IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro k l
      simp only [B, of_apply, star_div₀, star_mul, hTD.apply]
      rw [add_comm (h.eigenvalues l), mul_comm]
      simp
    change star (T.symm (B i)) = _
    rw [← map_star, Matrix.star_eq_conjTranspose, hB.eq]
  refine ⟨L, hL, ?_, ?_⟩
  · intro i
    apply (show Function.Injective (fun M => T M) from T.injective)
    simp only [map_add, map_mul, map_nsmul, hd, L, StarAlgEquiv.apply_symm_apply]
    ext k l : 1
    simp only [Matrix.add_apply, diagonal_mul, mul_diagonal, RCLike.ofReal_eq_complex_ofReal,
      Function.comp_apply, B, of_apply, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
    by_cases heq : h.eigenvalues k + h.eigenvalues l = 0
    · simp [hz i k l heq]
    have hu : ((h.eigenvalues k + h.eigenvalues l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast heq
    rw [mul_comm _ (h.eigenvalues l : ℂ), ← add_mul, ← Complex.ofReal_add,
      mul_div_cancel₀ _ hu]
  intro i j
  have hs : (((L i * pderiv A x j).trace.re : ℝ) : ℂ) = (L i * pderiv A x j).trace := by
    apply Complex.conj_eq_iff_re.mp
    rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul,
      (hL i).eq, (hD j).eq, trace_mul_comm]
  rw [← hs]
  apply congrArg Complex.ofReal
  rw [qfim, dif_pos h, of_apply, ← ht (L i * pderiv A x j), map_mul]
  simp only [L, StarAlgEquiv.apply_symm_apply, he, trace, diag_apply, Matrix.mul_apply,
    Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hp : 0 < h.eigenvalues k + h.eigenvalues l
  · simp only [if_pos hp, B, of_apply, div_mul_eq_mul_div, mul_assoc, Complex.div_ofReal_re]
    simp [Complex.mul_re, mul_div_assoc]
  · have heq : h.eigenvalues k + h.eigenvalues l = 0 :=
      le_antisymm (not_lt.mp hp) (add_nonneg (hn k) (hn l))
    rw [if_neg hp]
    simp [B, hz i k l heq]

end ZhouSLD

namespace ZhouVar
open Matrix PurifMetrology
open scoped ComplexOrder

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

/-- Attainable second moments of Hermitian observables having prescribed responses. -/
noncomputable def costs (A : EuclideanSpace ℝ ι → Matrix n n ℂ) (x : EuclideanSpace ℝ ι)
    (t : ι → ℝ) : Set ℝ :=
  {z | ∃ X : Matrix n n ℂ, X.IsHermitian ∧
    (∀ j, (X * pderiv A x j).trace = (t j : ℂ)) ∧ z = (A x * X * X).trace.re}

variable {A : EuclideanSpace ℝ ι → Matrix n n ℂ} {x : EuclideanSpace ℝ ι}

/-- The optimal observable combines the symmetric logarithmic derivatives with
coefficients J⁻¹t. Every other feasible observable has excess cost equal to the
second moment of its difference from this one. -/
theorem opt (hp : (A x).PosSemidef) (hq : (qfim A x).PosDef)
    (hL : ∃ L : ι → Matrix n n ℂ, (∀ i, (L i).IsHermitian) ∧
      (∀ i, A x * L i + L i * A x = (2 : ℕ) • pderiv A x i) ∧
      (∀ i j, (L i * pderiv A x j).trace = (qfim A x i j : ℂ)))
    (t : ι → ℝ) :
    IsLeast (costs A x t) (t ⬝ᵥ ((qfim A x)⁻¹ *ᵥ t)) := by
  obtain ⟨L,hherm,hsld,hgram⟩ := hL
  let c := (qfim A x)⁻¹ *ᵥ t
  let Y := ∑ i, c i • L i
  have hY : Y.IsHermitian := by
    simp [IsHermitian, Y, Matrix.conjTranspose_sum, fun i => (hherm i).eq]
  have hc : qfim A x *ᵥ c = t := by
    rw [show c = (qfim A x)⁻¹ *ᵥ t from rfl, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hq.isUnit), one_mulVec]
  have hresp (j : ι) : (Y * pderiv A x j).trace = (t j : ℂ) := by
    rw [← congrFun hc j]
    simp only [Y, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, hgram,
      Complex.real_smul, mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Fintype.sum_congr _ _ fun i => ?_
    have he : qfim A x i j = qfim A x j i := by
      simpa only [star_trivial] using hq.isHermitian.apply j i
    rw [he, mul_comm]
  have cross (X : Matrix n n ℂ) (hX : ∀ j, (X * pderiv A x j).trace = (t j : ℂ)) :
      (A x * Y * X).trace.re + (A x * X * Y).trace.re = 2 * (t ⬝ᵥ c) := by
    have hi (i : ι) : (A x * L i * X).trace.re + (A x * X * L i).trace.re = 2 * t i := by
      rw [← Complex.add_re, trace_mul_cycle (A x) X (L i), ← trace_add,
        ← add_mul, hsld, two_smul, add_mul, trace_add, trace_mul_comm (pderiv A x i) X, hX]
      simp [two_mul]
    simp only [Y, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, trace_sum,
      trace_smul, Complex.re_sum, Complex.smul_re, smul_eq_mul, ← Finset.sum_add_distrib,
      dotProduct, Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun i => ?_
    rw [← mul_add, hi]
    ring
  have hv : (A x * Y * Y).trace.re = t ⬝ᵥ c := by linarith [cross Y hresp]
  refine ⟨⟨Y,hY,hresp,hv.symm⟩, ?_⟩
  rintro _ ⟨X,hX,hrespX,rfl⟩
  have hn := (Complex.nonneg_iff.mp (hp.mul_mul_conjTranspose_same (X - Y)).trace_nonneg).1
  rw [(hX.sub hY).eq, Matrix.mul_assoc, trace_mul_comm] at hn
  simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Complex.sub_re] at hn
  change t ⬝ᵥ c ≤ _
  linarith [cross X hrespX]

end ZhouVar

namespace ZhouVar
open Matrix PurifMetrology

private theorem quadratic_ext {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℝ} (hp : P.IsHermitian) (hq : Q.IsHermitian)
    (he : ∀ t : ι → ℝ, t ⬝ᵥ (P *ᵥ t) = t ⬝ᵥ (Q *ᵥ t)) : P = Q := by
  ext i j : 1
  have hi := he (Pi.single i 1)
  have hj := he (Pi.single j 1)
  have hij := he (Pi.single i 1 + Pi.single j 1)
  have h1 := hp.apply i j
  have h2 := hq.apply i j
  simp only [star_trivial, mulVec_add, mulVec_single_one, add_dotProduct,
    single_one_dotProduct, Pi.add_apply, Matrix.col_apply] at hi hj hij h1 h2
  linarith

/-- Preserving all attainable costs with zero environmental response identifies
the system block of the inverse Fisher information by real polarization. -/
theorem block {m k : ℕ} {n l : Type*} [Fintype n] [DecidableEq n] [Fintype l] [DecidableEq l]
    {A : EuclideanSpace ℝ (Fin m) → Matrix n n ℂ} {x : EuclideanSpace ℝ (Fin m)}
    {B : EuclideanSpace ℝ (Fin m ⊕ Fin k) → Matrix l l ℂ}
    {y : EuclideanSpace ℝ (Fin m ⊕ Fin k)}
    (hp : (qfim A x).PosDef) (hq : (qfim B y).PosDef)
    (ha : ∀ t, IsLeast (costs A x t) (t ⬝ᵥ ((qfim A x)⁻¹ *ᵥ t)))
    (hb : ∀ t, IsLeast (costs B y t) (t ⬝ᵥ ((qfim B y)⁻¹ *ᵥ t)))
    (he : ∀ t, costs A x t = costs B y (Sum.elim t (fun _ => 0))) :
    (qfim A x)⁻¹ = ((qfim B y)⁻¹).submatrix Sum.inl Sum.inl := by
  apply quadratic_ext hp.isHermitian.inv (hq.isHermitian.inv.submatrix Sum.inl)
  intro t
  have h := ha t
  rw [he t] at h
  refine (h.unique (hb _)).trans ?_
  simp [dotProduct, mulVec, Fintype.sum_sum_type]

end ZhouVar

namespace ZhouWeight
open Matrix PurifMetrology
open scoped MatrixOrder

variable {m k : ℕ}

lemma pad_pos {W : Matrix (Fin m) (Fin m) ℝ} (hW : 0 ≤ W) :
    0 ≤ weightStar (k := k) W := by
  obtain ⟨V, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hW
  refine CStarAlgebra.nonneg_iff_eq_star_mul_self.mpr ⟨weightStar V,?_⟩
  simp [weightStar, Matrix.star_eq_conjTranspose, fromBlocks_transpose, fromBlocks_multiply]

lemma pad_sqrt {W : Matrix (Fin m) (Fin m) ℝ} (hW : 0 ≤ W) :
    CFC.sqrt (weightStar (k := k) W) = weightStar (CFC.sqrt W) := by
  rw [CFC.sqrt_eq_iff _ _ (pad_pos hW) (pad_pos (CFC.sqrt_nonneg W))]
  simp [weightStar, fromBlocks_multiply, CFC.sqrt_mul_sqrt_self W hW]

lemma pad_trace (W : Matrix (Fin m) (Fin m) ℝ) :
    (weightStar (k := k) W).trace = W.trace := by
  simp [weightStar, trace, Fintype.sum_sum_type]

lemma pad_gram (M : Matrix (Fin m) (Fin m) ℝ) :
    (weightStar (k := k) M)ᵀ * weightStar M = weightStar (Mᵀ * M) := by
  simp [weightStar, fromBlocks_multiply, fromBlocks_transpose]

lemma pad_sandwich (W : Matrix (Fin m) (Fin m) ℝ)
    (M : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ) :
    weightStar W * M * weightStar W = weightStar (W * M.toBlocks₁₁ * W) := by
  conv_lhs => rw [← M.fromBlocks_toBlocks]
  simp [weightStar, fromBlocks_multiply]

lemma pad_trace_mul (W : Matrix (Fin m) (Fin m) ℝ)
    (M : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ) :
    (weightStar W * M).trace = (W * M.toBlocks₁₁).trace := by
  conv_lhs => rw [← M.fromBlocks_toBlocks]
  simp [weightStar, fromBlocks_multiply, trace, Fintype.sum_sum_type]

lemma sqrt_spectral {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W.PosSemidef) : CFC.sqrt W = hW.isHermitian.cfc Real.sqrt := by
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ W hW.nonneg, hW.isHermitian.cfc_eq]
  congr 1
  funext x
  simp [Real.coe_sqrt]
  rcases le_total 0 x with h|h
  · rw [max_eq_left h]
  rw [max_eq_right h, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos h]

lemma sum_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W.PosSemidef) : (CFC.sqrt W).trace =
      ∑ i, Real.sqrt (hW.isHermitian.eigenvalues i) := by
  rw [sqrt_spectral hW, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, hW.isHermitian.eigenvectorUnitary.2.1, Matrix.one_mul]
  simp [trace]


lemma sqrt_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W.PosSemidef) : psdSqrt W = CFC.sqrt W := by
  rw [psdSqrt, dif_pos hW.isHermitian, sqrt_spectral hW, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]
  rfl

lemma norm_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    traceNorm A = (CFC.sqrt (Aᵀ * A)).trace := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, sum_sqrt (posSemidef_conjTranspose_mul_self A)]
  rfl

lemma pad_norm (A : Matrix (Fin m) (Fin m) ℝ) :
    traceNorm (weightStar (k := k) A) = traceNorm A := by
  have hA : 0 ≤ Aᵀ * A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (posSemidef_conjTranspose_mul_self A).nonneg
  rw [norm_eq, pad_gram, pad_sqrt hA, pad_trace, norm_eq]

/-- The zero nuisance weight discards every off-diagonal and nuisance block.
Zero padding preserves the sum of singular values via the positive square root. -/
lemma obj {m k : ℕ} {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {A : EuclideanSpace ℝ (Fin m) → Matrix n n ℂ} {x : EuclideanSpace ℝ (Fin m)}
    {B : EuclideanSpace ℝ (Fin m ⊕ Fin k) → Matrix n' n' ℂ}
    {y : EuclideanSpace ℝ (Fin m ⊕ Fin k)}
    {X : Fin m → Matrix n n ℂ} {Y : Fin m ⊕ Fin k → Matrix n' n' ℂ}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosDef)
    (hZ : ∀ i j, Zmat B y Y (Sum.inl i) (Sum.inl j) = Zmat A x X i j) :
    holevoObjective B y (weightStar (k := k) W) Y = holevoObjective A x W X := by
  have hpad (f : ℂ → ℝ) : ((Zmat B y Y).map f).toBlocks₁₁ = (Zmat A x X).map f :=
    Matrix.ext fun i j => congrArg f (hZ i j)
  have h := hW.posSemidef
  rw [holevoObjective, holevoObjective, pad_trace_mul, hpad, sqrt_eq h,
    sqrt_eq (pad_pos h.nonneg).posSemidef, pad_sqrt h.nonneg, pad_sandwich, hpad, pad_norm]

end ZhouWeight

namespace ZhouTransfer
open Matrix PurifMetrology

variable {m k : ℕ} {n N : Type*} [Fintype n] [Fintype N]
    {A : EuclideanSpace ℝ (Fin m) → Matrix n n ℂ} {x : EuclideanSpace ℝ (Fin m)}
    {B : EuclideanSpace ℝ (Fin m ⊕ Fin k) → Matrix N N ℂ}
    {y : EuclideanSpace ℝ (Fin m ⊕ Fin k)}

lemma same {v : N → ℂ} {X Y : Matrix N N ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (h : X *ᵥ v = Y *ᵥ v) : X * proj v = Y * proj v ∧ proj v * X = proj v * Y := by
  have he : X * proj v = Y * proj v := by
    rw [proj, mul_vecMulVec, mul_vecMulVec, h]
  refine ⟨he, ?_⟩
  have hp : (proj v)ᴴ = proj v := by simp [proj]
  simpa only [conjTranspose_mul, hp, hX.eq, hY.eq] using congrArg Matrix.conjTranspose he

lemma sameD {P D X Y : Matrix N N ℂ} (hD : D * P + P * D = D)
    (hr : X * P = Y * P) (hl : P * X = P * Y) :
    (X * D).trace = (Y * D).trace := by
  calc
    _ = (X * (D * P + P * D)).trace := by rw [hD]
    _ = (Y * (D * P + P * D)).trace := by
      rw [Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, ← Matrix.mul_assoc X P,
        ← Matrix.mul_assoc Y P, hr, ← Matrix.mul_assoc X D, ← Matrix.mul_assoc Y D,
        trace_mul_comm _ P, trace_mul_comm (Y * D) P, ← Matrix.mul_assoc P X,
        ← Matrix.mul_assoc P Y, hl]
    _ = _ := by rw [hD]

/-- A matched pair has exactly the same action on the purification, after
lifting the system operator. This preserves all responses and joint moments. -/
structure Match (A : EuclideanSpace ℝ (Fin m) → Matrix n n ℂ) (x : EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin m ⊕ Fin k) → Matrix N N ℂ)
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin k)) where
  rel : Matrix n n ℂ → Matrix N N ℂ → Prop
  forward : ∀ X, X.IsHermitian → ∃ Y, Y.IsHermitian ∧ rel X Y
  backward : ∀ Y, Y.IsHermitian →
    (∀ j, (Y * pderiv B y (Sum.inr j)).trace = 0) → ∃ X, X.IsHermitian ∧ rel X Y
  resp : ∀ {X Y}, rel X Y → ∀ j,
    (Y * pderiv B y j).trace = Sum.elim (fun i => (X * pderiv A x i).trace) (fun _ => 0) j
  moment : ∀ {X Y X' Y'}, rel X Y → rel X' Y' →
    (B y * Y * Y').trace = (A x * X * X').trace

theorem costs (h : Match A x B y) (t : Fin m → ℝ) :
    ZhouVar.costs A x t = ZhouVar.costs B y (Sum.elim t (fun _ => 0)) := by
  ext z
  constructor
  · rintro ⟨X,hX,ht,rfl⟩
    obtain ⟨Y,hY,hr⟩ := h.forward X hX
    refine ⟨Y,hY,?_,by rw [h.moment hr hr]⟩
    intro j
    rw [h.resp hr]
    cases j <;> simp [ht]
  · rintro ⟨Y,hY,ht,rfl⟩
    obtain ⟨X,hX,hr⟩ := h.backward Y hY (fun j => by simpa using ht (.inr j))
    refine ⟨X,hX,?_,by rw [h.moment hr hr]⟩
    intro j
    exact (h.resp hr (.inl j)).symm.trans (ht (.inl j))

theorem holevo [DecidableEq N] (h : Match A x B y)
    (hopt : ∀ t, IsLeast (ZhouVar.costs B y t) (t ⬝ᵥ ((qfim B y)⁻¹ *ᵥ t)))
    (W : Matrix (Fin m) (Fin m) ℝ)
    (obj : ∀ X Y, (∀ i j, Zmat B y Y (Sum.inl i) (Sum.inl j) = Zmat A x X i j) →
      holevoObjective B y (weightStar W) Y = holevoObjective A x W X) :
    hcrb A x W = hcrb B y (weightStar W) := by
  unfold hcrb
  apply congrArg sInf
  ext z
  constructor
  · rintro ⟨X,⟨hX,hF⟩,rfl⟩
    choose Y hY hr using fun i => h.forward (X i) (hX i)
    choose T hT hresp _ using fun i : Fin k =>
      (hopt (fun j => if Sum.inr i = j then 1 else 0)).1
    refine ⟨Sum.elim Y T, ⟨?_,?_⟩, obj X _ (fun i j => h.moment (hr i) (hr j))⟩
    · rintro (i|i)
      · exact hY i
      · exact hT i
    · rintro (i|i) j
      · rw [Sum.elim_inl, h.resp (hr i)]
        cases j <;> simp [hF]
      · simpa only [Sum.elim_inr, apply_ite Complex.ofReal, Complex.ofReal_one,
          Complex.ofReal_zero] using hresp i j
  · rintro ⟨Y,⟨hY,hF⟩,rfl⟩
    choose X hX hr using fun i => h.backward (Y (.inl i)) (hY _) (fun j => by simp [hF])
    refine ⟨X, ⟨hX, ?_⟩, (obj X Y fun i j => h.moment (hr i) (hr j)).symm⟩
    intro i j
    simpa using (h.resp (hr i) (.inl j)).symm.trans (hF _ _)
end ZhouTransfer

namespace ZhouTransfer
open Matrix PurifMetrology

theorem model {m d r : ℕ} (hrd : r ≤ d)
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    (ho : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    {Ω : Set (EuclideanSpace ℝ (Fin (r ^ 2 - 1)))}
    {f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ)}
    {H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ}
    {θ : EuclideanSpace ℝ (Fin m)} {φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))}
    (hE : IsEnvBasis Ω f H) (hθ : θ ∈ Θ) (hφ : φ ∈ Ω) :
    Nonempty (Match ρ θ (purFamily hrd lam e f) (joinParam θ φ)) := by
  let P := purFamily hrd lam e f (joinParam θ φ)
  let L := fun X : Matrix (Fin d) (Fin d) ℂ => ZhouLift.lift (r := r) X
  have he : ZhouAt Ω f H φ :=
    ⟨hE.isOpen, hE.orthonormal, hE.deriv_eq φ hφ,
      hE.traceless φ hφ, hE.linearIndependent φ hφ⟩
  refine ⟨⟨fun X Y => Y * P = L X * P ∧ P * Y = P * L X, ?_, ?_, ?_, ?_⟩⟩
  · intro X hX
    exact ⟨L X, ZhouLift.herm hX, rfl, rfl⟩
  · intro Y hY hzero
    obtain ⟨X,hX,hXY⟩ := ZhouRev.reverse hrd hS hθ hE hφ Y hY hzero
    refine ⟨X, hX, same (v := purVec hrd lam e f θ φ) hY (ZhouLift.herm hX) ?_⟩
    ext p : 1
    exact (hXY p.1 p.2).trans (ZhouLift.mulVec X _ p.1 p.2).symm
  · intro X Y h j
    exact (sameD (ZhouDer.idempD hrd ho hS he hθ hφ j) h.1 h.2).trans
      (ZhouLift.derivative hrd ho hS he hθ hφ X j)
  · intro X Y X' Y' h h'
    change (P * Y * Y').trace = _
    calc
      _ = (P * L X * L X').trace := by
        rw [h.2, trace_mul_cycle, trace_mul_cycle P (L X) (L X')]
        rw [h'.1]
      _ = _ := ZhouLift.product hrd hS he hθ hφ X X'
end ZhouTransfer

open Matrix PurifMetrology
open scoped ComplexOrder

theorem solution {m d r : ℕ} (hrd : r ≤ d)
    (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (hA : AppendixA Θ ρ r lam e)
    (Ω : Set (EuclideanSpace ℝ (Fin (r ^ 2 - 1))))
    (f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ))
    (H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ)
    (hE : IsEnvBasis Ω f H) :
    (∀ θ ∈ Θ, ∀ φ ∈ Ω,
      (qfim ρ θ)⁻¹ =
        ((qfim (purFamily hrd lam e f) (joinParam θ φ))⁻¹).submatrix Sum.inl Sum.inl) ∧
    (∀ W : Matrix (Fin m) (Fin m) ℝ, W.PosDef → ∀ θ ∈ Θ, ∀ φ ∈ Ω,
      hcrb ρ θ W = hcrb (purFamily hrd lam e f) (joinParam θ φ) (weightStar W)) := by
  have hS := hA.regular.spectral
  have ho := hA.isOpen
  suffices both : ∀ θ ∈ Θ, ∀ φ ∈ Ω,
      (qfim ρ θ)⁻¹ =
        ((qfim (purFamily hrd lam e f) (joinParam θ φ))⁻¹).submatrix Sum.inl Sum.inl ∧
      ∀ W : Matrix (Fin m) (Fin m) ℝ, W.PosDef →
        hcrb ρ θ W = hcrb (purFamily hrd lam e f) (joinParam θ φ) (weightStar W) from
    ⟨fun θ hθ φ hφ => (both θ hθ φ hφ).1, fun W hW θ hθ φ hφ => (both θ hθ φ hφ).2 W hW⟩
  intro θ hθ φ hφ
  have he : ZhouAt Ω f H φ :=
    ⟨hE.isOpen, hE.orthonormal, hE.deriv_eq φ hφ, hE.traceless φ hφ,
      hE.linearIndependent φ hφ⟩
  have hp := hA.regular.qfim_posDef θ hθ
  have hq := ZhouPoint.positive hrd ho hS he hθ hφ hp
  obtain ⟨M⟩ := ZhouTransfer.model hrd ho hS hE hθ hφ
  obtain ⟨ha, da, ka⟩ := ZhouKernel.mixed ho hS hθ
  obtain ⟨hb, db, kb⟩ := ZhouKernel.pure hrd ho hS he hθ hφ
  have optA := ZhouVar.opt ha hp (ZhouSLD.exists_sld ha da ka)
  have optB := ZhouVar.opt hb hq (ZhouSLD.exists_sld hb db kb)
  refine ⟨ZhouVar.block hp hq optA optB (ZhouTransfer.costs M), ?_⟩
  intro W hW
  exact ZhouTransfer.holevo M optB W (fun _ _ hZ => ZhouWeight.obj hW hZ)
