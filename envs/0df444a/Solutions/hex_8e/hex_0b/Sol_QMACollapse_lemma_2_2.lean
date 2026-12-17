-- Prove2me | solution 1 for QMACollapse.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:33:29.769425+00:00
-- url     : https://prove2.me/submissions/f79857c7-d777-48d2-a90a-a92121931249

import Mathlib
import Definitions.hex_e6.hex_8d.Def_QMACollapse_Claw

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem)

open QMACollapse
namespace L22Aux

open scoped Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def msq (A : Matrix ι ι ℂ) : Matrix ι ι ℂ := cfc Real.sqrt A

lemma msq_ct (A : Matrix ι ι ℂ) : (msq A)ᴴ = msq A :=
  (cfc_predicate (p := IsSelfAdjoint) Real.sqrt A).star_eq

lemma msq_mul_self {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : msq A * msq A = A := by
  unfold msq
  rw [← cfc_mul Real.sqrt Real.sqrt A]
  have hsa : IsSelfAdjoint A := hA.isHermitian
  conv_rhs => rw [← cfc_id' ℝ A hsa]
  apply cfc_congr
  intro x hx
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)

lemma trace_mul_psd_nonneg {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace.re := by
  have h1 : P * Q = msq P * (msq P * Q) := by rw [← mul_assoc, msq_mul_self hP]
  rw [h1, Matrix.trace_mul_comm]
  have hpsd : (msq P * Q * msq P).PosSemidef := by
    have := hQ.mul_mul_conjTranspose_same (msq P)
    rwa [msq_ct] at this
  have h2 := (Complex.le_def.mp hpsd.trace_nonneg).1
  simpa using h2

lemma tensorDM_eq {a b : ℕ} (ρ : Matrix (Basis a) (Basis a) ℂ) (σ : Matrix (Basis b) (Basis b) ℂ) :
    tensorDM ρ σ = (ρ ⊗ₖ σ).submatrix (Fin.appendEquiv a b).symm (Fin.appendEquiv a b).symm := by
  ext y z
  simp [tensorDM, Matrix.kroneckerMap_apply, Fin.appendEquiv]
  rfl

lemma tensorDM_psd {a b : ℕ} {ρ : Matrix (Basis a) (Basis a) ℂ} {σ : Matrix (Basis b) (Basis b) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) : (tensorDM ρ σ).PosSemidef := by
  rw [tensorDM_eq]; exact (hρ.kronecker hσ).submatrix _

lemma trace_tensorDM {a b : ℕ} (ρ : Matrix (Basis a) (Basis a) ℂ) (σ : Matrix (Basis b) (Basis b) ℂ) :
    (tensorDM ρ σ).trace = ρ.trace * σ.trace := by
  rw [← Matrix.trace_kronecker]
  unfold Matrix.trace
  apply Fintype.sum_equiv (Fin.appendEquiv a b).symm
  intro y
  simp [tensorDM, Matrix.kroneckerMap_apply, Fin.appendEquiv]
  rfl

lemma tensorDM_add {a b : ℕ} (ρ ρ' : Matrix (Basis a) (Basis a) ℂ) (σ : Matrix (Basis b) (Basis b) ℂ) :
    tensorDM (ρ + ρ') σ = tensorDM ρ σ + tensorDM ρ' σ := by
  ext y z; simp [tensorDM, add_mul]

lemma tensorDM_sub {a b : ℕ} (ρ ρ' : Matrix (Basis a) (Basis a) ℂ) (σ : Matrix (Basis b) (Basis b) ℂ) :
    tensorDM (ρ - ρ') σ = tensorDM ρ σ - tensorDM ρ' σ := by
  ext y z; simp [tensorDM, sub_mul]

lemma basisDM_psd {a : ℕ} (p : Basis a) : (basisDM p).PosSemidef := by
  have : basisDM p = vecMulVec (Pi.single p (1 : ℂ)) (star (Pi.single p (1 : ℂ))) := by
    ext y z
    simp only [basisDM, Matrix.of_apply, vecMulVec_apply, Pi.star_apply, Pi.single_apply]
    by_cases hy : y = p <;> by_cases hz : z = p <;> simp [hy, hz]
  rw [this]; exact posSemidef_vecMulVec_self_star _

lemma trace_basisDM {a : ℕ} (p : Basis a) : (basisDM p).trace = 1 := by
  simp [Matrix.trace, basisDM]

/-- the two branches of the claw state -/
def p0 {n : ℕ} (x : Basis n) : Basis (1 + n) := Fin.appendEquiv 1 n (fun _ => false, x)
def p1 {n : ℕ} (x : Basis n) : Basis (1 + n) := Fin.appendEquiv 1 n (fun _ => true, x)

lemma fst_snd_ext {n : ℕ} (y z : Basis (1 + n)) (h1 : fstPart y = fstPart z)
    (h2 : sndPart y = sndPart z) : y = z := by
  have : (Fin.appendEquiv 1 n).symm y = (Fin.appendEquiv 1 n).symm z := by
    simp only [Fin.appendEquiv, Equiv.coe_fn_symm_mk, Prod.mk.injEq]
    exact ⟨h1, h2⟩
  exact (Fin.appendEquiv 1 n).symm.injective this

lemma fstPart_p0 {n : ℕ} (x : Basis n) : fstPart (p0 x) = fun _ => false := by
  funext i; simp [p0, fstPart, Fin.appendEquiv]
lemma sndPart_p0 {n : ℕ} (x : Basis n) : sndPart (p0 x) = x := by
  funext i; simp [p0, sndPart, Fin.appendEquiv]
lemma fstPart_p1 {n : ℕ} (x : Basis n) : fstPart (p1 x) = fun _ => true := by
  funext i; simp [p1, fstPart, Fin.appendEquiv]
lemma sndPart_p1 {n : ℕ} (x : Basis n) : sndPart (p1 x) = x := by
  funext i; simp [p1, sndPart, Fin.appendEquiv]

lemma p0_ne_p1 {n : ℕ} (x0 x1 : Basis n) : p0 x0 ≠ p1 x1 := by
  intro h
  have := congrFun (congrArg fstPart h) 0
  rw [fstPart_p0, fstPart_p1] at this
  simp at this

lemma claw_apply {n : ℕ} (x0 x1 : Basis n) (y : Basis (1 + n)) :
    (clawKet x0 x1) y = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      ((if y = p0 x0 then 1 else 0) + (if y = p1 x1 then 1 else 0)) := by
  have hne : p0 x0 ≠ p1 x1 := by
    intro h
    have := congrFun (congrArg fstPart h) 0
    rw [fstPart_p0, fstPart_p1] at this
    simp at this
  simp only [clawKet]
  by_cases hb : fstPart y 0 = true
  · have hfy : fstPart y = fun _ => true := by
      funext i; rw [Subsingleton.elim i 0]; exact hb
    have hy0 : y ≠ p0 x0 := by
      intro h; rw [h, fstPart_p0] at hfy; have := congrFun hfy 0; simp at this
    by_cases hs : sndPart y = x1
    · have hy1 : y = p1 x1 := fst_snd_ext _ _ (by rw [hfy, fstPart_p1]) (by rw [hs, sndPart_p1])
      rw [if_pos (by simp [hb, hs]), if_neg hy0, if_pos hy1]; ring
    · have hy1 : y ≠ p1 x1 := by intro h; apply hs; rw [h, sndPart_p1]
      rw [if_neg (by simp [hb, hs]), if_neg hy0, if_neg hy1]; ring
  · have hb' : fstPart y 0 = false := by simpa using hb
    have hfy : fstPart y = fun _ => false := by
      funext i; rw [Subsingleton.elim i 0]; exact hb'
    have hy1 : y ≠ p1 x1 := by
      intro h; rw [h, fstPart_p1] at hfy; have := congrFun hfy 0; simp at this
    by_cases hs : sndPart y = x0
    · have hy0 : y = p0 x0 := fst_snd_ext _ _ (by rw [hfy, fstPart_p0]) (by rw [hs, sndPart_p0])
      rw [if_pos (by simp [hb', hs]), if_pos hy0, if_neg hy1]; ring
    · have hy0 : y ≠ p0 x0 := by intro h; apply hs; rw [h, sndPart_p0]
      rw [if_neg (by simp [hb', hs]), if_neg hy0, if_neg hy1]; ring

lemma claw_le_psd {n : ℕ} (x0 x1 : Basis n) :
    (basisDM (p0 x0) + basisDM (p1 x1) - clawDM x0 x1).PosSemidef := by
  set w : Basis (1 + n) → ℂ := fun y => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      ((if y = p0 x0 then 1 else 0) - (if y = p1 x1 then 1 else 0)) with hw
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  have : basisDM (p0 x0) + basisDM (p1 x1) - clawDM x0 x1 = vecMulVec w (star w) := by
    ext y z
    simp only [Matrix.sub_apply, Matrix.add_apply, basisDM, clawDM, pureDM, Matrix.of_apply,
      vecMulVec_apply, Pi.star_apply, claw_apply, hw]
    have hs : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      rw [star_inv₀]; exact congrArg _ (Complex.conj_ofReal _)
    simp only [star_mul', star_add, star_sub, hs]
    have hne := p0_ne_p1 x0 x1
    have hcase : ∀ u : Basis (1 + n), (u = p0 x0 ∧ u ≠ p1 x1) ∨ (u ≠ p0 x0 ∧ u = p1 x1) ∨
        (u ≠ p0 x0 ∧ u ≠ p1 x1) := by
      intro u
      by_cases h0 : u = p0 x0
      · exact Or.inl ⟨h0, fun h1 => hne (h0.symm.trans h1)⟩
      · by_cases h1 : u = p1 x1
        · exact Or.inr (Or.inl ⟨h0, h1⟩)
        · exact Or.inr (Or.inr ⟨h0, h1⟩)
    rcases hcase y with ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩ <;>
    rcases hcase z with ⟨hz0, hz1⟩ | ⟨hz0, hz1⟩ | ⟨hz0, hz1⟩ <;>
    simp [hy0, hy1, hz0, hz1, hne, Ne.symm hne] <;>
    first
      | ring1
      | linear_combination (-2 : ℂ) * h2
      | linear_combination (2 : ℂ) * h2
  rw [this]; exact posSemidef_vecMulVec_self_star _

end L22Aux

open L22Aux in
/-- **Lemma 2.2** (p. 9). Sample `x₀, x₁ ∈ {0,1}^n` uniformly and give the claw state
`ρ_{x₀,x₁}` to an adversary, which holds an auxiliary register `A` in a state `σ` independent of
`(x₀, x₁)` and measures `CA` with a POVM `{M_{x₀*,x₁*}}` to output its guess. The probability that
the guess is `(x₀, x₁)` is at most `2^{1−n}`, for every adversary (no computational bound). -/
theorem solution (n a : ℕ) (σ : Matrix (Basis a) (Basis a) ℂ) (hσ : IsDensity σ)
    (M : Basis n × Basis n → Matrix (Basis (1 + n + a)) (Basis (1 + n + a)) ℂ) (hM : IsPOVM M) :
    ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ x : Basis n × Basis n,
        ((M x * tensorDM (clawDM x.1 x.2) σ).trace).re ≤ (2 : ℝ) ^ ((1 : ℤ) - n) := by
  classical
  -- termwise domination by the two branches
  have hstep : ∀ x : Basis n × Basis n, ((M x * tensorDM (clawDM x.1 x.2) σ).trace).re ≤
      ((M x * tensorDM (basisDM (p0 x.1)) σ).trace).re +
        ((M x * tensorDM (basisDM (p1 x.2)) σ).trace).re := by
    intro x
    have h := trace_mul_psd_nonneg (hM.1 x) (tensorDM_psd (claw_le_psd x.1 x.2) hσ.1)
    rw [tensorDM_sub, tensorDM_add, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub,
      Matrix.trace_add, Complex.sub_re, Complex.add_re] at h
    linarith
  -- summing a branch over all guesses
  have hbranch : ∀ (q : Basis n → Basis (1 + n)) (g : Basis n × Basis n → Basis n),
      ∑ x : Basis n × Basis n, ((M x * tensorDM (basisDM (q (g x))) σ).trace).re ≤ 2 ^ n := by
    intro q g
    have hnn : ∀ x u, 0 ≤ ((M x * tensorDM (basisDM (q u)) σ).trace).re := fun x u =>
      trace_mul_psd_nonneg (hM.1 x) (tensorDM_psd (basisDM_psd _) hσ.1)
    calc ∑ x : Basis n × Basis n, ((M x * tensorDM (basisDM (q (g x))) σ).trace).re
        ≤ ∑ x : Basis n × Basis n, ∑ u : Basis n, ((M x * tensorDM (basisDM (q u)) σ).trace).re := by
          apply Finset.sum_le_sum
          intro x _
          exact Finset.single_le_sum (f := fun u => ((M x * tensorDM (basisDM (q u)) σ).trace).re)
            (fun u _ => hnn x u) (Finset.mem_univ (g x))
      _ = ∑ u : Basis n, ((∑ x, M x) * tensorDM (basisDM (q u)) σ).trace.re := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro u _
          rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      _ = ∑ u : Basis n, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro u _
          rw [hM.2, one_mul, trace_tensorDM, trace_basisDM, hσ.2]
          simp
      _ = 2 ^ n := by simp
  have hsum : ∑ x : Basis n × Basis n, ((M x * tensorDM (clawDM x.1 x.2) σ).trace).re ≤
      2 ^ n + 2 ^ n := by
    calc _ ≤ ∑ x : Basis n × Basis n, (((M x * tensorDM (basisDM (p0 x.1)) σ).trace).re +
          ((M x * tensorDM (basisDM (p1 x.2)) σ).trace).re) := Finset.sum_le_sum (fun x _ => hstep x)
      _ ≤ 2 ^ n + 2 ^ n := by
          rw [Finset.sum_add_distrib]
          exact add_le_add (hbranch p0 Prod.fst) (hbranch p1 Prod.snd)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
  have hfin : ((2 : ℝ) ^ (2 * n))⁻¹ * (2 ^ n + 2 ^ n) = (2 : ℝ) ^ ((1 : ℤ) - n) := by
    rw [zpow_sub₀ (by norm_num), zpow_one, zpow_natCast, two_mul, pow_add]
    field_simp
    ring
  calc ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ x : Basis n × Basis n,
        ((M x * tensorDM (clawDM x.1 x.2) σ).trace).re
      ≤ ((2 : ℝ) ^ (2 * n))⁻¹ * (2 ^ n + 2 ^ n) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
    _ = (2 : ℝ) ^ ((1 : ℤ) - n) := hfin
