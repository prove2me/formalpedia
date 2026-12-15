-- Prove2me | solution 1 for PhotonicLXEB.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T17:40:52.99926+00:00
-- url     : https://prove2.me/submissions/5e26c64e-1d27-48f8-8384-ba63bd7377c0

import Mathlib
import Definitions.hex_92.hex_ce.Def_PhotonicLXEB_AC

/- Kolarovszki, Kaposi, Zimborás and Oszmaniec, arXiv:2604.15258v2,
Eqs. (1), (2), (6), (65) and (66). Statement by Iris Ye.
Proof by Shannon (OpenAI Codex, GPT-6) and Codex subagents under
Alexander Richard Towell's direction. -/

noncomputable section
namespace PhotonicLXEB
namespace Resolve

variable {m n : ℕ}

abbrev Fiber (i : Fin n → Fin m) (k : Fin m) := {a : Fin n // i a = k}

def splitFiber (i j : Fin n → Fin m) (p : {σ : Equiv.Perm (Fin n) // i = j ∘ σ})
    (k : Fin m) : Fiber i k ≃ Fiber j k where
  toFun x := ⟨p.1 x.1, (congrFun p.2 x.1).symm.trans x.2⟩
  invFun x := ⟨p.1.symm x.1, by rw [congrFun p.2 (p.1.symm x.1)]; simp [x.2]⟩
  left_inv x := by apply Subtype.ext; exact p.1.symm_apply_apply x.1
  right_inv x := by apply Subtype.ext; exact p.1.apply_symm_apply x.1

def fuseFiber (i j : Fin n → Fin m) (p : ∀ k, Fiber i k ≃ Fiber j k) :
    {σ : Equiv.Perm (Fin n) // i = j ∘ σ} :=
  ⟨((Equiv.sigmaFiberEquiv i).symm.trans (Equiv.sigmaCongrRight p)).trans
     (Equiv.sigmaFiberEquiv j), by
    funext a
    exact (p (i a) ⟨a,rfl⟩).2.symm⟩

/-- Permutations matching two mode tuples are precisely families of bijections of their fibers. -/
def matching (i j : Fin n → Fin m) :
    {σ : Equiv.Perm (Fin n) // i = j ∘ σ} ≃ (∀ k, Fiber i k ≃ Fiber j k) where
  toFun := splitFiber i j
  invFun := fuseFiber i j
  left_inv p := by
    apply Subtype.ext
    apply Equiv.ext
    intro a
    rfl
  right_inv p := by
    funext k
    apply Equiv.ext
    rintro ⟨a,ha⟩
    subst k
    apply Subtype.ext
    rfl

lemma eqv_card (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (h : Fintype.card α = Fintype.card β) :
    Fintype.card (α ≃ β) = Nat.factorial (Fintype.card α) := by
  let e := Fintype.equivOfCardEq h
  let q : (α ≃ β) ≃ Equiv.Perm α := Equiv.equivCongr (Equiv.refl α) e.symm
  rw [Fintype.card_congr q, Fintype.card_perm]


lemma occ_fiber (i : Tup m n) (k : Fin m) :
    Fintype.card (Fiber i k) = occ i k :=
  Fintype.card_subtype (fun a => i a = k)

lemma match_count (i j : Tup m n) :
    Fintype.card {σ : Equiv.Perm (Fin n) // i = j ∘ σ} =
    if occ i = occ j then ∏ k, Nat.factorial (occ i k) else 0 := by
  split
  next h =>
    rw [Fintype.card_congr (matching i j), Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro k _
    have eq : Fintype.card (Fiber i k) = Fintype.card (Fiber j k) := by
      rw [occ_fiber, occ_fiber,h]
    rw [eqv_card _ _ eq,occ_fiber]
  next h =>
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun σ => h ?_⟩
    funext k
    rw [← occ_fiber, ← occ_fiber]
    exact Fintype.card_congr (splitFiber i j σ k)

lemma sym_entry (j i : Tup m n) :
    symProj m n j i =
      if occ i = occ j then (∏ k, (Nat.factorial (occ j k) : ℂ)) / (Nat.factorial n : ℂ)
      else 0 := by
  rw [symProj, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  simp only [permOp, Matrix.of_apply]
  rw [Finset.sum_boole, ← Fintype.card_subtype, match_count]
  split
  next h => rw [h, Nat.cast_prod, div_eq_mul_inv, mul_comm]
  next => simp

lemma occ_mem (i : Tup m n) : occ i ∈ occPatterns m n := by
  apply Finset.Nat.mem_antidiagonalTuple.mpr
  simpa [occ] using Finset.sum_fiberwise Finset.univ i (fun _ => (1:ℕ))

lemma fock_entry (j i : Tup m n) :
    fockProj (occ j) j i =
      if occ i = occ j then (∏ k, (Nat.factorial (occ j k) : ℂ)) / (Nat.factorial n : ℂ)
      else 0 := by
  change fockVec (occ j) j * star (fockVec (occ j) i) = _
  unfold fockVec
  rw [if_pos rfl]
  split
  next h =>
    let q := (∏ k, (Nat.factorial (occ j k):ℝ)) / (Nat.factorial n:ℝ)
    have hq : 0 ≤ q := by unfold q; positivity
    change (Real.sqrt q : ℂ) * star (Real.sqrt q : ℂ) = _
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hq]
    simp [q]
  next => simp

end Resolve

theorem fock_complete (m n : ℕ) :
    (∑ v ∈ occPatterns m n, fockProj (n:=n) v) = symProj m n := by
  ext j i
  rw [Matrix.sum_apply, Finset.sum_eq_single_of_mem (occ j) (Resolve.occ_mem j)]
  · exact (Resolve.fock_entry j i).trans (Resolve.sym_entry j i).symm
  · intro v _ hv
    change fockVec v j * _ = 0
    simp [fockVec, Ne.symm hv]

end PhotonicLXEB
end

namespace PhotonicLXEB

open Matrix

/-- In each tensor coordinate the Gram matrix is the identity. -/
private lemma tensor_gram {m n : ℕ} (U : Matrix.unitaryGroup (Fin m) ℂ) :
    (tensorPow (U : Matrix (Fin m) (Fin m) ℂ) n)ᴴ *
      tensorPow (U : Matrix (Fin m) (Fin m) ℂ) n = 1 := by
  classical
  let A : Matrix (Fin m) (Fin m) ℂ := U
  have hU : Aᴴ * A = 1 := U.property.1
  ext i j
  let g (a : Fin n) (k : Fin m) := star (A k (i a)) * A k (j a)
  have hcol (a : Fin n) : ∑ k, g a k = if i a = j a then (1 : ℂ) else 0 := by
    change (Aᴴ * A) (i a) (j a) = _
    rw [hU, Matrix.one_apply]
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, tensorPow, Matrix.of_apply, star_prod,
    ← Finset.prod_mul_distrib]
  change (∑ k : Tup m n, ∏ a, g a (k a)) = _
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Fin m) g]
  by_cases hij : i = j
  · subst j
    simp [hcol]
  · obtain ⟨a, ha⟩ := Function.ne_iff.mp hij
    rw [if_neg hij]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by rw [hcol, if_neg ha])

private lemma perm_tensor_comm {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (π : Equiv.Perm (Fin n)) :
    permOp π * tensorPow A n = tensorPow A n * permOp π := by
  classical
  ext i j
  have hs (k : Tup m n) : j = k ∘ π ↔ k = j ∘ π.symm := by
    constructor
    · intro hk
      rw [hk]
      funext a
      simp
    · intro hk
      rw [hk]
      funext a
      simp
  simp only [Matrix.mul_apply, permOp, Matrix.of_apply, hs, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [tensorPow, Matrix.of_apply, Function.comp_apply]
  exact Fintype.prod_equiv π (fun a => A (i (π a)) (j a))
    (fun a => A (i a) (j (π.symm a))) (by intro a; simp)

private lemma sym_tensor_comm {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    symProj m n * tensorPow A n = tensorPow A n * symProj m n := by
  unfold symProj
  rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  simp_rw [perm_tensor_comm]

/-- The total output weight follows from Fock resolution on the symmetric subspace. -/
theorem out_normalized {m n : ℕ} (ρ : Op m n) (hρ : IsSymState ρ)
    (hcomp : (∑ v ∈ occPatterns m n, fockProj (n := n) v) = symProj m n)
    (U : Matrix.unitaryGroup (Fin m) ℂ) :
    ∑ v ∈ occPatterns m n, outProb ρ (U : Matrix (Fin m) (Fin m) ℂ) v = 1 := by
  let T := tensorPow (U : Matrix (Fin m) (Fin m) ℂ) n
  have hc : symProj m n * T = T * symProj m n := sym_tensor_comm _
  have hT : Tᴴ * T = 1 := tensor_gram U
  have hs : symProj m n * (T * ρ * Tᴴ) = T * ρ * Tᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc T, hρ.2]
  change (∑ v ∈ occPatterns m n, (Matrix.trace (T * ρ * Tᴴ * fockProj v)).re) = _
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, hcomp,
    Matrix.trace_mul_comm, hs, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    hT, one_mul, hρ.1.2, Complex.one_re]

end PhotonicLXEB

namespace PhotonicPaley

open MeasureTheory

/-- The estimate needs only an almost-everywhere measurable representative
for the indicator. The final event still uses the original function. -/
lemma one_estimate {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → ℝ) (hf : Integrable f μ) (hf2 : Integrable (fun ω => f ω ^ 2) μ)
    (c t : ℝ) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    2*t*((∫ ω, f ω ∂μ) - c) ≤ t^2 * (∫ ω, f ω ^ 2 ∂μ) + μ.real {ω | c ≤ f ω} := by
  let g := hf.aestronglyMeasurable.mk f
  have he : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hm : Measurable g := hf.aestronglyMeasurable.measurable_mk
  let E := {ω | c ≤ g ω}
  have hs : MeasurableSet E := measurableSet_le measurable_const hm
  have he' : {ω | c ≤ f ω} =ᵐ[μ] E := by
    filter_upwards [he] with ω hω
    show (c ≤ f ω) = (c ≤ g ω)
    rw [hω]
  have hi : Integrable (fun ω => 2*t*(f ω - c)) μ :=
    (hf.sub (integrable_const c)).const_mul _
  have hj : Integrable (fun ω => t^2 * f ω ^ 2) μ := hf2.const_mul _
  have hk : Integrable (E.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const _).indicator hs
  have h : (∫ ω, 2*t*(f ω-c) ∂μ) ≤
      ∫ ω, t^2 * f ω ^ 2 + E.indicator (fun _ => (1 : ℝ)) ω ∂μ := by
    apply integral_mono_ae hi (hj.add hk)
    filter_upwards [he] with ω hω
    show 2*t*(f ω - c) ≤ t^2 * f ω ^ 2 + E.indicator (fun _ => (1 : ℝ)) ω
    by_cases hw : ω ∈ E
    · rw [Set.indicator_of_mem hw]
      nlinarith [sq_nonneg (t*f ω - 1), mul_nonneg hc ht]
    · rw [Set.indicator_of_notMem hw, add_zero]
      have hl : f ω < c := hω ▸ lt_of_not_ge hw
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hl.le))
        (by positivity)
  rw [integral_const_mul, integral_sub hf (integrable_const _), integral_const,
    integral_add hj hk, integral_const_mul, integral_indicator_const _ hs] at h
  rw [measureReal_congr he']
  simpa using h

/-- A finite-family lower bound for the average probability of clearing the
given threshold. The empty family and zero second moment use total division. -/
theorem finite_paley {α ι : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (s : Finset ι) (f : ι → α → ℝ) (h1 : ∀ ω, ∑ i ∈ s, f i ω = 1)
    (hint : ∀ i, Integrable (f i) μ)
    (h2 : ∀ i, Integrable (fun ω => (f i ω)^2) μ)
    (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    (1-τ)^2 / ((s.card:ℝ) * ∑ i ∈ s, ∫ ω, f i ω ^ 2 ∂μ) ≤
      ((s.card:ℝ))⁻¹ * ∑ i ∈ s, μ.real {ω | τ / (s.card:ℝ) ≤ f i ω} := by
  let m : ℝ := s.card
  let M := ∑ i ∈ s, ∫ ω, f i ω ^ 2 ∂μ
  let P := ∑ i ∈ s, μ.real {ω | τ / m ≤ f i ω}
  change (1-τ)^2 / (m * M) ≤ m⁻¹ * P
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hM : 0 ≤ M := Finset.sum_nonneg (fun i _ => integral_nonneg (fun ω => sq_nonneg _))
  have hP : 0 ≤ P := Finset.sum_nonneg (fun i _ => measureReal_nonneg)
  by_cases hm0 : m = 0
  · simp [hm0]
  by_cases hM0 : M = 0
  · rw [hM0, mul_zero, div_zero]
    positivity
  let t := (1-τ) / M
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hτ.2) hM
  have hc : 0 ≤ τ / m := div_nonneg hτ.1 hm
  have hmean : (∑ i ∈ s, ∫ ω, f i ω ∂μ) = 1 := by
    rw [← integral_finsetSum _ (fun i _ => hint i)]
    simp [h1]
  have hsum : 2*t*(1-τ) ≤ t^2 * M + P := by
    have h := Finset.sum_le_sum (s := s)
      (fun i _ => one_estimate μ (f i) (hint i) (h2 i) (τ/m) t hc ht)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hmean, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at h
    have hmul : (s.card : ℝ) * (τ/m) = τ := mul_div_cancel₀ τ hm0
    rw [hmul] at h
    exact h
  calc
    _ = m⁻¹ * ((1-τ)^2 / M) := by field_simp
    _ ≤ m⁻¹ * P := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hm)
      calc
        _ = 2*t*(1-τ) - t^2*M := by dsimp [t]; field_simp; ring
        _ ≤ P := by linarith only [hsum]

end PhotonicPaley

namespace PhotonicLXEB
open MeasureTheory Matrix

lemma out_continuous {m n : ℕ} (ρ : Op m n) (v : Fin m → ℕ) :
    Continuous (fun U : Matrix.unitaryGroup (Fin m) ℂ =>
      outProb ρ (U : Matrix (Fin m) (Fin m) ℂ) v) := by
  simp only [outProb, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, tensorPow,
    Matrix.of_apply, Matrix.conjTranspose_apply]
  have h (i j : Fin m) : Continuous (fun U : Matrix.unitaryGroup (Fin m) ℂ =>
      (U : Matrix (Fin m) (Fin m) ℂ) i j) := by
    exact (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  apply Complex.continuous_re.comp
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  apply Continuous.mul _ continuous_const
  apply continuous_finsetSum
  intro k _
  apply Continuous.mul
  · apply continuous_finsetSum
    intro l _
    apply Continuous.mul _ continuous_const
    exact continuous_finsetProd _ (fun a _ => h (i a) (l a))
  · apply Continuous.star
    exact continuous_finsetProd _ (fun a _ => h (j a) (k a))

end PhotonicLXEB
open PhotonicLXEB MeasureTheory QAdvFew.PoQOracle.Supplement

theorem solution (m n : ℕ) (hn : 1 ≤ n) (ρ : Op m n) (hρ : IsSymState ρ)
    (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    (1 - τ) ^ 2 / acAvg ρ ≤
      prJoint m n
        {p | τ / ((occPatterns m n).card : ℝ) ≤ outProb ρ (p.1 : Matrix (Fin m) (Fin m) ℂ) p.2} := by
  let μ := haarU (Fin m)
  let f : (Fin m → ℕ) → Matrix.unitaryGroup (Fin m) ℂ → ℝ :=
    fun v U => outProb ρ (U : Matrix (Fin m) (Fin m) ℂ) v
  have h1 : ∀ U, ∑ v ∈ occPatterns m n, f v U = 1 :=
    out_normalized ρ hρ (fock_complete m n)
  have hc (v : Fin m → ℕ) : Continuous (f v) := out_continuous ρ v
  have hint (v) : Integrable (f v) μ :=
    (hc v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsq (v) : Integrable (fun U => (f v U)^2) μ :=
    ((hc v).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact PhotonicPaley.finite_paley μ (occPatterns m n) f h1 hint hsq τ hτ
