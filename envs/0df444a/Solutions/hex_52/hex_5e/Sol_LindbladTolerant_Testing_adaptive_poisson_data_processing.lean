-- Prove2me | solution 1 for LindbladTolerant.Testing.adaptive_poisson_data_processing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:34:08.411643+00:00
-- url     : https://prove2.me/submissions/c097000b-15f3-42fa-8663-154460b2190e

import Definitions.hex_ca.hex_ce.Def_LindbladTolerant_Testing_lower_bound_model
set_option autoImplicit false
open scoped ComplexOrder
noncomputable section
open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory
namespace LindbladTolerant.Testing.LB3
open LindbladTolerant.Testing
variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
abbrev Pad (n : ℕ) := Qubits n → Qubits n → ℕ → ℕ → ℂ
def unpad {m : ℕ} (P : Pad n) : Op (Qubits n × Fin m) := fun u v => P u.1 v.1 u.2 v.2
def pad {m : ℕ} (A : Op (Qubits n × Fin m)) : Pad n := fun u v a b =>
  if ha : a < m then if hb : b < m then A (u, ⟨a, ha⟩) (v, ⟨b, hb⟩) else 0 else 0
def sgn (u : Qubits n) : ℂ := dephasingPauli n u u
def flipOp {m : ℕ} (A : Op (Qubits n × Fin m)) : Op (Qubits n × Fin m) :=
  fun x y => sgn x.1 * sgn y.1 * A x y
def flipPad (j : ℕ) (P : Pad n) : Pad n := fun u v a b =>
  if Even j then P u v a b else sgn u * sgn v * P u v a b
def padLin (α : ℝ) (P : Pad n) (β : ℝ) (Q : Pad n) : Pad n := fun u v a b =>
  (α : ℂ) * P u v a b + (β : ℂ) * Q u v a b
def applyPad (p : Protocol n Ω) (h : List Ω) (o : Ω) (P : Pad n) : Pad n := fun u v a b =>
  ∑ r : Qubits n, ∑ s : Qubits n, ∑ c ∈ Finset.range (p.memory h),
    ∑ d ∈ Finset.range (p.memory h), paddedBranch p h o (u, v) (r, s) a b c d * P r s c d
def newPad (p : Protocol n Ω) (h : List Ω) (j : ℕ) (P : Pad n) (o : Ω) : Pad n :=
  applyPad p h o (flipPad j P)
def clampR (d τ : ℝ) : ℝ := max 0 (min 1 (d / τ))
def wt (R j : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((R.choose j : ℝ) * x ^ j * (1 - x) ^ (R - j))
def coefP (p : Protocol n Ω) (yes : Bool) : ℕ → List Ω → Pad n → ℝ → ℕ → ℝ≥0∞
  | 0, h, P, _, _ => runOutcome p 0 yes 0 h (unpad P)
  | q+1, h, P, τ, R => ∑ j ∈ Finset.range (R+1), wt R j (clampR (p.duration h) τ) *
      ∫⁻ o, coefP p yes q (h ++ [o]) (newPad p h j P o) (τ - p.duration h) (R - j)
        ∂(p.instrument h).base
lemma unpad_pad {m : ℕ} (A : Op (Qubits n × Fin m)) : unpad (pad A) = A := by
  ext x y
  simp [unpad, pad, x.2.isLt, y.2.isLt]
lemma pad_flipOp {m : ℕ} (A : Op (Qubits n × Fin m)) : pad (flipOp A) = flipPad 1 (pad A) := by
  funext u v a b
  simp only [pad, flipOp, flipPad]
  simp only [Nat.not_even_one, if_false]
  split_ifs <;> simp
lemma flipPad_even {j : ℕ} (hj : Even j) (P : Pad n) : flipPad j P = P := by
  funext u v a b; simp [flipPad, hj]
lemma flipPad_odd {j : ℕ} (hj : ¬ Even j) (P : Pad n) : flipPad j P = flipPad 1 P := by
  funext u v a b; simp [flipPad, hj]
lemma sum_fin_range {m : ℕ} (f : ℕ → ℂ) : ∑ c : Fin m, f c = ∑ c ∈ Finset.range m, f c :=
  Fin.sum_univ_eq_sum_range f m
lemma pad_applySuper (p : Protocol n Ω) (h : List Ω) (o : Ω)
    (A : Op (Qubits n × Fin (p.memory h))) :
    pad (applySuper ((p.instrument h).branch o) A) = applyPad p h o (pad A) := by
  funext u v a b
  simp only [pad, applyPad, applySuper]
  by_cases ha : a < (p.memory (h ++ [o]) : ℕ)
  · by_cases hb : b < (p.memory (h ++ [o]) : ℕ)
    · rw [dif_pos ha, dif_pos hb]
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_congr rfl fun r _ => (Finset.sum_comm)]
      refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← sum_fin_range]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← sum_fin_range]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp [paddedBranch, ha, hb, c.isLt, d.isLt]
    · rw [dif_pos ha, dif_neg hb]
      symm
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
        Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
      simp [paddedBranch, hb]
  · rw [dif_neg ha]
    symm
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
      Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
    simp [paddedBranch, ha]
lemma pad_lin {m : ℕ} (α β : ℝ) (A B : Op (Qubits n × Fin m)) :
    pad ((α : ℂ) • A + (β : ℂ) • B) = padLin α (pad A) β (pad B) := by
  funext u v a b
  simp only [pad, padLin]
  split_ifs <;> simp
lemma applyPad_lin (p : Protocol n Ω) (h : List Ω) (o : Ω) (α β : ℝ) (P Q : Pad n) :
    applyPad p h o (padLin α P β Q) = padLin α (applyPad p h o P) β (applyPad p h o Q) := by
  funext u v a b
  simp only [applyPad, padLin, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring
lemma flipPad_lin (j : ℕ) (α β : ℝ) (P Q : Pad n) :
    flipPad j (padLin α P β Q) = padLin α (flipPad j P) β (flipPad j Q) := by
  funext u v a b
  simp only [flipPad, padLin]
  split_ifs <;> ring
lemma newPad_lin (p : Protocol n Ω) (h : List Ω) (j : ℕ) (o : Ω) (α β : ℝ) (P Q : Pad n) :
    newPad p h j (padLin α P β Q) o = padLin α (newPad p h j P o) β (newPad p h j Q o) := by
  simp only [newPad, flipPad_lin, applyPad_lin]
def flipj {m : ℕ} (j : ℕ) (A : Op (Qubits n × Fin m)) : Op (Qubits n × Fin m) :=
  if Even j then A else flipOp A
lemma pad_flipj {m : ℕ} (j : ℕ) (A : Op (Qubits n × Fin m)) :
    pad (flipj j A) = flipPad j (pad A) := by
  by_cases hj : Even j
  · simp [flipj, hj, flipPad_even hj]
  · simp only [flipj, hj, if_false, flipPad_odd hj, pad_flipOp]
lemma newPad_pad (p : Protocol n Ω) (h : List Ω) (j : ℕ) (o : Ω)
    (A : Op (Qubits n × Fin (p.memory h))) :
    newPad p h j (pad A) o = pad (applySuper ((p.instrument h).branch o) (flipj j A)) := by
  rw [pad_applySuper, pad_flipj]; rfl
lemma sgn_cases (u : Qubits n) : sgn u = 1 ∨ sgn u = -1 := by
  unfold sgn dephasingPauli
  simp only [if_true]
  split_ifs <;> simp
lemma sgn_mul_self (u : Qubits n) : sgn u * sgn u = 1 := by
  rcases sgn_cases u with h | h <;> simp [h]
lemma star_sgn (u : Qubits n) : star (sgn u) = sgn u := by
  rcases sgn_cases u with h | h <;> simp [h]
lemma flipOp_eq {m : ℕ} (A : Op (Qubits n × Fin m)) :
    flipOp A = Matrix.diagonal (fun x : Qubits n × Fin m => sgn x.1) * A *
      (Matrix.diagonal (fun x : Qubits n × Fin m => sgn x.1))ᴴ := by
  ext x y
  simp [flipOp, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_conjTranspose, star_sgn]
  ring
lemma flipOp_psd {m : ℕ} {A : Op (Qubits n × Fin m)} (hA : A.PosSemidef) :
    (flipOp A).PosSemidef := by
  rw [flipOp_eq]; exact hA.mul_mul_conjTranspose_same _
lemma flipj_psd {m : ℕ} (j : ℕ) {A : Op (Qubits n × Fin m)} (hA : A.PosSemidef) :
    (flipj j A).PosSemidef := by
  unfold flipj; split_ifs
  · exact hA
  · exact flipOp_psd hA
lemma trace_flipOp {m : ℕ} (A : Op (Qubits n × Fin m)) : (flipOp A).trace = A.trace := by
  simp [Matrix.trace, flipOp, sgn_mul_self]
lemma trace_flipj {m : ℕ} (j : ℕ) (A : Op (Qubits n × Fin m)) : (flipj j A).trace = A.trace := by
  unfold flipj; split_ifs
  · rfl
  · exact trace_flipOp A
lemma applySuper_psd {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {g : Super I J} (hg : IsCP g) {x : Op I} (hx : x.PosSemidef) :
    (applySuper g x).PosSemidef := by
  have h1 : (x.submatrix (Prod.fst : I × Fin 1 → I) Prod.fst).PosSemidef := hx.submatrix _
  have h2 := hg 1 _ h1
  have h3 := h2.submatrix (fun i : J => (i, (0 : Fin 1)))
  convert h3 using 1
  ext i j
  simp [applySuper, tensorId, Matrix.submatrix]
lemma trace_mul_nonneg {I : Type} [Fintype I] [DecidableEq I] {E A : Op I}
    (hE : E.PosSemidef) (hA : A.PosSemidef) : 0 ≤ (E * A).trace.re := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  subst hv
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have key : (E * Matrix.vecMulVec (v i) (star (v i))).trace = star (v i) ⬝ᵥ (E *ᵥ v i) := by
    simp only [Matrix.trace, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec,
      Matrix.diag, Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [key]
  have := hE.dotProduct_mulVec_nonneg (v i)
  exact (Complex.nonneg_iff.mp this).1
end LindbladTolerant.Testing.LB3
namespace LindbladTolerant.Testing.LB3
open LindbladTolerant.Testing
variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
def alphaC (γ t : ℝ) : ℝ := (1 + Real.exp (-2 * (γ * t))) / 2
def betaC (γ t : ℝ) : ℝ := (1 - Real.exp (-2 * (γ * t))) / 2
lemma dephasing_diag (γ : ℝ) : dephasing n γ =
    Matrix.diagonal (fun ij : Qubits n × Qubits n => (γ : ℂ) * (sgn ij.1 * sgn ij.2 - 1)) := by
  have hZ : ∀ x y : Qubits n, dephasingPauli n x y = if x = y then sgn x else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp [sgn]
    · simp [dephasingPauli, hxy]
  ext ⟨i, j⟩ ⟨r, s⟩
  simp only [dephasing, conjugation, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.one_apply, hZ, smul_eq_mul, Prod.mk.injEq]
  by_cases hir : i = r <;> by_cases hjs : j = s <;> simp [hir, hjs, star_sgn]
lemma evolution_dephasing (γ t : ℝ) : evolution (dephasing n γ) t =
    Matrix.diagonal (fun ij : Qubits n × Qubits n =>
      Complex.exp ((t : ℂ) * ((γ : ℂ) * (sgn ij.1 * sgn ij.2 - 1)))) := by
  rw [evolution, dephasing_diag, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext ij
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  rfl
lemma tensorId_diag {m : ℕ} (e : Qubits n × Qubits n → ℂ) (A : Op (Qubits n × Fin m)) :
    tensorId (Matrix.diagonal e) A = fun x y => e (x.1, y.1) * A x y := by
  funext x y
  simp [tensorId, Matrix.diagonal_apply, Prod.ext_iff, ite_and, Finset.sum_ite_eq]
lemma exp_sign (γ t : ℝ) (s : ℂ) (hs : s = 1 ∨ s = -1) :
    Complex.exp ((t : ℂ) * ((γ : ℂ) * (s - 1))) =
      ((alphaC γ t : ℝ) : ℂ) + ((betaC γ t : ℝ) : ℂ) * s := by
  rcases hs with rfl | rfl
  · simp only [alphaC, betaC, sub_self, mul_zero, Complex.exp_zero]
    push_cast; ring
  · have : (t : ℂ) * ((γ : ℂ) * (-1 - 1)) = ((-2 * (γ * t) : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_exp]
    simp only [alphaC, betaC]
    push_cast; ring
lemma tensorId_evolution {m : ℕ} (γ t : ℝ) (A : Op (Qubits n × Fin m)) :
    tensorId (evolution (dephasing n γ) t) A =
      ((alphaC γ t : ℝ) : ℂ) • A + ((betaC γ t : ℝ) : ℂ) • flipOp A := by
  rw [evolution_dephasing, tensorId_diag]
  ext x y
  have hs : sgn x.1 * sgn y.1 = 1 ∨ sgn x.1 * sgn y.1 = -1 := by
    rcases sgn_cases x.1 with h1 | h1 <;> rcases sgn_cases y.1 with h2 | h2 <;> simp [h1, h2]
  simp only [exp_sign γ t _ hs, Matrix.add_apply, Matrix.smul_apply, flipOp, smul_eq_mul]
  ring
lemma alphaC_nonneg (γ t : ℝ) : 0 ≤ alphaC γ t := by
  unfold alphaC; have := Real.exp_pos (-2 * (γ * t)); linarith
lemma betaC_nonneg {γ t : ℝ} (h : 0 ≤ γ * t) : 0 ≤ betaC γ t := by
  unfold betaC
  have : Real.exp (-2 * (γ * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith
lemma alpha_add_beta (γ t : ℝ) : alphaC γ t + betaC γ t = 1 := by
  unfold alphaC betaC; ring
lemma pm_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (r : ℕ) : 0 ≤ poissonMass μ r := by
  unfold poissonMass; positivity
lemma exp_series (x : ℝ) : HasSum (fun r : ℕ => x ^ r / (r.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
lemma pm_hasSum (μ : ℝ) : HasSum (fun r => poissonMass μ r) 1 := by
  have h := (exp_series μ).mul_left (Real.exp (-μ))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have e : (fun r => poissonMass μ r) = fun i : ℕ => Real.exp (-μ) * (μ ^ i / (i.factorial : ℝ)) := by
    funext r; unfold poissonMass; ring
  rw [e]; exact h
lemma pm_alt_hasSum (μ : ℝ) :
    HasSum (fun r => (-1 : ℝ) ^ r * poissonMass μ r) (Real.exp (-2 * μ)) := by
  have h := (exp_series (-μ)).mul_left (Real.exp (-μ))
  rw [← Real.exp_add, show -μ + -μ = -2 * μ by ring] at h
  have e : (fun r => (-1 : ℝ) ^ r * poissonMass μ r) =
      fun i : ℕ => Real.exp (-μ) * ((-μ) ^ i / (i.factorial : ℝ)) := by
    funext r; unfold poissonMass; rw [neg_pow]; ring
  rw [e]; exact h
lemma even_ind (r : ℕ) : (if Even r then (1 : ℝ) else 0) = (1 + (-1) ^ r) / 2 := by
  rcases Nat.even_or_odd r with h | h
  · rw [if_pos h, h.neg_one_pow]; norm_num
  · rw [if_neg (Nat.not_even_iff_odd.mpr h), h.neg_one_pow]; norm_num
lemma pm_even_hasSum (μ : ℝ) :
    HasSum (fun r => (if Even r then (1 : ℝ) else 0) * poissonMass μ r)
      ((1 + Real.exp (-2 * μ)) / 2) := by
  have h := ((pm_hasSum μ).add (pm_alt_hasSum μ)).div_const 2
  have e : (fun r => (if Even r then (1 : ℝ) else 0) * poissonMass μ r) =
      fun r => (poissonMass μ r + (-1) ^ r * poissonMass μ r) / 2 := by
    funext r; rw [even_ind]; ring
  rw [e]; exact h
lemma pm_odd_hasSum (μ : ℝ) :
    HasSum (fun r => (if Even r then (0 : ℝ) else 1) * poissonMass μ r)
      ((1 - Real.exp (-2 * μ)) / 2) := by
  have h := ((pm_hasSum μ).sub (pm_alt_hasSum μ)).div_const 2
  have e : (fun r => (if Even r then (0 : ℝ) else 1) * poissonMass μ r) =
      fun r => (poissonMass μ r - (-1) ^ r * poissonMass μ r) / 2 := by
    funext r
    have h1 : (if Even r then (0 : ℝ) else 1) = 1 - (if Even r then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    rw [h1, even_ind]; ring
  rw [e]; exact h
lemma ofReal_tsum_hasSum {f : ℕ → ℝ} {a : ℝ} (hf : HasSum f a) (h0 : ∀ r, 0 ≤ f r) :
    ENNReal.ofReal a = ∑' r, ENNReal.ofReal (f r) := by
  rw [← hf.tsum_eq, ENNReal.ofReal_tsum_of_nonneg h0 hf.summable]
lemma alphaC_tsum {γ t : ℝ} (h : 0 ≤ γ * t) :
    ENNReal.ofReal (alphaC γ t) =
      ∑' j, (if Even j then 1 else 0) * ENNReal.ofReal (poissonMass (γ * t) j) := by
  rw [alphaC, ofReal_tsum_hasSum (pm_even_hasSum (γ * t))]
  · congr 1; funext j; split_ifs <;> simp
  · intro r; split_ifs <;> simp [pm_nonneg h]
lemma betaC_tsum {γ t : ℝ} (h : 0 ≤ γ * t) :
    ENNReal.ofReal (betaC γ t) =
      ∑' j, (if Even j then 0 else 1) * ENNReal.ofReal (poissonMass (γ * t) j) := by
  rw [betaC, ofReal_tsum_hasSum (pm_odd_hasSum (γ * t))]
  · congr 1; funext j; split_ifs <;> simp
  · intro r; split_ifs <;> simp [pm_nonneg h]
lemma pm_zero_mu (r : ℕ) : poissonMass 0 r = if r = 0 then 1 else 0 := by
  unfold poissonMass
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [if_neg (by omega), zero_pow (by omega)]; simp
lemma pm_split {γ d τ : ℝ} (hd : 0 ≤ d) (hdτ : d ≤ τ) (j k : ℕ) :
    poissonMass (γ * d) j * poissonMass (γ * (τ - d)) k =
      poissonMass (γ * τ) (j + k) *
        (((j + k).choose j : ℝ) * clampR d τ ^ j * (1 - clampR d τ) ^ k) := by
  rcases eq_or_lt_of_le (hd.trans hdτ) with hτ | hτ
  · subst hτ
    have hd0 : d = 0 := le_antisymm hdτ hd
    subst hd0
    simp only [mul_zero, sub_zero, pm_zero_mu, clampR, div_zero]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · simp [zero_pow (by omega : j ≠ 0), show j ≠ 0 by omega]
  · have hx : clampR d τ = d / τ := by
      unfold clampR
      have h1 : d / τ ≤ 1 := (div_le_one hτ).mpr hdτ
      have h2 : 0 ≤ d / τ := div_nonneg hd hτ.le
      rw [min_eq_right h1, max_eq_right h2]
    rw [hx]
    have h1x : 1 - d / τ = (τ - d) / τ := by field_simp
    rw [h1x, Nat.cast_choose ℝ (Nat.le_add_right j k), Nat.add_sub_cancel_left]
    unfold poissonMass
    have he : Real.exp (-(γ * τ)) = Real.exp (-(γ * d)) * Real.exp (-(γ * (τ - d))) := by
      rw [← Real.exp_add]; ring_nf
    rw [he]
    have hτ0 : τ ≠ 0 := hτ.ne'
    have hf1 : (j.factorial : ℝ) ≠ 0 := by positivity
    have hf2 : (k.factorial : ℝ) ≠ 0 := by positivity
    have hf3 : ((j + k).factorial : ℝ) ≠ 0 := by positivity
    rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, pow_add, pow_add]
    field_simp
lemma tsum_prod_antidiag (F : ℕ → ℕ → ℝ≥0∞) :
    ∑' j, ∑' k, F j k = ∑' R, ∑ j ∈ Finset.range (R + 1), F j (R - j) := by
  rw [← ENNReal.tsum_prod]
  rw [← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq
    (fun p : ℕ × ℕ => F p.1 p.2)]
  rw [ENNReal.tsum_sigma']
  congr 1; funext R
  simp only [Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
  rw [Finset.tsum_subtype (Finset.HasAntidiagonal.antidiagonal R) (fun p : ℕ × ℕ => F p.1 p.2)]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun p : ℕ × ℕ => F p.1 p.2) R
end LindbladTolerant.Testing.LB3
namespace LindbladTolerant.Testing.LB3
open LindbladTolerant.Testing
variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
def TE (p : Protocol n Ω) (k : ℕ) (h : List Ω) (P : Pad n) : ℂ :=
  ∑ u : Qubits n, ∑ a ∈ Finset.range k, ∑ v : Qubits n, ∑ b ∈ Finset.range k,
    paddedEffect p h u v a b * P v u b a
def TU (k : ℕ) (P : Pad n) : ℂ :=
  ∑ u : Qubits n, ∑ a ∈ Finset.range k, P u u a a
lemma trace_effect_unpad (p : Protocol n Ω) (h : List Ω) (P : Pad n) :
    (p.effect h * unpad P).trace = TE p (p.memory h) h P := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, unpad, TE]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← sum_fin_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← sum_fin_range]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [paddedEffect, a.isLt, b.isLt]
lemma trace_unpad {m : ℕ} (P : Pad n) : (unpad P : Op (Qubits n × Fin m)).trace = TU m P := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, unpad, TU]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← sum_fin_range]
lemma coefP_zero_eq (p : Protocol n Ω) (yes : Bool) (h : List Ω) (P : Pad n) (τ : ℝ) (R : ℕ) :
    coefP p yes 0 h P τ R = ENNReal.ofReal (if yes then (TE p (p.memory h) h P).re
      else (TU (p.memory h) P - TE p (p.memory h) h P).re) := by
  cases yes
  · simp only [coefP, runOutcome, Bool.false_eq_true, if_false]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, trace_effect_unpad, trace_unpad]
  · simp only [coefP, runOutcome, if_true]
    rw [trace_effect_unpad]
lemma meas_nat_piece {X β : Type} [MeasurableSpace X] [MeasurableSpace β] {m : X → ℕ}
    (hm : Measurable m) {F : ℕ → X → β} (hF : ∀ k, Measurable (F k)) :
    Measurable fun x => F (m x) x := by
  have : Measurable (fun z : ℕ × X => F z.1 z.2) :=
    measurable_from_prod_countable_right (fun k => hF k)
  exact this.comp (hm.prodMk measurable_id)
lemma ofFn_snoc {r : ℕ} (f : Fin r → Ω) (o : Ω) :
    List.ofFn (Fin.snoc f o : Fin (r + 1) → Ω) = List.ofFn f ++ [o] := by
  rw [List.ofFn_succ']
  simp [Fin.snoc_castSucc, Fin.snoc_last]
lemma measurable_snoc {X : Type} [MeasurableSpace X] {r : ℕ} {K : X → Fin r → Ω}
    (hK : Measurable K) :
    Measurable (fun z : X × Ω => (Fin.snoc (K z.1) z.2 : Fin (r + 1) → Ω)) := by
  refine measurable_pi_lambda _ fun i => ?_
  induction i using Fin.lastCases with
  | last => simpa [Fin.snoc_last] using measurable_snd
  | cast i =>
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply i).comp (hK.comp measurable_fst)
lemma measurable_clampR {X : Type} [MeasurableSpace X] {d τ : X → ℝ} (hd : Measurable d)
    (hτ : Measurable τ) : Measurable (fun x => clampR (d x) (τ x)) := by
  unfold clampR
  exact measurable_const.max (measurable_const.min (hd.div hτ))
lemma measurable_wt {X : Type} [MeasurableSpace X] (R j : ℕ) {c : X → ℝ} (hc : Measurable c) :
    Measurable (fun x => wt R j (c x)) := by
  unfold wt
  exact ENNReal.measurable_ofReal.comp
    ((measurable_const.mul (hc.pow_const j)).mul ((measurable_const.sub hc).pow_const _))
lemma measurable_flipPad {X : Type} [MeasurableSpace X] (j : ℕ) {P : X → Pad n}
    (hP : ∀ u v a b, Measurable fun x => P x u v a b) :
    ∀ u v a b, Measurable fun x => flipPad j (P x) u v a b := by
  intro u v a b
  unfold flipPad
  split_ifs
  · exact hP u v a b
  · exact measurable_const.mul (hP u v a b)
theorem coefP_measurable (p : Protocol n Ω) (hp : Admissible p) (yes : Bool) :
    ∀ (q r : ℕ) {X : Type} [MeasurableSpace X] (K : X → Fin r → Ω), Measurable K →
      ∀ (P : X → Pad n), (∀ u v a b, Measurable fun x => P x u v a b) →
      ∀ (τ : X → ℝ), Measurable τ → ∀ R : ℕ,
      Measurable (fun x => coefP p yes q (List.ofFn (K x)) (P x) (τ x) R) := by
  intro q
  induction q with
  | zero =>
    intro r X _ K hK P hP τ hτ R
    simp only [coefP_zero_eq]
    have hm : Measurable (fun x => (p.memory (List.ofFn (K x)) : ℕ)) :=
      (hp.memoryMeasurable r).comp hK
    refine meas_nat_piece (F := fun k x => ENNReal.ofReal (if yes then (TE p k (List.ofFn (K x)) (P x)).re
      else (TU k (P x) - TE p k (List.ofFn (K x)) (P x)).re)) hm (fun k => ?_)
    have hTE : Measurable (fun x => TE p k (List.ofFn (K x)) (P x)) := by
      unfold TE
      refine Finset.measurable_sum _ fun u _ => Finset.measurable_sum _ fun a _ =>
        Finset.measurable_sum _ fun v _ => Finset.measurable_sum _ fun b _ => ?_
      exact ((hp.effectMeasurable r u v a b).comp hK).mul (hP v u b a)
    have hTU : Measurable (fun x => TU k (P x)) := by
      unfold TU
      exact Finset.measurable_sum _ fun u _ => Finset.measurable_sum _ fun a _ => hP u u a a
    cases yes
    · simp only [Bool.false_eq_true, if_false]
      exact ENNReal.measurable_ofReal.comp (Complex.measurable_re.comp (hTU.sub hTE))
    · simp only [if_true]
      exact ENNReal.measurable_ofReal.comp (Complex.measurable_re.comp hTE)
  | succ q ih =>
    intro r X _ K hK P hP τ hτ R
    simp only [coefP]
    have hd : Measurable (fun x => p.duration (List.ofFn (K x))) :=
      (hp.durationMeasurable r).comp hK
    have hm : Measurable (fun x => (p.memory (List.ofFn (K x)) : ℕ)) :=
      (hp.memoryMeasurable r).comp hK
    refine Finset.measurable_sum _ fun j _ => ?_
    refine (measurable_wt R j (measurable_clampR hd hτ)).mul ?_
    let κ : Kernel X Ω :=
      ⟨fun x => (p.instrument (List.ofFn (K x))).base,
        Measure.measurable_of_measurable_coe _ fun s hs => (hp.baseMeasurable r s hs).comp hK⟩
    have : IsMarkovKernel κ := ⟨fun x => (p.instrument (List.ofFn (K x))).probability⟩
    have hP' : ∀ u v a b, Measurable fun z : X × Ω =>
        newPad p (List.ofFn (K z.1)) j (P z.1) z.2 u v a b := by
      intro u v a b
      have hm' : Measurable (fun z : X × Ω => (p.memory (List.ofFn (K z.1)) : ℕ)) :=
        hm.comp measurable_fst
      refine meas_nat_piece (F := fun k (z : X × Ω) => ∑ r' : Qubits n, ∑ s : Qubits n,
        ∑ c ∈ Finset.range k, ∑ d ∈ Finset.range k,
          paddedBranch p (List.ofFn (K z.1)) z.2 (u, v) (r', s) a b c d *
            flipPad j (P z.1) r' s c d) hm' (fun k => ?_)
      refine Finset.measurable_sum _ fun r' _ => Finset.measurable_sum _ fun s _ =>
        Finset.measurable_sum _ fun c _ => Finset.measurable_sum _ fun d _ => ?_
      refine Measurable.mul ?_ ((measurable_flipPad j hP r' s c d).comp measurable_fst)
      exact (hp.branchMeasurable r (u, v) (r', s) a b c d).comp
        ((hK.comp measurable_fst).prodMk measurable_snd)
    have hf := ih (r + 1) (X := X × Ω) (fun z => Fin.snoc (K z.1) z.2) (measurable_snoc hK)
      (fun z => newPad p (List.ofFn (K z.1)) j (P z.1) z.2) hP'
      (fun z => τ z.1 - p.duration (List.ofFn (K z.1)))
      ((hτ.comp measurable_fst).sub (hd.comp measurable_fst)) (R - j)
    simp only [ofFn_snoc] at hf
    exact hf.lintegral_kernel_prod_right' (κ := κ)
end LindbladTolerant.Testing.LB3
namespace LindbladTolerant.Testing.LB3
open LindbladTolerant.Testing
variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
lemma re_trace_nonneg {I : Type} [Fintype I] [DecidableEq I] {A : Op I} (hA : A.PosSemidef) :
    0 ≤ A.trace.re := (Complex.nonneg_iff.mp hA.trace_nonneg).1
lemma effect'_psd (p : Protocol n Ω) (hp : Admissible p) (yes : Bool) (h : List Ω) :
    (if yes = true then p.effect h else 1 - p.effect h).PosSemidef := by
  cases yes
  · simpa using hp.effectBound h
  · simpa using hp.effectPositive h
lemma lin_trace {I : Type} [Fintype I] [DecidableEq I] {E A B : Op I} (hE : E.PosSemidef)
    (hA : A.PosSemidef) (hB : B.PosSemidef) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ENNReal.ofReal α * ENNReal.ofReal (E * A).trace.re +
      ENNReal.ofReal β * ENNReal.ofReal (E * B).trace.re =
      ENNReal.ofReal (E * ((α : ℂ) • A + (β : ℂ) • B)).trace.re := by
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, Complex.add_re, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, ← ENNReal.ofReal_mul hα, ← ENNReal.ofReal_mul hβ,
    ENNReal.ofReal_add (mul_nonneg hα (trace_mul_nonneg hE hA))
      (mul_nonneg hβ (trace_mul_nonneg hE hB))]
lemma coefP_zero_pad (p : Protocol n Ω) (yes : Bool) (h : List Ω)
    (A : Op (Qubits n × Fin (p.memory h))) (τ : ℝ) (R : ℕ) :
    coefP p yes 0 h (pad A) τ R = runOutcome p 0 yes 0 h A := by
  simp only [coefP, unpad_pad]
lemma coefP_succ (p : Protocol n Ω) (yes : Bool) (q : ℕ) (h : List Ω) (P : Pad n) (τ : ℝ)
    (R : ℕ) : coefP p yes (q + 1) h P τ R =
      ∑ j ∈ Finset.range (R+1), wt R j (clampR (p.duration h) τ) *
      ∫⁻ o, coefP p yes q (h ++ [o]) (newPad p h j P o) (τ - p.duration h) (R - j)
        ∂(p.instrument h).base := rfl
lemma run_zero (p : Protocol n Ω) (g : Super (Qubits n) (Qubits n)) (yes : Bool) (h : List Ω)
    (A : Op (Qubits n × Fin (p.memory h))) :
    runOutcome p g yes 0 h A = ENNReal.ofReal
      (((if yes = true then p.effect h else 1 - p.effect h) * A).trace.re) := rfl
lemma run_succ (p : Protocol n Ω) (g : Super (Qubits n) (Qubits n)) (yes : Bool) (q : ℕ)
    (h : List Ω) (A : Op (Qubits n × Fin (p.memory h))) :
    runOutcome p g yes (q + 1) h A = ∫⁻ o, runOutcome p g yes q (h ++ [o])
        (applySuper ((p.instrument h).branch o) (tensorId (evolution g (p.duration h)) A))
        ∂(p.instrument h).base := rfl
lemma run_zero_sum (p : Protocol n Ω) (hp : Admissible p) (g : Super (Qubits n) (Qubits n))
    (h : List Ω) (A : Op (Qubits n × Fin (p.memory h))) (hA : A.PosSemidef) :
    runOutcome p g true 0 h A + runOutcome p g false 0 h A = ENNReal.ofReal A.trace.re := by
  have h1 := trace_mul_nonneg (effect'_psd p hp true h) hA
  have h2 := trace_mul_nonneg (effect'_psd p hp false h) hA
  rw [run_zero, run_zero, ← ENNReal.ofReal_add h1 h2]
  congr 1
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re]
  ring
theorem coefP_superlin (p : Protocol n Ω) (hp : Admissible p) (yes : Bool) :
    ∀ (q : ℕ) (h : List Ω) (A B : Op (Qubits n × Fin (p.memory h))), A.PosSemidef →
      B.PosSemidef → ∀ (α β : ℝ), 0 ≤ α → 0 ≤ β → ∀ (τ : ℝ) (R : ℕ),
      ENNReal.ofReal α * coefP p yes q h (pad A) τ R +
        ENNReal.ofReal β * coefP p yes q h (pad B) τ R ≤
        coefP p yes q h (padLin α (pad A) β (pad B)) τ R := by
  intro q
  induction q with
  | zero =>
    intro h A B hA hB α β hα hβ τ R
    rw [← pad_lin, coefP_zero_pad, coefP_zero_pad, coefP_zero_pad, run_zero, run_zero, run_zero,
      lin_trace (effect'_psd p hp yes h) hA hB hα hβ]
  | succ q ih =>
    intro h A B hA hB α β hα hβ τ R
    rw [coefP_succ, coefP_succ, coefP_succ, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    set w := wt R j (clampR (p.duration h) τ)
    calc ENNReal.ofReal α * (w * ∫⁻ o, coefP p yes q (h ++ [o]) (newPad p h j (pad A) o)
            (τ - p.duration h) (R - j) ∂(p.instrument h).base) +
          ENNReal.ofReal β * (w * ∫⁻ o, coefP p yes q (h ++ [o]) (newPad p h j (pad B) o)
            (τ - p.duration h) (R - j) ∂(p.instrument h).base)
        = w * ((∫⁻ o, ENNReal.ofReal α * coefP p yes q (h ++ [o]) (newPad p h j (pad A) o)
            (τ - p.duration h) (R - j) ∂(p.instrument h).base) +
          ∫⁻ o, ENNReal.ofReal β * coefP p yes q (h ++ [o]) (newPad p h j (pad B) o)
            (τ - p.duration h) (R - j) ∂(p.instrument h).base) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          ring
      _ ≤ w * ∫⁻ o, (ENNReal.ofReal α * coefP p yes q (h ++ [o]) (newPad p h j (pad A) o)
            (τ - p.duration h) (R - j) + ENNReal.ofReal β * coefP p yes q (h ++ [o])
              (newPad p h j (pad B) o) (τ - p.duration h) (R - j)) ∂(p.instrument h).base := by
          gcongr
          exact le_lintegral_add _ _
      _ ≤ w * ∫⁻ o, coefP p yes q (h ++ [o]) (newPad p h j (padLin α (pad A) β (pad B)) o)
            (τ - p.duration h) (R - j) ∂(p.instrument h).base := by
          gcongr with o
          rw [newPad_lin, newPad_pad, newPad_pad]
          exact ih (h ++ [o]) _ _
            (applySuper_psd ((p.instrument h).completelyPositive o) (flipj_psd j hA))
            (applySuper_psd ((p.instrument h).completelyPositive o) (flipj_psd j hB))
            α β hα hβ _ _
lemma coefP_meas_fixed (p : Protocol n Ω) (hp : Admissible p) (yes : Bool) (q : ℕ)
    (h : List Ω) (j : ℕ) (P : Pad n) (τ : ℝ) (R : ℕ) :
    Measurable (fun o => coefP p yes q (h ++ [o]) (newPad p h j P o) τ R) := by
  have hK : Measurable (fun o : Ω => (Fin.snoc (fun i => h.get i) o : Fin (h.length + 1) → Ω)) :=
    (measurable_snoc (K := fun _ : Ω => fun i => h.get i) measurable_const).comp
      (measurable_id.prodMk measurable_id)
  have hP : ∀ u v a b, Measurable fun o => newPad p h j P o u v a b := by
    intro u v a b
    unfold newPad applyPad
    refine Finset.measurable_sum _ fun r' _ => Finset.measurable_sum _ fun s _ =>
      Finset.measurable_sum _ fun c _ => Finset.measurable_sum _ fun d _ => ?_
    refine Measurable.mul ?_ measurable_const
    have := (hp.branchMeasurable h.length (u, v) (r', s) a b c d).comp
      ((measurable_const (a := fun i => h.get i)).prodMk (measurable_id (α := Ω)))
    simpa [Function.comp_def, List.ofFn_get] using this
  have := coefP_measurable p hp yes q (h.length + 1) (X := Ω) _ hK (fun o => newPad p h j P o) hP
    (fun _ => τ) measurable_const R
  simp only [ofFn_snoc, List.ofFn_get] at this
  exact this
lemma lintegral_branch_trace (p : Protocol n Ω) (h : List Ω)
    (X : Op (Qubits n × Fin (p.memory h))) (hX : X.PosSemidef) :
    ∫⁻ o, ENNReal.ofReal (applySuper ((p.instrument h).branch o) X).trace.re
      ∂(p.instrument h).base = ENNReal.ofReal X.trace.re := by
  rw [← (p.instrument h).normalized X hX,
    ofReal_integral_eq_lintegral_ofReal ((p.instrument h).integrableMass X hX)
      (ae_of_all _ fun o => re_trace_nonneg
        (applySuper_psd ((p.instrument h).completelyPositive o) hX))]
lemma clampR_mem (d τ : ℝ) : 0 ≤ clampR d τ ∧ clampR d τ ≤ 1 := by
  unfold clampR
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
lemma wt_sum (R : ℕ) {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) : ∑ j ∈ Finset.range (R + 1), wt R j x = 1 := by
  unfold wt
  have h1x : 0 ≤ 1 - x := by linarith
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 _)) (pow_nonneg h1x _))]
  have := add_pow x (1 - x) R
  rw [add_sub_cancel, one_pow] at this
  rw [← ENNReal.ofReal_one]
  congr 1
  calc ∑ j ∈ Finset.range (R + 1), (R.choose j : ℝ) * x ^ j * (1 - x) ^ (R - j)
      = ∑ m ∈ Finset.range (R + 1), x ^ m * (1 - x) ^ (R - m) * (R.choose m : ℝ) :=
        Finset.sum_congr rfl fun j _ => by ring
    _ = 1 := this.symm
theorem coefP_sum (p : Protocol n Ω) (hp : Admissible p) :
    ∀ (q : ℕ) (h : List Ω) (A : Op (Qubits n × Fin (p.memory h))), A.PosSemidef →
      ∀ (τ : ℝ) (R : ℕ), coefP p true q h (pad A) τ R + coefP p false q h (pad A) τ R =
        ENNReal.ofReal A.trace.re := by
  intro q
  induction q with
  | zero =>
    intro h A hA τ R
    rw [coefP_zero_pad, coefP_zero_pad]
    exact run_zero_sum p hp 0 h A hA
  | succ q ih =>
    intro h A hA τ R
    rw [coefP_succ, coefP_succ, ← Finset.sum_add_distrib]
    have : ∀ j ∈ Finset.range (R + 1),
        wt R j (clampR (p.duration h) τ) * ∫⁻ o, coefP p true q (h ++ [o])
            (newPad p h j (pad A) o) (τ - p.duration h) (R - j) ∂(p.instrument h).base +
          wt R j (clampR (p.duration h) τ) * ∫⁻ o, coefP p false q (h ++ [o])
            (newPad p h j (pad A) o) (τ - p.duration h) (R - j) ∂(p.instrument h).base =
          wt R j (clampR (p.duration h) τ) * ENNReal.ofReal A.trace.re := by
      intro j _
      rw [← mul_add, ← lintegral_add_left (coefP_meas_fixed p hp true q h j _ _ _)]
      congr 1
      have e : ∀ o, coefP p true q (h ++ [o]) (newPad p h j (pad A) o) (τ - p.duration h) (R - j)
          + coefP p false q (h ++ [o]) (newPad p h j (pad A) o) (τ - p.duration h) (R - j) =
          ENNReal.ofReal (applySuper ((p.instrument h).branch o) (flipj j A)).trace.re := by
        intro o
        rw [newPad_pad]
        exact ih _ _ (applySuper_psd ((p.instrument h).completelyPositive o) (flipj_psd j hA))
          _ _
      simp_rw [e]
      rw [lintegral_branch_trace p h _ (flipj_psd j hA), trace_flipj]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, wt_sum R (clampR_mem _ _), one_mul]
lemma evo_psd {m : ℕ} {γ t : ℝ} (ht : 0 ≤ γ * t) {A : Op (Qubits n × Fin m)}
    (hA : A.PosSemidef) : (tensorId (evolution (dephasing n γ) t) A).PosSemidef := by
  rw [tensorId_evolution]
  exact (hA.smul (Complex.zero_le_real.mpr (alphaC_nonneg γ t))).add
    ((flipOp_psd hA).smul (Complex.zero_le_real.mpr (betaC_nonneg ht)))
lemma evo_trace {m : ℕ} (γ t : ℝ) (A : Op (Qubits n × Fin m)) :
    (tensorId (evolution (dephasing n γ) t) A).trace = A.trace := by
  rw [tensorId_evolution, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_flipOp,
    smul_eq_mul, smul_eq_mul, ← add_mul, ← Complex.ofReal_add, alpha_add_beta]
  simp
theorem run_tot (p : Protocol n Ω) (hp : Admissible p) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∀ (q : ℕ) (h : List Ω) (A : Op (Qubits n × Fin (p.memory h))), A.PosSemidef →
      runOutcome p (dephasing n γ) true q h A + runOutcome p (dephasing n γ) false q h A ≤
        ENNReal.ofReal A.trace.re := by
  intro q
  induction q with
  | zero =>
    intro h A hA
    exact (run_zero_sum p hp _ h A hA).le
  | succ q ih =>
    intro h A hA
    rw [run_succ, run_succ]
    have hE := evo_psd (n := n) (mul_nonneg hγ (hp.forward h)) hA
    refine (le_lintegral_add _ _).trans ?_
    calc ∫⁻ o, (runOutcome p (dephasing n γ) true q (h ++ [o])
            (applySuper ((p.instrument h).branch o)
              (tensorId (evolution (dephasing n γ) (p.duration h)) A)) +
          runOutcome p (dephasing n γ) false q (h ++ [o])
            (applySuper ((p.instrument h).branch o)
              (tensorId (evolution (dephasing n γ) (p.duration h)) A))) ∂(p.instrument h).base
        ≤ ∫⁻ o, ENNReal.ofReal (applySuper ((p.instrument h).branch o)
              (tensorId (evolution (dephasing n γ) (p.duration h)) A)).trace.re
            ∂(p.instrument h).base := by
          gcongr with o
          exact ih _ _ (applySuper_psd ((p.instrument h).completelyPositive o) hE)
      _ = ENNReal.ofReal A.trace.re := by
          rw [lintegral_branch_trace p h _ hE, evo_trace]
end LindbladTolerant.Testing.LB3
namespace LindbladTolerant.Testing.LB3
open LindbladTolerant.Testing
variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
lemma even0 : Even (0 : ℕ) := ⟨0, rfl⟩
def Bud (p : Protocol n Ω) (q : ℕ) (h : List Ω) (τ : ℝ) : Prop :=
  ∀ l : List Ω, l.length = q → ∑ j ∈ Finset.range q, p.duration (h ++ l.take j) ≤ τ
lemma bud_nonneg [Nonempty Ω] {p : Protocol n Ω} (hp : Admissible p) {q : ℕ} {h : List Ω}
    {τ : ℝ} (hb : Bud p q h τ) : 0 ≤ τ := by
  have := hb (List.replicate q (Classical.arbitrary Ω)) (by simp)
  exact le_trans (Finset.sum_nonneg fun j _ => hp.forward _) this
lemma bud_step {p : Protocol n Ω} {q : ℕ} {h : List Ω} {τ : ℝ} (hb : Bud p (q + 1) h τ)
    (o : Ω) : Bud p q (h ++ [o]) (τ - p.duration h) := by
  intro l hl
  have := hb (o :: l) (by simp [hl])
  rw [Finset.sum_range_succ'] at this
  simp only [List.take_succ_cons, List.take_zero, List.append_nil] at this
  have e : ∀ j, h ++ o :: l.take j = h ++ [o] ++ l.take j := by intro j; simp
  simp only [e] at this
  linarith
lemma poisson_regroup {γ d τ : ℝ} (hγ : 0 ≤ γ) (hd : 0 ≤ d) (hdτ : d ≤ τ)
    (I : ℕ → ℕ → ℝ≥0∞) :
    ∑' r, ENNReal.ofReal (poissonMass (γ * (τ - d)) r) *
        (ENNReal.ofReal (alphaC γ d) * I 0 r + ENNReal.ofReal (betaC γ d) * I 1 r) =
      ∑' R, ENNReal.ofReal (poissonMass (γ * τ) R) *
        ∑ j ∈ Finset.range (R + 1), wt R j (clampR d τ) *
          (if Even j then I 0 (R - j) else I 1 (R - j)) := by
  have hγd : 0 ≤ γ * d := mul_nonneg hγ hd
  have hγτ : 0 ≤ γ * τ := mul_nonneg hγ (hd.trans hdτ)
  have hγτd : 0 ≤ γ * (τ - d) := mul_nonneg hγ (by linarith)
  have hmix : ∀ r, ENNReal.ofReal (alphaC γ d) * I 0 r + ENNReal.ofReal (betaC γ d) * I 1 r =
      ∑' j, ENNReal.ofReal (poissonMass (γ * d) j) * (if Even j then I 0 r else I 1 r) := by
    intro r
    rw [alphaC_tsum hγd, betaC_tsum hγd, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right,
      ← ENNReal.tsum_add]
    congr 1; funext j; split_ifs <;> simp
  simp_rw [hmix, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm, tsum_prod_antidiag]
  congr 1; funext R
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjR : j ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have key := pm_split (γ := γ) hd hdτ j (R - j)
  rw [Nat.add_sub_cancel' hjR] at key
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (pm_nonneg hγτd _), wt,
    ← ENNReal.ofReal_mul (pm_nonneg hγτ _)]
  congr 2
  rw [mul_comm]; exact key
theorem run_ge (p : Protocol n Ω) (hp : Admissible p) (yes : Bool) {γ : ℝ} (hγ : 0 ≤ γ)
    [Nonempty Ω] :
    ∀ (q : ℕ) (h : List Ω) (A : Op (Qubits n × Fin (p.memory h))), A.PosSemidef →
      ∀ τ : ℝ, Bud p q h τ →
      ∑' R, ENNReal.ofReal (poissonMass (γ * τ) R) * coefP p yes q h (pad A) τ R ≤
        runOutcome p (dephasing n γ) yes q h A := by
  intro q
  induction q with
  | zero =>
    intro h A _ τ hb
    have hτ := bud_nonneg hp hb
    simp_rw [coefP_zero_pad]
    rw [ENNReal.tsum_mul_right, ← ofReal_tsum_hasSum (pm_hasSum _)
      (pm_nonneg (mul_nonneg hγ hτ)), ENNReal.ofReal_one, one_mul, run_zero, run_zero]
  | succ q ih =>
    intro h A hA τ hb
    have hd0 := hp.forward h
    have hdτ : p.duration h ≤ τ := by
      have := bud_nonneg hp (bud_step hb (Classical.arbitrary Ω)); linarith
    let I : ℕ → ℕ → ℝ≥0∞ := fun j r => ∫⁻ o, coefP p yes q (h ++ [o]) (newPad p h j (pad A) o)
      (τ - p.duration h) r ∂(p.instrument h).base
    have hI : ∀ R, coefP p yes (q + 1) h (pad A) τ R =
        ∑ j ∈ Finset.range (R + 1), wt R j (clampR (p.duration h) τ) *
          (if Even j then I 0 (R - j) else I 1 (R - j)) := by
      intro R
      rw [coefP_succ]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      split_ifs with hj
      · simp only [I, newPad, flipPad_even hj, flipPad_even even0]
      · simp only [I, newPad, flipPad_odd hj]
    have hpt : ∀ o, ∑' r, ENNReal.ofReal (poissonMass (γ * (τ - p.duration h)) r) *
        (ENNReal.ofReal (alphaC γ (p.duration h)) *
            coefP p yes q (h ++ [o]) (newPad p h 0 (pad A) o) (τ - p.duration h) r +
          ENNReal.ofReal (betaC γ (p.duration h)) *
            coefP p yes q (h ++ [o]) (newPad p h 1 (pad A) o) (τ - p.duration h) r) ≤
        runOutcome p (dephasing n γ) yes q (h ++ [o])
          (applySuper ((p.instrument h).branch o)
            (tensorId (evolution (dephasing n γ) (p.duration h)) A)) := by
      intro o
      have hX := applySuper_psd ((p.instrument h).completelyPositive o)
        (evo_psd (n := n) (mul_nonneg hγ hd0) hA)
      refine le_trans ?_ (ih (h ++ [o]) _ hX (τ - p.duration h) (bud_step hb o))
      refine ENNReal.tsum_le_tsum fun r => ?_
      gcongr
      have e1 : pad (applySuper ((p.instrument h).branch o)
          (tensorId (evolution (dephasing n γ) (p.duration h)) A)) =
          padLin (alphaC γ (p.duration h)) (pad (applySuper ((p.instrument h).branch o) (flipj 0 A)))
            (betaC γ (p.duration h)) (pad (applySuper ((p.instrument h).branch o) (flipj 1 A))) := by
        rw [tensorId_evolution]
        simp only [pad_applySuper, pad_lin, applyPad_lin, flipj, even0, if_true,
          Nat.not_even_one, if_false]
      rw [e1, newPad_pad, newPad_pad]
      exact coefP_superlin p hp yes q (h ++ [o]) _ _
        (applySuper_psd ((p.instrument h).completelyPositive o) (flipj_psd 0 hA))
        (applySuper_psd ((p.instrument h).completelyPositive o) (flipj_psd 1 hA))
        _ _ (alphaC_nonneg _ _) (betaC_nonneg (mul_nonneg hγ hd0)) _ _
    have hm : ∀ j r, Measurable (fun o => coefP p yes q (h ++ [o]) (newPad p h j (pad A) o)
        (τ - p.duration h) r) := fun j r => coefP_meas_fixed p hp yes q h j _ _ r
    simp_rw [hI]
    rw [← poisson_regroup hγ hd0 hdτ I, run_succ]
    calc ∑' r, ENNReal.ofReal (poissonMass (γ * (τ - p.duration h)) r) *
          (ENNReal.ofReal (alphaC γ (p.duration h)) * I 0 r +
            ENNReal.ofReal (betaC γ (p.duration h)) * I 1 r)
        = ∫⁻ o, ∑' r, ENNReal.ofReal (poissonMass (γ * (τ - p.duration h)) r) *
          (ENNReal.ofReal (alphaC γ (p.duration h)) *
              coefP p yes q (h ++ [o]) (newPad p h 0 (pad A) o) (τ - p.duration h) r +
            ENNReal.ofReal (betaC γ (p.duration h)) *
              coefP p yes q (h ++ [o]) (newPad p h 1 (pad A) o) (τ - p.duration h) r)
          ∂(p.instrument h).base := by
          have hA0 : ∀ r, Measurable (fun o => ENNReal.ofReal (alphaC γ (p.duration h)) *
              coefP p yes q (h ++ [o]) (newPad p h 0 (pad A) o) (τ - p.duration h) r) :=
            fun r => (hm 0 r).const_mul _
          have hB0 : ∀ r, Measurable (fun o => ENNReal.ofReal (betaC γ (p.duration h)) *
              coefP p yes q (h ++ [o]) (newPad p h 1 (pad A) o) (τ - p.duration h) r) :=
            fun r => (hm 1 r).const_mul _
          have hS : ∀ r, Measurable (fun o => ENNReal.ofReal (alphaC γ (p.duration h)) *
              coefP p yes q (h ++ [o]) (newPad p h 0 (pad A) o) (τ - p.duration h) r +
              ENNReal.ofReal (betaC γ (p.duration h)) *
              coefP p yes q (h ++ [o]) (newPad p h 1 (pad A) o) (τ - p.duration h) r) :=
            fun r => (hA0 r).add (hB0 r)
          have hT : ∀ r, Measurable (fun o => ENNReal.ofReal (poissonMass (γ * (τ - p.duration h)) r) *
              (ENNReal.ofReal (alphaC γ (p.duration h)) *
              coefP p yes q (h ++ [o]) (newPad p h 0 (pad A) o) (τ - p.duration h) r +
              ENNReal.ofReal (betaC γ (p.duration h)) *
              coefP p yes q (h ++ [o]) (newPad p h 1 (pad A) o) (τ - p.duration h) r)) :=
            fun r => (hS r).const_mul _
          rw [lintegral_tsum (fun r => (hT r).aemeasurable)]
          congr 1; funext r
          rw [lintegral_const_mul _ (hS r), lintegral_add_left (hA0 r),
            lintegral_const_mul _ (hm 0 r), lintegral_const_mul _ (hm 1 r)]
      _ ≤ _ := lintegral_mono hpt
lemma tsum_conv {μ : ℝ} (hμ : 0 ≤ μ) (c : ℕ → ℝ≥0∞) (hc : ∀ R, c R ≤ 1) :
    ∑' R, ENNReal.ofReal (poissonMass μ R) * c R =
      ENNReal.ofReal (∑' R, poissonMass μ R * (c R).toReal) := by
  have hc' : ∀ R, c R ≠ ⊤ := fun R => ne_top_of_le_ne_top ENNReal.one_ne_top (hc R)
  have hs : Summable (fun R => poissonMass μ R * (c R).toReal) :=
    Summable.of_nonneg_of_le (fun R => mul_nonneg (pm_nonneg hμ R) ENNReal.toReal_nonneg)
      (fun R => by
        have : (c R).toReal ≤ 1 := by
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hc R)
        nlinarith [pm_nonneg hμ R, ENNReal.toReal_nonneg (a := c R)])
      (pm_hasSum μ).summable
  rw [ENNReal.ofReal_tsum_of_nonneg (fun R => mul_nonneg (pm_nonneg hμ R) ENNReal.toReal_nonneg) hs]
  congr 1; funext R
  rw [ENNReal.ofReal_mul (pm_nonneg hμ R), ENNReal.ofReal_toReal (hc' R)]
lemma tv_bound (a b u : ℕ → ℝ) (ha : HasSum a 1) (hb : HasSum b 1) (ha0 : ∀ r, 0 ≤ a r)
    (hb0 : ∀ r, 0 ≤ b r) (hu : ∀ r, 0 ≤ u r ∧ u r ≤ 1) (h1 : 2/3 ≤ ∑' r, a r * u r)
    (h2 : 2/3 ≤ ∑' r, b r * (1 - u r)) : 1/3 ≤ (∑' r, |a r - b r|) / 2 := by
  have sa := ha.summable
  have sb := hb.summable
  have sau : Summable (fun r => a r * u r) :=
    Summable.of_nonneg_of_le (fun r => mul_nonneg (ha0 r) (hu r).1)
      (fun r => by nlinarith [hu r, ha0 r]) sa
  have sbu : Summable (fun r => b r * u r) :=
    Summable.of_nonneg_of_le (fun r => mul_nonneg (hb0 r) (hu r).1)
      (fun r => by nlinarith [hu r, hb0 r]) sb
  have sabs : Summable (fun r => |a r - b r|) := (sa.sub sb).abs
  have e2 : ∑' r, b r * (1 - u r) = 1 - ∑' r, b r * u r := by
    rw [show (fun r => b r * (1 - u r)) = fun r => b r - b r * u r by funext r; ring,
      sb.tsum_sub sbu, hb.tsum_eq]
  have e3 : ∑' r, (a r - b r) = 0 := by rw [sa.tsum_sub sb, ha.tsum_eq, hb.tsum_eq, sub_self]
  have hle : ∑' r, (a r * u r - b r * u r) ≤ ∑' r, ((a r - b r) + |a r - b r|) / 2 := by
    refine Summable.tsum_le_tsum (fun r => ?_) (sau.sub sbu) (((sa.sub sb).add sabs).div_const 2)
    have := hu r
    rcases abs_cases (a r - b r) with ⟨h, hh⟩ | ⟨h, hh⟩
    · rw [h]; nlinarith
    · rw [h]; nlinarith
  rw [tsum_div_const, ((sa.sub sb).tsum_add sabs), e3, sau.tsum_sub sbu] at hle
  linarith
end LindbladTolerant.Testing.LB3
open LindbladTolerant.Testing LindbladTolerant.Testing.LB3
theorem solution {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (p : Protocol n Ω) (T gamma0 gamma1 : ℝ)
    (hp : Admissible p) (hT : TimeAtMost p T)
    (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (hyes : (2/3 : ℝ≥0∞) ≤ outputProbability p (dephasing n gamma0) true)
    (hno : (2/3 : ℝ≥0∞) ≤ outputProbability p (dephasing n gamma1) false) :
    (1/3 : ℝ) ≤ poissonTV (gamma0 * T) (gamma1 * T) := by
  have : IsProbabilityMeasure (p.instrument []).base := (p.instrument []).probability
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure (p.instrument []).base
  have hρ := hp.initialDensity.1
  have htr : p.initial.trace.re = 1 := by rw [hp.initialDensity.2]; simp
  have hb : Bud p p.queries [] T := by intro l hl; simpa using hT.2 l hl
  have hT0 : 0 ≤ T := hT.1
  set cY : ℕ → ℝ≥0∞ := fun R => coefP p true p.queries [] (pad p.initial) T R with hcY
  set cN : ℕ → ℝ≥0∞ := fun R => coefP p false p.queries [] (pad p.initial) T R with hcN
  have hsum : ∀ R, cY R + cN R = 1 := fun R => by
    simp only [cY, cN]; rw [coefP_sum p hp _ _ _ hρ, htr, ENNReal.ofReal_one]
  have hY1 : ∀ R, cY R ≤ 1 := fun R => by rw [← hsum R]; exact le_self_add
  have hN1 : ∀ R, cN R ≤ 1 := fun R => by rw [← hsum R]; exact le_add_self
  have key : ∀ γ, 0 ≤ γ → (∑' R, ENNReal.ofReal (poissonMass (γ * T) R) * cY R) +
      (∑' R, ENNReal.ofReal (poissonMass (γ * T) R) * cN R) = 1 := by
    intro γ hγ
    rw [← ENNReal.tsum_add]
    simp_rw [← mul_add, hsum, mul_one]
    rw [← ofReal_tsum_hasSum (pm_hasSum _) (pm_nonneg (mul_nonneg hγ hT0)), ENNReal.ofReal_one]
  have FY : ∀ γ, 0 ≤ γ → ∑' R, ENNReal.ofReal (poissonMass (γ * T) R) * cY R ≤
      outputProbability p (dephasing n γ) true :=
    fun γ hγ => run_ge p hp true hγ _ _ _ hρ T hb
  have FN : ∀ γ, 0 ≤ γ → ∑' R, ENNReal.ofReal (poissonMass (γ * T) R) * cN R ≤
      outputProbability p (dephasing n γ) false :=
    fun γ hγ => run_ge p hp false hγ _ _ _ hρ T hb
  have TOT : ∀ γ, 0 ≤ γ → outputProbability p (dephasing n γ) true +
      outputProbability p (dephasing n γ) false ≤ 1 := by
    intro γ hγ
    have := run_tot p hp hγ p.queries [] p.initial hρ
    rwa [htr, ENNReal.ofReal_one] at this
  have SY0 : (2/3 : ℝ≥0∞) ≤ ∑' R, ENNReal.ofReal (poissonMass (gamma0 * T) R) * cY R := by
    have hfin : ∑' R, ENNReal.ofReal (poissonMass (gamma0 * T) R) * cN R ≠ ⊤ := by
      intro htop; have := key gamma0 hgamma0; rw [htop] at this; simp at this
    refine hyes.trans (ENNReal.le_of_add_le_add_right hfin ?_)
    rw [key gamma0 hgamma0]
    exact (add_le_add le_rfl (FN gamma0 hgamma0)).trans (TOT gamma0 hgamma0)
  have SN1 : (2/3 : ℝ≥0∞) ≤ ∑' R, ENNReal.ofReal (poissonMass (gamma1 * T) R) * cN R := by
    have hfin : ∑' R, ENNReal.ofReal (poissonMass (gamma1 * T) R) * cY R ≠ ⊤ := by
      intro htop; have := key gamma1 hgamma1; rw [htop] at this; simp at this
    refine hno.trans (ENNReal.le_of_add_le_add_left hfin ?_)
    rw [key gamma1 hgamma1]
    exact (add_le_add (FY gamma1 hgamma1) le_rfl).trans (TOT gamma1 hgamma1)
  have hm0 : 0 ≤ gamma0 * T := mul_nonneg hgamma0 hT0
  have hm1 : 0 ≤ gamma1 * T := mul_nonneg hgamma1 hT0
  rw [tsum_conv hm0 cY hY1] at SY0
  rw [tsum_conv hm1 cN hN1] at SN1
  have hcN' : ∀ R, (cN R).toReal = 1 - (cY R).toReal := by
    intro R
    have hne : cY R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hY1 R)
    have : cN R = 1 - cY R := by rw [← hsum R, ENNReal.add_sub_cancel_left hne]
    rw [this, ENNReal.toReal_sub_of_le (hY1 R) ENNReal.one_ne_top, ENNReal.toReal_one]
  simp_rw [hcN'] at SN1
  have h23 : ((2/3 : ℝ≥0∞)).toReal = 2/3 := by
    rw [ENNReal.toReal_div]; norm_num
  have toR : ∀ x : ℝ, 0 ≤ x → (2/3 : ℝ≥0∞) ≤ ENNReal.ofReal x → (2/3 : ℝ) ≤ x := by
    intro x hx h
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rwa [h23, ENNReal.toReal_ofReal hx] at this
  have hu : ∀ R, 0 ≤ (cY R).toReal ∧ (cY R).toReal ≤ 1 := fun R =>
    ⟨ENNReal.toReal_nonneg, by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hY1 R)⟩
  have A1 := toR _ (tsum_nonneg fun R => mul_nonneg (pm_nonneg hm0 R) (hu R).1) SY0
  have B1 := toR _ (tsum_nonneg fun R => mul_nonneg (pm_nonneg hm1 R) (by linarith [hu R])) SN1
  unfold poissonTV
  exact tv_bound _ _ _ (pm_hasSum _) (pm_hasSum _) (pm_nonneg hm0) (pm_nonneg hm1) hu A1 B1
