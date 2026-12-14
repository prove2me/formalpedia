-- Prove2me | solution 1 for ArbLindbladLearn.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:51:44.91767+00:00
-- url     : https://prove2.me/submissions/04269f54-8494-418b-a8a3-c544578b449c

import Definitions.hex_2a.hex_72.Def_ArbLindbladLearn_twirled
import Mathlib
import Definitions.hex_83.hex_b0.Def_LindbladTolerant_Testing_PauliLib
import Definitions.hex_5d.hex_59.Def_ArbLindbladLearn_signal
import Definitions.hex_c9.hex_c0.Def_ArbLindbladLearn_chiCoeff
import Definitions.hex_8d.hex_70.Def_ArbLindbladLearn_IsLindbladCoeffs
import Definitions.hex_ce.hex_20.Def_ArbLindbladLearn_muMix
import Definitions.hex_b2.hex_72.Def_ArbLindbladLearn_StrengthLE

set_option autoImplicit false
open scoped ComplexOrder Matrix
open LindbladTolerant.Testing ArbLindbladLearn
noncomputable section

namespace BellResponse
open LindbladTolerant.Testing.PL
variable {n : ℕ}

def amp (A B : Op (Qubits n)) : Super (Qubits n) (Qubits n) →ₗ[ℂ] ℂ where
  toFun g := bellForm (choiJ g) (bellVec A) (bellVec B)
  map_add' g h := by
    simp only [bellForm, choiJ, Matrix.add_apply, add_div, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' z g := by
    simp only [bellForm, choiJ, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def coord (a b : Pauli n) := amp (pauliMatrix a) (pauliMatrix b)

lemma coord_eq (a b : Pauli n) (g : Super (Qubits n) (Qubits n)) :
    coord a b g = chiCoeff g a b := by
  change bellForm _ _ _ = _
  unfold bellForm chiCoeff
  simp only [Fintype.sum_prod_type, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
  have h : (Real.sqrt ((2 : ℝ) ^ n) : ℂ) ^ 2 = (2 : ℂ)^n := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2^n)
  simp only [bellVec, choiJ, leftRight, star_div₀, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  rw [show starRingEnd ℂ (pauliMatrix b s j) = pauliMatrix b j s from
    (pauliMatrix_isHermitian b).apply j s]
  have h' : (Real.sqrt ((2 : ℝ) ^ n) : ℂ) ≠ 0 := by positivity
  field_simp
  rw [h]
  ring

lemma pr_complete (x y : (Qubits n × Qubits n) × (Qubits n × Qubits n)) :
    ∑ p : Pauli n × Pauli n,
      star (star (leftRight (pauliMatrix p.1) (pauliMatrix p.2) x.1 x.2)) *
        star (leftRight (pauliMatrix p.1) (pauliMatrix p.2) y.1 y.2) =
      if x = y then ((((2:ℝ)^n)^2 : ℝ) : ℂ) else 0 := by
  rw [Fintype.sum_prod_type]
  have step (a b : Pauli n) :
      star (star (leftRight (pauliMatrix a) (pauliMatrix b) x.1 x.2)) *
        star (leftRight (pauliMatrix a) (pauliMatrix b) y.1 y.2) =
      (star (pauliMatrix a y.1.1 y.2.1) * pauliMatrix a x.1.1 x.2.1) *
      (star (pauliMatrix b y.2.2 y.1.2) * pauliMatrix b x.2.2 x.1.2) := by
    simp only [leftRight, star_star, star_mul']
    ring
  simp only [step, ← Finset.mul_sum, ← Finset.sum_mul, (pauliMatrix_isHermitian _).apply,
    pauli_sum_mul, Prod.ext_iff, Complex.ofReal_pow, Complex.ofReal_ofNat]
  split_ifs <;> first | ring1 | solve_by_elim | grind


lemma expand {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (P : I → J → ℂ) {d : ℂ} (hd : d ≠ 0) (x : J → ℂ)
    (h : ∀ a b, ∑ i, P i a * star (P i b) = if a = b then d else 0) (a : J) :
    x a = ∑ i, ((∑ b, star (P i b) * x b) / d) * P i a := by
  simp only [div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have step (b : J) :
      (∑ i, star (P i b) * x b * P i a) = (if a = b then d else 0) * x b := by
    rw [← h a b, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [step]
  simp [hd]

lemma chi_expand (g : Super (Qubits n) (Qubits n)) :
    g = ∑ a, ∑ b, chiCoeff g a b • leftRight (pauliMatrix a) (pauliMatrix b) := by
  ext ij rs
  have h := expand
    (J := (Qubits n × Qubits n) × (Qubits n × Qubits n))
    (fun (p : Pauli n × Pauli n) x => leftRight (pauliMatrix p.1) (pauliMatrix p.2) x.1 x.2)
    (d := ((2:ℂ)^n)^2) (by positivity) (fun x => g x.1 x.2)
    (by simpa only [star_star, Complex.ofReal_pow, Complex.ofReal_ofNat] using @pr_complete n) (ij,rs)
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, chiCoeff,
    Fintype.sum_prod_type] using h

def act (X : Op (Qubits n)) : Super (Qubits n) (Qubits n) →ₗ[ℂ] Op (Qubits n) where
  toFun g := applySuper g X
  map_add' g h := by
    ext i j
    simp [applySuper, add_mul, Finset.sum_add_distrib]
  map_smul' z g := by
    ext i j
    simp [applySuper, Finset.mul_sum, mul_assoc]

lemma act_lr (X A B : Op (Qubits n)) : act X (leftRight A B) = A * X * B := by
  ext i j
  change applySuper _ _ i j = _
  simp only [applySuper, leftRight, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma act_expand (g : Super (Qubits n) (Qubits n)) (X : Op (Qubits n)) :
    applySuper g X = ∑ a, ∑ b, chiCoeff g a b • (pauliMatrix a * X * pauliMatrix b) := by
  change act X g = _
  conv_lhs => rw [chi_expand g]
  simp only [map_sum, map_smul, act_lr]

def sgn (w a : Fin 4) : ℂ := if w = 0 ∨ a = 0 ∨ w = a then 1 else -1

lemma one_term (w a : Fin 4) :
    onePauli w * onePauli a * onePauli w = sgn w a • onePauli a := by
  fin_cases w <;> fin_cases a <;> ext i j <;> cases i <;> cases j <;>
    simp [sgn, onePauli, Matrix.mul_apply]

lemma one_ortho (a b : Fin 4) :
    ∑ w : Fin 4, sgn w a * sgn w b = if a = b then 4 else 0 := by
  rw [Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;> simp (config := {decide := true}) [sgn] <;> norm_num

def phase (w a : Pauli n) := ∏ i, sgn (w i) (a i)

lemma conjugate (w a : Pauli n) :
    pauliMatrix w * pauliMatrix a * pauliMatrix w = phase w a • pauliMatrix a := by
  simp only [pauliMatrix_eq_prodMat, prodMat_mul, one_term, prodMat_smul, phase]

lemma ortho (a b : Pauli n) :
    ∑ w, phase w a * phase w b = if a = b then (4:ℂ)^n else 0 := by
  simp only [phase, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i w => sgn w (a i) * sgn w (b i))]
  simp only [one_ortho, Finset.prod_ite_zero]
  by_cases h : a = b
  · simp [h]
  · rw [if_neg (fun ha => h (funext fun i => ha i (Finset.mem_univ i))), if_neg h]

lemma twirl_lr (w a b : Pauli n) (X : Op (Qubits n)) :
    pauliMatrix w * (pauliMatrix a * (pauliMatrix w * X * pauliMatrix w) * pauliMatrix b) *
        pauliMatrix w =
      (phase w a * phase w b) • (pauliMatrix a * X * pauliMatrix b) := by
  calc
    _ = (pauliMatrix w * pauliMatrix a * pauliMatrix w) * X *
        (pauliMatrix w * pauliMatrix b * pauliMatrix w) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [conjugate, conjugate, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

lemma twirl (g : Super (Qubits n) (Qubits n)) (X : Op (Qubits n)) :
    ∑ w : Pauli n, pauliMatrix w * applySuper g (pauliMatrix w * X * pauliMatrix w) *
      pauliMatrix w = ∑ a, ((4:ℂ)^n * chiCoeff g a a) •
        (pauliMatrix a * X * pauliMatrix a) := by
  simp only [act_expand, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, twirl_lr]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, ← Finset.sum_smul, ortho]
  rw [Finset.sum_eq_single a]
  · simp [smul_smul, mul_comm]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- Entrywise conjugation combined with reversal of both pairs of matrix indices. -/
def mirror : Super (Qubits n) (Qubits n) →+* Super (Qubits n) (Qubits n) where
  toFun g := fun x y => star (g x.swap y.swap)
  map_one' := by
    ext x y
    simp [Matrix.one_apply]
  map_mul' g h := by
    ext x y
    simp only [Matrix.mul_apply, star_sum, star_mul']
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun i => by simp)
  map_zero' := by ext; simp
  map_add' g h := by ext; exact star_add _ _

lemma mirror_apply (g : Super (Qubits n) (Qubits n)) (i j : Qubits n × Qubits n) :
    mirror g i j = star (g i.swap j.swap) := rfl

lemma mirror_smul (z : ℂ) (g : Super (Qubits n) (Qubits n)) :
    mirror (z • g) = star z • (mirror g) := by
  ext
  simp only [mirror_apply, Matrix.smul_apply, smul_eq_mul, star_mul']

lemma mirror_lr (A B : Op (Qubits n)) :
    mirror (leftRight A B) = leftRight Bᴴ Aᴴ := by
  ext
  simp [mirror_apply, leftRight, mul_comm]

lemma mirror_gen (c : Coeffs n) (hc : IsLindbladCoeffs c) : mirror (gen c) = gen c := by
  simp only [gen, map_add, map_sum, mirror_smul, map_sub, mirror_lr, Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul, (pauliMatrix_isHermitian _).eq]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← neg_sub (leftRight (pauliMatrix i) 1) (leftRight 1 (pauliMatrix i)),
      smul_neg, ← neg_smul]
    simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hg : star (c.γ j i) = c.γ i j :=
      hc.isHermitian.apply ⟨i, (Finset.mem_filter.mp hi).2⟩ ⟨j, (Finset.mem_filter.mp hj).2⟩
    rw [hg, star_div₀, star_one, star_ofNat, add_comm]

open scoped Matrix.Norms.Operator in
lemma mirror_evol (c : Coeffs n) (hc : IsLindbladCoeffs c) (t : ℝ) :
    mirror (evolution (gen c) t) = evolution (gen c) t := by
  have hm : Continuous (mirror (n:=n)) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun g : Super (Qubits n) (Qubits n) => star (g i.swap j.swap))
    fun_prop
  have he := NormedSpace.map_exp mirror hm ((t:ℂ) • gen c)
  rw [mirror_smul, mirror_gen c hc, Complex.star_def, Complex.conj_ofReal] at he
  exact he

lemma real_chi (g : Super (Qubits n) (Qubits n)) (hg : mirror g = g) (a : Pauli n) :
    ((chiCoeff g a a).re : ℂ) = chiCoeff g a a := by
  apply Complex.conj_eq_iff_re.mp
  change star (chiCoeff g a a) = _
  conv_rhs => rw [← hg]
  unfold chiCoeff
  rw [star_div₀, star_pow, star_pow, star_ofNat]
  congr 1
  simp only [star_sum, star_mul', star_star]
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun ij =>
    Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun rs => ?_
  simp only [mirror_apply, Prod.fst_swap, Prod.snd_swap,
    Equiv.prodComm_apply, Prod.swap_swap, leftRight, star_mul', (pauliMatrix_isHermitian _).apply]
  ring

lemma twirl_time (c : Coeffs n) (hc : IsLindbladCoeffs c) (X : Op (Qubits n)) (t : ℝ) :
    ∑ w : Pauli n, pauliMatrix w * applySuper (evolution (gen c) t)
        (pauliMatrix w * X * pauliMatrix w) * pauliMatrix w =
      ∑ a, ((4:ℂ)^n * ((bellCoh c a a t).re : ℂ)) • (pauliMatrix a * X * pauliMatrix a) := by
  rw [twirl]
  refine Finset.sum_congr rfl fun a _ => ?_
  change _ = ((4:ℂ)^n * ((coord a a (evolution (gen c) t)).re : ℂ)) • _
  rw [coord_eq, real_chi _ (mirror_evol c hc t)]

end BellResponse
open BellResponse

-- The identity holds for arbitrary real mixture weights and times.
set_option linter.unusedVariables false in
theorem solution {n : ℕ} (c : Coeffs n) (hc : IsLindbladCoeffs c) (Λ η : ℝ)
    (hΛ : StrengthLE c Λ) (hη : 0 < η) (hηΛ : η ≤ Λ) (ρ : Op (Qubits n)) :
    twirled c Λ η ρ =
      ∑ a : Pauli n, (muMix c Λ η a : ℂ) • (pauliMatrix a * ρ * pauliMatrix a) := by
  simp only [muMix, twirled, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.smul_sum, twirl_time c hc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat,
    ← mul_assoc, div_mul_cancel₀ _ (by positivity : (4:ℂ)^n ≠ 0)]
