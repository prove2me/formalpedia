-- Prove2me | solution 1 for QPSpinProfile.corollary_2_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:02:33.717872+00:00
-- url     : https://prove2.me/submissions/449e3537-285e-4eb4-a800-2b4e3907b84e

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_1f.hex_e9.Def_QPSpinProfile_pauliPOVM
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_ae.hex_77.Def_QPSpinProfile_profile
import Definitions.hex_5f.hex_9a.Def_QPSpinProfile_prodStatesOn
import Theorems.hex_99.hex_ed.Thm_QPSpinProfile_lemma_2_1
import Theorems.hex_70.hex_92.Thm_QPSpinProfile_lemma_2_2

section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace QPSpinProfile.Dev.TN

variable {n : Type} [Fintype n] [DecidableEq n]

/-- spectral functional calculus -/
noncomputable def S (A : Matrix n n ℂ) (hA : A.IsHermitian) (f : n → ℝ) : Matrix n n ℂ :=
  (hA.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => ((f i : ℝ) : ℂ)) *
    star (hA.eigenvectorUnitary : Matrix n n ℂ)

theorem S_eq (A : Matrix n n ℂ) (hA : A.IsHermitian) : A = S A hA hA.eigenvalues := by
  have hs := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  simpa [S, Function.comp_def] using hs

theorem S_mul (A : Matrix n n ℂ) (hA : A.IsHermitian) (f g : n → ℝ) :
    S A hA f * S A hA g = S A hA (fun i => f i * g i) := by
  have hu : (star (hA.eigenvectorUnitary : Matrix n n ℂ)) * (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self _
  unfold S
  calc _ = (hA.eigenvectorUnitary : Matrix n n ℂ) * (diagonal (fun i => ((f i : ℝ) : ℂ)) *
          (star (hA.eigenvectorUnitary : Matrix n n ℂ) * (hA.eigenvectorUnitary : Matrix n n ℂ)) *
          diagonal (fun i => ((g i : ℝ) : ℂ))) * star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hu, Matrix.mul_one, diagonal_mul_diagonal]
        simp

theorem S_trace (A : Matrix n n ℂ) (hA : A.IsHermitian) (f : n → ℝ) :
    (S A hA f).trace = ((∑ i, f i : ℝ) : ℂ) := by
  have hu : (star (hA.eigenvectorUnitary : Matrix n n ℂ)) * (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self _
  unfold S
  rw [Matrix.trace_mul_cycle, hu, Matrix.one_mul, trace_diagonal]
  simp

theorem S_posSemidef (A : Matrix n n ℂ) (hA : A.IsHermitian) (f : n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (S A hA f).PosSemidef := by
  unfold S
  have h := Matrix.PosSemidef.mul_mul_conjTranspose_same
    (A := diagonal (fun i => ((f i : ℝ) : ℂ)))
    (by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact_mod_cast hf i) (hA.eigenvectorUnitary : Matrix n n ℂ)
  simpa [Matrix.star_eq_conjTranspose] using h

theorem traceNorm_hermitian (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    WildeQIT.traceNorm A = ∑ i, |hA.eigenvalues i| := by
  unfold WildeQIT.traceNorm
  have hB : 0 ≤ S A hA (fun i => |hA.eigenvalues i|) :=
    Matrix.nonneg_iff_posSemidef.mpr (S_posSemidef A hA _ (fun i => abs_nonneg _))
  have hAA : Aᴴ * A = S A hA (fun i => |hA.eigenvalues i|) * S A hA (fun i => |hA.eigenvalues i|) := by
    have h1 := S_mul A hA hA.eigenvalues hA.eigenvalues
    rw [← S_eq] at h1
    rw [S_mul, hA.eq, h1]
    congr 2
    funext i
    simp [abs_mul_abs_self]
  have hAA0 : 0 ≤ Aᴴ * A :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self A)
  have hsq : CFC.sqrt (Aᴴ * A) = S A hA (fun i => |hA.eigenvalues i|) := by
    rw [CFC.sqrt_eq_iff (Aᴴ * A) _ hAA0 hB]
    exact hAA.symm
  rw [hsq, S_trace]
  simp


end QPSpinProfile.Dev.TN
end

section
open Matrix
open scoped ComplexOrder
namespace QPSpinProfile.Dev.PM


theorem psd_of (A : Matrix (Fin 2) (Fin 2) ℂ) (w : Fin 2 → ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : A = (c : ℂ) • vecMulVec w (star w)) : A.PosSemidef := by
  rw [h]
  have := Matrix.posSemidef_vecMulVec_self_star w
  exact this.smul (Complex.nonneg_iff.mpr ⟨by simpa using hc, by simp⟩)

theorem psd_pair (k : Fin 6) :
    ((3:ℂ) • pauliPOVM k).PosSemidef ∧ (1 - (3:ℂ) • pauliPOVM k).PosSemidef := by
  have key : ∀ (w w' : Fin 2 → ℂ) (c : ℝ), 0 ≤ c →
      (3:ℂ) • pauliPOVM k = (c : ℂ) • vecMulVec w (star w) →
      1 - (3:ℂ) • pauliPOVM k = (c : ℂ) • vecMulVec w' (star w') →
      ((3:ℂ) • pauliPOVM k).PosSemidef ∧ (1 - (3:ℂ) • pauliPOVM k).PosSemidef :=
    fun w w' c hc h h' => ⟨psd_of _ w c hc h, psd_of _ w' c hc h'⟩
  fin_cases k
  · refine key ![1, 1] ![1, -1] (1/2) (by norm_num) ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, Matrix.sub_apply, Matrix.one_apply, pauliPOVM, Matrix.add_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, pauliMat] <;> simp <;> norm_num <;> (try ring)
  · refine key ![1, -1] ![1, 1] (1/2) (by norm_num) ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, Matrix.sub_apply, Matrix.one_apply, pauliPOVM, Matrix.add_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, pauliMat] <;> simp <;> norm_num <;> (try ring)
  · refine key ![1, Complex.I] ![1, -Complex.I] (1/2) (by norm_num) ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, Matrix.sub_apply, Matrix.one_apply, pauliPOVM, Matrix.add_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, pauliMat] <;> simp <;> norm_num <;> (try ring)
  · refine key ![1, -Complex.I] ![1, Complex.I] (1/2) (by norm_num) ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, Matrix.sub_apply, Matrix.one_apply, pauliPOVM, Matrix.add_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, pauliMat] <;> simp <;> norm_num <;> (try ring)
  · refine key ![1, 0] ![0, 1] 1 (by norm_num) ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, Matrix.sub_apply, Matrix.one_apply, pauliPOVM, Matrix.add_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, pauliMat] <;> simp <;> norm_num <;> (try ring)
  · refine key ![0, 1] ![1, 0] 1 (by norm_num) ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, Matrix.sub_apply, Matrix.one_apply, pauliPOVM, Matrix.add_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, pauliMat] <;> simp <;> norm_num <;> (try ring)

end QPSpinProfile.Dev.PM

namespace QPSpinProfile.Dev.PM
end QPSpinProfile.Dev.PM
end

section
set_option autoImplicit false

open Matrix
open scoped MatrixOrder ComplexOrder

namespace QPSpinProfile.Dev.C24

open QPSpinProfile QPSpinProfile.Dev.TN QPSpinProfile.Dev.PM

theorem povm : DeFinettiSDP.Hierarchy.IsPOVM pauliPOVM := by
  refine ⟨fun z => ?_, ?_⟩
  · have h := ((psd_pair z).1).smul (a := ((1/3 : ℝ) : ℂ))
      (Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩)
    rw [smul_smul] at h
    have e : (((1/3 : ℝ) : ℂ) * 3) = 1 := by push_cast; norm_num
    rwa [e, one_smul] at h
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.sum_apply, Fin.sum_univ_succ, pauliPOVM, pauliMat, Matrix.one_apply] <;>
      ring_nf

theorem pauli_complete (a b a' b' : Fin 2) :
    ∑ c : Fin 4, pauliMat c a b * star (pauliMat c a' b') =
      (if a = a' then (1:ℂ) else 0) * (if b = b' then 1 else 0) * 2 := by
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [Fin.sum_univ_succ, pauliMat, Matrix.one_apply] <;> norm_num

section Parseval
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def pm (c : ι → Fin 4) : Matrix (ι → Fin 2) (ι → Fin 2) ℂ :=
  Matrix.of fun x y => ∏ i, pauliMat (c i) (x i) (y i)

theorem complete (x y x' y' : ι → Fin 2) :
    ∑ c : ι → Fin 4, pm c x y * star (pm c x' y') =
      if x = x' ∧ y = y' then (2:ℂ) ^ Fintype.card ι else 0 := by
  have e : ∑ c : ι → Fin 4, pm c x y * star (pm c x' y') =
      ∏ i, ∑ c : Fin 4, pauliMat c (x i) (y i) * star (pauliMat c (x' i) (y' i)) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [pm, Matrix.of_apply, star_prod, Finset.prod_mul_distrib]
  rw [e]
  simp only [pauli_complete, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [Fintype.prod_boole, Fintype.prod_boole]
  simp only [← funext_iff]
  by_cases h1 : x = x' <;> by_cases h2 : y = y' <;> simp [h1, h2]

theorem parseval (A : Matrix (ι → Fin 2) (ι → Fin 2) ℂ) :
    ∑ c : ι → Fin 4, ‖(pm c * A).trace‖ ^ 2 =
      2 ^ Fintype.card ι * ∑ x, ∑ y, ‖A x y‖ ^ 2 := by
  have key : ∑ c : ι → Fin 4, (pm c * A).trace * star (pm c * A).trace =
      (2:ℂ) ^ Fintype.card ι * ∑ y, ∑ x, A y x * star (A y x) := by
    have e1 : ∀ c : ι → Fin 4, (pm c * A).trace = ∑ p : (ι → Fin 2) × (ι → Fin 2),
        pm c p.1 p.2 * A p.2 p.1 := by
      intro c
      rw [Fintype.sum_prod_type]
      simp [Matrix.trace, Matrix.mul_apply]
    simp only [e1, star_sum, Finset.sum_mul_sum, star_mul']
    rw [Finset.sum_comm]
    have e2 : ∀ p : (ι → Fin 2) × (ι → Fin 2),
        ∑ c : ι → Fin 4, ∑ p' : (ι → Fin 2) × (ι → Fin 2),
          pm c p.1 p.2 * A p.2 p.1 * (star (pm c p'.1 p'.2) * star (A p'.2 p'.1)) =
        (2:ℂ) ^ Fintype.card ι * (A p.2 p.1 * star (A p.2 p.1)) := by
      intro p
      rw [Finset.sum_comm]
      have e3 : ∀ p' : (ι → Fin 2) × (ι → Fin 2),
          ∑ c : ι → Fin 4, pm c p.1 p.2 * A p.2 p.1 * (star (pm c p'.1 p'.2) * star (A p'.2 p'.1)) =
          if p' = p then (2:ℂ) ^ Fintype.card ι * (A p.2 p.1 * star (A p.2 p.1)) else 0 := by
        intro p'
        have : ∑ c : ι → Fin 4, pm c p.1 p.2 * A p.2 p.1 * (star (pm c p'.1 p'.2) * star (A p'.2 p'.1))
            = (∑ c : ι → Fin 4, pm c p.1 p.2 * star (pm c p'.1 p'.2)) *
              (A p.2 p.1 * star (A p'.2 p'.1)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun c _ => by ring
        rw [this, complete]
        by_cases h : p' = p
        · subst h; simp
        · rw [if_neg, if_neg h, zero_mul]
          rintro ⟨h1, h2⟩
          exact h (Prod.ext h1.symm h2.symm)
      simp only [e3, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_congr rfl fun p _ => e2 p, ← Finset.mul_sum, Fintype.sum_prod_type_right]
  have h : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [Complex.star_def, Complex.mul_conj']
    push_cast; ring
  simp only [h] at key
  have := congrArg Complex.re key
  simp only [← Complex.ofReal_sum, Complex.ofReal_re] at this
  rw [this]
  have : ((2:ℂ) ^ Fintype.card ι) = (((2:ℝ) ^ Fintype.card ι : ℝ) : ℂ) := by push_cast; ring
  rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]

end Parseval

theorem hs_le {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) (hA : A.IsHermitian) :
    ∑ x, ∑ y, ‖A x y‖ ^ 2 ≤ WildeQIT.traceNorm A ^ 2 := by
  have h1 : ∑ x, ∑ y, ‖A x y‖ ^ 2 = ((A * A).trace).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have : A y x = star (A x y) := (hA.apply y x).symm
    rw [this, Complex.star_def, Complex.mul_conj']
    norm_cast
  have h2 : A * A = S A hA (fun i => hA.eigenvalues i * hA.eigenvalues i) := by
    rw [← S_mul, ← S_eq]
  rw [h1, h2, S_trace, traceNorm_hermitian A hA, Complex.ofReal_re]
  have : ∀ i, hA.eigenvalues i * hA.eigenvalues i = |hA.eigenvalues i| ^ 2 := by
    intro i; rw [sq_abs, sq]
  simp only [this]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _

section Marg
variable {n : ℕ}

/-- trace of a product-type observable supported on `I` factors through the marginal -/
theorem trace_marg (I : Finset (Fin n)) (w : Fin n → Fin 4) (hw : ∀ i, i ∉ I → w i = 0)
    (X : Matrix (Qubits n) (Qubits n) ℂ) :
    ((Matrix.of fun x y : Qubits n => ∏ i, pauliMat (w i) (x i) (y i)) * X).trace =
      (pm (fun i : {i // i ∈ I} => w i.1) * marg (fun i => i ∈ I) X).trace := by
  set e := (Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ I) (fun _ => Fin 2)).symm with he
  have ev : ∀ (a : {i // i ∈ I} → Fin 2) (c : {i // i ∉ I} → Fin 2),
      e (a, c) = fun s => if h : s ∈ I then a ⟨s, h⟩ else c ⟨s, h⟩ := by
    intro a c; funext s; simp [he, Equiv.piEquivPiSubtypeProd_symm_apply]
  have fac : ∀ a b c d, (∏ i, pauliMat (w i) (e (a, c) i) (e (b, d) i)) =
      pm (fun i : {i // i ∈ I} => w i.1) a b * (if c = d then 1 else 0) := by
    intro a b c d
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ I)]
    congr 1
    · simp only [pm, Matrix.of_apply]
      refine Finset.prod_congr (by congr; exact Subsingleton.elim _ _) fun i _ => ?_
      simp [ev, i.2]
    · have : ∀ i : {i // i ∉ I}, pauliMat (w i.1) (e (a, c) i.1) (e (b, d) i.1) =
          if c i = d i then 1 else 0 := by
        intro i
        rw [hw _ i.2]
        simp [ev, i.2, pauliMat, Matrix.one_apply]
      simp only [this]
      rw [Fintype.prod_boole]
      simp only [← funext_iff]
  have lhs : ((Matrix.of fun x y : Qubits n => ∏ i, pauliMat (w i) (x i) (y i)) * X).trace =
      ∑ a, ∑ c, ∑ b, ∑ d, (∏ i, pauliMat (w i) (e (a, c) i) (e (b, d) i)) * X (e (b, d)) (e (a, c)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rw [← e.sum_comp, Fintype.sum_prod_type]
  rw [lhs]
  simp only [fac]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, marg, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single c]
  · simp [ev]
  · intro d _ hd
    simp [Ne.symm hd]
  · simp

/-- extend an operator on the qubits of `J` by `|0⟩⟨0|` outside `J` -/
def ext0 (J : Finset (Fin n)) :
    Matrix (J → Fin 2) (J → Fin 2) ℂ →ₗ[ℝ] Matrix (Qubits n) (Qubits n) ℂ where
  toFun η := Matrix.of fun x y => η (fun s => x s.1) (fun s => y s.1) *
    ((if ∀ i, i ∉ J → x i = 0 then 1 else 0) * (if ∀ i, i ∉ J → y i = 0 then 1 else 0))
  map_add' a b := by
    ext x y
    simp only [Matrix.add_apply, Matrix.of_apply]
    exact add_mul _ _ _
  map_smul' c a := by
    ext x y
    simp only [Matrix.smul_apply, Matrix.of_apply, RingHom.id_apply]
    exact smul_mul_assoc _ _ _

theorem ext0_prod (J : Finset (Fin n)) (η : Matrix (J → Fin 2) (J → Fin 2) ℂ)
    (h : η ∈ prodStatesOn J) : ext0 J η ∈ prodStates n := by
  obtain ⟨ψ, hψ, rfl⟩ := h
  refine ⟨fun i => if h : i ∈ J then ψ ⟨i, h⟩ else fun a => if a = 0 then 1 else 0, ?_, ?_⟩
  · intro i
    by_cases h : i ∈ J
    · simp only [dif_pos h]; exact hψ _
    · simp [dif_neg h, Fin.sum_univ_two]
  · have key : ∀ x : Qubits n, (∏ i, (if h : i ∈ J then ψ ⟨i, h⟩ else
          fun a => if a = 0 then (1:ℂ) else 0) (x i)) =
        (∏ s : J, ψ s (x s.1)) * (if ∀ i, i ∉ J → x i = 0 then 1 else 0) := by
      intro x
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ J)]
      congr 1
      · refine Finset.prod_congr (by congr; exact Subsingleton.elim _ _) fun i _ => ?_
        simp [i.2]
      · have : ∀ i : {i // i ∉ J}, (if h : i.1 ∈ J then ψ ⟨i.1, h⟩ else
            fun a => if a = 0 then (1:ℂ) else 0) (x i.1) = if x i.1 = 0 then 1 else 0 := by
          intro i; rw [dif_neg i.2]
        simp only [this]
        rw [Fintype.prod_boole]
        simp only [Subtype.forall]
    ext x y
    simp only [ext0, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, vecMulVec_apply,
      Pi.star_apply, key, star_mul']
    have : ∀ (P : Prop) [Decidable P], star (if P then (1:ℂ) else 0) = if P then 1 else 0 := by
      intro P _; split <;> simp
    rw [this]
    ring

theorem ext0_hull (J : Finset (Fin n)) (η : Matrix (J → Fin 2) (J → Fin 2) ℂ)
    (h : η ∈ convexHull ℝ (prodStatesOn J)) : ext0 J η ∈ convexHull ℝ (prodStates n) := by
  have h1 : ext0 J η ∈ ext0 J '' convexHull ℝ (prodStatesOn J) := ⟨η, h, rfl⟩
  rw [LinearMap.image_convexHull] at h1
  refine convexHull_mono ?_ h1
  rintro _ ⟨a, ha, rfl⟩
  exact ext0_prod J a ha

theorem marg_ext0 (J I : Finset (Fin n)) (hI : I ⊆ J) (η : Matrix (J → Fin 2) (J → Fin 2) ℂ) :
    marg (fun i => i ∈ I) (ext0 J η) =
      (marg (fun s : J => s.1 ∈ I) η).submatrix
        (fun x s => x ⟨s.1.1, s.2⟩) (fun x s => x ⟨s.1.1, s.2⟩) := by
  ext a b
  simp only [marg, Matrix.of_apply, Matrix.submatrix_apply, ext0, LinearMap.coe_mk, AddHom.coe_mk]
  set G : ({s // s ∉ I} → Fin 2) → Prop := fun w => ∀ i : {s // s ∉ I}, i.1 ∉ J → w i = 0 with hG
  have cond : ∀ (a : {s // s ∈ I} → Fin 2) (w : {s // s ∉ I} → Fin 2),
      (∀ i, i ∉ J → (if h : i ∈ I then a ⟨i, h⟩ else w ⟨i, h⟩) = 0) ↔ G w := by
    intro a w
    constructor
    · intro h i hi
      have := h i.1 hi
      rwa [dif_neg i.2] at this
    · intro h i hi
      have hiI : i ∉ I := fun c => hi (hI c)
      rw [dif_neg hiI]
      exact h ⟨i, hiI⟩ hi
  classical
  simp only [cond]
  have e : ∀ (w : {s // s ∉ I} → Fin 2) (c : ℂ),
      c * ((if G w then 1 else 0) * (if G w then 1 else 0)) = if G w then c else 0 := by
    intro w c; split <;> simp
  simp only [e]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun w _ => fun s : {s : J // ¬ s.1 ∈ I} => w ⟨s.1.1, s.2⟩)
    (fun v _ => fun i : {s // s ∉ I} => if h : i.1 ∈ J then v ⟨⟨i.1, h⟩, i.2⟩ else 0)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro v _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
    simp [hi]
  · intro w hw
    rw [Finset.mem_filter] at hw
    funext i
    by_cases h : i.1 ∈ J
    · simp [h]
    · simp [h, hw.2 i h]
  · intro v _
    funext s
    simp [s.1.2]
  · intro w _
    congr 1

end Marg

theorem main (C : ℝ) (hC : 0 < C) (n p m : ℕ) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) (hpn : p ≤ n) (hm : m ≤ n - p)
    (J : Finset (Fin n)) (hJ : (Finset.univ \ J).card ≤ m)
    (η : Matrix (J → Fin 2) (J → Fin 2) ℂ)
    (hhull : η ∈ convexHull ℝ (prodStatesOn J)) (hden : WildeQIT.IsDensityOperator η)
    (hbound : ((J.card.choose p : ℝ))⁻¹ * ∑ I ∈ J.powersetCard p,
              WildeQIT.traceNorm (marg (fun i => i ∈ I) ρ -
                (marg (fun s : J => s.1 ∈ I) η).submatrix
                  (fun x s => x ⟨s.1.1, s.2⟩) (fun x s => x ⟨s.1.1, s.2⟩)) ^ 2
            ≤ C * (4:ℝ) ^ 2 * (p : ℝ) ^ 3 / ((m : ℝ) + 1)) :
    ∃ σ ∈ convexHull ℝ (prodStates n),
      profileNorm (coordProj J (profile p ρ - profile p σ))
        ≤ 4 * Real.sqrt C * Real.sqrt 2 ^ p * (p : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt ((m : ℝ) + 1) := by
  refine ⟨ext0 J η, ext0_hull J η hhull, ?_⟩
  set σ := ext0 J η with hσ
  set T : Finset (Fin n) → ℝ := fun I => WildeQIT.traceNorm (marg (fun i => i ∈ I) ρ -
                (marg (fun s : J => s.1 ∈ I) η).submatrix
                  (fun x s => x ⟨s.1.1, s.2⟩) (fun x s => x ⟨s.1.1, s.2⟩)) ^ 2 with hT
  have hI : ∀ I ∈ J.powersetCard p,
      ∑ P ∈ Finset.univ.filter (fun P : PauliString n p => P.supp = I),
        (profile p ρ P - profile p σ P) ^ 2 ≤ 2 ^ p * T I := by
    intro I hIm
    rw [Finset.mem_powersetCard] at hIm
    set A := marg (fun i => i ∈ I) ρ - marg (fun i => i ∈ I) σ with hA
    have hAherm : A.IsHermitian := by
      have mh : ∀ X : Matrix (Qubits n) (Qubits n) ℂ, X.IsHermitian →
          (marg (fun i => i ∈ I) X).IsHermitian := by
        intro X hX
        ext a b
        simp only [Matrix.conjTranspose_apply, marg, Matrix.of_apply, star_sum]
        exact Finset.sum_congr rfl fun w _ => hX.apply _ _
      have sh : σ.IsHermitian := by
        ext x y
        have := hden.1.isHermitian.apply (fun s => x s.1) (fun s => y s.1)
        simp only [Matrix.conjTranspose_apply, hσ, ext0, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.of_apply, star_mul', this]
        have : ∀ (P : Prop) [Decidable P], star (if P then (1:ℂ) else 0) = if P then 1 else 0 := by
          intro P _; split <;> simp
        rw [this, this]
        ring
      exact (mh ρ hρ.1.isHermitian).sub (mh σ sh)
    have hTI : T I = WildeQIT.traceNorm A ^ 2 := by
      simp only [hT, hA, hσ, marg_ext0 J I hIm.1]
    set g : ({i // i ∈ I} → Fin 4) → ℝ := fun c => ‖(pm c * A).trace‖ ^ 2 with hg
    set res : PauliString n p → ({i // i ∈ I} → Fin 4) := fun P i => P.1 i.1 with hres
    have hw : ∀ P : PauliString n p, P.supp = I → ∀ i, i ∉ I → P.1 i = 0 := by
      intro P hP i hi
      by_contra h
      apply hi
      rw [← hP]
      simpa [PauliString.supp] using h
    have step1 : ∀ P ∈ Finset.univ.filter (fun P : PauliString n p => P.supp = I),
        (profile p ρ P - profile p σ P) ^ 2 ≤ g (res P) := by
      intro P hP
      rw [Finset.mem_filter] at hP
      have e : profile p ρ P - profile p σ P = ((pm (res P) * A).trace).re := by
        unfold profile PauliString.mat
        rw [trace_marg I P.1 (hw P hP.2) ρ, trace_marg I P.1 (hw P hP.2) σ, hA, Matrix.mul_sub,
          Matrix.trace_sub, Complex.sub_re]
      rw [e, hg]
      simp only
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    have inj : Set.InjOn res (Finset.univ.filter (fun P : PauliString n p => P.supp = I) : Set _) := by
      intro P hP Q hQ h
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hP hQ
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ I
      · exact congrFun h ⟨i, hi⟩
      · rw [hw P hP i hi, hw Q hQ i hi]
    calc ∑ P ∈ Finset.univ.filter (fun P : PauliString n p => P.supp = I),
          (profile p ρ P - profile p σ P) ^ 2
        ≤ ∑ P ∈ Finset.univ.filter (fun P : PauliString n p => P.supp = I), g (res P) :=
          Finset.sum_le_sum step1
      _ = ∑ c ∈ (Finset.univ.filter (fun P : PauliString n p => P.supp = I)).image res, g c :=
          (Finset.sum_image inj).symm
      _ ≤ ∑ c, g c := Finset.sum_le_univ_sum_of_nonneg fun c => by positivity
      _ = 2 ^ p * ∑ x, ∑ y, ‖A x y‖ ^ 2 := by
          rw [hg, parseval]
          have : Fintype.card {i // i ∈ I} = p := by rw [Fintype.card_coe]; exact hIm.2
          rw [this]
      _ ≤ 2 ^ p * T I := by
          rw [hTI]
          exact mul_le_mul_of_nonneg_left (hs_le A hAherm) (by positivity)
  have hsum : ∑ P : PauliString n p, coordProj J (profile p ρ - profile p σ) P ^ 2
      ≤ 2 ^ p * ∑ I ∈ J.powersetCard p, T I := by
    have e : ∑ P : PauliString n p, coordProj J (profile p ρ - profile p σ) P ^ 2
        = ∑ I ∈ J.powersetCard p, ∑ P ∈ Finset.univ.filter (fun P : PauliString n p => P.supp = I),
          (profile p ρ P - profile p σ P) ^ 2 := by
      have e1 : ∑ P : PauliString n p, coordProj J (profile p ρ - profile p σ) P ^ 2
          = ∑ P ∈ Finset.univ.filter (fun P : PauliString n p => P.supp ∈ J.powersetCard p),
              (profile p ρ P - profile p σ P) ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun P _ => ?_
        have : P.supp ∈ J.powersetCard p ↔ P.supp ⊆ J := by
          rw [Finset.mem_powersetCard]
          exact and_iff_left P.2
        simp only [coordProj, this, Pi.sub_apply]
        split <;> simp
      rw [e1, ← Finset.sum_fiberwise_of_maps_to (g := fun P : PauliString n p => P.supp)
        (t := J.powersetCard p) (by intro P hP; exact (Finset.mem_filter.mp hP).2)]
      refine Finset.sum_congr rfl fun I hI => Finset.sum_congr ?_ fun _ _ => rfl
      ext P
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hI, h⟩
    rw [e, Finset.mul_sum]
    exact Finset.sum_le_sum hI
  have hJc : p ≤ J.card := by
    have h1 : (Finset.univ \ J).card = n - J.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have h2 : J.card ≤ n := by
      simpa using Finset.card_le_univ J
    omega
  have hcJ : (0:ℝ) < J.card.choose p := by exact_mod_cast Nat.choose_pos hJc
  have hcn : (J.card.choose p : ℝ) ≤ n.choose p := by
    exact_mod_cast Nat.choose_le_choose p (by simpa using Finset.card_le_univ J)
  have hTnn : 0 ≤ ∑ I ∈ J.powersetCard p, T I := Finset.sum_nonneg fun I _ => sq_nonneg _
  have hfin : ((n.choose p : ℝ))⁻¹ * ∑ P : PauliString n p, coordProj J (profile p ρ - profile p σ) P ^ 2
      ≤ 2 ^ p * (C * (4:ℝ) ^ 2 * (p : ℝ) ^ 3 / ((m : ℝ) + 1)) := by
    calc _ ≤ ((J.card.choose p : ℝ))⁻¹ * (2 ^ p * ∑ I ∈ J.powersetCard p, T I) := by
          refine mul_le_mul (inv_anti₀ hcJ hcn) hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (inv_nonneg.mpr hcJ.le)
      _ = 2 ^ p * (((J.card.choose p : ℝ))⁻¹ * ∑ I ∈ J.powersetCard p, T I) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbound (by positivity)
  unfold profileNorm
  refine (Real.sqrt_le_left (by positivity)).mpr (le_trans hfin (le_of_eq ?_))
  have h2 : (Real.sqrt 2 ^ p) ^ 2 = 2 ^ p := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  have h3 : ((p:ℝ) ^ ((3:ℝ)/2)) ^ 2 = (p:ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((p:ℝ) ^ ((3:ℝ)/2)) 2, ← Real.rpow_mul (Nat.cast_nonneg p)]
    norm_num
  rw [div_pow, mul_pow, mul_pow, mul_pow, h2, h3, Real.sq_sqrt hC.le,
    Real.sq_sqrt (by positivity)]
  ring

end QPSpinProfile.Dev.C24

namespace QPSpinProfile

theorem chk_corollary_2_4 : ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ (n p m : ℕ) (ρ : Matrix (Qubits n) (Qubits n) ℂ),
      WildeQIT.IsDensityOperator ρ → 2 ≤ p → p ≤ n → m ≤ n - p →
      ∃ J : Finset (Fin n), (Finset.univ \ J).card ≤ m ∧
        ∃ σ ∈ convexHull ℝ (prodStates n),
          profileNorm (coordProj J (profile p ρ - profile p σ))
            ≤ C₀ * Real.sqrt 2 ^ p * (p : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt ((m : ℝ) + 1) := by
  obtain ⟨C, hC, h⟩ := lemma_2_2
  refine ⟨4 * Real.sqrt C, by have := Real.sqrt_pos.mpr hC; positivity, ?_⟩
  intro n p m ρ hρ hp hpn hm
  obtain ⟨J, hJ, hhull, hden, hbound⟩ :=
    h 6 pauliPOVM 4 Dev.C24.povm lemma_2_1 n p m ρ hρ hp hpn hm
  exact ⟨J, hJ, Dev.C24.main C hC n p m ρ hρ hpn hm J hJ _ hhull hden hbound⟩

end QPSpinProfile
end

theorem solution : type_of% @QPSpinProfile.chk_corollary_2_4 := @QPSpinProfile.chk_corollary_2_4
