-- Prove2me | solution 1 for HamSimOptLB.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:01:06.098704+00:00
-- url     : https://prove2.me/submissions/3193e02b-0faa-4a5d-bc50-3b897a8e6d0d

import Mathlib
import Definitions.hex_32.hex_58.Def_SparseHamSim_TraceDist
import Definitions.hex_21.hex_d7.Def_HamSimOptLB_QueryModel
import Definitions.hex_42.hex_14.Def_HamSimOptLB_TimeEvolution
import Definitions.hex_23.hex_c8.Def_HamSimOptLB_QueryInstances
import Definitions.hex_d3.hex_8f.Def_HamSimOptLB_SignDistribution
import Theorems.hex_ff.hex_36.Thm_HamSimOptLB_lemma_4
import Theorems.hex_15.hex_1e.Thm_HamSimOptLB_lemma_8
import Theorems.hex_15.hex_32.Thm_HamSimOptLB_lemma_9

open HamSimOptLB
open SparseHamSim
open Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace L4

section Eig

theorem sum_eig_of_eq {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (M : Matrix n n ℂ) (M' : Matrix m m ℂ) (hM : M.IsHermitian) (hM' : M'.IsHermitian) (e : n ≃ m)
    (h : M' = Matrix.reindex e e M) (f : ℝ → ℝ) :
    ∑ i, f (hM'.eigenvalues i) = ∑ i, f (hM.eigenvalues i) := by
  have h1 := hM'.roots_charpoly_eq_eigenvalues
  have h2 := hM.roots_charpoly_eq_eigenvalues
  have hc : M'.charpoly = M.charpoly := by rw [h, Matrix.charpoly_reindex]
  rw [hc, h2] at h1
  have h4 : Multiset.map hM.eigenvalues Finset.univ.val = Multiset.map hM'.eigenvalues Finset.univ.val := by
    have h3 := congrArg (Multiset.map (RCLike.re : ℂ → ℝ)) h1
    simpa [Multiset.map_map, Function.comp_def] using h3
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  have h5 : Multiset.map (fun i => f (hM'.eigenvalues i)) Finset.univ.val =
      Multiset.map f (Multiset.map hM'.eigenvalues Finset.univ.val) := by rw [Multiset.map_map]; rfl
  have h6 : Multiset.map (fun i => f (hM.eigenvalues i)) Finset.univ.val =
      Multiset.map f (Multiset.map hM.eigenvalues Finset.univ.val) := by rw [Multiset.map_map]; rfl
  rw [h5, h6, h4]

theorem traceNorm_reindex {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (e : n ≃ m) (A : Matrix n n ℂ) : traceNorm (Matrix.reindex e e A) = traceNorm A := by
  unfold traceNorm
  have hEq : (Matrix.reindex e e A)ᴴ * Matrix.reindex e e A = Matrix.reindex e e (Aᴴ * A) := by
    rw [Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv]
  exact sum_eig_of_eq _ _ _ _ e hEq (fun x => Real.sqrt x)

theorem traceDist_reindex {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (e : n ≃ m) (A B : Matrix n n ℂ) :
    traceDist (Matrix.reindex e e A) (Matrix.reindex e e B) = traceDist A B := by
  unfold traceDist
  have : Matrix.reindex e e A - Matrix.reindex e e B = Matrix.reindex e e (A - B) := by ext i j; rfl
  rw [this, traceNorm_reindex]

theorem trace_reindex' {n m : Type} [Fintype n] [Fintype m] (e : n ≃ m) (A : Matrix n n ℂ) :
    (Matrix.reindex e e A).trace = A.trace := by
  unfold Matrix.trace
  simp only [Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ (fun i => rfl)

end Eig

section Relab
variable {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']

/-- The basis relabelling `x ↦ x ∘ σ`. -/
def bE (σ : X' ≃ X) : (X → Fin 2) ≃ (X' → Fin 2) := Equiv.arrowCongr σ.symm (Equiv.refl (Fin 2))

theorem bE_apply (σ : X' ≃ X) (x : X → Fin 2) (q : X') : bE σ x q = x (σ q) := rfl

theorem bE_symm_apply (σ : X' ≃ X) (x : X' → Fin 2) (q : X) : (bE σ).symm x q = x (σ.symm q) := rfl

/-- Relabel an operator along `σ : X' ≃ X`. -/
def relab (σ : X' ≃ X) (M : Op X) : Op X' := Matrix.reindex (bE σ) (bE σ) M

theorem relab_apply (σ : X' ≃ X) (M : Op X) (x y : X' → Fin 2) :
    relab σ M x y = M ((bE σ).symm x) ((bE σ).symm y) := rfl

theorem relab_mul (σ : X' ≃ X) (A B : Op X) : relab σ (A * B) = relab σ A * relab σ B := by
  unfold relab
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

theorem relab_one (σ : X' ≃ X) : relab σ (1 : Op X) = 1 := by
  unfold relab; simp

theorem relab_conjTranspose (σ : X' ≃ X) (A : Op X) : relab σ Aᴴ = (relab σ A)ᴴ := by
  unfold relab; rw [Matrix.conjTranspose_reindex]

theorem relab_add (σ : X' ≃ X) (A B : Op X) : relab σ (A + B) = relab σ A + relab σ B := by
  ext i j; rfl

theorem relab_sub (σ : X' ≃ X) (A B : Op X) : relab σ (A - B) = relab σ A - relab σ B := by
  ext i j; rfl

theorem relab_smul (σ : X' ≃ X) (c : ℂ) (A : Op X) : relab σ (c • A) = c • relab σ A := by
  ext i j; rfl

theorem relab_sum {ι : Type} (s : Finset ι) (σ : X' ≃ X) (A : ι → Op X) :
    relab σ (∑ i ∈ s, A i) = ∑ i ∈ s, relab σ (A i) := by
  ext i j; simp only [relab_apply, Matrix.sum_apply]

theorem relab_symm_relab (σ : X' ≃ X) (A : Op X) : relab σ.symm (relab σ A) = A := by
  ext x y
  simp only [relab_apply]
  congr 1 <;> funext q <;> simp [bE_symm_apply]

theorem relab_relab_symm (σ : X' ≃ X) (A : Op X') : relab σ (relab σ.symm A) = A := by
  ext x y
  simp only [relab_apply]
  congr 1 <;> funext q <;> simp [bE_symm_apply]

theorem relab_conjBy (σ : X' ≃ X) (U ρ : Op X) : relab σ (conjBy U ρ) = conjBy (relab σ U) (relab σ ρ) := by
  unfold conjBy; rw [relab_mul, relab_mul, relab_conjTranspose]

theorem traceDist_relab (σ : X' ≃ X) (A B : Op X) : traceDist (relab σ A) (relab σ B) = traceDist A B :=
  traceDist_reindex _ A B

theorem isDensity_relab (σ : X' ≃ X) (ρ : Op X) (h : IsDensity ρ) : IsDensity (relab σ ρ) := by
  refine ⟨?_, ?_⟩
  · unfold relab
    rw [Matrix.reindex_apply]
    exact h.1.submatrix _
  · unfold relab; rw [trace_reindex']; exact h.2

theorem relab_diagonal (σ : X' ≃ X) (d : (X → Fin 2) → ℂ) :
    relab σ (Matrix.diagonal d) = Matrix.diagonal (fun x => d ((bE σ).symm x)) := by
  unfold relab
  rw [Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
  rfl

end Relab

end L4

namespace L4

section Diag
variable {X : Type} [Fintype X] [DecidableEq X]

theorem smul_diag (c : ℂ) (d : (X → Fin 2) → ℂ) :
    c • Matrix.diagonal d = Matrix.diagonal (fun x => c * d x) := by
  rw [← Matrix.diagonal_smul]; rfl

theorem sum_diag {ι : Type} (s : Finset ι) (d : ι → (X → Fin 2) → ℂ) :
    ∑ i ∈ s, Matrix.diagonal (d i) = Matrix.diagonal (fun x => ∑ i ∈ s, d i x) := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem evolve_diag (τ : ℝ) (d : (X → Fin 2) → ℂ) :
    evolve τ (Matrix.diagonal d) = Matrix.diagonal (fun x => Complex.exp (-(Complex.I * τ) * d x)) := by
  unfold evolve
  rw [smul_diag, Matrix.exp_diagonal]
  congr 1
  funext x
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

theorem list_prod_diag (l : List ((X → Fin 2) → ℂ)) :
    (l.map Matrix.diagonal).prod = Matrix.diagonal (fun x => (l.map (fun d => d x)).prod) := by
  induction l with
  | nil => simp
  | cons d l ih =>
    rw [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]
    simp

theorem ofFn_reverse_prod_diag {t : ℕ} (d : Fin t → (X → Fin 2) → ℂ) :
    (List.ofFn fun b => Matrix.diagonal (d b)).reverse.prod = Matrix.diagonal (fun x => ∏ b, d b x) := by
  have h : (List.ofFn fun b => Matrix.diagonal (d b)).reverse = ((List.ofFn d).reverse.map Matrix.diagonal) := by
    rw [List.map_reverse, List.map_ofFn]; rfl
  rw [h, list_prod_diag]
  congr 1; funext x
  rw [List.map_reverse, List.prod_reverse, List.map_ofFn, List.prod_ofFn]
  rfl

end Diag

section QueryDiag
variable {J : Type} [Fintype J] [DecidableEq J]

noncomputable def ind1 (j : J) (x : J → Fin 2) : ℂ := if x j = 1 then 1 else 0

theorem proj1_eq (j : J) : proj1 j = Matrix.diagonal (ind1 j) := rfl

end QueryDiag

theorem U1qTD_diag (t : ℕ) {L : ℕ} (a : Fin L → ℝ) (s : Fin t → Fin L → ℤˣ) :
    U1qTD t a s = Matrix.diagonal (fun x => ∏ b : Fin t, Complex.exp (-(Complex.I * (1 : ℝ)) *
      ∑ j, ((((s b j : ℤ) : ℝ) * a j : ℝ) : ℂ) * ind1 (b, j) x)) := by
  unfold U1qTD
  have h : ∀ b : Fin t, evolve 1 (H1qBlock a s b) = Matrix.diagonal (fun x => Complex.exp
      (-(Complex.I * (1 : ℝ)) * ∑ j, ((((s b j : ℤ) : ℝ) * a j : ℝ) : ℂ) * ind1 (b, j) x)) := by
    intro b
    unfold H1qBlock
    simp_rw [proj1_eq, smul_diag]
    rw [sum_diag, evolve_diag]
  simp_rw [h]
  rw [ofFn_reverse_prod_diag]

end L4

namespace L4

section QueryMap
variable {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']

/-- Relabel a Kraus channel. -/
def kmap (σ : X' ≃ X) (Φ : KrausChannel X) : KrausChannel X' where
  n := Φ.n
  K := fun i => relab σ (Φ.K i)
  trace_preserving := by
    have h : ∀ i, (relab σ (Φ.K i))ᴴ * relab σ (Φ.K i) = relab σ ((Φ.K i)ᴴ * Φ.K i) := by
      intro i; rw [relab_mul, relab_conjTranspose]
    simp_rw [h]
    rw [← relab_sum, Φ.trace_preserving, relab_one]

theorem kmap_apply (σ : X' ≃ X) (Φ : KrausChannel X) (ρ' : Op X') :
    (kmap σ Φ).apply ρ' = relab σ (Φ.apply (relab σ.symm ρ')) := by
  unfold KrausChannel.apply
  rw [relab_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  show relab σ (Φ.K i) * ρ' * (relab σ (Φ.K i))ᴴ = _
  conv_lhs => rw [← relab_relab_symm σ ρ']
  rw [← relab_conjTranspose, ← relab_mul, ← relab_mul]

end QueryMap

end L4

namespace L4

theorem tailMass_nonneg {L : ℕ} (a : Fin L → ℝ) (ha : ∀ i, 0 ≤ a i) (K : ℕ) : 0 ≤ tailMass a K :=
  Finset.sum_nonneg (fun i _ => ha i)

theorem tailMass_top {L : ℕ} (a : Fin L → ℝ) : tailMass a L = 0 := by
  unfold tailMass
  apply Finset.sum_eq_zero
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact absurd i.2 (not_lt.mpr hi)

theorem splitCost_le {L : ℕ} (a : Fin L → ℝ) (t ϵ : ℝ) (K : ℕ) (hK : K ≤ L) :
    splitCost a t ϵ ≤ (K : ℝ) * t + t ^ 2 * tailMass a K ^ 2 / ϵ := by
  unfold splitCost
  exact Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hK))


end L4

namespace SD

variable {L : ℕ}

theorem sum_units {M : Type} [AddCommMonoid M] (f : ℤˣ → M) : ∑ σ : ℤˣ, f σ = f 1 + f (-1) := by
  rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl]
  simp

theorem signBias_nonneg (a : Fin L → ℝ) (ha : ∀ i, 0 < a i) (ϵ : ℝ) (K : ℕ) :
    0 ≤ signBias a ϵ K ∧ signBias a ϵ K ≤ 1 / 2 := by
  unfold signBias
  have hlam0 : 0 ≤ tailMass a K := Finset.sum_nonneg (fun i _ => (ha i).le)
  split_ifs with h
  · norm_num
  · refine ⟨le_min (by positivity) (by norm_num), min_le_right _ _⟩

theorem biased_nonneg (a : Fin L → ℝ) (ha : ∀ i, 0 < a i) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) (i : Fin L) (σ : ℤˣ) :
    0 ≤ biasedSignProb a ϵ K ν i σ := by
  unfold biasedSignProb
  split_ifs
  · norm_num
  · obtain ⟨h0, h1⟩ := signBias_nonneg a ha ϵ K
    rcases Int.units_eq_one_or (ν * σ) with h | h <;> rw [h] <;> simp <;> linarith

theorem signDist_nonneg (a : Fin L → ℝ) (ha : ∀ i, 0 < a i) (ϵ : ℝ) (K : ℕ) (s : Fin L → ℤˣ) :
    0 ≤ signDist a ϵ K s := by
  unfold signDist
  have h1 : 0 ≤ ∏ i, biasedSignProb a ϵ K 1 i (s i) := Finset.prod_nonneg (fun i _ => biased_nonneg a ha ϵ K _ i _)
  have h2 : 0 ≤ ∏ i, biasedSignProb a ϵ K (-1) i (s i) := Finset.prod_nonneg (fun i _ => biased_nonneg a ha ϵ K _ i _)
  positivity

theorem sum_biased (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) (i : Fin L) :
    ∑ σ : ℤˣ, biasedSignProb a ϵ K ν i σ = 1 := by
  rw [sum_units]
  unfold biasedSignProb
  split_ifs
  · norm_num
  · rcases Int.units_eq_one_or ν with h | h <;> subst h <;> simp <;> ring

theorem signDist_sum (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) : ∑ s, signDist a ϵ K s = 1 := by
  unfold signDist
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have h : ∀ ν : ℤˣ, ∑ s : Fin L → ℤˣ, ∏ i, biasedSignProb a ϵ K ν i (s i) = 1 := by
    intro ν
    rw [← Fintype.prod_sum (fun i σ => biasedSignProb a ϵ K ν i σ)]
    exact Finset.prod_eq_one (fun i _ => sum_biased a ϵ K ν i)
  rw [h 1, h (-1)]; norm_num

end SD

namespace T2

theorem traceNorm_eq_of {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (h : Bᴴ * B = Aᴴ * A) : traceNorm B = traceNorm A := by
  unfold traceNorm
  exact L4.sum_eig_of_eq _ _ _ _ (Equiv.refl _) (by rw [Matrix.reindex_refl_refl]; exact h)
    (fun x => Real.sqrt x)

theorem traceDist_comm' {X : Type} [Fintype X] [DecidableEq X] (A B : Op X) :
    traceDist A B = traceDist B A := by
  unfold traceDist
  have h : (B - A)ᴴ * (B - A) = (A - B)ᴴ * (A - B) := by
    rw [show B - A = -(A - B) by abel, Matrix.conjTranspose_neg, neg_mul_neg]
  rw [traceNorm_eq_of (A - B) (B - A) h]

theorem opNorm_proj {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) (hH : Pᴴ = P)
    (hI : P * P = P) (h0 : P ≠ 0) : opNorm P = 1 := by
  unfold opNorm
  set T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) P with hT
  have hstar : star T = T := by rw [hT, ← map_star, Matrix.star_eq_conjTranspose, hH]
  have hmul : T * T = T := by rw [hT, ← map_mul, hI]
  have h1 : ‖T‖ * ‖T‖ = ‖T‖ := by rw [← CStarRing.norm_star_mul_self, hstar, hmul]
  have hne : T ≠ 0 := by
    intro h; apply h0
    rw [hT] at h
    exact (map_eq_zero_iff _ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).injective).mp h
  have hpos : ‖T‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  exact mul_left_cancel₀ hpos (by rw [h1, mul_one])

theorem opNorm_smul {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℂ) (P : Matrix ι ι ℂ) :
    opNorm (c • P) = ‖c‖ * opNorm P := by
  unfold opNorm
  rw [map_smul, norm_smul]

theorem diag_embed {X : Type} [Fintype X] [DecidableEq X] (S : Finset X) (f : (S → Fin 2) → ℂ) :
    Matrix.diagonal (fun x : X → Fin 2 => f (fun q : S => x q)) = embedOp S (Matrix.diagonal f) := by
  ext x y
  simp only [embedOp, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    have key : ¬ ((∀ q, q ∉ S → x q = y q) ∧ (fun q : S => x q) = (fun q : S => y q)) := by
      rintro ⟨h1, h2⟩; apply hxy; funext q
      by_cases hq : q ∈ S
      · exact congrFun h2 ⟨q, hq⟩
      · exact h1 q hq
    by_cases h1 : ∀ q, q ∉ S → x q = y q
    · rw [if_pos h1, if_neg (fun h2 => key ⟨h1, h2⟩)]
    · rw [if_neg h1]

theorem combine (Ct C₁ C₂ C₃ : ℝ) (hCt : 0 < Ct) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) :
    ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ (G x y : ℝ), 0 ≤ y → Ct * y ≤ G + 1 →
      C₂ * x - C₃ * y ≤ G + C₁ → c * (x + y) ≤ G + C := by
  set A := 1 / C₂ + (C₃ / C₂ + 1) / Ct with hAdef
  set B := C₁ / C₂ + (C₃ / C₂ + 1) / Ct with hBdef
  have hA : 0 < A := by positivity
  have hB : 0 ≤ B := by positivity
  refine ⟨1 / A, by positivity, B / A, by positivity, ?_⟩
  intro G x y hy h6 h7
  have hx : x ≤ (G + C₁ + C₃ * y) / C₂ := by rw [le_div_iff₀ hC₂]; linarith
  have hy' : y ≤ (G + 1) / Ct := by rw [le_div_iff₀ hCt]; linarith
  have key : x + y ≤ A * G + B := by
    have e1 : (G + C₁ + C₃ * y) / C₂ + y = G / C₂ + C₁ / C₂ + (C₃ / C₂ + 1) * y := by
      field_simp; ring
    have e2 : (C₃ / C₂ + 1) * y ≤ (C₃ / C₂ + 1) * ((G + 1) / Ct) :=
      mul_le_mul_of_nonneg_left hy' (by positivity)
    have e3 : A * G + B = G / C₂ + C₁ / C₂ + (C₃ / C₂ + 1) * ((G + 1) / Ct) := by
      rw [hAdef, hBdef]; field_simp; ring
    linarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hA]
  have : (G + B / A) * A = A * G + B := by field_simp
  linarith


theorem unit_query_bound :
    ∃ c > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ ϵ₀ > (0 : ℝ),
        ∀ (L : ℕ) (a : Fin L → ℝ), IsHardCoeff a → ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵ₀ →
        ∃ μ : (Fin L → ℤˣ) → ℝ, (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1 ∧
        ∀ (Q : ℕ) (alg : QueryAlgorithm (Fin L) ℤˣ (Fin L)), alg.MakesAtMost Q →
        (∀ ρ, IsDensity ρ →
          ∑ s, μ s * traceDist (conjBy (U1q a s) ρ) (alg.output (signOracle s) ρ) ≤ ϵ) →
        c * splitCost a 1 ϵ ≤ (Q : ℝ) + C := by
  obtain ⟨ϵ₈, hϵ₈, ct, hct, h8⟩ := HamSimOptLB.lemma_8
  obtain ⟨ϵ₉, hϵ₉, c₁, hc₁, c₂, hc₂, c₃, hc₃, h9⟩ := HamSimOptLB.lemma_9
  obtain ⟨c, hc, C, hC, hcomb⟩ := combine ct c₁ c₂ c₃ hct hc₁ hc₂ hc₃
  refine ⟨c, hc, C, hC, min ϵ₈ ϵ₉, lt_min hϵ₈ hϵ₉, ?_⟩
  intro L a ha ϵ hϵ hϵ₀
  obtain ⟨K, hKmem, hKmin⟩ := Finset.exists_min_image (Finset.range (L + 1))
    (fun K : ℕ => (K : ℝ) + tailMass a K ^ 2 / ϵ) ⟨0, by simp⟩
  have hKL : K ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hKmem)
  have hK : IsSplitArgmin a ϵ K :=
    ⟨hKL, fun K' hK' => hKmin K' (Finset.mem_range.mpr (Nat.lt_succ_of_le hK'))⟩
  refine ⟨signDist a ϵ K, fun s => SD.signDist_nonneg a ha.2.1 ϵ K s, SD.signDist_sum a ϵ K, ?_⟩
  intro Q alg hQ happrox
  have e8 := h8 L a ha ϵ hϵ (lt_of_lt_of_le hϵ₀ (min_le_left _ _)) K hK Q alg hQ happrox
  have e9 := h9 L a ha ϵ hϵ (lt_of_lt_of_le hϵ₀ (min_le_right _ _)) K hK Q alg hQ happrox
  have hsc := L4.splitCost_le a 1 ϵ K hKL
  have hy : 0 ≤ tailMass a K ^ 2 / ϵ := by positivity
  have hfin := hcomb Q (K : ℝ) (tailMass a K ^ 2 / ϵ) hy (by rw [← mul_div_assoc]; exact e8)
    (by rw [← mul_div_assoc]; exact e9)
  calc c * splitCost a 1 ϵ ≤ c * ((K : ℝ) + tailMass a K ^ 2 / ϵ) := by
        apply mul_le_mul_of_nonneg_left _ hc.le; simpa using hsc
    _ ≤ Q + C := hfin

theorem td_query_bound :
    ∃ c' > (0 : ℝ), ∃ C' ≥ (0 : ℝ), ∃ ϵ₀' > (0 : ℝ),
        ∀ t : ℕ, 1 ≤ t → ∀ (L : ℕ) (a : Fin L → ℝ), IsHardCoeff a → ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵ₀' →
        ∃ μ : (Fin t → Fin L → ℤˣ) → ℝ, (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1 ∧
        ∀ (Q : ℕ) (alg : QueryAlgorithm (Fin t × Fin L) ℤˣ (Fin t × Fin L)), alg.MakesAtMost Q →
        (∀ ρ, IsDensity ρ →
          ∑ s, μ s * traceDist (conjBy (U1qTD t a s) ρ) (alg.output (blockSignOracle s) ρ) ≤ ϵ) →
        c' * splitCost a (t : ℝ) ϵ ≤ (Q : ℝ) + C' :=
  HamSimOptLB.lemma_4.2 unit_query_bound

/-- Simulate a decision tree with queries `I` and answers `A` by one with queries `I'` and
answers `A'`: the query `i` becomes `f i`, and the answer `x` is translated back as `g i x`. -/
def tconv {I I' A A' C C' : Type} (f : I → I') (g : I → A' → A) (k : C → C') :
    QTree I A C → QTree I' A' C'
  | .leaf c => .leaf (k c)
  | .query i next => .query (f i) (fun x => tconv f g k (next (g i x)))

theorem run_tconv {I I' A A' C C' : Type} (f : I → I') (g : I → A' → A) (k : C → C')
    (O : I → A) (O' : I' → A') (hO : ∀ i, O i = g i (O' (f i))) (T : QTree I A C) :
    (tconv f g k T).run O' = k (T.run O) := by
  induction T with
  | leaf c => rfl
  | query i next ih =>
    show (tconv f g k (next (g i (O' (f i))))).run O' = k ((next (O i)).run O)
    rw [ih, hO i]

theorem depth_tconv {I I' A A' C C' : Type} (f : I → I') (g : I → A' → A) (k : C → C')
    (T : QTree I A C) (Q : ℕ) (h : T.DepthLE Q) : (tconv f g k T).DepthLE Q := by
  induction T generalizing Q with
  | leaf c => trivial
  | query i next ih =>
    cases Q with
    | zero => exact h.elim
    | succ Q => exact fun x => ih _ Q (h _)

section AConv
variable {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']

/-- The simulating query algorithm, with relabelled output channels. -/
def aconv {I I' A A' : Type} (σ : X' ≃ X) (f : I → I') (g : I → A' → A)
    (alg : QueryAlgorithm I A X) : QueryAlgorithm I' A' X' where
  k := alg.k
  p := alg.p
  tree := fun r => tconv f g (L4.kmap σ) (alg.tree r)
  nonneg := alg.nonneg
  sum_eq_one := alg.sum_eq_one

theorem aconv_makes {I I' A A' : Type} (σ : X' ≃ X) (f : I → I') (g : I → A' → A)
    (alg : QueryAlgorithm I A X) (Q : ℕ) (h : alg.MakesAtMost Q) :
    (aconv σ f g alg).MakesAtMost Q :=
  fun r => depth_tconv f g _ (alg.tree r) Q (h r)

theorem aconv_output {I I' A A' : Type} (σ : X' ≃ X) (f : I → I') (g : I → A' → A)
    (alg : QueryAlgorithm I A X) (O : I → A) (O' : I' → A') (hO : ∀ i, O i = g i (O' (f i)))
    (ρ' : Op X') :
    (aconv σ f g alg).output O' ρ' = L4.relab σ (alg.output O (L4.relab σ.symm ρ')) := by
  unfold QueryAlgorithm.output
  rw [L4.relab_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  show ((alg.p r : ℝ) : ℂ) • ((tconv f g (L4.kmap σ) (alg.tree r)).run O').apply ρ' = _
  rw [run_tconv f g _ O O' hO, L4.kmap_apply, L4.relab_smul]

end AConv

end T2

namespace T2

/-- The block `⌈τ T / t⌉ - 1` (clamped) containing the time `τ`. -/
noncomputable def blk (T : ℕ) (hT : 0 < T) (t τ : ℝ) : Fin T :=
  ⟨min (⌈τ * T / t⌉₊ - 1) (T - 1), by omega⟩

theorem blk_eq (T : ℕ) (hT : 0 < T) (t : ℝ) (ht : 0 < t) (k : Fin T) (τ : ℝ)
    (h1 : (k : ℝ) * (t / T) < τ) (h2 : τ ≤ ((k : ℝ) + 1) * (t / T)) : blk T hT t τ = k := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hx1 : (k : ℝ) < τ * T / t := by
    rw [lt_div_iff₀ ht]
    calc (k : ℝ) * t = (k * (t / T)) * T := by field_simp
      _ < τ * T := mul_lt_mul_of_pos_right h1 hT'
  have hx2 : τ * T / t ≤ (k : ℝ) + 1 := by
    rw [div_le_iff₀ ht]
    calc τ * T ≤ (((k : ℝ) + 1) * (t / T)) * T := mul_le_mul_of_nonneg_right h2 hT'.le
      _ = ((k : ℝ) + 1) * t := by field_simp
  have hc : ⌈τ * T / t⌉₊ = (k : ℕ) + 1 := by
    rw [Nat.ceil_eq_iff (by omega)]
    constructor
    · simpa using hx1
    · exact_mod_cast hx2
  apply Fin.ext
  show min (⌈τ * T / t⌉₊ - 1) (T - 1) = (k : ℕ)
  rw [hc]
  have := k.isLt
  omega

theorem tail_scale {L : ℕ} (a : Fin L → ℝ) (s : ℝ) (K : ℕ) :
    tailMass (fun j => s * a j) K = s * tailMass a K := by
  unfold tailMass; rw [Finset.mul_sum]

theorem tail_zero {L : ℕ} (a : Fin L → ℝ) : tailMass a 0 = ∑ i, a i := by
  unfold tailMass; simp

theorem cost_le (L T : ℕ) (a : Fin L → ℝ) (t ϵ : ℝ) (hϵ : 0 < ϵ) (ht : 0 < t) (hTt : t ≤ T) :
    splitCost a t ϵ ≤ splitCost (fun j => (t / T) * a j) (T : ℝ) ϵ := by
  have hT : (0:ℝ) < T := lt_of_lt_of_le ht hTt
  conv_rhs => unfold splitCost
  apply Finset.le_inf'
  intro K hK
  have hKL : K ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hK)
  refine le_trans (L4.splitCost_le a t ϵ K hKL) ?_
  rw [tail_scale]
  have e : (T : ℝ) ^ 2 * (t / T * tailMass a K) ^ 2 / ϵ = t ^ 2 * tailMass a K ^ 2 / ϵ := by
    field_simp
  rw [e]
  have : (K : ℝ) * t ≤ (K : ℝ) * T := mul_le_mul_of_nonneg_left hTt (Nat.cast_nonneg K)
  linarith

theorem cost_ge (L T : ℕ) (a : Fin L → ℝ) (ha : ∑ i, a i = 1) (t ϵ : ℝ) (hϵ : 0 < ϵ)
    (ht : 1 ≤ t) (hTt : t ≤ T) :
    min (T : ℝ) (1 / ϵ) ≤ splitCost (fun j => (t / T) * a j) (T : ℝ) ϵ := by
  have hT : (0:ℝ) < T := by linarith
  unfold splitCost
  apply Finset.le_inf'
  intro K _
  rw [tail_scale]
  rcases Nat.eq_zero_or_pos K with h0 | hpos
  · subst h0
    rw [tail_zero, ha]
    have e : (T : ℝ) ^ 2 * (t / T * 1) ^ 2 / ϵ = t ^ 2 / ϵ := by field_simp
    simp only [Nat.cast_zero, zero_mul, zero_add]
    rw [e]
    refine le_trans (min_le_right _ _) ?_
    apply div_le_div_of_nonneg_right _ hϵ.le
    nlinarith
  · have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hpos
    have h2 : 0 ≤ (T : ℝ) ^ 2 * (t / T * tailMass a K) ^ 2 / ϵ := by positivity
    refine le_trans (min_le_left _ _) ?_
    nlinarith

theorem hard_scale {L T : ℕ} (a : Fin L → ℝ) (ha : IsCoeffVec a) (t : ℝ) (ht : 0 < t)
    (hTt : t ≤ T) : IsHardCoeff (fun j => (t / T) * a j) := by
  obtain ⟨h1, h2, h3⟩ := ha
  have hT : (0:ℝ) < T := lt_of_lt_of_le ht hTt
  have hs0 : 0 < t / T := by positivity
  have hs1 : t / T ≤ 1 := by rw [div_le_one hT]; exact hTt
  have hle : ∀ i, a i ≤ 1 := by
    intro i; rw [← h3]; exact Finset.single_le_sum (fun j _ => (h2 j).le) (Finset.mem_univ i)
  refine ⟨?_, fun i => mul_pos hs0 (h2 i), fun i => ?_⟩
  · intro i j hij; exact mul_le_mul_of_nonneg_left (h1 hij) hs0.le
  · have : t / T * a i ≤ 1 := by
      calc t / T * a i ≤ 1 * 1 := mul_le_mul hs1 (hle i) (h2 i).le zero_le_one
        _ = 1 := by ring
    have hpi : (1:ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    linarith

end T2

namespace T2

/-- The labelling of the `TL` qubits `Fin (T * L)` as `(b, j)`. -/
def eQ (T L : ℕ) : Fin (T * L) ≃ Fin T × Fin L := finProdFinEquiv.symm

/-- Qubit `(b, j)`. -/
def q1 (T L : ℕ) (b : Fin T) (j : Fin L) : Fin (T * L) := (eQ T L).symm (b, j)

/-- Indicator of `|1⟩` on qubit `(b, j)`. -/
noncomputable def ind1q (T L : ℕ) (b : Fin T) (j : Fin L) (x : Fin (T * L) → Fin 2) : ℂ :=
  if x (q1 T L b j) = 1 then 1 else 0

/-- The projector `|1⟩⟨1|` on qubit `(b, j)`. -/
noncomputable def D1 (T L : ℕ) (b : Fin T) (j : Fin L) : Op (Fin (T * L)) :=
  Matrix.diagonal (ind1q T L b j)

/-- The hard instance for the signs `s`: `T` blocks of duration `t / T`, the term `j` on block
`b` being `s^{(b)}_j |1⟩⟨1|_{(b,j)}`. -/
noncomputable def ham2 (T L : ℕ) (hT : 0 < T) (t : ℝ) (s : Fin T → Fin L → ℤˣ) :
    PWHamiltonian (Fin (T * L)) L where
  m := T
  τs := fun k => (k : ℝ) * (t / T)
  h := fun τ j => ((s (blk T hT t τ) j : ℤ) : ℂ) • D1 T L (blk T hT t τ) j

theorem D1_herm (T L : ℕ) (b : Fin T) (j : Fin L) : (D1 T L b j).IsHermitian := by
  unfold D1
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1; funext x
  simp only [Pi.star_apply, ind1q]
  split_ifs <;> simp

theorem D1_idem (T L : ℕ) (b : Fin T) (j : Fin L) : D1 T L b j * D1 T L b j = D1 T L b j := by
  unfold D1
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext x
  simp only [ind1q]
  split_ifs <;> simp

theorem D1_ne (T L : ℕ) (b : Fin T) (j : Fin L) : D1 T L b j ≠ 0 := by
  intro h
  have := congrFun (congrFun h (fun _ => 1)) (fun _ => 1)
  simp [D1, ind1q] at this

theorem D1_norm (T L : ℕ) (b : Fin T) (j : Fin L) : opNorm (D1 T L b j) = 1 :=
  opNorm_proj _ (D1_herm T L b j) (D1_idem T L b j) (D1_ne T L b j)

theorem S1_herm (T L : ℕ) (σ : ℤˣ) (b : Fin T) (j : Fin L) :
    (((σ : ℤ) : ℂ) • D1 T L b j).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (D1_herm T L b j).eq]
  congr 1
  simp

theorem S1_norm (T L : ℕ) (σ : ℤˣ) (b : Fin T) (j : Fin L) :
    opNorm (((σ : ℤ) : ℂ) • D1 T L b j) = 1 := by
  rw [opNorm_smul, D1_norm]
  rcases Int.units_eq_one_or σ with h | h <;> simp [h]

theorem S1_local (T L : ℕ) (σ : ℤˣ) (b : Fin T) (j : Fin L) :
    IsLocal 2 (((σ : ℤ) : ℂ) • D1 T L b j) := by
  have e : ((σ : ℤ) : ℂ) • D1 T L b j = Matrix.diagonal (fun x : Fin (T * L) → Fin 2 =>
      if x (q1 T L b j) = 1 then ((σ : ℤ) : ℂ) else 0) := by
    unfold D1
    rw [L4.smul_diag]
    congr 1; funext x
    simp only [ind1q]
    split_ifs <;> simp
  rw [e]
  exact ⟨{q1 T L b j}, by simp, _,
    diag_embed {q1 T L b j} (fun z => if z ⟨q1 T L b j, by simp⟩ = 1 then ((σ : ℤ) : ℂ) else 0)⟩

theorem S1_inj (T L : ℕ) (s : Fin T → Fin L → ℤˣ) (b : Fin T) :
    Function.Injective (fun j => ((s b j : ℤ) : ℂ) • D1 T L b j) := by
  intro j₁ j₂ h
  by_contra hne
  let x : Fin (T * L) → Fin 2 := fun q => if q = q1 T L b j₁ then 1 else 0
  have h1 := congrFun (congrFun h x) x
  simp only [D1, Matrix.smul_apply, Matrix.diagonal_apply_eq, ind1q, smul_eq_mul] at h1
  have hq : q1 T L b j₂ ≠ q1 T L b j₁ := by
    intro heq
    apply hne
    have := (eQ T L).symm.injective heq
    simp only [Prod.mk.injEq] at this
    exact this.2.symm
  have hx1 : x (q1 T L b j₁) = 1 := by simp [x]
  have hx2 : x (q1 T L b j₂) = 0 := by simp [x, hq]
  rw [if_pos hx1, if_neg (by rw [hx2]; simp)] at h1
  simp at h1

theorem ham2_admissible (T L : ℕ) (hT : 0 < T) (t : ℝ) (ht : 0 < t) (s : Fin T → Fin L → ℤˣ) :
    (ham2 T L hT t s).IsAdmissible t := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ((0 : Fin (T + 1)) : ℕ) * (t / T) = 0
    simp
  · show ((Fin.last T : Fin (T + 1)) : ℕ) * (t / T) = t
    simp only [Fin.val_last]
    field_simp
  · intro k k' hkk'
    show ((k : ℕ) : ℝ) * (t / T) < ((k' : ℕ) : ℝ) * (t / T)
    apply mul_lt_mul_of_pos_right _ (by positivity)
    exact_mod_cast hkk'
  · intro k τ hτ
    show (fun j => ((s (blk T hT t τ) j : ℤ) : ℂ) • D1 T L (blk T hT t τ) j) =
      (fun j => ((s (blk T hT t (((k.succ : Fin (T + 1)) : ℕ) * (t / T))) j : ℤ) : ℂ) •
        D1 T L (blk T hT t (((k.succ : Fin (T + 1)) : ℕ) * (t / T))) j)
    have hk1 : (((k.castSucc : Fin (T + 1)) : ℕ) : ℝ) = (k : ℝ) := by simp
    have hk2 : (((k.succ : Fin (T + 1)) : ℕ) : ℝ) = (k : ℝ) + 1 := by simp
    obtain ⟨hτ1, hτ2⟩ := hτ
    change ((k.castSucc : Fin (T + 1)) : ℕ) * (t / T) < τ at hτ1
    change τ ≤ ((k.succ : Fin (T + 1)) : ℕ) * (t / T) at hτ2
    rw [hk1] at hτ1
    rw [hk2] at hτ2
    rw [hk2, blk_eq T hT t ht k τ hτ1 hτ2,
      blk_eq T hT t ht k (((k : ℝ) + 1) * (t / T)) (by nlinarith) le_rfl]
  · intro τ _ j
    exact ⟨S1_herm T L _ _ j, S1_norm T L _ _ j, S1_local T L _ _ j⟩
  · intro τ _
    exact S1_inj T L s _

theorem ham2_term (T L : ℕ) (hT : 0 < T) (t : ℝ) (ht : 0 < t) (s : Fin T → Fin L → ℤˣ)
    (a : Fin L → ℝ) (k : Fin T) :
    evolve ((ham2 T L hT t s).τs k.succ - (ham2 T L hT t s).τs k.castSucc)
      ((ham2 T L hT t s).ham a ((ham2 T L hT t s).τs k.succ)) =
    Matrix.diagonal (fun x => Complex.exp (-(Complex.I * ((t / T : ℝ) : ℂ)) *
      ∑ j, (a j : ℂ) * (((s k j : ℤ) : ℂ) * ind1q T L k j x))) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hk2 : (((k.succ : Fin (T + 1)) : ℕ) : ℝ) = (k : ℝ) + 1 := by simp
  have hd : (ham2 T L hT t s).τs k.succ - (ham2 T L hT t s).τs k.castSucc = t / T := by
    show (((k.succ : Fin (T + 1)) : ℕ) : ℝ) * (t / T) -
      (((k.castSucc : Fin (T + 1)) : ℕ) : ℝ) * (t / T) = t / T
    rw [hk2]; simp; ring
  have hb : blk T hT t ((ham2 T L hT t s).τs k.succ) = k := by
    show blk T hT t ((((k.succ : Fin (T + 1)) : ℕ) : ℝ) * (t / T)) = k
    rw [hk2]
    exact blk_eq T hT t ht k _ (by nlinarith [show (0:ℝ) < t / T by positivity]) le_rfl
  rw [hd]
  have hham : (ham2 T L hT t s).ham a ((ham2 T L hT t s).τs k.succ) =
      Matrix.diagonal (fun x => ∑ j, (a j : ℂ) * (((s k j : ℤ) : ℂ) * ind1q T L k j x)) := by
    unfold PWHamiltonian.ham
    show ∑ j, ((a j : ℝ) : ℂ) • ((((s (blk T hT t ((ham2 T L hT t s).τs k.succ)) j : ℤ) : ℂ)) •
      D1 T L (blk T hT t ((ham2 T L hT t s).τs k.succ)) j) = _
    rw [hb]
    simp_rw [D1, L4.smul_diag]
    rw [L4.sum_diag]
  rw [hham, L4.evolve_diag]

theorem ham2_evolution (T L : ℕ) (hT : 0 < T) (t : ℝ) (ht : 0 < t) (s : Fin T → Fin L → ℤˣ)
    (a : Fin L → ℝ) :
    L4.relab (eQ T L).symm ((ham2 T L hT t s).evolution a) =
      U1qTD T (fun j => (t / T) * a j) s := by
  unfold PWHamiltonian.evolution
  have h : (List.ofFn fun k : Fin (ham2 T L hT t s).m =>
      evolve ((ham2 T L hT t s).τs k.succ - (ham2 T L hT t s).τs k.castSucc)
        ((ham2 T L hT t s).ham a ((ham2 T L hT t s).τs k.succ))) =
      List.ofFn (fun k : Fin T => Matrix.diagonal (fun x => Complex.exp
        (-(Complex.I * ((t / T : ℝ) : ℂ)) *
          ∑ j, (a j : ℂ) * (((s k j : ℤ) : ℂ) * ind1q T L k j x)))) :=
    congrArg List.ofFn (funext (fun k => ham2_term T L hT t ht s a k))
  rw [h, L4.ofFn_reverse_prod_diag, L4.relab_diagonal, L4.U1qTD_diag]
  congr 1; funext y
  refine Finset.prod_congr rfl (fun b _ => ?_)
  congr 1
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hi : ind1q T L b j ((L4.bE (eQ T L).symm).symm y) = L4.ind1 (b, j) y := by
    simp [ind1q, L4.ind1, L4.bE_symm_apply, q1]
  rw [hi]
  push_cast
  ring

end T2

open T2 in
theorem solution :
    ∃ c > (0 : ℝ), ∃ ϵ₀ > (0 : ℝ), ∀ (L : ℕ) (a : Fin L → ℝ), IsCoeffVec a →
      ∀ t : ℝ, 1 ≤ t → ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵ₀ →
      ∃ (n N : ℕ) (μ : Fin N → ℝ) (H : Fin N → PWHamiltonian (Fin n) L),
        (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1 ∧ (∀ s, (H s).IsAdmissible t) ∧
        ∀ (Q : ℕ) (alg : QueryAlgorithm (Fin L × Set.Ioc (0 : ℝ) t) (ℝ × Op (Fin n)) (Fin n)),
          alg.MakesAtMost Q →
          (∀ ρ : Op (Fin n), IsDensity ρ →
            ∑ s, μ s * traceDist (alg.output ((H s).oracle a t) ρ)
              (conjBy ((H s).evolution a) ρ) ≤ ϵ) →
          c * splitCost a t ϵ ≤ (Q : ℝ) := by
  obtain ⟨c', hc', C', hC', ϵ₀', hϵ₀', hTB⟩ := td_query_bound
  refine ⟨c' / (1 + C'), by positivity, min ϵ₀' (c' / (C' + 1)),
    lt_min hϵ₀' (by positivity), ?_⟩
  intro L a ha t ht ϵ hϵ hϵ₀
  set T : ℕ := ⌈max t (C' / c' + 1)⌉₊ with hTdef
  have hTt : t ≤ (T : ℝ) := le_trans (le_max_left _ _) (Nat.le_ceil _)
  have hTC : C' / c' + 1 ≤ (T : ℝ) := le_trans (le_max_right _ _) (Nat.le_ceil _)
  have hTpos : 0 < T := by
    have : (0 : ℝ) < T := by linarith
    exact_mod_cast this
  have ht0 : 0 < t := by linarith
  obtain ⟨μ', hμ0, hμ1, hμ⟩ := hTB T (by omega) L (fun j => (t / T) * a j)
    (hard_scale a ha t ht0 hTt) ϵ hϵ (lt_of_lt_of_le hϵ₀ (min_le_left _ _))
  let eS : Fin (Fintype.card (Fin T → Fin L → ℤˣ)) ≃ (Fin T → Fin L → ℤˣ) :=
    (Fintype.equivFin _).symm
  refine ⟨T * L, Fintype.card (Fin T → Fin L → ℤˣ), fun s => μ' (eS s),
    fun s => ham2 T L hTpos t (eS s), fun s => hμ0 _, ?_,
    fun s => ham2_admissible T L hTpos t ht0 (eS s), ?_⟩
  · rw [← hμ1]
    exact Fintype.sum_equiv eS _ _ (fun s => rfl)
  · intro Q alg hQ happrox
    let f : Fin L × Set.Ioc (0 : ℝ) t → Fin T × Fin L := fun q => (blk T hTpos t q.2, q.1)
    let g : Fin L × Set.Ioc (0 : ℝ) t → ℤˣ → ℝ × Op (Fin (T * L)) :=
      fun q σ => (a q.1, ((σ : ℤ) : ℂ) • D1 T L (blk T hTpos t q.2) q.1)
    have hQ' := aconv_makes (eQ T L).symm f g alg Q hQ
    have hbound := hμ Q (aconv (eQ T L).symm f g alg) hQ' ?_
    · have hle := cost_le L T a t ϵ hϵ ht0 hTt
      have hge := cost_ge L T a ha.2.2 t ϵ hϵ ht hTt
      have hϵc : ϵ < c' / (C' + 1) := lt_of_lt_of_le hϵ₀ (min_le_right _ _)
      have hQ1 : (1 : ℝ) ≤ Q := by
        by_contra hlt0
        have hlt : (Q : ℝ) < 1 := not_le.mp hlt0
        have hQ0 : Q = 0 := by
          rcases Nat.eq_zero_or_pos Q with h | h
          · exact h
          · exfalso
            have : (1:ℝ) ≤ Q := by exact_mod_cast h
            linarith
        have h1 : C' < c' * (T : ℝ) := by
          have h' := mul_le_mul_of_nonneg_left hTC hc'.le
          have e : c' * (C' / c' + 1) = C' + c' := by field_simp
          linarith
        have h2 : C' < c' * (1 / ϵ) := by
          rw [lt_div_iff₀ (by positivity)] at hϵc
          rw [mul_one_div, lt_div_iff₀ hϵ]
          nlinarith
        have h3 : C' < c' * min (T : ℝ) (1 / ϵ) := by
          rcases min_cases (T : ℝ) (1 / ϵ) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;> assumption
        have h4 : c' * min (T : ℝ) (1 / ϵ) ≤
            c' * splitCost (fun j => (t / T) * a j) (T : ℝ) ϵ :=
          mul_le_mul_of_nonneg_left hge hc'.le
        rw [hQ0] at hbound
        simp only [Nat.cast_zero, zero_add] at hbound
        linarith
      have hsc : c' * splitCost a t ϵ ≤ Q + C' :=
        le_trans (mul_le_mul_of_nonneg_left hle hc'.le) hbound
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    · intro ρ' hρ'
      have hρ := L4.isDensity_relab (eQ T L).symm.symm ρ' hρ'
      have hA := happrox _ hρ
      have hsum : ∑ s', μ' s' * traceDist (conjBy (U1qTD T (fun j => (t / T) * a j) s') ρ')
            ((aconv (eQ T L).symm f g alg).output (blockSignOracle s') ρ') =
          ∑ s, μ' (eS s) * traceDist (conjBy (U1qTD T (fun j => (t / T) * a j) (eS s)) ρ')
            ((aconv (eQ T L).symm f g alg).output (blockSignOracle (eS s)) ρ') :=
        (Fintype.sum_equiv eS _ _ (fun s => rfl)).symm
      rw [hsum]
      refine le_trans (le_of_eq ?_) hA
      refine Finset.sum_congr rfl (fun s _ => ?_)
      congr 1
      have e1 : conjBy (U1qTD T (fun j => (t / T) * a j) (eS s)) ρ' = L4.relab (eQ T L).symm
          (conjBy ((ham2 T L hTpos t (eS s)).evolution a) (L4.relab (eQ T L).symm.symm ρ')) := by
        rw [L4.relab_conjBy, ham2_evolution T L hTpos t ht0 (eS s) a, L4.relab_relab_symm]
      have e2 : (aconv (eQ T L).symm f g alg).output (blockSignOracle (eS s)) ρ' =
          L4.relab (eQ T L).symm (alg.output ((ham2 T L hTpos t (eS s)).oracle a t)
            (L4.relab (eQ T L).symm.symm ρ')) :=
        aconv_output (eQ T L).symm f g alg _ _ (fun q => rfl) ρ'
      rw [e1, e2, L4.traceDist_relab, traceDist_comm']
