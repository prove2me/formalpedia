-- Prove2me | solution 1 for CoherentZThreshold.eq_70
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:24:37.336405+00:00
-- url     : https://prove2.me/submissions/19eb9397-aeca-4668-a136-1e9137b89fe8

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer
import Theorems.hex_e0.hex_b4.Thm_CoherentZThreshold_theorem_1
import Theorems.hex_2c.hex_89.Thm_CoherentZThreshold_eq_72_75
import Theorems.hex_f3.hex_ef.Thm_WildeQIT_DiamondDist_property_9_1_6
import Theorems.hex_77.hex_f1.Thm_WildeQIT_Purification_exists_unitary_eq_mul_of_mul_conjTranspose_eq

open Matrix Filter Topology

open CoherentZThreshold

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped ComplexOrder

namespace E70

open WildeQIT

section TN

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Euclidean norm of a vector. -/
noncomputable def vn (u : κ → ℂ) : ℝ := Real.sqrt (∑ i, ‖u i‖ ^ 2)

lemma vn_nonneg (u : κ → ℂ) : 0 ≤ vn u := Real.sqrt_nonneg _

lemma vn_sq (u : κ → ℂ) : vn u ^ 2 = ∑ i, ‖u i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by positivity))

lemma vn_smul (c : ℂ) (u : κ → ℂ) : vn (c • u) = ‖c‖ * vn u := by
  unfold vn
  have : ∑ i, ‖(c • u) i‖ ^ 2 = ‖c‖ ^ 2 * ∑ i, ‖u i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

lemma tn_le_of_unitary (M U : Matrix κ κ ℂ) (hU : U ∈ unitaryGroup κ ℂ) :
    ‖(M * U).trace‖ ≤ traceNorm M :=
  (WildeQIT.DiamondDist.property_9_1_6 M).2 ⟨U, hU, rfl⟩

lemma tn_eq_attained (M : Matrix κ κ ℂ) :
    ∃ U ∈ unitaryGroup κ ℂ, traceNorm M = ‖(M * U).trace‖ :=
  (WildeQIT.DiamondDist.property_9_1_6 M).1

lemma tn_nonneg (M : Matrix κ κ ℂ) : 0 ≤ traceNorm M :=
  le_trans (norm_nonneg _) (tn_le_of_unitary M 1 (one_mem _))

lemma tn_add (M N : Matrix κ κ ℂ) : traceNorm (M + N) ≤ traceNorm M + traceNorm N := by
  obtain ⟨U, hU, h⟩ := tn_eq_attained (M + N)
  rw [h, Matrix.add_mul, trace_add]
  exact (norm_add_le _ _).trans (add_le_add (tn_le_of_unitary M U hU) (tn_le_of_unitary N U hU))

lemma tn_smul (c : ℂ) (M : Matrix κ κ ℂ) : traceNorm (c • M) = ‖c‖ * traceNorm M := by
  apply le_antisymm
  · obtain ⟨U, hU, h⟩ := tn_eq_attained (c • M)
    rw [h, Matrix.smul_mul, trace_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (tn_le_of_unitary M U hU) (norm_nonneg _)
  · obtain ⟨U, hU, h⟩ := tn_eq_attained M
    rw [h, ← norm_smul, ← trace_smul, ← Matrix.smul_mul]
    exact tn_le_of_unitary _ U hU

lemma tn_sum_le {σ : Type} (s : Finset σ) (f : σ → Matrix κ κ ℂ) :
    traceNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, traceNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := tn_smul 0 (0 : Matrix κ κ ℂ)
    simp only [zero_smul, norm_zero, zero_mul] at this
    exact this.le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (tn_add _ _).trans (by linarith)

lemma sum_sq_norm (w : κ → ℂ) : ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [RCLike.star_def, Complex.conj_mul']

lemma unitary_sum_sq (U : Matrix κ κ ℂ) (hU : U ∈ unitaryGroup κ ℂ) (u : κ → ℂ) :
    ∑ i, ‖(U *ᵥ u) i‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := by
  have h : star (U *ᵥ u) ⬝ᵥ (U *ᵥ u) = star u ⬝ᵥ u := by
    rw [mem_unitaryGroup_iff'] at hU
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← star_eq_conjTranspose, hU, vecMul_one]
  exact_mod_cast (sum_sq_norm (U *ᵥ u)).trans (h.trans (sum_sq_norm u).symm)

lemma tn_rank_one (u v : κ → ℂ) : traceNorm (vecMulVec u (star v)) ≤ vn u * vn v := by
  obtain ⟨U, hU, h⟩ := tn_eq_attained (vecMulVec u (star v))
  rw [h]
  have htr : (vecMulVec u (star v) * U).trace = ∑ i, star (v i) * (U *ᵥ u) i := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct,
      Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  rw [htr]
  calc ‖∑ i, star (v i) * (U *ᵥ u) i‖ ≤ ∑ i, ‖v i‖ * ‖(U *ᵥ u) i‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp
    _ ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖(U *ᵥ u) i‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = vn u * vn v := by unfold vn; rw [unitary_sum_sq U hU u, mul_comm]

/-- Square SVD: `X = U diag(s) V` with unitary `U, V` and `s ≥ 0`. -/
lemma svd_exists (A : Matrix κ κ ℂ) :
    ∃ (U V : Matrix κ κ ℂ) (s : κ → ℝ), U ∈ unitaryGroup κ ℂ ∧ V ∈ unitaryGroup κ ℂ ∧
      (∀ i, 0 ≤ s i) ∧ A = U * diagonal (fun i => (s i : ℂ)) * V := by
  classical
  let hG := posSemidef_conjTranspose_mul_self A
  let Q := hG.isHermitian.eigenvectorUnitary
  let s : κ → ℝ := fun i => Real.sqrt (hG.isHermitian.eigenvalues i)
  have hs (i : κ) : 0 ≤ s i := Real.sqrt_nonneg _
  have hsq (i : κ) : s i ^ 2 = hG.isHermitian.eigenvalues i := Real.sq_sqrt (hG.eigenvalues_nonneg i)
  let D : Matrix κ κ ℂ := diagonal (fun i => (s i : ℂ))
  let B : Matrix κ κ ℂ := D * (Q : Matrix κ κ ℂ)ᴴ
  have hD : Dᴴ = D := by simp [D, diagonal_conjTranspose]
  have hB : Bᴴ * B = Aᴴ * A := by
    dsimp [B]
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hD]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc D D]
    have hd : D * D = diagonal (fun i => (hG.isHermitian.eigenvalues i : ℂ)) := by
      dsimp [D]
      rw [diagonal_mul_diagonal]
      congr 1
      funext i
      exact_mod_cast (show s i * s i = hG.isHermitian.eigenvalues i by simpa only [pow_two] using hsq i)
    rw [hd]
    rw [← Matrix.mul_assoc]
    exact hG.isHermitian.spectral_theorem.symm
  obtain ⟨W, hW, hh⟩ := WildeQIT.Purification.exists_unitary_eq_mul_of_mul_conjTranspose_eq Aᴴ Bᴴ
    (by simpa only [conjTranspose_conjTranspose] using hB.symm)
  refine ⟨Wᴴ, (Q : Matrix κ κ ℂ)ᴴ, s, ?_, ?_, hs, ?_⟩
  · rw [← star_eq_conjTranspose]; exact Unitary.star_mem hW
  · rw [← star_eq_conjTranspose]; exact Unitary.star_mem Q.2
  · have hh' := congrArg conjTranspose hh
    simp only [conjTranspose_conjTranspose, conjTranspose_mul] at hh'
    rw [hh']
    simp only [B, D, Matrix.mul_assoc]

/-- `Y(X) = Σ_s A_s X A_s† - X`. -/
noncomputable def Yop {σ : Type} [Fintype σ] (A : σ → Matrix κ κ ℂ) (X : Matrix κ κ ℂ) :
    Matrix κ κ ℂ :=
  ∑ s, A s * X * (A s)ᴴ - X

lemma Yop_rank1 {σ : Type} [Fintype σ] (A : σ → Matrix κ κ ℂ) (u w : κ → ℂ) :
    Yop A (vecMulVec u (star w)) =
      ∑ s, vecMulVec (A s *ᵥ u) (star (A s *ᵥ w)) - vecMulVec u (star w) := by
  unfold Yop
  congr 1
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]

lemma Yop_sum {σ ι : Type} [Fintype σ] [Fintype ι] (A : σ → Matrix κ κ ℂ)
    (f : ι → Matrix κ κ ℂ) : Yop A (∑ i, f i) = ∑ i, Yop A (f i) := by
  unfold Yop
  rw [Finset.sum_sub_distrib]
  congr 1
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_comm

lemma Yop_smul {σ : Type} [Fintype σ] (A : σ → Matrix κ κ ℂ) (c : ℂ) (X : Matrix κ κ ℂ) :
    Yop A (c • X) = c • Yop A X := by
  unfold Yop
  rw [smul_sub, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul]

lemma rank_one_bound {σ : Type} [Fintype σ] (A : σ → Matrix κ κ ℂ) (c : σ → ℂ) (T : ℝ)
    (hT : 0 ≤ T) (hc : ∑ s, ‖c s‖ ^ 2 = 1)
    (hA : ∀ x : κ → ℂ, ∑ s, vn (A s *ᵥ x) ^ 2 ≤ vn x ^ 2)
    (hG : ∀ x : κ → ℂ, ∑ s, vn (A s *ᵥ x - c s • x) ^ 2 ≤ T * vn x ^ 2)
    (u w : κ → ℂ) :
    traceNorm (Yop A (vecMulVec u (star w))) ≤ 2 * Real.sqrt T * (vn u * vn w) := by
  rw [Yop_rank1]
  have hc' : ∑ s, c s * star (c s) = 1 := by
    have : ((∑ s, ‖c s‖ ^ 2 : ℝ) : ℂ) = ∑ s, c s * star (c s) := by
      push_cast
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [RCLike.star_def, Complex.mul_conj']
    rw [← this, hc]; simp
  have hdec : ∑ s, vecMulVec (A s *ᵥ u) (star (A s *ᵥ w)) - vecMulVec u (star w) =
      ∑ s, (vecMulVec (A s *ᵥ u - c s • u) (star (A s *ᵥ w)) +
        vecMulVec (c s • u) (star (A s *ᵥ w - c s • w))) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.add_apply, vecMulVec_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_sub, star_mul']
    have : ∑ s, (((A s *ᵥ u) i - c s * u i) * star ((A s *ᵥ w) j) +
          c s * u i * (star ((A s *ᵥ w) j) - star (c s) * star (w j))) =
        ∑ s, (A s *ᵥ u) i * star ((A s *ᵥ w) j) - (∑ s, c s * star (c s)) * (u i * star (w j)) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      ring
    rw [this, hc', one_mul]
  rw [hdec]
  refine (tn_sum_le _ _).trans ?_
  have hterm : ∀ s, traceNorm (vecMulVec (A s *ᵥ u - c s • u) (star (A s *ᵥ w)) +
        vecMulVec (c s • u) (star (A s *ᵥ w - c s • w))) ≤
      vn (A s *ᵥ u - c s • u) * vn (A s *ᵥ w) + ‖c s‖ * vn u * vn (A s *ᵥ w - c s • w) := by
    intro s
    refine (tn_add _ _).trans (add_le_add (tn_rank_one _ _) ?_)
    rw [← vn_smul]
    exact tn_rank_one _ _
  refine (Finset.sum_le_sum (fun s _ => hterm s)).trans ?_
  rw [Finset.sum_add_distrib]
  have h1 : ∑ s, vn (A s *ᵥ u - c s • u) * vn (A s *ᵥ w) ≤ Real.sqrt T * vn u * vn w := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    have e1 : Real.sqrt (∑ s, vn (A s *ᵥ u - c s • u) ^ 2) ≤ Real.sqrt T * vn u := by
      rw [← Real.sqrt_sq (vn_nonneg u), ← Real.sqrt_mul hT]
      exact Real.sqrt_le_sqrt (hG u)
    have e2 : Real.sqrt (∑ s, vn (A s *ᵥ w) ^ 2) ≤ vn w := by
      rw [← Real.sqrt_sq (vn_nonneg w)]
      exact Real.sqrt_le_sqrt (hA w)
    calc _ ≤ (Real.sqrt T * vn u) * vn w :=
          mul_le_mul e1 e2 (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (vn_nonneg u))
      _ = _ := by ring
  have h2 : ∑ s, ‖c s‖ * vn u * vn (A s *ᵥ w - c s • w) ≤ vn u * (Real.sqrt T * vn w) := by
    have : ∑ s, ‖c s‖ * vn u * vn (A s *ᵥ w - c s • w) =
        vn u * ∑ s, ‖c s‖ * vn (A s *ᵥ w - c s • w) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun s _ => by ring)
    rw [this]
    apply mul_le_mul_of_nonneg_left _ (vn_nonneg u)
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    rw [hc, Real.sqrt_one, one_mul, ← Real.sqrt_sq (vn_nonneg w), ← Real.sqrt_mul hT]
    exact Real.sqrt_le_sqrt (hG w)
  nlinarith

lemma tn_Yop_le {σ : Type} [Fintype σ] (A : σ → Matrix κ κ ℂ) (B : ℝ) (hB : 0 ≤ B)
    (h1 : ∀ u w : κ → ℂ, traceNorm (Yop A (vecMulVec u (star w))) ≤ B * (vn u * vn w))
    (X : Matrix κ κ ℂ) : traceNorm (Yop A X) ≤ B * traceNorm X := by
  obtain ⟨U, V, s, hU, hV, hs, hX⟩ := svd_exists X
  set u : κ → κ → ℂ := fun i p => U p i with hudef
  set w : κ → κ → ℂ := fun i p => star (V i p) with hwdef
  have hXsum : X = ∑ i, ((s i : ℂ)) • vecMulVec (u i) (star (w i)) := by
    rw [hX]
    ext p p'
    simp only [Matrix.mul_apply, diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul, hudef, hwdef, Pi.star_apply, star_star, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  have hu : ∀ i, vn (u i) = 1 := by
    intro i
    have hUU : star U * U = 1 := (mem_unitaryGroup_iff').mp hU
    have hii := congrFun (congrFun hUU i) i
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at hii
    have : ((∑ p, ‖u i p‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← hii]
      push_cast
      refine Finset.sum_congr rfl (fun p _ => ?_)
      simp only [hudef]
      rw [RCLike.star_def, mul_comm, Complex.mul_conj']
    unfold vn
    rw [show (∑ p, ‖u i p‖ ^ 2 : ℝ) = 1 by exact_mod_cast this, Real.sqrt_one]
  have hw : ∀ i, vn (w i) = 1 := by
    intro i
    have hVV : V * star V = 1 := (mem_unitaryGroup_iff).mp hV
    have hii := congrFun (congrFun hVV i) i
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at hii
    have : ((∑ p, ‖w i p‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← hii]
      push_cast
      refine Finset.sum_congr rfl (fun p _ => ?_)
      simp only [hwdef, norm_star]
      rw [RCLike.star_def, Complex.mul_conj']
    unfold vn
    rw [show (∑ p, ‖w i p‖ ^ 2 : ℝ) = 1 by exact_mod_cast this, Real.sqrt_one]
  have hsum_le : ∑ i, s i ≤ traceNorm X := by
    have hW : star V * star U ∈ unitaryGroup κ ℂ :=
      Submonoid.mul_mem _ (Unitary.star_mem hV) (Unitary.star_mem hU)
    have h := tn_le_of_unitary X (star V * star U) hW
    have hVV : V * star V = 1 := (mem_unitaryGroup_iff).mp hV
    have hUU : star U * U = 1 := (mem_unitaryGroup_iff').mp hU
    have htr : (X * (star V * star U)).trace = ((∑ i, s i : ℝ) : ℂ) := by
      rw [hX]
      have : U * diagonal (fun i => (s i : ℂ)) * V * (star V * star U) =
          U * diagonal (fun i => (s i : ℂ)) * star U := by
        rw [Matrix.mul_assoc (U * _) V, ← Matrix.mul_assoc V, hVV, Matrix.one_mul]
      rw [this, trace_mul_cycle, hUU, Matrix.one_mul, trace_diagonal]
      push_cast; rfl
    rw [htr, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg (fun i _ => hs i))] at h
    exact h
  rw [hXsum, Yop_sum]
  calc traceNorm (∑ i, Yop A ((s i : ℂ) • vecMulVec (u i) (star (w i))))
      ≤ ∑ i, traceNorm (Yop A ((s i : ℂ) • vecMulVec (u i) (star (w i)))) := tn_sum_le _ _
    _ = ∑ i, s i * traceNorm (Yop A (vecMulVec (u i) (star (w i)))) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Yop_smul, tn_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hs i)]
    _ ≤ ∑ i, s i * (B * (vn (u i) * vn (w i))) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h1 _ _) (hs i))
    _ = B * ∑ i, s i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hu i, hw i]; ring
    _ ≤ B * traceNorm (∑ i, ((s i : ℂ)) • vecMulVec (u i) (star (w i))) := by
        rw [← hXsum]; exact mul_le_mul_of_nonneg_left hsum_le hB

end TN

section Kraus

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]

/-- Squared Frobenius norm. -/
noncomputable def fro (A : Matrix ι ι ℂ) : ℝ := ∑ a, ∑ b, ‖A a b‖ ^ 2

lemma fro_nonneg (A : Matrix ι ι ℂ) : 0 ≤ fro A :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))

lemma vn_mulVec_sq_le (A : Matrix ι ι ℂ) (x : ι → ℂ) : vn (A *ᵥ x) ^ 2 ≤ fro A * vn x ^ 2 := by
  rw [vn_sq, vn_sq]
  unfold fro
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun a _ => ?_)
  have h1 : ‖(A *ᵥ x) a‖ ≤ ∑ b, ‖A a b‖ * ‖x b‖ := by
    simp only [mulVec, dotProduct]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  have h2 : ∑ b, ‖A a b‖ * ‖x b‖ ≤ Real.sqrt (∑ b, ‖A a b‖ ^ 2) * Real.sqrt (∑ b, ‖x b‖ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have h3 := h1.trans h2
  calc ‖(A *ᵥ x) a‖ ^ 2 ≤ (Real.sqrt (∑ b, ‖A a b‖ ^ 2) * Real.sqrt (∑ b, ‖x b‖ ^ 2)) ^ 2 := by
        gcongr
    _ = (∑ b, ‖A a b‖ ^ 2) * (∑ b, ‖x b‖ ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by positivity)),
          Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by positivity))]

lemma fro_sum_le (L : σ → Matrix ι ι ℂ) (H1 : ∀ x : ι → ℂ, ∑ s, vn (L s *ᵥ x) ^ 2 ≤ vn x ^ 2) :
    ∑ s, fro (L s) ≤ Fintype.card ι := by
  have hb : ∀ b, ∑ s, ∑ a, ‖L s a b‖ ^ 2 ≤ 1 := by
    intro b
    have h := H1 (Pi.single b 1)
    have hx : vn (Pi.single b (1 : ℂ) : ι → ℂ) ^ 2 = 1 := by
      rw [vn_sq]
      rw [Finset.sum_eq_single b]
      · simp
      · intro a _ hab; simp [hab]
      · simp
    rw [hx] at h
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [vn_sq, mulVec_single_one]
    rfl
  unfold fro
  calc ∑ s, ∑ a, ∑ b, ‖L s a b‖ ^ 2 = ∑ s, ∑ b, ∑ a, ‖L s a b‖ ^ 2 :=
        Finset.sum_congr rfl (fun s _ => Finset.sum_comm)
    _ = ∑ b, ∑ s, ∑ a, ‖L s a b‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ _b : ι, (1 : ℝ) := Finset.sum_le_sum (fun b _ => hb b)
    _ = Fintype.card ι := by simp

lemma trace_normSq_le (A : Matrix ι ι ℂ) :
    Complex.normSq (∑ a, A a a) ≤ Fintype.card ι * fro A := by
  rw [Complex.normSq_eq_norm_sq]
  have h1 : ‖∑ a, A a a‖ ≤ ∑ a, ‖A a a‖ := norm_sum_le _ _
  have h2 : (∑ a, ‖A a a‖) ^ 2 ≤ (Finset.univ : Finset ι).card * ∑ a, ‖A a a‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h3 : ∑ a, ‖A a a‖ ^ 2 ≤ fro A := by
    unfold fro
    refine Finset.sum_le_sum (fun a _ => ?_)
    exact Finset.single_le_sum (f := fun b => ‖A a b‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ a)
  rw [Finset.card_univ] at h2
  calc ‖∑ a, A a a‖ ^ 2 ≤ (∑ a, ‖A a a‖) ^ 2 := by gcongr
    _ ≤ Fintype.card ι * ∑ a, ‖A a a‖ ^ 2 := h2
    _ ≤ Fintype.card ι * fro A := by gcongr

lemma fro_sub_smul (A : Matrix ι ι ℂ) (c : ℂ) :
    fro (A - c • (1 : Matrix ι ι ℂ)) =
      fro A - 2 * (∑ a, A a a * star c).re + Fintype.card ι * ‖c‖ ^ 2 := by
  unfold fro
  have h : ∀ a b, ‖(A - c • (1 : Matrix ι ι ℂ)) a b‖ ^ 2 =
      ‖A a b‖ ^ 2 + (if a = b then ‖c‖ ^ 2 - 2 * (A a b * star c).re else 0) := by
    intro a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    split_ifs with hab
    · rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_sub, RCLike.star_def]
      ring
    · simp
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Complex.re_sum,
    Finset.mul_sum]
  ring

lemma choose_c [Nonempty σ] (t : σ → ℂ) (q : ℝ) (hq : 0 < q) :
    ∃ c : σ → ℂ, ∑ s, ‖c s‖ ^ 2 = 1 ∧
      (∑ s, t s * star (c s)).re = q * Real.sqrt ((q ^ 2)⁻¹ * ∑ s, Complex.normSq (t s)) := by
  classical
  set S := ∑ s, Complex.normSq (t s) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  by_cases h0 : S = 0
  · obtain ⟨s0⟩ := ‹Nonempty σ›
    refine ⟨Pi.single s0 1, ?_, ?_⟩
    · rw [Finset.sum_eq_single s0]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · have ht : ∀ s, t s = 0 := by
        intro s
        apply Complex.normSq_eq_zero.mp
        apply le_antisymm _ (Complex.normSq_nonneg _)
        rw [← h0]
        exact Finset.single_le_sum (f := fun i => Complex.normSq (t i))
          (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ s)
      simp [ht, h0]
  · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm h0)
    have hsq : 0 < Real.sqrt S := Real.sqrt_pos.mpr hSpos
    refine ⟨fun s => t s / (Real.sqrt S : ℂ), ?_, ?_⟩
    · have : ∀ s, ‖t s / (Real.sqrt S : ℂ)‖ ^ 2 = Complex.normSq (t s) / S := by
        intro s
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq, div_pow,
          Real.sq_sqrt hS0, ← Complex.normSq_eq_norm_sq]
      simp_rw [this]
      rw [← Finset.sum_div, ← hS, div_self h0]
    · have e : ∀ s, (t s * star (t s / (Real.sqrt S : ℂ))).re = Complex.normSq (t s) / Real.sqrt S := by
        intro s
        rw [star_div₀, Complex.star_def, Complex.conj_ofReal, mul_div_assoc']
        have h' : t s * (starRingEnd ℂ) (t s) = ((Complex.normSq (t s) : ℝ) : ℂ) := by
          rw [Complex.mul_conj]
        rw [h', ← Complex.ofReal_div, Complex.ofReal_re]
      rw [Complex.re_sum]
      simp_rw [e]
      rw [← Finset.sum_div, ← hS, Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg q)), Real.sqrt_inv,
        Real.sqrt_sq hq.le]
      field_simp
      rw [Real.sq_sqrt hS0]

end Kraus

section Lift

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]

/-- `1 ⊗ A` on `ι × ι` (reference first). -/
def liftL (A : Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  fun p p' => if p.1 = p'.1 then A p.2 p'.2 else 0

lemma liftL_mulVec (A : Matrix ι ι ℂ) (x : ι × ι → ℂ) (p : ι × ι) :
    (liftL A *ᵥ x) p = (A *ᵥ fun a => x (p.1, a)) p.2 := by
  simp only [liftL, mulVec, dotProduct, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

lemma vn_prod_sq (x : ι × ι → ℂ) : vn x ^ 2 = ∑ r, vn (fun a => x (r, a)) ^ 2 := by
  rw [vn_sq, Fintype.sum_prod_type]
  simp_rw [vn_sq]

lemma vn_liftL_sq (A : Matrix ι ι ℂ) (x : ι × ι → ℂ) :
    vn (liftL A *ᵥ x) ^ 2 = ∑ r, vn (A *ᵥ (fun a => x (r, a))) ^ 2 := by
  rw [vn_prod_sq]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  congr 2
  funext a
  rw [liftL_mulVec]

lemma vn_liftL_sub_sq (A : Matrix ι ι ℂ) (c : ℂ) (x : ι × ι → ℂ) :
    vn (liftL A *ᵥ x - c • x) ^ 2 =
      ∑ r, vn (A *ᵥ (fun a => x (r, a)) - c • (fun a => x (r, a))) ^ 2 := by
  rw [vn_prod_sq]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  congr 2
  funext a
  simp only [Pi.sub_apply, Pi.smul_apply, liftL_mulVec]

lemma liftL_mul (A : Matrix ι ι ℂ) (Y : Matrix (ι × ι) (ι × ι) ℂ) (p q : ι × ι) :
    (liftL A * Y) p q = ∑ b, A p.2 b * Y (p.1, b) q := by
  simp only [liftL, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

lemma mul_liftL_conj (A : Matrix ι ι ℂ) (Z : Matrix (ι × ι) (ι × ι) ℂ) (q p' : ι × ι) :
    (Z * (liftL A)ᴴ) q p' = ∑ b', Z q (p'.1, b') * star (A p'.2 b') := by
  have hst : ∀ (c : Prop) [Decidable c] (z : ℂ), star (if c then z else 0) = if c then star z else 0 := by
    intro c _ z; split_ifs <;> simp
  simp only [liftL, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, hst, mul_ite,
    mul_zero]
  rw [Finset.sum_eq_single p'.1]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

lemma idTensor_kraus (L : σ → Matrix ι ι ℂ) (X : Matrix (ι × ι) (ι × ι) ℂ) :
    idTensor (fun ρ : Matrix ι ι ℂ => (∑ s, L s * ρ * (L s)ᴴ) - ρ) X = Yop (fun s => liftL (L s)) X := by
  ext p p'
  have hL : idTensor (fun ρ : Matrix ι ι ℂ => (∑ s, L s * ρ * (L s)ᴴ) - ρ) X p p' =
      ((∑ s, L s * (Matrix.of fun a a' => X (p.1, a) (p'.1, a')) * (L s)ᴴ) -
        Matrix.of fun a a' => X (p.1, a) (p'.1, a')) p.2 p'.2 := rfl
  rw [hL, Matrix.sub_apply, Matrix.sum_apply, Matrix.of_apply]
  unfold Yop
  rw [Matrix.sub_apply, Matrix.sum_apply]
  congr 1
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [mul_liftL_conj]
  simp only [liftL_mul]
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]

theorem kraus_tn_bound [Nonempty σ] (L : σ → Matrix ι ι ℂ)
    (H1 : ∀ x : ι → ℂ, ∑ s, vn (L s *ᵥ x) ^ 2 ≤ vn x ^ 2) (hq : 2 ≤ Fintype.card ι)
    (X : Matrix (ι × ι) (ι × ι) ℂ) :
    traceNorm (idTensor (fun ρ : Matrix ι ι ℂ => (∑ s, L s * ρ * (L s)ᴴ) - ρ) X) ≤
      2 * ((Fintype.card ι : ℝ) * Real.sqrt (1 - ((Fintype.card ι : ℝ) ^ 2)⁻¹ *
        ∑ s, Complex.normSq (∑ r, L s r r))) * traceNorm X := by
  set q : ℝ := (Fintype.card ι : ℝ) with hqdef
  have hq2 : (2 : ℝ) ≤ q := by rw [hqdef]; exact_mod_cast hq
  have hq0 : 0 < q := by linarith
  set t : σ → ℂ := fun s => ∑ r, L s r r with htdef
  set F := (q ^ 2)⁻¹ * ∑ s, Complex.normSq (t s) with hFdef
  have hF0 : 0 ≤ F := by
    rw [hFdef]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))
  have h2 := fro_sum_le L H1
  have hF1 : F ≤ 1 := by
    have h1 : ∑ s, Complex.normSq (t s) ≤ q * ∑ s, fro (L s) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun s _ => trace_normSq_le (L s))
    have h3 : ∑ s, Complex.normSq (t s) ≤ q ^ 2 := by nlinarith
    rw [hFdef, inv_mul_le_iff₀ (by positivity)]
    linarith
  obtain ⟨c, hc1, hc2⟩ := choose_c t q hq0
  set T := 2 * q * (1 - Real.sqrt F) with hTdef
  have hsF1 : Real.sqrt F ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hF1
  have hsF0 : 0 ≤ Real.sqrt F := Real.sqrt_nonneg F
  have hT0 : 0 ≤ T := by rw [hTdef]; nlinarith
  have hfro : ∑ s, fro (L s - c s • (1 : Matrix ι ι ℂ)) ≤ T := by
    simp_rw [fro_sub_smul]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hc1]
    have e : ∑ s, (∑ a, L s a a * star (c s)).re = (∑ s, t s * star (c s)).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [htdef, Finset.sum_mul]
    rw [e, hc2]
    rw [hTdef]
    nlinarith
  have hA : ∀ x : ι × ι → ℂ, ∑ s, vn (liftL (L s) *ᵥ x) ^ 2 ≤ vn x ^ 2 := by
    intro x
    simp_rw [vn_liftL_sq]
    rw [Finset.sum_comm, vn_prod_sq]
    exact Finset.sum_le_sum (fun r _ => H1 _)
  have hG : ∀ x : ι × ι → ℂ, ∑ s, vn (liftL (L s) *ᵥ x - c s • x) ^ 2 ≤ T * vn x ^ 2 := by
    intro x
    simp_rw [vn_liftL_sub_sq]
    rw [Finset.sum_comm, vn_prod_sq, Finset.mul_sum]
    refine Finset.sum_le_sum (fun r _ => ?_)
    have hx : ∀ s, L s *ᵥ (fun a => x (r, a)) - c s • (fun a => x (r, a)) =
        (L s - c s • (1 : Matrix ι ι ℂ)) *ᵥ (fun a => x (r, a)) := by
      intro s; rw [sub_mulVec, smul_mulVec, one_mulVec]
    simp_rw [hx]
    calc ∑ s, vn ((L s - c s • (1 : Matrix ι ι ℂ)) *ᵥ fun a => x (r, a)) ^ 2
        ≤ ∑ s, fro (L s - c s • (1 : Matrix ι ι ℂ)) * vn (fun a => x (r, a)) ^ 2 :=
          Finset.sum_le_sum (fun s _ => vn_mulVec_sq_le _ _)
      _ = (∑ s, fro (L s - c s • (1 : Matrix ι ι ℂ))) * vn (fun a => x (r, a)) ^ 2 := by
          rw [Finset.sum_mul]
      _ ≤ T * vn (fun a => x (r, a)) ^ 2 := mul_le_mul_of_nonneg_right hfro (sq_nonneg _)
  rw [idTensor_kraus]
  have hB : 2 * Real.sqrt T ≤ 2 * (q * Real.sqrt (1 - F)) := by
    have hle : T ≤ (q * Real.sqrt (1 - F)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have hF : F = Real.sqrt F ^ 2 := (Real.sq_sqrt hF0).symm
      have hp : 0 ≤ q * (1 - Real.sqrt F) * (q * (1 + Real.sqrt F) - 2) :=
        mul_nonneg (mul_nonneg hq0.le (by linarith)) (by nlinarith)
      rw [hTdef]
      nlinarith
    have := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_sq (mul_nonneg hq0.le (Real.sqrt_nonneg _))] at this
    linarith
  calc traceNorm (Yop (fun s => liftL (L s)) X) ≤ 2 * Real.sqrt T * traceNorm X :=
        tn_Yop_le _ _ (by positivity) (fun u w => rank_one_bound _ c T hT0 hc1 hA hG u w) X
    _ ≤ 2 * (q * Real.sqrt (1 - F)) * traceNorm X := mul_le_mul_of_nonneg_right hB (tn_nonneg X)

end Lift

section Code

variable {n mX mZ k : ℕ}

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

lemma one_add_one_zmod2 : (1 : ZMod 2) + 1 = 0 := by decide

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgn, one_add_one_zmod2]

lemma sgn_mul_self (a : ZMod 2) : sgn a * sgn a = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [sgn]

lemma sgn_zero : sgn 0 = 1 := by simp [sgn]

lemma star_sgn (a : ZMod 2) : star (sgn a) = sgn a := by
  rcases zmod2_cases a with rfl | rfl <;> simp [sgn]

/-- injectivity of `(α, y) ↦ α O_X + y H_X`. -/
lemma inj (C : CSSCode n mX mZ k) {α α' : F2Vec k} {y y' : F2Vec mX}
    (h : α ᵥ* C.OX + y ᵥ* C.HX = α' ᵥ* C.OX + y' ᵥ* C.HX) : α = α' ∧ y = y' := by
  have h1 : (α - α') ᵥ* C.OX + (y - y') ᵥ* C.HX = 0 := by
    rw [sub_vecMul, sub_vecMul]
    have : α ᵥ* C.OX - α' ᵥ* C.OX + (y ᵥ* C.HX - y' ᵥ* C.HX) =
      (α ᵥ* C.OX + y ᵥ* C.HX) - (α' ᵥ* C.OX + y' ᵥ* C.HX) := by abel
    rw [this, h, sub_self]
  have hHO : C.HX * C.OZᵀ = 0 := by
    have := congrArg Matrix.transpose C.OZ_HX
    simpa [Matrix.transpose_mul] using this
  have h2 := congrArg (fun v => v ᵥ* C.OZᵀ) h1
  simp only [add_vecMul, vecMul_vecMul, C.OX_OZ, hHO, vecMul_one, vecMul_zero, add_zero,
    zero_vecMul] at h2
  have hα : α = α' := sub_eq_zero.mp h2
  subst hα
  refine ⟨rfl, ?_⟩
  rw [sub_self, zero_vecMul, zero_add] at h1
  have hli := C.HX_indep
  rw [Fintype.linearIndependent_iff] at hli
  have h3 : ∑ i, (y - y') i • C.HX i = 0 := by
    rw [← h1]
    ext j
    simp [vecMul, dotProduct, Finset.sum_apply, mul_comm]
  have := hli _ h3
  exact sub_eq_zero.mp (funext this)

lemma ket_term (a b : ℂ) (x x' : F2Vec n) (d : F2Vec n → ℂ) :
    star (a • ket x) ⬝ᵥ (diagonal d *ᵥ (b • ket x')) =
      star a * b * d x' * (if x = x' then 1 else 0) := by
  simp only [ket, star_smul, Matrix.mulVec_smul, diagonal_mulVec_single, smul_dotProduct,
    dotProduct_smul, ← Pi.single_star, star_one, single_dotProduct, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp_all <;> ring

lemma c_sq (m : ℕ) :
    star (((Real.sqrt 2 ^ m : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 ^ m : ℝ) : ℂ)⁻¹ = ((2 : ℂ) ^ m)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    ← mul_pow, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

lemma sandwich (C : CSSCode n mX mZ k) (s s' : F2Vec mX) (α β : F2Vec k) (d : F2Vec n → ℂ) :
    star (ketSZ C s α) ⬝ᵥ (diagonal d *ᵥ ketSZ C s' β) =
      if α = β then ((2 : ℂ) ^ mX)⁻¹ *
        ∑ y, sgn (s ⬝ᵥ y) * sgn (s' ⬝ᵥ y) * d (α ᵥ* C.OX + y ᵥ* C.HX) else 0 := by
  unfold ketSZ
  rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, star_sum,
    Matrix.mulVec_sum, sum_dotProduct]
  simp_rw [dotProduct_sum, ket_term, star_sgn]
  have key : ∀ y y' : F2Vec mX,
      (if α ᵥ* C.OX + y ᵥ* C.HX = β ᵥ* C.OX + y' ᵥ* C.HX then (1 : ℂ) else 0) =
        if α = β ∧ y = y' then 1 else 0 := by
    intro y y'
    by_cases h : α ᵥ* C.OX + y ᵥ* C.HX = β ᵥ* C.OX + y' ᵥ* C.HX
    · rw [if_pos h, if_pos (inj C h)]
    · rw [if_neg h, if_neg]
      rintro ⟨rfl, rfl⟩
      exact h rfl
  simp_rw [key]
  split_ifs with hαβ
  · subst hαβ
    simp only [true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, smul_eq_mul]
    rw [← mul_assoc, c_sq]
  · simp [hαβ]

lemma card_F2Vec (m : ℕ) : (Fintype.card (F2Vec m) : ℂ) = (2 : ℂ) ^ m := by
  simp [F2Vec, ZMod.card]

lemma sum_one_F2Vec (m : ℕ) : ∑ _y : F2Vec m, (1 : ℂ) = (2 : ℂ) ^ m := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_F2Vec]

lemma two_pow_ne (m : ℕ) : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero

lemma orth (C : CSSCode n mX mZ k) (s : F2Vec mX) (α β : F2Vec k) :
    star (ketSZ C s α) ⬝ᵥ ketSZ C s β = if α = β then 1 else 0 := by
  have h := sandwich C s s α β (fun _ => 1)
  rw [diagonal_one, one_mulVec] at h
  rw [h]
  split_ifs
  · simp only [mul_one, sgn_mul_self, sum_one_F2Vec]
    exact inv_mul_cancel₀ (two_pow_ne mX)
  · rfl


lemma chan_apply {ι σ : Type*} [Fintype ι] [Fintype σ] (L : σ → Matrix ι ι ℂ)
    (B : Matrix ι ι ℂ) (r r' : ι) :
    (∑ s, L s * B * (L s)ᴴ) r r' = ∑ s, ∑ a, ∑ a', L s r a * B a a' * star (L s r' a') := by
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]

lemma idTensor_kraus_apply {ι σ : Type*} [Fintype ι] [Fintype σ] (L : σ → Matrix ι ι ℂ)
    (X : Matrix (ι × ι) (ι × ι) ℂ) (p p' : ι × ι) :
    idTensor (fun ρ => ∑ s, L s * ρ * (L s)ᴴ) X p p' =
      ∑ s, ∑ a, ∑ a', L s p.2 a * X (p.1, a) (p'.1, a') * star (L s p'.2 a') := by
  unfold idTensor
  exact chan_apply L (fun a a' => X (p.1, a) (p'.1, a')) p.2 p'.2

lemma entFidelity_kraus {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (L : σ → Matrix ι ι ℂ) :
    entFidelity (fun ρ => ∑ s, L s * ρ * (L s)ᴴ) =
      ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ s, Complex.normSq (∑ r, L s r r) := by
  unfold entFidelity
  simp only [mulVec, dotProduct, idTensor_kraus_apply]
  unfold maxEntVec
  set c : ℂ := ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ with hc_def
  have hcs : star c = c := by
    rw [hc_def, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  simp only [vecMulVec, Fintype.sum_prod_type, Pi.star_apply,
    of_apply, apply_ite star,
    star_zero, hcs, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_const_zero]
  have hcc : star c * c = ((Fintype.card ι : ℝ) : ℂ)⁻¹ := by
    rw [hcs, hc_def, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have : (∑ x, c * ∑ x_1, (∑ x_2, L x_2 x x * (c * c) * star (L x_2 x_1 x_1)) * c) =
      ((((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ s, Complex.normSq (∑ r, L s r r) : ℝ) : ℂ) := by
    have h2' : c * c = ((Fintype.card ι : ℂ))⁻¹ := by
      calc c * c = star c * c := by rw [hcs]
        _ = _ := hcc
        _ = _ := by rw [Complex.ofReal_natCast]
    push_cast
    simp_rw [← Complex.mul_conj, ← Complex.star_def, star_sum, Finset.sum_mul, Finset.mul_sum]
    calc (∑ x, ∑ x_1, ∑ i, c * (L i x x * (c * c) * star (L i x_1 x_1) * c))
        = ∑ x, ∑ i, ∑ x_1, c * (L i x x * (c * c) * star (L i x_1 x_1) * c) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ i, ∑ x, ∑ x_1, c * (L i x x * (c * c) * star (L i x_1 x_1) * c) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ =>
            Finset.sum_congr rfl fun r' _ => ?_
          rw [show c * (L s r r * (c * c) * star (L s r' r') * c) =
            (c * c) * (c * c) * (L s r r * star (L s r' r')) by ring, h2']
          ring
  rw [this, Complex.ofReal_re]


end Code

section Code2

variable {n mX mZ k : ℕ}

lemma vn_sq_dot {κ : Type} [Fintype κ] [DecidableEq κ] (u : κ → ℂ) : vn u ^ 2 = (star u ⬝ᵥ u).re := by
  rw [vn_sq, ← sum_sq_norm, Complex.ofReal_re]

lemma dot_norm_le {κ : Type} [Fintype κ] [DecidableEq κ] (y w : κ → ℂ) : ‖star y ⬝ᵥ w‖ ≤ vn y * vn w := by
  simp only [dotProduct, Pi.star_apply]
  refine (norm_sum_le _ _).trans ?_
  have : ∑ i, ‖star (y i) * w i‖ = ∑ i, ‖y i‖ * ‖w i‖ := by simp
  rw [this]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

lemma vn_mulVec_sq_eq {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (M : Matrix κ' κ ℂ) (w : κ → ℂ) :
    vn (M *ᵥ w) ^ 2 = (star w ⬝ᵥ ((Mᴴ * M) *ᵥ w)).re := by
  rw [vn_sq_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

lemma enc_isom (C : CSSCode n mX mZ k) : (encoder C)ᴴ * encoder C = 1 := by
  ext α β
  have h := orth C 0 α β
  simp only [dotProduct, Pi.star_apply] at h
  simp only [Matrix.mul_apply, conjTranspose_apply, encoder, of_apply, Matrix.one_apply]
  exact h

lemma projQ_eq (C : CSSCode n mX mZ k) : projQ C = encoder C * (encoder C)ᴴ := by
  ext b b'
  simp only [projQ, projS, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, Matrix.mul_apply,
    conjTranspose_apply, encoder, of_apply]

lemma vn_enc (C : CSSCode n mX mZ k) (z : F2Vec k → ℂ) : vn (encoder C *ᵥ z) = vn z := by
  have h : vn (encoder C *ᵥ z) ^ 2 = vn z ^ 2 := by
    rw [vn_mulVec_sq_eq, enc_isom, one_mulVec, vn_sq_dot]
  have h1 := vn_nonneg (encoder C *ᵥ z)
  have h2 := vn_nonneg z
  nlinarith

lemma vn_encH_le (C : CSSCode n mX mZ k) (y : F2Vec n → ℂ) :
    vn ((encoder C)ᴴ *ᵥ y) ≤ vn y := by
  set z := (encoder C)ᴴ *ᵥ y with hz
  have hsq : vn z ^ 2 = (star y ⬝ᵥ (encoder C *ᵥ z)).re := by
    rw [vn_sq_dot]
    congr 1
    rw [hz, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
  have hle : vn z ^ 2 ≤ vn y * vn z := by
    rw [hsq]
    refine (Complex.re_le_norm _).trans ?_
    refine (dot_norm_le _ _).trans (le_of_eq ?_)
    rw [vn_enc]
  have h1 := vn_nonneg z
  have h2 := vn_nonneg y
  nlinarith

lemma sum_re_dot {κ σ' : Type} [Fintype κ] [Fintype σ'] (A : σ' → Matrix κ κ ℂ) (w : κ → ℂ) :
    ∑ s, (star w ⬝ᵥ (A s *ᵥ w)).re = (star w ⬝ᵥ ((∑ s, A s) *ᵥ w)).re := by
  rw [sum_mulVec, dotProduct_sum, Complex.re_sum]

lemma kraus_H1 (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4)
    (f : F2Vec mX → F2Vec k) (e : F2Vec mX → F2Vec n) (he : IsRecoveryFor C f e)
    (x : F2Vec k → ℂ) :
    ∑ s, vn (logicalKraus C θ e s *ᵥ x) ^ 2 ≤ vn x ^ 2 := by
  have h72 := (eq_72_75 C θ hθ f e he).1
  set w := encoder C *ᵥ x with hw
  have hK : ∑ s, vn (krausOp C θ e s *ᵥ w) ^ 2 ≤ vn w ^ 2 := by
    simp_rw [vn_mulVec_sq_eq]
    rw [sum_re_dot, h72, projQ_eq]
    have := vn_mulVec_sq_eq (encoder C)ᴴ w
    rw [conjTranspose_conjTranspose] at this
    rw [← this]
    have h1 := vn_encH_le C w
    have h2 := vn_nonneg ((encoder C)ᴴ *ᵥ w)
    nlinarith
  have hstep : ∀ s, vn (logicalKraus C θ e s *ᵥ x) ^ 2 ≤ vn (krausOp C θ e s *ᵥ w) ^ 2 := by
    intro s
    have e1 : logicalKraus C θ e s *ᵥ x = (encoder C)ᴴ *ᵥ (krausOp C θ e s *ᵥ w) := by
      unfold logicalKraus
      rw [hw, mulVec_mulVec, mulVec_mulVec]
    rw [e1]
    have h1 := vn_encH_le C (krausOp C θ e s *ᵥ w)
    have h2 := vn_nonneg ((encoder C)ᴴ *ᵥ (krausOp C θ e s *ᵥ w))
    nlinarith
  calc ∑ s, vn (logicalKraus C θ e s *ᵥ x) ^ 2 ≤ ∑ s, vn (krausOp C θ e s *ᵥ w) ^ 2 :=
        Finset.sum_le_sum (fun s _ => hstep s)
    _ ≤ vn w ^ 2 := hK
    _ = vn x ^ 2 := by rw [hw, vn_enc]

end Code2

end E70

open E70 in
theorem solution (n mX mZ k : ℕ → ℕ) (C : ∀ i, CSSCode (n i) (mX i) (mZ i) (k i))
    (r c : ℕ) (hr : 2 ≤ r) (hc : 1 ≤ c) (hC : ∀ i, (C i).IsQLDPC r c)
    (hn : Tendsto n atTop atTop) (k0 : ℕ) (hk : ∀ i, 1 ≤ k i ∧ k i ≤ k0)
    (θ : ∀ i, Fin (n i) → ℝ) (hθ : ∀ i j, |θ i j| < Real.pi / 4)
    (δs : ℝ) (hδs : 0 < δs) (htan : ∀ i j, |Real.tan (2 * θ i j)| ≤ δs) (hδth : δs < deltaTh r c)
    (uhat : ∀ i, F2Vec (mX i) → F2Vec (k i)) (e : ∀ i, F2Vec (mX i) → F2Vec (n i))
    (hML : ∀ i, IsMLDecoder (C i) (θ i) (uhat i)) (he : ∀ i, IsRecoveryFor (C i) (uhat i) (e i)) :
    (∀ i, 1 / 2 * diamondNorm (fun ρ => logicalChannel (C i) (θ i) (e i) ρ - ρ) ≤
      (2 : ℝ) ^ k0 * Real.sqrt (((2 : ℝ) ^ k0 - 1) ^ 2 * (n i : ℝ)) *
        Real.exp (-(1 / 2 * Real.log (deltaTh r c / δs)) * ((C i).distance : ℝ) / 2)) ∧
    (Tendsto (fun i => ((C i).distance : ℝ) / Real.log (n i : ℝ)) atTop atTop →
      Tendsto (fun i => (2 : ℝ) ^ k0 * Real.sqrt (((2 : ℝ) ^ k0 - 1) ^ 2 * (n i : ℝ)) *
        Real.exp (-(1 / 2 * Real.log (deltaTh r c / δs)) * ((C i).distance : ℝ) / 2)) atTop (𝓝 0)) := by
  have hT1 := CoherentZThreshold.theorem_1 n mX mZ k C r c hr hc hC hn k0 hk θ hθ δs hδs htan hδth
    uhat e hML he
  set b := 1 / 2 * Real.log (deltaTh r c / δs) with hbdef
  have hb : 0 < b := by
    have h1 : 1 < deltaTh r c / δs := by rw [one_lt_div hδs]; exact hδth
    have := Real.log_pos h1
    rw [hbdef]; positivity
  constructor
  · intro i
    have hcard : Fintype.card (F2Vec (k i)) = 2 ^ (k i) := by simp [F2Vec, ZMod.card]
    have hq2 : 2 ≤ Fintype.card (F2Vec (k i)) := by
      rw [hcard]
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k i) := Nat.pow_le_pow_right (by norm_num) (hk i).1
    have hFeq : entFidelity (logicalChannel (C i) (θ i) (e i)) =
        ((Fintype.card (F2Vec (k i)) : ℝ) ^ 2)⁻¹ *
          ∑ s, Complex.normSq (∑ r, logicalKraus (C i) (θ i) (e i) s r r) :=
      entFidelity_kraus (logicalKraus (C i) (θ i) (e i))
    have hH1 := kraus_H1 (C i) (θ i) (hθ i) (uhat i) (e i) (he i)
    set q : ℝ := (Fintype.card (F2Vec (k i)) : ℝ) with hqdef
    set F := entFidelity (logicalChannel (C i) (θ i) (e i)) with hFdef
    have hX : ∀ X : Matrix (F2Vec (k i) × F2Vec (k i)) (F2Vec (k i) × F2Vec (k i)) ℂ,
        WildeQIT.traceNorm (idTensor (fun ρ => logicalChannel (C i) (θ i) (e i) ρ - ρ) X) ≤
          2 * (q * Real.sqrt (1 - F)) * WildeQIT.traceNorm X := by
      intro X
      have h := kraus_tn_bound (logicalKraus (C i) (θ i) (e i)) hH1 hq2 X
      rw [hFeq]
      exact h
    have hdiam : diamondNorm (fun ρ => logicalChannel (C i) (θ i) (e i) ρ - ρ) ≤
        2 * (q * Real.sqrt (1 - F)) := by
      unfold diamondNorm
      apply Real.sSup_le
      · rintro t ⟨X, hX1, rfl⟩
        have h := hX X
        rw [hX1, mul_one] at h
        exact h
      · positivity
    have h1F : 1 - F ≤ ((2 : ℝ) ^ k0 - 1) ^ 2 * (n i : ℝ) * Real.exp (-b * ((C i).distance : ℝ)) :=
      ((hT1.1 i).1).trans ((hT1.1 i).2)
    have hqk : q ≤ 2 ^ k0 := by
      rw [hqdef, hcard]
      push_cast
      exact pow_le_pow_right₀ (by norm_num) (hk i).2
    have hexp : Real.sqrt (Real.exp (-b * ((C i).distance : ℝ))) =
        Real.exp (-b * ((C i).distance : ℝ) / 2) := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos _), ← Real.exp_add]
      congr 1
      ring
    have hs : Real.sqrt (1 - F) ≤ Real.sqrt (((2 : ℝ) ^ k0 - 1) ^ 2 * (n i : ℝ)) *
        Real.exp (-b * ((C i).distance : ℝ) / 2) := by
      calc Real.sqrt (1 - F) ≤ Real.sqrt (((2 : ℝ) ^ k0 - 1) ^ 2 * (n i : ℝ) *
            Real.exp (-b * ((C i).distance : ℝ))) := Real.sqrt_le_sqrt h1F
        _ = Real.sqrt (((2 : ℝ) ^ k0 - 1) ^ 2 * (n i : ℝ)) *
            Real.sqrt (Real.exp (-b * ((C i).distance : ℝ))) := Real.sqrt_mul (by positivity) _
        _ = _ := by rw [hexp]
    calc 1 / 2 * diamondNorm (fun ρ => logicalChannel (C i) (θ i) (e i) ρ - ρ)
        ≤ 1 / 2 * (2 * (q * Real.sqrt (1 - F))) := by gcongr
      _ = q * Real.sqrt (1 - F) := by ring
      _ ≤ (2 : ℝ) ^ k0 * (Real.sqrt (((2 : ℝ) ^ k0 - 1) ^ 2 * (n i : ℝ)) *
            Real.exp (-b * ((C i).distance : ℝ) / 2)) :=
          mul_le_mul hqk hs (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  · intro hlim
    set C' : ℝ := ((2 : ℝ) ^ k0 - 1) ^ 2 with hC'
    have hC'0 : 0 ≤ C' := sq_nonneg _
    have hn' : Tendsto (fun i => (n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
    have hlog : Tendsto (fun i => Real.log (n i : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hn'
    have hg1 : Tendsto (fun i => b * (((C i).distance : ℝ) / Real.log (n i : ℝ)) + (-1)) atTop
        atTop := tendsto_atTop_add_const_right _ (-1) (hlim.const_mul_atTop hb)
    have hg : Tendsto (fun i => Real.log (n i : ℝ) *
        (b * (((C i).distance : ℝ) / Real.log (n i : ℝ)) + (-1))) atTop atTop :=
      hlog.atTop_mul_atTop₀ hg1
    have hexp : Tendsto (fun i => Real.exp (-(1 / 2 * (Real.log (n i : ℝ) *
        (b * (((C i).distance : ℝ) / Real.log (n i : ℝ)) + (-1)))))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (hg.const_mul_atTop (by norm_num))
    have hfin : Tendsto (fun i => (2 : ℝ) ^ k0 * Real.sqrt C' * Real.exp (-(1 / 2 *
        (Real.log (n i : ℝ) * (b * (((C i).distance : ℝ) / Real.log (n i : ℝ)) + (-1)))))) atTop
        (𝓝 0) := by
      have h := hexp.const_mul ((2 : ℝ) ^ k0 * Real.sqrt C')
      simpa using h
    refine Tendsto.congr' ?_ hfin
    have hev : ∀ᶠ i in atTop, (2 : ℝ) ≤ (n i : ℝ) := hn'.eventually (eventually_ge_atTop 2)
    filter_upwards [hev] with i hi
    have hnpos : (0 : ℝ) < n i := by linarith
    have hlogpos : 0 < Real.log (n i : ℝ) := Real.log_pos (by linarith)
    have hsq : Real.sqrt (n i : ℝ) = Real.exp (Real.log (n i : ℝ) / 2) := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos _), ← Real.exp_add, add_halves,
        Real.exp_log hnpos]
    have hmul : Real.log (n i : ℝ) * (b * (((C i).distance : ℝ) / Real.log (n i : ℝ)) + (-1)) =
        b * ((C i).distance : ℝ) - Real.log (n i : ℝ) := by
      field_simp
      ring
    rw [hmul, Real.sqrt_mul hC'0, hsq,
      show -(1 / 2 * (b * ((C i).distance : ℝ) - Real.log (n i : ℝ))) =
        -b * ((C i).distance : ℝ) / 2 + Real.log (n i : ℝ) / 2 by ring, Real.exp_add]
    ring
