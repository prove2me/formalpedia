-- Prove2me | solution 1 for CollectivityEntanglement.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:53:53.542244+00:00
-- url     : https://prove2.me/submissions/60895c86-5e35-4d77-9c47-b7dc8ae6360c

import Mathlib
import Definitions.hex_c5.hex_93.Def_CollectivityEntanglement_Deviation
import Theorems.hex_34.hex_23.Thm_CollectivityEntanglement_claim_3
import Theorems.hex_1a.hex_51.Thm_CollectivityEntanglement_lemma_1
import Theorems.hex_99.hex_8f.Thm_CollectivityEntanglement_lemma_2

set_option autoImplicit false

open scoped BigOperators Matrix

open CollectivityEntanglement
open Classical

namespace A4CL6

noncomputable def nsq {ι : Type*} [Fintype ι] (x : ι → ℂ) : ℝ := ∑ i, Complex.normSq (x i)

lemma nsq_nonneg {ι : Type*} [Fintype ι] (x : ι → ℂ) : 0 ≤ nsq x :=
  Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)

lemma nsq_smul {ι : Type*} [Fintype ι] (c : ℂ) (x : ι → ℂ) :
    nsq (c • x) = Complex.normSq c * nsq x := by
  unfold nsq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]


noncomputable def cip {ι : Type*} [Fintype ι] (x y : ι → ℂ) : ℂ := ∑ i, star (x i) * y i

lemma cip_self {ι : Type*} [Fintype ι] (x : ι → ℂ) : cip x x = (nsq x : ℂ) := by
  unfold cip nsq
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

lemma cip_mulVec {ι : Type*} [Fintype ι] (x : ι → ℂ) (M : Matrix ι ι ℂ) (y : ι → ℂ) :
    cip x (M *ᵥ y) = cip (Mᴴ *ᵥ x) y := by
  unfold cip
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul,
    star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

lemma cip_smul_left {ι : Type*} [Fintype ι] (c : ℂ) (x y : ι → ℂ) :
    cip (c • x) y = star c * cip x y := by
  unfold cip
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']
  ring

lemma cip_smul_right {ι : Type*} [Fintype ι] (c : ℂ) (x y : ι → ℂ) :
    cip x (c • y) = c * cip x y := by
  unfold cip
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma cip_sub_right {ι : Type*} [Fintype ι] (x y z : ι → ℂ) :
    cip x (y - z) = cip x y - cip x z := by
  unfold cip
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.sub_apply]
  ring

lemma cip_swap {ι : Type*} [Fintype ι] (x y : ι → ℂ) : cip y x = star (cip x y) := by
  unfold cip
  rw [star_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [star_mul', star_star, mul_comm]

lemma norm_cip_le {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    ‖cip x y‖ ≤ Real.sqrt (nsq x) * Real.sqrt (nsq y) := by
  unfold cip
  have h1 : ‖∑ i, star (x i) * y i‖ ≤ ∑ i, ‖x i‖ * ‖y i‖ := by
    refine le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl (fun i _ => ?_)))
    rw [norm_mul, norm_star]
  have h2 : ∑ i, ‖x i‖ * ‖y i‖ ≤ Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ i, ‖y i‖ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have e1 : nsq x = ∑ i, ‖x i‖ ^ 2 := by
    unfold nsq; exact Finset.sum_congr rfl (fun i _ => Complex.normSq_eq_norm_sq _)
  have e2 : nsq y = ∑ i, ‖y i‖ ^ 2 := by
    unfold nsq; exact Finset.sum_congr rfl (fun i _ => Complex.normSq_eq_norm_sq _)
  rw [e1, e2]
  exact le_trans h1 h2


section Spec

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unitary of eigenvectors. -/
noncomputable def Umat {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : Matrix ι ι ℂ :=
  (hA.eigenvectorUnitary : Matrix ι ι ℂ)

lemma U_mul_star {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : Umat hA * (Umat hA)ᴴ = 1 := by
  have := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  rw [Unitary.coe_star, Matrix.star_eq_conjTranspose] at this
  exact this

lemma star_mul_U {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : (Umat hA)ᴴ * Umat hA = 1 := by
  have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [Matrix.star_eq_conjTranspose] at this
  exact this

lemma spec_A {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A = Umat hA * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * (Umat hA)ᴴ := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rfl

lemma quad_diag (U : Matrix ι ι ℂ) (d : ι → ℂ) (x : ι → ℂ) :
    cip x ((U * Matrix.diagonal d * Uᴴ) *ᵥ x) =
      ∑ i, d i * (Complex.normSq ((Uᴴ *ᵥ x) i) : ℂ) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cip_mulVec]
  unfold cip
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mulVec_diagonal, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

lemma nsq_unitary (U : Matrix ι ι ℂ) (hU : U * Uᴴ = 1) (x : ι → ℂ) : nsq (Uᴴ *ᵥ x) = nsq x := by
  have h : cip (Uᴴ *ᵥ x) (Uᴴ *ᵥ x) = cip x x := by
    rw [← cip_mulVec x U (Uᴴ *ᵥ x), Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  rw [cip_self, cip_self] at h
  exact_mod_cast h

lemma diag_herm (U : Matrix ι ι ℂ) (d : ι → ℝ) :
    (U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ)ᴴ =
      U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ := by
  have hD : (Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)))ᴴ =
      Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD]
  simp only [Matrix.mul_assoc]

lemma diag_mul_diag (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (d e : ι → ℂ) :
    (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal e * Uᴴ) =
      U * Matrix.diagonal (fun i => d i * e i) * Uᴴ := by
  have : (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal e * Uᴴ) =
      U * Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal e * Uᴴ := by
    simp only [Matrix.mul_assoc]
  rw [this, hU, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]

lemma quad_diag_re (U : Matrix ι ι ℂ) (d : ι → ℝ) (x : ι → ℂ) :
    (cip x ((U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ) *ᵥ x)).re =
      ∑ i, d i * Complex.normSq ((Uᴴ *ᵥ x) i) := by
  rw [quad_diag, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

end Spec


variable {κ τ : Type*} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]

lemma cip_eq_inner (x y : κ → ℂ) : cip x y = CollectivityEntanglement.inner x y := rfl

lemma vnorm_sq_nsq (x : κ → ℂ) : vnorm x ^ 2 = nsq x := by
  unfold vnorm nsq
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _))]

lemma specAsc_eq {M : Matrix τ τ ℂ} (hM : M.IsHermitian) :
    specAsc M = (List.ofFn hM.eigenvalues₀).reverse := by
  unfold specAsc
  rw [← hM.sort_roots_charpoly_eq_eigenvalues₀]
  have hre : M.charpoly.roots.map Complex.re = M.charpoly.roots.map RCLike.re := by
    congr 1
  rw [hre]
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact Multiset.pairwise_sort _ _
  · rw [List.pairwise_reverse]
    exact Multiset.pairwise_sort _ _
  · rw [← Multiset.coe_eq_coe, Multiset.coe_reverse, Multiset.sort_eq, Multiset.sort_eq]

lemma E0_eq {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (hN : 1 ≤ Fintype.card τ) :
    E0 M = hM.eigenvalues₀ ⟨Fintype.card τ - 1, by omega⟩ := by
  unfold E0
  rw [specAsc_eq hM, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_reverse,
    List.getElem_ofFn]
  congr 1
  ext
  simp

lemma E1_eq {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (hN : 2 ≤ Fintype.card τ) :
    E1 M = hM.eigenvalues₀ ⟨Fintype.card τ - 2, by omega⟩ := by
  unfold E1
  rw [specAsc_eq hM, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_reverse,
    List.getElem_ofFn]
  congr 1
  ext
  simp
  omega

/-- Eigenvectors: the columns of the eigenvector unitary. -/
noncomputable def uvec {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (i : τ) : τ → ℂ :=
  Umat hM *ᵥ Pi.single i 1

lemma Ustar_uvec {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (i : τ) :
    (Umat hM)ᴴ *ᵥ uvec hM i = Pi.single i 1 := by
  unfold uvec
  rw [Matrix.mulVec_mulVec, star_mul_U, Matrix.one_mulVec]

lemma M_uvec {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (i : τ) :
    M *ᵥ uvec hM i = ((hM.eigenvalues i : ℝ) : ℂ) • uvec hM i := by
  unfold uvec Umat
  rw [Matrix.IsHermitian.eigenvectorUnitary_mulVec, hM.mulVec_eigenvectorBasis]
  funext j
  simp [Complex.real_smul]

lemma rayleigh {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (x : τ → ℂ) :
    (cip x (M *ᵥ x)).re = ∑ i, hM.eigenvalues i * Complex.normSq (((Umat hM)ᴴ *ᵥ x) i) := by
  have hs := spec_A hM
  conv_lhs => rw [hs]
  exact quad_diag_re _ _ _

lemma nsq_U {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (x : τ → ℂ) :
    nsq x = ∑ i, Complex.normSq (((Umat hM)ᴴ *ᵥ x) i) := by
  rw [← nsq_unitary (Umat hM) (U_mul_star hM) x]
  rfl

lemma Ustar_apply {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (x : τ → ℂ) (i : τ) :
    ((Umat hM)ᴴ *ᵥ x) i = cip (uvec hM i) x := by
  unfold uvec cip
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.single_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp

lemma cip_mulVec' {ι ι' : Type*} [Fintype ι] [Fintype ι'] (x : ι → ℂ) (M : Matrix ι ι' ℂ)
    (y : ι' → ℂ) : cip x (M *ᵥ y) = cip (Mᴴ *ᵥ x) y := by
  unfold cip
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Finset.mul_sum, star_sum,
    star_mul, star_star, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

lemma idx_facts {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (hN : 2 ≤ Fintype.card τ) :
    ∃ i0 i1 : τ, i0 ≠ i1 ∧ hM.eigenvalues i0 = E0 M ∧ hM.eigenvalues i1 = E1 M ∧
      (∀ i, E0 M ≤ hM.eigenvalues i) ∧ (∀ i, i ≠ i0 → E1 M ≤ hM.eigenvalues i) := by
  set N := Fintype.card τ with hNdef
  set e := Fintype.equivOfCardEq (Fintype.card_fin N) with he
  have hev : ∀ i, hM.eigenvalues i = hM.eigenvalues₀ (e.symm i) := fun i => rfl
  refine ⟨e ⟨N - 1, by omega⟩, e ⟨N - 2, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := e.injective h
    simp only [Fin.mk.injEq] at this
    omega
  · rw [hev, Equiv.symm_apply_apply, E0_eq hM (by omega)]
  · rw [hev, Equiv.symm_apply_apply, E1_eq hM hN]
  · intro i
    rw [E0_eq hM (by omega), hev]
    apply hM.eigenvalues₀_antitone
    show (e.symm i).val ≤ N - 1
    have := (e.symm i).isLt
    omega
  · intro i hi
    rw [E1_eq hM hN, hev]
    apply hM.eigenvalues₀_antitone
    show (e.symm i).val ≤ N - 2
    have h1 : e.symm i ≠ ⟨N - 1, by omega⟩ := by
      intro h; apply hi; rw [← h, Equiv.apply_symm_apply]
    have h2 := (e.symm i).isLt
    have h3 : (e.symm i).val ≠ N - 1 := fun h => h1 (Fin.ext h)
    omega

lemma cip_sub_left (x y z : κ → ℂ) : cip (x - y) z = cip x z - cip y z := by
  unfold cip
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.sub_apply, star_sub]
  ring

lemma cip_add_left' (x y z : κ → ℂ) : cip (x + y) z = cip x z + cip y z := by
  unfold cip
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.add_apply, star_add]
  ring

lemma cip_add_right' (x y z : κ → ℂ) : cip x (y + z) = cip x y + cip x z := by
  unfold cip
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.add_apply]
  ring

lemma nsq_eq_re (x : κ → ℂ) : nsq x = (cip x x).re := by
  rw [cip_self]; simp

end A4CL6


namespace A4CL7

open A4CL6

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma cip_proj (R : Matrix κ κ ℂ) (hR : IsOrthProj R) (v : κ → ℂ) :
    cip v (R *ᵥ v) = (nsq (R *ᵥ v) : ℂ) := by
  rw [← cip_self]
  have h1 : R *ᵥ v = R *ᵥ (R *ᵥ v) := by rw [Matrix.mulVec_mulVec, hR.2]
  conv_lhs => rw [h1]
  rw [cip_mulVec, hR.1.eq]

lemma proj_orth (N : ℕ) (R : ℕ → Matrix κ κ ℂ) (hRproj : ∀ x, x ≤ N → IsOrthProj (R x))
    (hRsum : ∑ x ∈ Finset.range (N + 1), R x = 1) (x y : ℕ) (hx : x ≤ N) (hy : y ≤ N)
    (hxy : x ≠ y) : R y * R x = 0 := by
  have hv : ∀ v : κ → ℂ, R y *ᵥ (R x *ᵥ v) = 0 := by
    intro v
    set w := R x *ᵥ v with hw
    have hRxw : R x *ᵥ w = w := by rw [hw, Matrix.mulVec_mulVec, (hRproj x hx).2]
    have hsum : nsq w = ∑ z ∈ Finset.range (N + 1), nsq (R z *ᵥ w) := by
      have h1 : cip w w = ∑ z ∈ Finset.range (N + 1), cip w (R z *ᵥ w) := by
        have hid : (∑ z ∈ Finset.range (N + 1), R z) *ᵥ w = w := by rw [hRsum, Matrix.one_mulVec]
        calc cip w w = cip w ((∑ z ∈ Finset.range (N + 1), R z) *ᵥ w) := by rw [hid]
          _ = _ := by
            rw [Matrix.sum_mulVec]
            unfold cip
            simp only [Finset.sum_apply, Finset.mul_sum]
            rw [Finset.sum_comm]
      have h2 := congrArg Complex.re h1
      rw [← nsq_eq_re, Complex.re_sum] at h2
      rw [h2]
      refine Finset.sum_congr rfl (fun z hz => ?_)
      rw [cip_proj _ (hRproj z (by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hz))]
      simp
    have hsplit := Finset.add_sum_erase (Finset.range (N + 1)) (fun z => nsq (R z *ᵥ w))
      (Finset.mem_range.mpr (by omega : x < N + 1))
    simp only [hRxw] at hsplit
    have hzero : ∑ z ∈ (Finset.range (N + 1)).erase x, nsq (R z *ᵥ w) = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => nsq_nonneg (R z *ᵥ w))).mp hzero y
      (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_range.mpr (by omega)⟩)
    funext i
    have hi : Complex.normSq ((R y *ᵥ w) i) = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg ((R y *ᵥ w) j))).mp
        hall i (Finset.mem_univ _)
      exact this
    exact Complex.normSq_eq_zero.mp hi
  ext i j
  have := congrFun (hv (Pi.single j 1)) i
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at this
  simpa using this

lemma vnorm_eq_sqrt (v : κ → ℂ) : vnorm v = Real.sqrt (nsq v) := rfl

lemma vnorm_eq_euclid' (v : κ → ℂ) : vnorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ κ)‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold vnorm
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Complex.normSq_eq_norm_sq]

lemma vnorm_mulVec_le' (M : Matrix κ κ ℂ) (v : κ → ℂ) :
    vnorm (M *ᵥ v) ≤ CollectivityEntanglement.opNorm M * vnorm v := by
  rw [vnorm_eq_euclid', vnorm_eq_euclid']
  unfold CollectivityEntanglement.opNorm
  have h := (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) M).le_opNorm (WithLp.toLp 2 v)
  rwa [Matrix.toEuclideanCLM_toLp] at h

lemma vnorm_add_le' (u v : κ → ℂ) : vnorm (u + v) ≤ vnorm u + vnorm v := by
  rw [vnorm_eq_euclid', vnorm_eq_euclid', vnorm_eq_euclid']
  exact norm_add_le _ _

lemma norm_cip_le' (x y : κ → ℂ) : ‖cip x y‖ ≤ vnorm x * vnorm y := by
  have h := norm_cip_le x y
  simpa [vnorm_eq_sqrt] using h

section Shells

variable (N : ℕ) (R : ℕ → Matrix κ κ ℂ)

/-- Sum of the shell projections over a finite set of indices. -/
noncomputable def Qs (S : Finset ℕ) : Matrix κ κ ℂ := ∑ y ∈ S, R y

variable {N R}

lemma Qs_herm (hR : ∀ x, IsOrthProj (R x)) (S : Finset ℕ) : (Qs R S)ᴴ = Qs R S := by
  unfold Qs
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl (fun x _ => (hR x).1.eq)

lemma Qs_mul_R (hR : ∀ x, IsOrthProj (R x)) (horth : ∀ x y, x ≠ y → R y * R x = 0)
    (S : Finset ℕ) (x : ℕ) : Qs R S * R x = if x ∈ S then R x else 0 := by
  unfold Qs
  rw [Finset.sum_mul]
  split_ifs with hx
  · rw [Finset.sum_eq_single x]
    · exact (hR x).2
    · intro y _ hy; exact horth x y (Ne.symm hy)
    · intro h; exact absurd hx h
  · apply Finset.sum_eq_zero
    intro y hy
    exact horth x y (fun h => hx (h ▸ hy))

lemma Qs_idem (hR : ∀ x, IsOrthProj (R x)) (horth : ∀ x y, x ≠ y → R y * R x = 0)
    (S : Finset ℕ) : Qs R S * Qs R S = Qs R S := by
  conv_lhs => rw [show Qs R S * Qs R S = ∑ x ∈ S, Qs R S * R x by unfold Qs; rw [Finset.mul_sum]]
  rw [Finset.sum_congr rfl (fun x hx => by rw [Qs_mul_R hR horth, if_pos hx])]
  rfl

lemma Qs_proj (hR : ∀ x, IsOrthProj (R x)) (horth : ∀ x y, x ≠ y → R y * R x = 0)
    (S : Finset ℕ) : IsOrthProj (Qs R S) :=
  ⟨Qs_herm hR S, Qs_idem hR horth S⟩

lemma Qs_disj (hR : ∀ x, IsOrthProj (R x)) (horth : ∀ x y, x ≠ y → R y * R x = 0)
    (S T : Finset ℕ) (hST : Disjoint S T) : Qs R S * Qs R T = 0 := by
  have h : Qs R S * Qs R T = ∑ x ∈ T, Qs R S * R x := by
    show Qs R S * (∑ x ∈ T, R x) = _
    rw [Finset.mul_sum]
  rw [h]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Qs_mul_R hR horth, if_neg (Finset.disjoint_right.mp hST hx)]

lemma nsq_Qs (hR : ∀ x, IsOrthProj (R x)) (horth : ∀ x y, x ≠ y → R y * R x = 0)
    (S : Finset ℕ) (v : κ → ℂ) : nsq (Qs R S *ᵥ v) = ∑ y ∈ S, nsq (R y *ᵥ v) := by
  have h1 := cip_proj _ (Qs_proj hR horth S) v
  have h2 : cip v (Qs R S *ᵥ v) = ∑ y ∈ S, cip v (R y *ᵥ v) := by
    unfold Qs
    rw [Matrix.sum_mulVec]
    unfold cip
    simp only [Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [h2] at h1
  have h3 := congrArg Complex.re h1
  rw [Complex.re_sum, Complex.ofReal_re] at h3
  rw [← h3]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [cip_proj _ (hR y)]
  simp

end Shells

/-- Gap inequality in terms of the overlap with the ground state. -/
lemma hlow_gen (H : Matrix κ κ ℂ) (hH : H.IsHermitian) (Ω : κ → ℂ) (E Δ : ℝ)
    (hΩ : IsGappedGroundState H Ω E Δ) (φ : κ → ℂ) :
    Δ * (nsq φ - Complex.normSq (cip Ω φ)) ≤ (cip φ ((H - (E : ℂ) • 1) *ᵥ φ)).re := by
  obtain ⟨hΩn, hΩe, hgap⟩ := hΩ
  set M : Matrix κ κ ℂ := H - (E : ℂ) • 1 with hMdef
  have hMh : Mᴴ = M := by
    rw [hMdef, Matrix.conjTranspose_sub, hH.eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  have hMΩ : M *ᵥ Ω = 0 := by
    rw [hMdef, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hΩe, sub_self]
  have hnsqΩ : nsq Ω = 1 := by rw [← vnorm_sq_nsq, hΩn]; norm_num
  have hcipΩΩ : cip Ω Ω = 1 := by rw [cip_self, hnsqΩ]; simp
  set a := cip Ω φ with ha
  set ψ : κ → ℂ := φ - a • Ω with hψ
  have hψΩ : cip Ω ψ = 0 := by
    rw [hψ, cip_sub_right, cip_smul_right, hcipΩΩ, ← ha]; ring
  have hψΩ' : cip ψ Ω = 0 := by rw [cip_swap, hψΩ, star_zero]
  have hφ : φ = ψ + a • Ω := by rw [hψ]; abel
  have hnsq : nsq φ = nsq ψ + Complex.normSq a := by
    have h1 : cip φ φ = cip ψ ψ + (Complex.normSq a : ℂ) := by
      rw [hφ, cip_add_left', cip_add_right', cip_add_right', cip_smul_right, cip_smul_right,
        cip_smul_left, cip_smul_left, hψΩ, hψΩ', hcipΩΩ]
      rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
      ring
    rw [nsq_eq_re, nsq_eq_re, h1, Complex.add_re, Complex.ofReal_re]
  have hMφ : M *ᵥ φ = M *ᵥ ψ := by
    rw [hφ, Matrix.mulVec_add, Matrix.mulVec_smul, hMΩ, smul_zero, add_zero]
  have hq : (cip φ (M *ᵥ φ)).re = (cip ψ (M *ᵥ ψ)).re := by
    rw [hMφ]
    have h0 : cip Ω (M *ᵥ ψ) = 0 := by rw [cip_mulVec, hMh, hMΩ]; simp [cip]
    rw [hφ, cip_add_left', cip_smul_left, h0, mul_zero, add_zero]
  rw [hq]
  have h := hgap ψ hψΩ
  rw [vnorm_sq_nsq] at h
  rw [hnsq]
  simp only [add_sub_cancel_right]
  exact h

lemma Ioc_eq_Ico' (z N : ℕ) : Finset.Ioc z N = Finset.Ico (z + 1) (N + 1) := by
  ext y; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega

lemma ceil_half (a : ℕ) : (⌈(a : ℝ) / 2⌉ : ℝ) = (((a + 1) / 2 : ℕ) : ℝ) := by
  obtain ⟨q, hq | hq⟩ := Nat.even_or_odd' a
  · subst hq
    have h1 : (2 * q + 1) / 2 = q := by omega
    rw [h1]
    have h2 : ((2 * q : ℕ) : ℝ) / 2 = ((q : ℤ) : ℝ) := by push_cast; ring
    rw [h2, Int.ceil_intCast]
    push_cast; rfl
  · subst hq
    have h1 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
    rw [h1]
    have : ⌈((2 * q + 1 : ℕ) : ℝ) / 2⌉ = (q : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [this]
    push_cast
    ring

lemma theta_le (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    8 * ρ ^ 2 / (1 + 8 * ρ ^ 2) ≤ ρ ^ (1 / 2 : ℝ) := by
  set u := ρ ^ (1 / 2 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos h0 _
  have hu2 : u ^ 2 = ρ := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
  have hu1 : u < 1 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  rw [← hu2]
  nlinarith [sq_nonneg (u - 3 / 4), sq_nonneg (u ^ 2 - 3 / 4 * u), mul_pos hu0 hu0,
    sq_nonneg (2 * u ^ 2 - u - 1 / 2), sq_nonneg (u ^ 2 - u)]

end A4CL7


namespace A4CL3

open A4CL6 A4CL7

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {dims : ι → ℕ}

lemma vnorm_nonneg' {κ : Type*} [Fintype κ] (v : κ → ℂ) : 0 ≤ vnorm v := Real.sqrt_nonneg _

lemma prodOp_mul (A B : (i : ι) → Matrix (Fin (dims i)) (Fin (dims i)) ℂ) :
    prodOp A * prodOp B = prodOp (fun i => A i * B i) := by
  ext x w
  simp only [Matrix.mul_apply, prodOp]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.prod_mul_distrib]

lemma siteOp_eq (i : ι) (u : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) :
    siteOp i u = prodOp (Function.update (fun j => (1 : Matrix (Fin (dims j)) (Fin (dims j)) ℂ)) i u) := by
  ext x y
  simp only [siteOp, prodOp]
  rw [Fintype.prod_eq_mul_prod_compl i, Function.update_self]
  have hupd : ∀ j, j ≠ i → Function.update (fun j => (1 : Matrix (Fin (dims j)) (Fin (dims j)) ℂ)) i u j = 1 :=
    fun j hj => Function.update_of_ne hj _ _
  have h1 : ∏ j ∈ {i}ᶜ, Function.update (fun j => (1 : Matrix (Fin (dims j)) (Fin (dims j)) ℂ)) i u j
      (x j) (y j) = ∏ j ∈ {i}ᶜ, (if x j = y j then (1 : ℂ) else 0) := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [hupd j (by simpa using hj), Matrix.one_apply]
  have h : ∏ j ∈ {i}ᶜ, Function.update (fun j => (1 : Matrix (Fin (dims j)) (Fin (dims j)) ℂ)) i u j
      (x j) (y j) = if ∀ j, j ≠ i → x j = y j then 1 else 0 := by
    rw [h1, Finset.prod_boole]
    congr 1
    apply propext
    constructor
    · intro h j hj; exact h j (by simpa using hj)
    · intro h j hj; exact h j (by simpa using hj)
  rw [h]
  split_ifs <;> simp

lemma prodOp_eq_zero (A : (i : ι) → Matrix (Fin (dims i)) (Fin (dims i)) ℂ) (i : ι) (hi : A i = 0) :
    prodOp A = 0 := by
  ext x y
  simp only [prodOp, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; rfl)

lemma prodOp_herm (A : (i : ι) → Matrix (Fin (dims i)) (Fin (dims i)) ℂ) (hA : ∀ i, (A i)ᴴ = A i) :
    (prodOp A)ᴴ = prodOp A := by
  ext x y
  simp only [Matrix.conjTranspose_apply, prodOp]
  rw [star_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have := congrFun (congrFun (hA i) (x i)) (y i)
  rw [Matrix.conjTranspose_apply] at this
  exact this

section Local

variable {m : ℕ} (v : Fin m → ℂ)

lemma unit_sum (hv : vnorm v = 1) : ∑ a, star (v a) * v a = 1 := by
  have h2 : vnorm v ^ 2 = 1 := by rw [hv]; norm_num
  rw [vnorm_sq_nsq] at h2
  have h3 : ((nsq v : ℝ) : ℂ) = 1 := by rw [h2]; simp
  rw [← cip_self] at h3
  exact h3

lemma Ploc_idem (hv : vnorm v = 1) : Ploc v * Ploc v = Ploc v := by
  ext x y
  simp only [Ploc, CollectivityEntanglement.ketbra, Matrix.mul_apply]
  have h := unit_sum v hv
  calc ∑ a, v x * star (v a) * (v a * star (v y)) = v x * star (v y) * ∑ a, star (v a) * v a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => ?_); ring
    _ = v x * star (v y) := by rw [h, mul_one]

lemma Ploc_herm : (Ploc v)ᴴ = Ploc v := by
  ext x y
  simp [Ploc, CollectivityEntanglement.ketbra, Matrix.conjTranspose_apply, mul_comm]

lemma Qloc_idem (hv : vnorm v = 1) : Qloc v * Qloc v = Qloc v := by
  unfold Qloc
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Ploc_idem v hv]
  abel

lemma Qloc_herm : (Qloc v)ᴴ = Qloc v := by
  unfold Qloc; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Ploc_herm]

lemma Qloc_mul_Ploc (hv : vnorm v = 1) : Qloc v * Ploc v = 0 := by
  unfold Qloc; rw [Matrix.sub_mul, Matrix.one_mul, Ploc_idem v hv, sub_self]

lemma Ploc_mul_Qloc (hv : vnorm v = 1) : Ploc v * Qloc v = 0 := by
  unfold Qloc; rw [Matrix.mul_sub, Matrix.mul_one, Ploc_idem v hv, sub_self]

end Local

/-- The one-site factors of a sector projection. -/
noncomputable def secA (e : RefVecs dims) (X S : Finset ι) (i : ι) : Matrix (Fin (dims i)) (Fin (dims i)) ℂ :=
  if i ∈ S then Qloc (e i) else if i ∈ X then Ploc (e i) else 1

lemma sector_eq (e : RefVecs dims) (X S : Finset ι) : sectorProj e X S = prodOp (secA e X S) := rfl

lemma secA_herm (e : RefVecs dims) (X S : Finset ι) (i : ι) : (secA e X S i)ᴴ = secA e X S i := by
  unfold secA
  split_ifs
  · exact Qloc_herm _
  · exact Ploc_herm _
  · exact Matrix.conjTranspose_one

lemma sector_herm (e : RefVecs dims) (X S : Finset ι) : (sectorProj e X S)ᴴ = sectorProj e X S := by
  rw [sector_eq]; exact prodOp_herm _ (secA_herm e X S)

lemma sector_mul (e : RefVecs dims) (he : e.IsUnit) (X S T : Finset ι) (hS : S ⊆ X) (hT : T ⊆ X) :
    sectorProj e X S * sectorProj e X T = if S = T then sectorProj e X S else 0 := by
  rw [sector_eq, sector_eq, prodOp_mul]
  split_ifs with hST
  · subst hST
    congr 1
    funext i
    unfold secA
    split_ifs
    · exact Qloc_idem _ (he i)
    · exact Ploc_idem _ (he i)
    · exact Matrix.one_mul 1
  · have : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra h
      push Not at h
      apply hST
      ext i
      constructor
      · intro hi; exact (h i).1 hi
      · intro hi; by_contra hn; exact (h i).2 hn hi
    obtain ⟨i, hi⟩ := this
    apply prodOp_eq_zero _ i
    unfold secA
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_pos h1, if_neg h2, if_pos (hS h1)]; exact Qloc_mul_Ploc _ (he i)
    · rw [if_neg h1, if_pos (hT h2), if_pos h2]; exact Ploc_mul_Qloc _ (he i)

lemma Q_mul_sector (e : RefVecs dims) (he : e.IsUnit) (X S : Finset ι) (i : ι) (hi : i ∈ X) :
    Qproj e i * sectorProj e X S = if i ∈ S then sectorProj e X S else 0 := by
  unfold Qproj
  rw [siteOp_eq, sector_eq, prodOp_mul]
  split_ifs with hS
  · congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      unfold secA
      rw [if_pos hS]
      exact Qloc_idem _ (he j)
    · rw [Function.update_of_ne hj, Matrix.one_mul]
  · apply prodOp_eq_zero _ i
    rw [Function.update_self]
    unfold secA
    rw [if_neg hS, if_pos hi]
    exact Qloc_mul_Ploc _ (he i)

lemma sector_mul_Q (e : RefVecs dims) (he : e.IsUnit) (X S : Finset ι) (i : ι) (hi : i ∈ X) :
    sectorProj e X S * Qproj e i = if i ∈ S then sectorProj e X S else 0 := by
  unfold Qproj
  rw [siteOp_eq, sector_eq, prodOp_mul]
  split_ifs with hS
  · congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      unfold secA
      rw [if_pos hS]
      exact Qloc_idem _ (he j)
    · rw [Function.update_of_ne hj, Matrix.mul_one]
  · apply prodOp_eq_zero _ i
    rw [Function.update_self]
    unfold secA
    rw [if_neg hS, if_pos hi]
    exact Ploc_mul_Qloc _ (he i)

lemma Q_herm (e : RefVecs dims) (i : ι) : (Qproj e i)ᴴ = Qproj e i := by
  unfold Qproj
  rw [siteOp_eq]
  apply prodOp_herm
  intro j
  by_cases hj : j = i
  · subst hj; rw [Function.update_self]; exact Qloc_herm _
  · rw [Function.update_of_ne hj]; exact Matrix.conjTranspose_one

lemma Q_idem (e : RefVecs dims) (he : e.IsUnit) (i : ι) : Qproj e i * Qproj e i = Qproj e i := by
  unfold Qproj
  rw [siteOp_eq, prodOp_mul]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; rw [Function.update_self]; exact Qloc_idem _ (he j)
  · rw [Function.update_of_ne hj, Matrix.one_mul]

lemma P_herm (e : RefVecs dims) (i : ι) : (Pproj e i)ᴴ = Pproj e i := by
  unfold Pproj
  rw [siteOp_eq]
  apply prodOp_herm
  intro j
  by_cases hj : j = i
  · subst hj; rw [Function.update_self]; exact Ploc_herm _
  · rw [Function.update_of_ne hj]; exact Matrix.conjTranspose_one

lemma P_add_Q (e : RefVecs dims) (i : ι) : Pproj e i + Qproj e i = 1 := by
  unfold Pproj Qproj
  ext x y
  simp only [siteOp, Matrix.add_apply, Qloc]
  split_ifs with h
  · simp only [Matrix.sub_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · have : x i ≠ y i := by
        intro hi; apply hxy; funext j; by_cases hj : j = i
        · subst hj; exact hi
        · exact h j hj
      simp [hxy, this]
  · have : x ≠ y := fun hxy => h (fun j _ => by rw [hxy])
    simp [Matrix.one_apply, this]

lemma piEq_herm (e : RefVecs dims) (X : Finset ι) (z : ℕ) : (piEq e X z)ᴴ = piEq e X z := by
  unfold piEq
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl (fun S _ => sector_herm e X S)

lemma piEq_idem (e : RefVecs dims) (he : e.IsUnit) (X : Finset ι) (z : ℕ) :
    piEq e X z * piEq e X z = piEq e X z := by
  unfold piEq
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  rw [Finset.mul_sum]
  have hSX : S ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  rw [Finset.sum_eq_single S]
  · rw [sector_mul e he X S S hSX hSX, if_pos rfl]
  · intro T hT hne
    have hTX : T ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    rw [sector_mul e he X S T hSX hTX, if_neg (Ne.symm hne)]
  · intro h; exact absurd hS h

lemma N_mul_piEq (e : RefVecs dims) (he : e.IsUnit) (X : Finset ι) (z : ℕ) :
    (∑ i ∈ X, Qproj e i) * piEq e X z = (z : ℂ) • piEq e X z := by
  unfold piEq
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have hSX : S ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hcard : S.card = z := (Finset.mem_filter.mp hS).2
  rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun i hi => Q_mul_sector e he X S i hi)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSX, hcard]
  rw [← Nat.cast_smul_eq_nsmul ℂ]

lemma piEq_mul_N (e : RefVecs dims) (he : e.IsUnit) (X : Finset ι) (z : ℕ) :
    piEq e X z * (∑ i ∈ X, Qproj e i) = (z : ℂ) • piEq e X z := by
  unfold piEq
  rw [Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have hSX : S ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hcard : S.card = z := (Finset.mem_filter.mp hS).2
  rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i hi => sector_mul_Q e he X S i hi)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSX, hcard]
  rw [← Nat.cast_smul_eq_nsmul ℂ]

end A4CL3


namespace A4P6

open A4CL6 A4CL7 A4CL3

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {dims : ι → ℕ}

lemma glue1_at (i : ι) (s : Fin (dims i)) (b : (j : {j : ι // j ≠ i}) → Fin (dims j)) :
    glue1 i s b i = s := by
  unfold glue1; simp

lemma glue1_ne (i : ι) (s : Fin (dims i)) (b : (j : {j : ι // j ≠ i}) → Fin (dims j)) (j : ι)
    (h : j ≠ i) : glue1 i s b j = b ⟨j, h⟩ := by
  unfold glue1; simp [h]

lemma glue1_eq (i : ι) (s : Fin (dims i)) (b : (j : {j : ι // j ≠ i}) → Fin (dims j)) :
    glue1 i s b = (Equiv.piSplitAt i (fun j => Fin (dims j))).symm (s, b) := by
  funext j
  by_cases h : j = i
  · subst h; rw [glue1_at]; simp [Equiv.piSplitAt]
  · rw [glue1_ne i s b j h]; simp [Equiv.piSplitAt, h]

lemma sum_cfg (i : ι) (F : Cfg dims → ℂ) :
    ∑ x, F x = ∑ s : Fin (dims i), ∑ b : (j : {j : ι // j ≠ i}) → Fin (dims j), F (glue1 i s b) := by
  rw [← Equiv.sum_comp (Equiv.piSplitAt i (fun j => Fin (dims j))).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [glue1_eq]

lemma glue1_cond (i : ι) (s t : Fin (dims i)) (b c : (j : {j : ι // j ≠ i}) → Fin (dims j)) :
    (∀ j, j ≠ i → glue1 i s b j = glue1 i t c j) ↔ b = c := by
  constructor
  · intro h
    funext ⟨j, hj⟩
    have := h j hj
    rwa [glue1_ne i s b j hj, glue1_ne i t c j hj] at this
  · intro h j hj
    rw [glue1_ne i s b j hj, glue1_ne i t c j hj, h]

lemma siteOp_mulVec_glue (i : ι) (u : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) (ψ : Cfg dims → ℂ)
    (s : Fin (dims i)) (b : (j : {j : ι // j ≠ i}) → Fin (dims j)) :
    (siteOp i u *ᵥ ψ) (glue1 i s b) = ∑ t, u s t * ψ (glue1 i t b) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_cfg i]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.sum_eq_single b]
  · simp only [siteOp]
    rw [if_pos ((glue1_cond i s t b b).mpr rfl), glue1_at, glue1_at]
  · intro c _ hc
    simp only [siteOp]
    rw [if_neg (fun h => hc ((glue1_cond i s t b c).mp h).symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma expect_siteOp (i : ι) (u : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) (ψ : Cfg dims → ℂ) :
    expect (siteOp i u) ψ = ∑ s, ∑ t, u s t * siteState ψ i t s := by
  unfold expect CollectivityEntanglement.inner
  rw [sum_cfg i]
  simp only [siteOp_mulVec_glue, siteState, Matrix.of_apply]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring

lemma siteOp_mul' (i : ι) (u v : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) :
    siteOp i u * siteOp i v = siteOp i (u * v) := by
  rw [siteOp_eq, siteOp_eq, siteOp_eq, prodOp_mul]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self]
  · simp only [Function.update_of_ne hj, Matrix.one_mul]

lemma siteOp_ct (i : ι) (u : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) :
    (siteOp i u)ᴴ = siteOp i uᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, siteOp]
  by_cases h : ∀ j, j ≠ i → x j = y j
  · have h' : ∀ j, j ≠ i → y j = x j := fun j hj => (h j hj).symm
    rw [if_pos h', if_pos h]
  · have h' : ¬ ∀ j, j ≠ i → y j = x j := fun h2 => h (fun j hj => (h2 j hj).symm)
    rw [if_neg h', if_neg h, star_zero]

lemma siteOp_one (i : ι) : siteOp (dims := dims) i 1 = 1 := by
  ext x y
  simp only [siteOp, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases h : ∀ j, j ≠ i → x j = y j
    · have : x i ≠ y i := by
        intro hi; apply hxy; funext j; by_cases hj : j = i
        · subst hj; exact hi
        · exact h j hj
      rw [if_pos h, if_neg this, if_neg hxy]
    · rw [if_neg h, if_neg hxy]

lemma siteOp_sub (i : ι) (u v : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) :
    siteOp i (u - v) = siteOp i u - siteOp i v := by
  ext x y
  simp only [siteOp, Matrix.sub_apply]
  split_ifs <;> simp

lemma siteState_herm (ψ : Cfg dims → ℂ) (i : ι) : (siteState ψ i)ᴴ = siteState ψ i := by
  ext s t
  simp only [Matrix.conjTranspose_apply, siteState, Matrix.of_apply]
  rw [star_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [star_mul, star_star, mul_comm]

lemma siteState_psd (ψ : Cfg dims → ℂ) (i : ι) (x : Fin (dims i) → ℂ) :
    0 ≤ (cip x (siteState ψ i *ᵥ x)).re := by
  set c : ((j : {j : ι // j ≠ i}) → Fin (dims j)) → ℂ := fun b => ∑ s, star (x s) * ψ (glue1 i s b) with hc
  have h : cip x (siteState ψ i *ᵥ x) = ∑ b, c b * star (c b) := by
    unfold cip
    simp only [Matrix.mulVec, dotProduct, siteState, Matrix.of_apply, hc, star_sum, star_mul, star_star]
    simp only [Finset.mul_sum, Finset.sum_mul]
    calc ∑ s, ∑ t, ∑ b, star (x s) * (ψ (glue1 i s b) * star (ψ (glue1 i t b)) * x t)
        = ∑ s, ∑ b, ∑ t, star (x s) * (ψ (glue1 i s b) * star (ψ (glue1 i t b)) * x t) := by
          refine Finset.sum_congr rfl (fun s _ => ?_); rw [Finset.sum_comm]
      _ = ∑ b, ∑ s, ∑ t, star (x s) * (ψ (glue1 i s b) * star (ψ (glue1 i t b)) * x t) := by
          rw [Finset.sum_comm]
      _ = _ := by
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
          ring
  rw [h, Complex.re_sum]
  refine Finset.sum_nonneg (fun b _ => ?_)
  rw [Complex.star_def, Complex.mul_conj]
  simp [Complex.normSq_nonneg]

lemma siteState_trace (ψ : Cfg dims → ℂ) (i : ι) :
    ∑ s, siteState ψ i s s = ((nsq ψ : ℝ) : ℂ) := by
  simp only [siteState, Matrix.of_apply]
  unfold nsq
  push_cast
  rw [sum_cfg i (fun x => ((Complex.normSq (ψ x) : ℝ) : ℂ))]
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [Complex.normSq_eq_conj_mul_self, Complex.star_def, mul_comm]

lemma gap_unitary {κ : Type*} [Fintype κ] [DecidableEq κ] (K : Matrix κ κ ℂ) (hK : K.IsHermitian)
    (ω : κ → ℂ) (E δ : ℝ) (hω : IsGappedGroundState K ω E δ) (W : Matrix κ κ ℂ) (hW : Wᴴ * W = 1) :
    δ * (1 - Complex.normSq (cip ω (W *ᵥ ω))) ≤ (expect (Wᴴ * K * W) ω).re - E := by
  have h := hlow_gen K hK ω E δ hω (W *ᵥ ω)
  have hnsqω : nsq ω = 1 := by rw [← vnorm_sq_nsq, hω.1]; norm_num
  have hn : nsq (W *ᵥ ω) = 1 := by
    rw [nsq_eq_re, cip_mulVec, Matrix.mulVec_mulVec, hW, Matrix.one_mulVec, ← nsq_eq_re, hnsqω]
  have hq : (cip (W *ᵥ ω) ((K - (E : ℂ) • 1) *ᵥ (W *ᵥ ω))).re = (expect (Wᴴ * K * W) ω).re - E := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, cip_sub_right, cip_smul_right]
    have e1 : cip (W *ᵥ ω) (K *ᵥ (W *ᵥ ω)) = expect (Wᴴ * K * W) ω := by
      symm
      unfold expect
      rw [← cip_eq_inner]
      calc cip ω ((Wᴴ * K * W) *ᵥ ω) = cip ω (Wᴴ *ᵥ (K *ᵥ (W *ᵥ ω))) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = cip (W *ᵥ ω) (K *ᵥ (W *ᵥ ω)) := by
            rw [cip_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [e1, cip_self, hn]
    simp
  rw [hn, hq] at h
  exact h

/-- A sign. -/
def sg {n : Type*} (ε : n → Bool) (a : n) : ℝ := if ε a then 1 else -1

lemma sg_sq {n : Type*} (ε : n → Bool) (a : n) : sg ε a * sg ε a = 1 := by
  unfold sg; split_ifs <;> norm_num

lemma sgn_sum {n : Type*} [Fintype n] [DecidableEq n] (a b : n) :
    ∑ ε : n → Bool, sg ε a * sg ε b = if a = b then (2 : ℝ) ^ (Fintype.card n) else 0 := by
  split_ifs with hab
  · subst hab
    simp only [sg_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, mul_one]
    push_cast; ring
  · refine Finset.sum_involution (fun ε _ => Function.update ε a (!ε a)) ?_ ?_ ?_ ?_
    · intro ε _
      simp only [sg, Function.update_self, Function.update_of_ne (Ne.symm hab)]
      cases ε a <;> simp <;> split_ifs <;> norm_num
    · intro ε _ _ h
      have := congrFun h a
      rw [Function.update_self] at this
      cases hε : ε a <;> simp [hε] at this
    · intro ε _; exact Finset.mem_univ _
    · intro ε _
      funext x
      by_cases hx : x = a
      · subst hx; simp
      · simp [Function.update_of_ne hx]

lemma sign_avg {n : Type*} [Fintype n] [DecidableEq n] (lam : n → ℝ) :
    ∑ ε : n → Bool, (∑ a, sg ε a * lam a) ^ 2 = (2 : ℝ) ^ (Fintype.card n) * ∑ a, lam a ^ 2 := by
  have hsq : ∀ ε : n → Bool, (∑ a, sg ε a * lam a) ^ 2 =
      ∑ a, ∑ b, (sg ε a * sg ε b) * (lam a * lam b) := by
    intro ε
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_)); ring
  rw [Finset.sum_congr rfl (fun ε _ => hsq ε), Finset.sum_comm]
  have h2 : ∀ a, ∑ ε : n → Bool, ∑ b, (sg ε a * sg ε b) * (lam a * lam b) =
      (2 : ℝ) ^ (Fintype.card n) * lam a ^ 2 := by
    intro a
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, sgn_sum]
    rw [Finset.sum_eq_single a]
    · rw [if_pos rfl]; ring
    · intro b _ hb; rw [if_neg (Ne.symm hb), zero_mul]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [Finset.sum_congr rfl (fun a _ => h2 a), ← Finset.mul_sum]

lemma lamMax_ge {τ : Type*} [Fintype τ] [DecidableEq τ] {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (a : τ) :
    hM.eigenvalues a ≤ lamMax M := by
  have hpos : 0 < Fintype.card τ := Fintype.card_pos_iff.mpr ⟨a⟩
  have hlm : lamMax M = hM.eigenvalues₀ ⟨0, hpos⟩ := by
    unfold lamMax
    rw [specAsc_eq hM, List.getLast?_reverse]
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card τ = m + 1 := ⟨Fintype.card τ - 1, by omega⟩
    have : (List.ofFn hM.eigenvalues₀).head? = some (hM.eigenvalues₀ ⟨0, hpos⟩) := by
      rw [List.head?_eq_getElem?, List.getElem?_ofFn]
      simp [hpos]
    rw [this]
    rfl
  rw [hlm]
  unfold Matrix.IsHermitian.eigenvalues
  apply hM.eigenvalues₀_antitone
  show (0 : ℕ) ≤ _
  exact Nat.zero_le _

lemma eig_nonneg_of_psd {τ : Type*} [Fintype τ] [DecidableEq τ] {M : Matrix τ τ ℂ} (hM : M.IsHermitian)
    (hpsd : ∀ x, 0 ≤ (cip x (M *ᵥ x)).re) (a : τ) : 0 ≤ hM.eigenvalues a := by
  have h := rayleigh hM (uvec hM a)
  rw [Ustar_uvec] at h
  have e : ∑ i, hM.eigenvalues i * Complex.normSq ((Pi.single a (1 : ℂ) : τ → ℂ) i) = hM.eigenvalues a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [e] at h
  rw [← h]
  exact hpsd _

lemma trace_conj {τ : Type*} [Fintype τ] [DecidableEq τ] (U : Matrix τ τ ℂ) (hU : Uᴴ * U = 1) (d : τ → ℂ) :
    Matrix.trace (U * Matrix.diagonal d * Uᴴ) = ∑ a, d a := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.trace_diagonal]

end A4P6


namespace A4L5

open A4CL6 A4CL7 A4CL3 A4P6

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {dims : ι → ℕ}

/-- Operators supported on `Z` commute with one-site operators outside `Z`. -/
lemma supported_comm (O : Op dims) (Z : Finset ι) (hO : IsSupportedOn O Z) (l : ι) (hl : l ∉ Z)
    (a : Matrix (Fin (dims l)) (Fin (dims l)) ℂ) : O * siteOp l a = siteOp l a * O := by
  obtain ⟨oZ, hoZ⟩ := hO
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  -- the unique contributing intermediate configurations
  rw [Finset.sum_eq_single (Function.update y l (x l)), Finset.sum_eq_single (Function.update x l (y l))]
  · rw [hoZ, hoZ]
    simp only [siteOp]
    have hr1 : restrict Z (Function.update y l (x l)) = restrict Z y := by
      funext ⟨j, hj⟩
      simp only [restrict]
      rw [Function.update_of_ne (show j ≠ l from fun h => hl (h ▸ hj))]
    have hr2 : restrict Z (Function.update x l (y l)) = restrict Z x := by
      funext ⟨j, hj⟩
      simp only [restrict]
      rw [Function.update_of_ne (show j ≠ l from fun h => hl (h ▸ hj))]
    rw [hr1, hr2]
    by_cases hc : ∀ j, j ∉ Z → j ≠ l → x j = y j
    · have c1 : ∀ j, j ∉ Z → x j = Function.update y l (x l) j := by
        intro j hj
        by_cases hjl : j = l
        · subst hjl; rw [Function.update_self]
        · rw [Function.update_of_ne hjl]; exact hc j hj hjl
      have c2 : ∀ j, j ≠ l → Function.update y l (x l) j = y j := by
        intro j hjl; rw [Function.update_of_ne hjl]
      have c3 : ∀ j, j ≠ l → x j = Function.update x l (y l) j := by
        intro j hjl; rw [Function.update_of_ne hjl]
      have c4 : ∀ j, j ∉ Z → Function.update x l (y l) j = y j := by
        intro j hj
        by_cases hjl : j = l
        · subst hjl; rw [Function.update_self]
        · rw [Function.update_of_ne hjl]; exact hc j hj hjl
      rw [if_pos c1, if_pos c2, if_pos c3, if_pos c4, Function.update_self, Function.update_self]
      ring
    · push Not at hc
      obtain ⟨j, hjZ, hjl, hne⟩ := hc
      have n1 : ¬ ∀ j, j ∉ Z → x j = Function.update y l (x l) j := by
        intro h; apply hne; rw [h j hjZ, Function.update_of_ne hjl]
      have n2 : ¬ ∀ j, j ∉ Z → Function.update x l (y l) j = y j := by
        intro h; apply hne; rw [← h j hjZ, Function.update_of_ne hjl]
      rw [if_neg n1, if_neg n2]
      ring
  · intro w _ hw
    simp only [siteOp]
    by_cases h1 : ∀ j, j ≠ l → x j = w j
    · rw [if_pos h1, hoZ]
      by_cases h2 : ∀ j, j ∉ Z → w j = y j
      · exfalso; apply hw
        funext j
        by_cases hjl : j = l
        · subst hjl; rw [Function.update_self]; exact h2 j hl
        · rw [Function.update_of_ne hjl]; exact (h1 j hjl).symm
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro w _ hw
    simp only [siteOp]
    by_cases h1 : ∀ j, j ≠ l → w j = y j
    · rw [if_pos h1, hoZ]
      by_cases h2 : ∀ j, j ∉ Z → x j = w j
      · exfalso; apply hw
        funext j
        by_cases hjl : j = l
        · subst hjl; rw [Function.update_self]; exact (h2 j hl).symm
        · rw [Function.update_of_ne hjl]; exact h1 j hjl
      · rw [if_neg h2, zero_mul]
    · rw [if_neg h1, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h


section Norms

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma opN_mul (A B : Matrix κ κ ℂ) : opNorm (A * B) ≤ opNorm A * opNorm B := by
  unfold CollectivityEntanglement.opNorm; rw [map_mul]; exact norm_mul_le _ _

lemma opN_add (A B : Matrix κ κ ℂ) : opNorm (A + B) ≤ opNorm A + opNorm B := by
  unfold CollectivityEntanglement.opNorm; rw [map_add]; exact norm_add_le _ _

lemma opN_sub (A B : Matrix κ κ ℂ) : opNorm (A - B) ≤ opNorm A + opNorm B := by
  unfold CollectivityEntanglement.opNorm; rw [map_sub]; exact norm_sub_le _ _

lemma opN_smul (c : ℂ) (A : Matrix κ κ ℂ) : opNorm (c • A) = ‖c‖ * opNorm A := by
  unfold CollectivityEntanglement.opNorm; rw [map_smul, norm_smul]

lemma opN_sum {β : Type*} (s : Finset β) (A : β → Matrix κ κ ℂ) :
    opNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, opNorm (A i) := by
  unfold CollectivityEntanglement.opNorm; rw [map_sum]; exact norm_sum_le _ _

lemma opN_nonneg (A : Matrix κ κ ℂ) : 0 ≤ opNorm A := norm_nonneg _

/-- The double commutator `[X, [k, X]]`. -/
def dc (X k : Matrix κ κ ℂ) : Matrix κ κ ℂ := X * (k * X - X * k) - (k * X - X * k) * X

lemma dc_norm (X k : Matrix κ κ ℂ) : opNorm (dc X k) ≤ 4 * opNorm X ^ 2 * opNorm k := by
  unfold dc
  have e : X * (k * X - X * k) - (k * X - X * k) * X = (X * k * X - X * X * k) - (k * X * X - X * k * X) := by
    noncomm_ring
  rw [e]
  have h1 : ∀ P Q R : Matrix κ κ ℂ, opNorm (P * Q * R) ≤ opNorm P * opNorm Q * opNorm R := by
    intro P Q R
    refine le_trans (opN_mul _ _) ?_
    exact mul_le_mul_of_nonneg_right (opN_mul _ _) (opN_nonneg _)
  have hX := opN_nonneg X
  have hk := opN_nonneg k
  calc opNorm ((X * k * X - X * X * k) - (k * X * X - X * k * X))
      ≤ (opNorm (X * k * X) + opNorm (X * X * k)) + (opNorm (k * X * X) + opNorm (X * k * X)) :=
        le_trans (opN_sub _ _) (add_le_add (opN_sub _ _) (opN_sub _ _))
    _ ≤ (opNorm X * opNorm k * opNorm X + opNorm X * opNorm X * opNorm k) +
        (opNorm k * opNorm X * opNorm X + opNorm X * opNorm k * opNorm X) := by
        gcongr <;> exact h1 _ _ _
    _ = 4 * opNorm X ^ 2 * opNorm k := by ring

lemma dc_add (X k1 k2 : Matrix κ κ ℂ) : dc X (k1 + k2) = dc X k1 + dc X k2 := by
  unfold dc; noncomm_ring

lemma dc_smul (X k : Matrix κ κ ℂ) (c : ℂ) : dc X (c • k) = c • dc X k := by
  unfold dc
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, Matrix.mul_sub, Matrix.sub_mul]

lemma dc_sum {β : Type*} (X : Matrix κ κ ℂ) (s : Finset β) (k : β → Matrix κ κ ℂ) :
    dc X (∑ i ∈ s, k i) = ∑ i ∈ s, dc X (k i) := by
  induction s using Finset.induction_on with
  | empty => simp [dc]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dc_add, ih]

lemma dc_local (AZ AR k : Matrix κ κ ℂ) (h1 : k * AR = AR * k) (h2 : AZ * AR = AR * AZ) :
    dc (AZ + AR) k = dc AZ k := by
  unfold dc
  have e1 : k * (AZ + AR) - (AZ + AR) * k = k * AZ - AZ * k := by
    rw [Matrix.mul_add, Matrix.add_mul, h1]; abel
  have e2 : AR * (k * AZ - AZ * k) = (k * AZ - AZ * k) * AR := by
    have a1 : AR * (k * AZ) = (k * AZ) * AR := by
      rw [← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, ← h2, Matrix.mul_assoc]
    have a2 : AR * (AZ * k) = (AZ * k) * AR := by
      rw [← Matrix.mul_assoc, ← h2, Matrix.mul_assoc, ← h1, ← Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.sub_mul, a1, a2]
  rw [e1, Matrix.add_mul, Matrix.mul_add, e2]
  abel

end Norms

lemma prodOp_one : prodOp (fun i => (1 : Matrix (Fin (dims i)) (Fin (dims i)) ℂ)) = (1 : Op dims) := by
  ext x y
  simp only [prodOp, Matrix.one_apply]
  rw [Finset.prod_boole]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy, if_neg]
    intro h; apply hxy; funext j; exact h j (Finset.mem_univ j)

lemma sector_sum (e : RefVecs dims) (C : Finset ι) :
    ∑ S ∈ C.powerset, sectorProj e C S = 1 := by
  rw [← prodOp_one]
  ext x y
  simp only [Matrix.sum_apply, sectorProj, prodOp]
  have key : ∀ S ∈ C.powerset, ∏ i, (if i ∈ S then Qloc (e i) else if i ∈ C then Ploc (e i) else 1) (x i) (y i) =
      (∏ i ∈ S, Qloc (e i) (x i) (y i)) * (∏ i ∈ C \ S, Ploc (e i) (x i) (y i)) *
        ∏ i ∈ Cᶜ, (1 : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) (x i) (y i) := by
    intro S hS
    have hSC : S ⊆ C := Finset.mem_powerset.mp hS
    rw [← Finset.prod_compl_mul_prod C, mul_comm]
    congr 1
    · rw [← Finset.prod_sdiff hSC, mul_comm]
      congr 1
      · refine Finset.prod_congr rfl (fun i hi => ?_); rw [if_pos hi]
      · refine Finset.prod_congr rfl (fun i hi => ?_)
        have h1 : i ∉ S := (Finset.mem_sdiff.mp hi).2
        have h2 : i ∈ C := (Finset.mem_sdiff.mp hi).1
        rw [if_neg h1, if_pos h2]
    · refine Finset.prod_congr rfl (fun i hi => ?_)
      have h2 : i ∉ C := Finset.mem_compl.mp hi
      have h1 : i ∉ S := fun h => h2 (hSC h)
      rw [if_neg h1, if_neg h2]
  rw [Finset.sum_congr rfl key, ← Finset.sum_mul]
  have hadd := Finset.prod_add (fun i => Qloc (e i) (x i) (y i)) (fun i => Ploc (e i) (x i) (y i)) C
  rw [← hadd]
  rw [← Finset.prod_compl_mul_prod C, mul_comm]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp only [Qloc, Matrix.sub_apply]
  ring

/-- Sum of sector projections over a family of subsets. -/
noncomputable def secF (e : RefVecs dims) (C : Finset ι) (F : Finset (Finset ι)) : Op dims :=
  ∑ S ∈ F, sectorProj e C S

lemma secF_herm (e : RefVecs dims) (C : Finset ι) (F : Finset (Finset ι)) : (secF e C F)ᴴ = secF e C F := by
  unfold secF; rw [Matrix.conjTranspose_sum]; exact Finset.sum_congr rfl (fun S _ => sector_herm e C S)

lemma secF_mul (e : RefVecs dims) (he : e.IsUnit) (C : Finset ι) (F F' : Finset (Finset ι))
    (hF : F ⊆ C.powerset) (hF' : F' ⊆ C.powerset) :
    secF e C F * secF e C F' = secF e C (F ∩ F') := by
  unfold secF
  rw [Finset.sum_mul]
  have : ∀ S ∈ F, sectorProj e C S * ∑ T ∈ F', sectorProj e C T =
      if S ∈ F' then sectorProj e C S else 0 := by
    intro S hS
    have hSC : S ⊆ C := Finset.mem_powerset.mp (hF hS)
    rw [Finset.mul_sum]
    split_ifs with hSF'
    · rw [Finset.sum_eq_single S]
      · rw [sector_mul e he C S S hSC hSC, if_pos rfl]
      · intro T hT hne
        rw [sector_mul e he C S T hSC (Finset.mem_powerset.mp (hF' hT)), if_neg (Ne.symm hne)]
      · intro h; exact absurd hSF' h
    · apply Finset.sum_eq_zero
      intro T hT
      rw [sector_mul e he C S T hSC (Finset.mem_powerset.mp (hF' hT)), if_neg]
      intro h; exact hSF' (h ▸ hT)
  rw [Finset.sum_congr rfl this, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter]

lemma secF_proj (e : RefVecs dims) (he : e.IsUnit) (C : Finset ι) (F : Finset (Finset ι))
    (hF : F ⊆ C.powerset) : IsOrthProj (secF e C F) :=
  ⟨secF_herm e C F, by rw [secF_mul e he C F F hF hF, Finset.inter_self]⟩

lemma piLe_eq (e : RefVecs dims) (C : Finset ι) (m : ℕ) :
    piLe e C m = secF e C (C.powerset.filter fun S => S.card ≤ m) := rfl

lemma piGt_eq (e : RefVecs dims) (C : Finset ι) (m : ℕ) :
    piGt e C m = secF e C (C.powerset.filter fun S => ¬ S.card ≤ m) := by
  unfold piGt
  rw [piLe_eq, ← sector_sum e C]
  unfold secF
  rw [← Finset.sum_filter_add_sum_filter_not C.powerset (fun S => S.card ≤ m)]
  abel

lemma sector_mul_Q' (e : RefVecs dims) (he : e.IsUnit) (C S : Finset ι) (k : ι) (hk : k ∈ C) (hkS : k ∈ S) :
    sectorProj e C S * Qproj e k = sectorProj e C S := by
  rw [sector_mul_Q e he C S k hk, if_pos hkS]

lemma P_mul_sector (e : RefVecs dims) (he : e.IsUnit) (C T : Finset ι) (k : ι) (hk : k ∈ C) (hkT : k ∉ T) :
    Pproj e k * sectorProj e C T = sectorProj e C T := by
  have h1 : Qproj e k * sectorProj e C T = 0 := by rw [Q_mul_sector e he C T k hk, if_neg hkT]
  have h2 : Pproj e k = 1 - Qproj e k := by rw [← P_add_Q e k]; abel
  rw [h2, Matrix.sub_mul, Matrix.one_mul, h1, sub_zero]

lemma Q_mul_sector' (e : RefVecs dims) (he : e.IsUnit) (C T : Finset ι) (k : ι) (hk : k ∈ C) (hkT : k ∈ T) :
    Qproj e k * sectorProj e C T = sectorProj e C T := by
  rw [Q_mul_sector e he C T k hk, if_pos hkT]

lemma sector_mul_P (e : RefVecs dims) (he : e.IsUnit) (C S : Finset ι) (k : ι) (hk : k ∈ C) (hkS : k ∉ S) :
    sectorProj e C S * Pproj e k = sectorProj e C S := by
  have h1 : sectorProj e C S * Qproj e k = 0 := by rw [sector_mul_Q e he C S k hk, if_neg hkS]
  have h2 : Pproj e k = 1 - Qproj e k := by rw [← P_add_Q e k]; abel
  rw [h2, Matrix.mul_sub, Matrix.mul_one, h1, sub_zero]

lemma QP_zero (e : RefVecs dims) (he : e.IsUnit) (k : ι) : Qproj e k * Pproj e k = 0 := by
  unfold Qproj Pproj
  rw [siteOp_mul', Qloc_mul_Ploc _ (he k)]
  ext x y; simp [siteOp]

lemma PQ_zero (e : RefVecs dims) (he : e.IsUnit) (k : ι) : Pproj e k * Qproj e k = 0 := by
  unfold Qproj Pproj
  rw [siteOp_mul', Ploc_mul_Qloc _ (he k)]
  ext x y; simp [siteOp]

lemma sandwich (e : RefVecs dims) (he : e.IsUnit) (C : Finset ι) (O : Op dims) (Z : Finset ι)
    (hO : IsSupportedOn O Z) (S T : Finset ι) (k : ι) (hk : k ∈ C) (hkZ : k ∉ Z)
    (hST : (k ∈ S ∧ k ∉ T) ∨ (k ∉ S ∧ k ∈ T)) :
    sectorProj e C S * O * sectorProj e C T = 0 := by
  have hQ : O * Qproj e k = Qproj e k * O := supported_comm O Z hO k hkZ _
  have hP : O * Pproj e k = Pproj e k * O := supported_comm O Z hO k hkZ _
  rcases hST with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← sector_mul_Q' e he C S k hk h1, ← P_mul_sector e he C T k hk h2]
    calc sectorProj e C S * Qproj e k * O * (Pproj e k * sectorProj e C T)
        = sectorProj e C S * (Qproj e k * O) * Pproj e k * sectorProj e C T := by
          simp only [Matrix.mul_assoc]
      _ = sectorProj e C S * O * (Qproj e k * Pproj e k) * sectorProj e C T := by
          rw [← hQ]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [QP_zero e he k]; simp
  · rw [← sector_mul_P e he C S k hk h1, ← Q_mul_sector' e he C T k hk h2]
    calc sectorProj e C S * Pproj e k * O * (Qproj e k * sectorProj e C T)
        = sectorProj e C S * (Pproj e k * O) * Qproj e k * sectorProj e C T := by
          simp only [Matrix.mul_assoc]
      _ = sectorProj e C S * O * (Pproj e k * Qproj e k) * sectorProj e C T := by
          rw [← hP]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [PQ_zero e he k]; simp

lemma loc_op (e : RefVecs dims) (he : e.IsUnit) (C : Finset ι) (O : Op dims) (Z : Finset ι)
    (hO : IsSupportedOn O Z) (hZ : Z.card ≤ 2) (m : ℕ) :
    piGt e C (m + 2) * O * piLe e C m = 0 := by
  rw [piGt_eq, piLe_eq]
  unfold secF
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro S hS
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro T hT
  simp only [Finset.mem_filter, Finset.mem_powerset] at hS hT
  -- find k ∈ S \ T outside Z
  have hcard : Z.card < (S \ T).card := by
    have h1 : S.card ≤ (S \ T).card + T.card := by
      have := Finset.card_le_card_sdiff_add_card (s := S) (t := T)
      omega
    omega
  have : ¬ (S \ T) ⊆ Z := fun h => absurd (Finset.card_le_card h) (by omega)
  rw [Finset.not_subset] at this
  obtain ⟨k, hk1, hk2⟩ := this
  have hkS := (Finset.mem_sdiff.mp hk1).1
  have hkT := (Finset.mem_sdiff.mp hk1).2
  exact sandwich e he C O Z hO S T k (hS.1 hkS) hk2 (Or.inl ⟨hkS, hkT⟩)

lemma gt_le_zero (e : RefVecs dims) (he : e.IsUnit) (C : Finset ι) (m m' : ℕ) (h : m ≤ m') :
    piGt e C m' * piLe e C m = 0 := by
  rw [piGt_eq, piLe_eq, secF_mul e he C _ _ (Finset.filter_subset _ _) (Finset.filter_subset _ _)]
  have : (C.powerset.filter fun S => ¬ S.card ≤ m') ∩ (C.powerset.filter fun S => S.card ≤ m) = ∅ := by
    ext S; simp only [Finset.mem_inter, Finset.mem_filter, Finset.notMem_empty, iff_false]
    intro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; omega
  rw [this]; unfold secF; simp

lemma le_add_gt (e : RefVecs dims) (C : Finset ι) (m : ℕ) : piLe e C m + piGt e C m = 1 := by
  unfold piGt; abel

/-- `v` has at most `m` deviations in `C`. -/
def SuppLe (e : RefVecs dims) (C : Finset ι) (m : ℕ) (v : Cfg dims → ℂ) : Prop := piGt e C m *ᵥ v = 0

lemma suppLe_eq (e : RefVecs dims) (C : Finset ι) (m : ℕ) (v : Cfg dims → ℂ) (hv : SuppLe e C m v) :
    piLe e C m *ᵥ v = v := by
  have h := congrArg (fun M => M *ᵥ v) (le_add_gt e C m)
  simp only [Matrix.add_mulVec, Matrix.one_mulVec] at h
  unfold SuppLe at hv
  rw [hv, add_zero] at h
  exact h

lemma suppLe_mono (e : RefVecs dims) (he : e.IsUnit) (C : Finset ι) (m m' : ℕ) (h : m ≤ m')
    (v : Cfg dims → ℂ) (hv : SuppLe e C m v) : SuppLe e C m' v := by
  unfold SuppLe
  rw [← suppLe_eq e C m v hv, Matrix.mulVec_mulVec, gt_le_zero e he C m m' h, Matrix.zero_mulVec]

lemma suppLe_add (e : RefVecs dims) (C : Finset ι) (m : ℕ) (v w : Cfg dims → ℂ)
    (hv : SuppLe e C m v) (hw : SuppLe e C m w) : SuppLe e C m (v + w) := by
  unfold SuppLe at *; rw [Matrix.mulVec_add, hv, hw, add_zero]

lemma suppLe_sub (e : RefVecs dims) (C : Finset ι) (m : ℕ) (v w : Cfg dims → ℂ)
    (hv : SuppLe e C m v) (hw : SuppLe e C m w) : SuppLe e C m (v - w) := by
  unfold SuppLe at *; rw [Matrix.mulVec_sub, hv, hw, sub_zero]

lemma suppLe_smul (e : RefVecs dims) (C : Finset ι) (m : ℕ) (c : ℂ) (v : Cfg dims → ℂ)
    (hv : SuppLe e C m v) : SuppLe e C m (c • v) := by
  unfold SuppLe at *; rw [Matrix.mulVec_smul, hv, smul_zero]

lemma suppLe_piLe (e : RefVecs dims) (he : e.IsUnit) (C : Finset ι) (m : ℕ) (v : Cfg dims → ℂ) :
    SuppLe e C m (piLe e C m *ᵥ v) := by
  unfold SuppLe; rw [Matrix.mulVec_mulVec, gt_le_zero e he C m m le_rfl, Matrix.zero_mulVec]

lemma loc_ham (e : RefVecs dims) (he : e.IsUnit) (C : Finset ι) (h : TwoLocal dims) (hh : h.IsValid)
    (E : ℝ) (m : ℕ) : piGt e C (m + 2) * (h.ham - (E : ℂ) • 1) * piLe e C m = 0 := by
  obtain ⟨hk1, _, hk2, _⟩ := hh
  unfold TwoLocal.ham
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, gt_le_zero e he C m (m + 2) (by omega), smul_zero,
    sub_zero]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  have h1 : ∑ i, piGt e C (m + 2) * h.h1 i * piLe e C m = 0 :=
    Finset.sum_eq_zero (fun i _ => loc_op e he C _ {i} (hk1 i).2 (by simp) m)
  have h2 : ∑ i, piGt e C (m + 2) * (∑ j ∈ (Finset.univ.filter fun j => j ≠ i), h.h2 i j) * piLe e C m = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro j hj
    have hij : i ≠ j := Ne.symm (Finset.mem_filter.mp hj).2
    exact loc_op e he C _ {i, j} (hk2 i j hij).2 (Finset.card_le_two) m
  rw [h1, h2, smul_zero, add_zero]

lemma suppLe_K (e : RefVecs dims) (he : e.IsUnit) (C : Finset ι) (h : TwoLocal dims) (hh : h.IsValid)
    (E : ℝ) (m : ℕ) (v : Cfg dims → ℂ) (hv : SuppLe e C m v) :
    SuppLe e C (m + 2) ((h.ham - (E : ℂ) • 1) *ᵥ v) := by
  unfold SuppLe
  rw [← suppLe_eq e C m v hv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, loc_ham e he C h hh E m,
    Matrix.zero_mulVec]

/-- Chebyshev polynomials of the first kind, as functions. -/
noncomputable def cheb : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, y => y
  | (n + 2), y => 2 * y * cheb (n + 1) y - cheb n y

lemma cheb_cos (n : ℕ) (φ : ℝ) : cheb n (Real.cos φ) = Real.cos (n * φ) := by
  have key : ∀ n, cheb n (Real.cos φ) = Real.cos (n * φ) ∧
      cheb (n + 1) (Real.cos φ) = Real.cos ((n + 1 : ℕ) * φ) := by
    intro n
    induction n with
    | zero => simp [cheb]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show 2 * Real.cos φ * cheb (k + 1) (Real.cos φ) - cheb k (Real.cos φ) = _
      rw [ih.1, ih.2]
      have e1 : ((k + 1 + 1 : ℕ) : ℝ) * φ = ((k + 1 : ℕ) : ℝ) * φ + φ := by push_cast; ring
      have e2 : (k : ℝ) * φ = ((k + 1 : ℕ) : ℝ) * φ - φ := by push_cast; ring
      rw [e1, e2, Real.cos_add, Real.cos_sub]
      ring
  exact (key n).1

lemma cheb_abs_le (n : ℕ) (y : ℝ) (hy1 : -1 ≤ y) (hy2 : y ≤ 1) : |cheb n y| ≤ 1 := by
  rw [← Real.cos_arccos hy1 hy2, cheb_cos]
  exact Real.abs_cos_le_one _

lemma cheb_z (n : ℕ) (z : ℝ) (hz : z ≠ 0) : cheb n ((z + z⁻¹) / 2) = (z ^ n + z⁻¹ ^ n) / 2 := by
  have key : ∀ n, cheb n ((z + z⁻¹) / 2) = (z ^ n + z⁻¹ ^ n) / 2 ∧
      cheb (n + 1) ((z + z⁻¹) / 2) = (z ^ (n + 1) + z⁻¹ ^ (n + 1)) / 2 := by
    intro n
    induction n with
    | zero => simp [cheb]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show 2 * ((z + z⁻¹) / 2) * cheb (k + 1) ((z + z⁻¹) / 2) - cheb k ((z + z⁻¹) / 2) = _
      rw [ih.1, ih.2]
      have hzw : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
      linear_combination ((z⁻¹ ^ k + z ^ k) / 2) * hzw
  exact (key n).1

/-- Matrix Chebyshev recursion. -/
noncomputable def chebM {κ : Type*} [Fintype κ] [DecidableEq κ] (L : Matrix κ κ ℂ) : ℕ → Matrix κ κ ℂ
  | 0 => 1
  | 1 => L
  | (n + 2) => (2 : ℂ) • (L * chebM L (n + 1)) - chebM L n

lemma chebM_diag {κ : Type*} [Fintype κ] [DecidableEq κ] (U : Matrix κ κ ℂ) (hU : Uᴴ * U = 1)
    (hU' : U * Uᴴ = 1) (d : κ → ℝ) (n : ℕ) :
    chebM (U * Matrix.diagonal (fun a => ((d a : ℝ) : ℂ)) * Uᴴ) n =
      U * Matrix.diagonal (fun a => ((cheb n (d a) : ℝ) : ℂ)) * Uᴴ := by
  have key : ∀ n, chebM (U * Matrix.diagonal (fun a => ((d a : ℝ) : ℂ)) * Uᴴ) n =
      U * Matrix.diagonal (fun a => ((cheb n (d a) : ℝ) : ℂ)) * Uᴴ ∧
      chebM (U * Matrix.diagonal (fun a => ((d a : ℝ) : ℂ)) * Uᴴ) (n + 1) =
      U * Matrix.diagonal (fun a => ((cheb (n + 1) (d a) : ℝ) : ℂ)) * Uᴴ := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · show (1 : Matrix κ κ ℂ) = _
        simp only [cheb, Complex.ofReal_one]
        rw [Matrix.diagonal_one, Matrix.mul_one, hU']
      · show U * Matrix.diagonal (fun a => ((d a : ℝ) : ℂ)) * Uᴴ = _
        simp only [cheb]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show (2 : ℂ) • ((U * Matrix.diagonal (fun a => ((d a : ℝ) : ℂ)) * Uᴴ) *
        chebM (U * Matrix.diagonal (fun a => ((d a : ℝ) : ℂ)) * Uᴴ) (k + 1)) -
        chebM (U * Matrix.diagonal (fun a => ((d a : ℝ) : ℂ)) * Uᴴ) k = _
      rw [ih.1, ih.2, diag_mul_diag U hU]
      have e : ∀ (f g : κ → ℂ), (2 : ℂ) • (U * Matrix.diagonal f * Uᴴ) - U * Matrix.diagonal g * Uᴴ =
          U * Matrix.diagonal (fun a => 2 * f a - g a) * Uᴴ := by
        intro f g
        have hd : (Matrix.diagonal fun a => 2 * f a - g a) = (2 : ℂ) • Matrix.diagonal f - Matrix.diagonal g := by
          ext i j
          by_cases hij : i = j
          · subst hij; simp
          · simp [Matrix.diagonal_apply_ne _ hij]
        rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [e]
      congr 2
      funext a
      simp only [cheb]
      push_cast
      ring
  exact (key n).1

lemma log_ratio_ge (s : ℝ) (h0 : 0 ≤ s) (h1 : s < 1) : 2 * s ≤ Real.log ((1 + s) / (1 - s)) := by
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one (x := s) (abs_lt.mpr ⟨by linarith, h1⟩)
  have := le_hasSum hs 0 (fun j _ => by positivity)
  simp only [Nat.cast_zero, mul_zero, zero_add, div_one, mul_one, pow_one] at this
  rw [Real.log_div (by linarith) (by linarith)]
  linarith

lemma exp_le_zpow (s : ℝ) (h0 : 0 ≤ s) (h1 : s < 1) (r : ℕ) :
    Real.exp (2 * r * s) ≤ ((1 + s) / (1 - s)) ^ r := by
  have hz : 0 < (1 + s) / (1 - s) := div_pos (by linarith) (by linarith)
  have h2 : Real.exp (2 * s) ≤ (1 + s) / (1 - s) := by
    rw [← Real.exp_log hz]; exact Real.exp_le_exp.mpr (log_ratio_ge s h0 h1)
  calc Real.exp (2 * r * s) = Real.exp (2 * s) ^ r := by
        rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ ((1 + s) / (1 - s)) ^ r := pow_le_pow_left₀ (Real.exp_pos _).le h2 r

lemma chebM_supp (e : RefVecs dims) (he : e.IsUnit) (C : Finset ι) (L : Op dims)
    (hL : ∀ m v, SuppLe e C m v → SuppLe e C (m + 2) (L *ᵥ v)) (m : ℕ) (v : Cfg dims → ℂ)
    (hv : SuppLe e C m v) (n : ℕ) : SuppLe e C (m + 2 * n) (chebM L n *ᵥ v) := by
  have key : ∀ n, SuppLe e C (m + 2 * n) (chebM L n *ᵥ v) ∧
      SuppLe e C (m + 2 * (n + 1)) (chebM L (n + 1) *ᵥ v) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · show SuppLe e C (m + 2 * 0) ((1 : Op dims) *ᵥ v)
        rw [Matrix.one_mulVec]; simpa using hv
      · show SuppLe e C (m + 2 * (0 + 1)) (L *ᵥ v)
        simpa using hL m v hv
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show SuppLe e C (m + 2 * (k + 1 + 1)) (((2 : ℂ) • (L * chebM L (k + 1)) - chebM L k) *ᵥ v)
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
      apply suppLe_sub
      · apply suppLe_smul
        have := hL _ _ ih.2
        rwa [show m + 2 * (k + 1) + 2 = m + 2 * (k + 1 + 1) by ring] at this
      · exact suppLe_mono e he C _ _ (by omega) _ ih.1
  exact (key n).1

lemma nsq_U_mulVec {κ : Type*} [Fintype κ] [DecidableEq κ] (U : Matrix κ κ ℂ) (hU : Uᴴ * U = 1)
    (x : κ → ℂ) : nsq (U *ᵥ x) = nsq x := by
  have := nsq_unitary Uᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact hU) x
  rwa [Matrix.conjTranspose_conjTranspose] at this

lemma spec_bound {κ : Type*} [Fintype κ] [DecidableEq κ] (U : Matrix κ κ ℂ) (hU : Uᴴ * U = 1)
    (hU' : U * Uᴴ = 1) (f : κ → ℝ) (η : κ → ℂ) (B : ℝ) (hB : ∀ a, (Uᴴ *ᵥ η) a ≠ 0 → |f a| ≤ B) :
    nsq ((U * Matrix.diagonal (fun a => ((f a : ℝ) : ℂ)) * Uᴴ) *ᵥ η) ≤ B ^ 2 * nsq η := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, nsq_U_mulVec U hU, ← nsq_unitary U hU' η]
  unfold nsq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun a _ => ?_)
  rw [Matrix.mulVec_diagonal, Complex.normSq_mul, Complex.normSq_ofReal]
  by_cases ha : (Uᴴ *ᵥ η) a = 0
  · rw [ha]; simp
  · have h1 := hB a ha
    have h2 : f a * f a ≤ B ^ 2 := by
      have := abs_le.mp h1
      nlinarith [abs_nonneg (f a)]
    exact mul_le_mul_of_nonneg_right h2 (Complex.normSq_nonneg _)

section Eig

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma nsq_uvec {M : Matrix κ κ ℂ} (hM : M.IsHermitian) (a : κ) : nsq (uvec hM a) = 1 := by
  unfold uvec
  rw [nsq_U_mulVec _ (star_mul_U hM)]
  unfold nsq
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma nsq_zero_imp (w : κ → ℂ) (h : nsq w = 0) : w = 0 := by
  unfold nsq at h
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (w j))).mp h i
    (Finset.mem_univ _)
  exact Complex.normSq_eq_zero.mp this

lemma eig_dich (H : Matrix κ κ ℂ) (Ω : κ → ℂ) (E Δ : ℝ) (hΩ : IsGappedGroundState H Ω E Δ) (hΔ : 0 < Δ)
    (hKH : (H - (E : ℂ) • 1).IsHermitian) (a : κ) :
    Δ ≤ hKH.eigenvalues a ∨ ∀ η, cip Ω η = 0 → cip (uvec hKH a) η = 0 := by
  obtain ⟨hΩn, hΩe, hgap⟩ := hΩ
  set K := H - (E : ℂ) • 1 with hK
  set u := uvec hKH a with hu
  set la := hKH.eigenvalues a with hla
  have hKu : K *ᵥ u = ((la : ℝ) : ℂ) • u := M_uvec hKH a
  have hnu : nsq u = 1 := nsq_uvec hKH a
  have hKΩ : K *ᵥ Ω = 0 := by
    rw [hK, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hΩe, sub_self]
  have hnΩ : nsq Ω = 1 := by rw [← vnorm_sq_nsq, hΩn]; norm_num
  set c := cip Ω u with hc
  have h1 : (la : ℂ) * c = 0 := by
    have e1 : cip Ω (K *ᵥ u) = (la : ℂ) * c := by rw [hKu, cip_smul_right]
    have e2 : cip Ω (K *ᵥ u) = 0 := by rw [cip_mulVec, hKH.eq, hKΩ]; simp [cip]
    rw [← e1, e2]
  by_cases hc0 : c = 0
  · left
    have hg := hgap u hc0
    rw [vnorm_sq_nsq, hnu, mul_one] at hg
    have : (expect K u).re = la := by
      unfold expect; rw [← cip_eq_inner, hKu, cip_smul_right, cip_self, hnu]; simp
    rw [← this]; exact hg
  · right
    have hla0 : (la : ℂ) = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact h
      · exact absurd h hc0
    set w := u - c • Ω with hw
    have hwΩ : cip Ω w = 0 := by
      rw [hw, cip_sub_right, cip_smul_right, cip_self, hnΩ]; simp [hc]
    have hKw : K *ᵥ w = 0 := by
      rw [hw, Matrix.mulVec_sub, Matrix.mulVec_smul, hKΩ, smul_zero, sub_zero, hKu, hla0, zero_smul]
    have hg := hgap w hwΩ
    have : (expect K w).re = 0 := by
      unfold expect; rw [← cip_eq_inner, hKw]; simp [cip]
    rw [this, vnorm_sq_nsq] at hg
    have hnw : nsq w = 0 := by
      have := nsq_nonneg w
      nlinarith
    have hw0 : w = 0 := nsq_zero_imp w hnw
    have hu' : u = c • Ω := by
      have := congrArg (fun x => x + c • Ω) hw0
      simp only [hw, sub_add_cancel, zero_add] at this
      exact this
    intro η hη
    rw [hu', cip_smul_left, hη, mul_zero]

lemma eig_le (H : Matrix κ κ ℂ) (Ω : κ → ℂ) (E Δ : ℝ) (hΩ : IsGappedGroundState H Ω E Δ)
    (hKH : (H - (E : ℂ) • 1).IsHermitian) (a : κ) :
    hKH.eigenvalues a ≤ 2 * opNorm H := by
  obtain ⟨hΩn, hΩe, _⟩ := hΩ
  set u := uvec hKH a with hu
  have hKu : (H - (E : ℂ) • 1) *ᵥ u = ((hKH.eigenvalues a : ℝ) : ℂ) • u := M_uvec hKH a
  have hnu : nsq u = 1 := nsq_uvec hKH a
  have hvu : vnorm u = 1 := by rw [vnorm_eq_sqrt, hnu, Real.sqrt_one]
  have e1 : (cip u ((H - (E : ℂ) • 1) *ᵥ u)).re = hKH.eigenvalues a := by
    rw [hKu, cip_smul_right, cip_self, hnu]; simp
  have e2 : (cip u ((H - (E : ℂ) • 1) *ᵥ u)).re = (cip u (H *ᵥ u)).re - E := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, cip_sub_right, cip_smul_right,
      cip_self, hnu]; simp
  have b1 : (cip u (H *ᵥ u)).re ≤ opNorm H := by
    refine le_trans (Complex.re_le_norm _) (le_trans (norm_cip_le' _ _) ?_)
    rw [hvu, one_mul]
    refine le_trans (vnorm_mulVec_le' _ _) ?_
    rw [hvu, mul_one]
  have hnΩ : nsq Ω = 1 := by rw [← vnorm_sq_nsq, hΩn]; norm_num
  have b2 : -opNorm H ≤ E := by
    have eE : (cip Ω (H *ᵥ Ω)).re = E := by
      rw [hΩe, cip_smul_right, cip_self, hnΩ]; simp
    have : ‖cip Ω (H *ᵥ Ω)‖ ≤ opNorm H := by
      refine le_trans (norm_cip_le' _ _) ?_
      rw [hΩn, one_mul]
      refine le_trans (vnorm_mulVec_le' _ _) ?_
      rw [hΩn, mul_one]
    have := Complex.abs_re_le_norm (cip Ω (H *ᵥ Ω))
    rw [eE] at this
    have := abs_le.mp (le_trans this (by assumption))
    linarith
  linarith

end Eig

lemma ham_norm {D ℓ d : ℕ} (bc : BC) (α J μ0 gbar : ℝ) (hJ : 0 ≤ J) (hμ0 : 1 ≤ μ0)
    (h : TwoLocal (microDims D ℓ d)) (hkac : KacPairBound bc α J μ0 h)
    (hloc : LocalEnergyBound bc α J μ0 gbar h) :
    opNorm h.ham ≤ (nSites D ℓ : ℝ) * gbar := by
  have hrow : ∀ i, opNorm (h.h1 i) + ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), opNorm (h.h2 i j) ≤ gbar := by
    intro i
    have hs : ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), opNorm (h.h2 i j) ≤ J * kacRowSum bc α μ0 i := by
      unfold kacRowSum
      rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hij : i ≠ j := Ne.symm (Finset.mem_filter.mp hj).2
      refine le_trans (hkac i j hij) (le_of_eq ?_)
      rw [Real.rpow_neg (Nat.cast_nonneg _)]
      ring
    have := hloc i i
    linarith
  unfold TwoLocal.ham
  refine le_trans (opN_add _ _) ?_
  rw [opN_smul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [hhalf]
  have h1 := opN_sum Finset.univ h.h1
  have h2 : opNorm (∑ i, ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), h.h2 i j) ≤
      ∑ i, ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), opNorm (h.h2 i j) :=
    le_trans (opN_sum _ _) (Finset.sum_le_sum (fun i _ => opN_sum _ _))
  have h3 : 0 ≤ ∑ i, ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), opNorm (h.h2 i j) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => opN_nonneg _))
  have h4 : ∑ i, opNorm (h.h1 i) + ∑ i, ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), opNorm (h.h2 i j) ≤
      (nSites D ℓ : ℝ) * gbar := by
    rw [← Finset.sum_add_distrib]
    calc ∑ i, (opNorm (h.h1 i) + ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), opNorm (h.h2 i j))
        ≤ ∑ _i : Site D ℓ, gbar := Finset.sum_le_sum (fun i _ => hrow i)
      _ = (nSites D ℓ : ℝ) * gbar := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        congr 1
        simp [nSites, Fintype.card_fin]
  nlinarith

lemma sector_proj (e : RefVecs dims) (he : e.IsUnit) (C S : Finset ι) (hS : S ⊆ C) :
    IsOrthProj (sectorProj e C S) :=
  ⟨sector_herm e C S, by rw [sector_mul e he C S S hS hS, if_pos rfl]⟩

lemma devNum_sector (e : RefVecs dims) (he : e.IsUnit) (C S : Finset ι) (hS : S ⊆ C) :
    devNum e C * sectorProj e C S = (S.card : ℂ) • sectorProj e C S := by
  unfold devNum
  rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun i hi => Q_mul_sector e he C S i hi)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]
  rw [← Nat.cast_smul_eq_nsmul ℂ]

lemma cip_secF (e : RefVecs dims) (he : e.IsUnit) (C : Finset ι) (F : Finset (Finset ι))
    (hF : F ⊆ C.powerset) (v : Cfg dims → ℂ) :
    nsq (secF e C F *ᵥ v) = ∑ S ∈ F, nsq (sectorProj e C S *ᵥ v) := by
  have h1 := cip_proj _ (secF_proj e he C F hF) v
  have h2 : cip v (secF e C F *ᵥ v) = ∑ S ∈ F, cip v (sectorProj e C S *ᵥ v) := by
    unfold secF
    rw [Matrix.sum_mulVec]
    unfold cip
    simp only [Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [h2] at h1
  have h3 := congrArg Complex.re h1
  rw [Complex.re_sum, Complex.ofReal_re] at h3
  rw [← h3]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  rw [cip_proj _ (sector_proj e he C S (Finset.mem_powerset.mp (hF hS)))]
  simp

lemma markov (e : RefVecs dims) (he : e.IsUnit) (C : Finset ι) (Ω : Cfg dims → ℂ) (m : ℕ) :
    ((m : ℝ) + 1) * nsq (piGt e C m *ᵥ Ω) ≤ (expect (devNum e C) Ω).re := by
  have hdev : devNum e C = ∑ S ∈ C.powerset, (S.card : ℂ) • sectorProj e C S := by
    conv_lhs => rw [← Matrix.mul_one (devNum e C), ← sector_sum e C]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun S hS => devNum_sector e he C S (Finset.mem_powerset.mp hS))
  have hexp : (expect (devNum e C) Ω).re = ∑ S ∈ C.powerset, (S.card : ℝ) * nsq (sectorProj e C S *ᵥ Ω) := by
    unfold expect
    rw [hdev, ← cip_eq_inner, Matrix.sum_mulVec]
    have : cip Ω (∑ S ∈ C.powerset, ((S.card : ℂ) • sectorProj e C S) *ᵥ Ω) =
        ∑ S ∈ C.powerset, cip Ω (((S.card : ℂ) • sectorProj e C S) *ᵥ Ω) := by
      unfold cip
      simp only [Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [this, Complex.re_sum]
    refine Finset.sum_congr rfl (fun S hS => ?_)
    rw [Matrix.smul_mulVec, cip_smul_right,
      cip_proj _ (sector_proj e he C S (Finset.mem_powerset.mp hS))]
    simp
  rw [hexp, piGt_eq, cip_secF e he C _ (Finset.filter_subset _ _), Finset.mul_sum]
  calc ∑ S ∈ C.powerset.filter (fun S => ¬ S.card ≤ m), ((m : ℝ) + 1) * nsq (sectorProj e C S *ᵥ Ω)
      ≤ ∑ S ∈ C.powerset.filter (fun S => ¬ S.card ≤ m), (S.card : ℝ) * nsq (sectorProj e C S *ᵥ Ω) := by
        refine Finset.sum_le_sum (fun S hS => ?_)
        have h1 : ¬ S.card ≤ m := (Finset.mem_filter.mp hS).2
        have h2 : (m : ℝ) + 1 ≤ S.card := by exact_mod_cast (by omega : m + 1 ≤ S.card)
        exact mul_le_mul_of_nonneg_right h2 (nsq_nonneg _)
    _ ≤ ∑ S ∈ C.powerset, (S.card : ℝ) * nsq (sectorProj e C S *ᵥ Ω) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro S _ _
        exact mul_nonneg (Nat.cast_nonneg _) (nsq_nonneg _)

lemma chebM_eigvec {κ : Type*} [Fintype κ] [DecidableEq κ] (L : Matrix κ κ ℂ) (v : κ → ℂ) (y : ℝ)
    (hv : L *ᵥ v = ((y : ℝ) : ℂ) • v) (n : ℕ) : chebM L n *ᵥ v = ((cheb n y : ℝ) : ℂ) • v := by
  have key : ∀ n, chebM L n *ᵥ v = ((cheb n y : ℝ) : ℂ) • v ∧
      chebM L (n + 1) *ᵥ v = ((cheb (n + 1) y : ℝ) : ℂ) • v := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · show (1 : Matrix κ κ ℂ) *ᵥ v = _
        simp [cheb]
      · show L *ᵥ v = _
        simp only [cheb]; exact hv
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show ((2 : ℂ) • (L * chebM L (k + 1)) - chebM L k) *ᵥ v = _
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ih.2, Matrix.mulVec_smul, hv, ih.1]
      simp only [cheb, smul_smul]
      rw [← sub_smul]
      congr 1
      push_cast
      ring
  exact (key n).1

lemma diag_comb {κ : Type*} [Fintype κ] [DecidableEq κ] (U : Matrix κ κ ℂ) (a b : ℂ) (d1 d2 : κ → ℂ) :
    a • (U * Matrix.diagonal d1 * Uᴴ) + b • (U * Matrix.diagonal d2 * Uᴴ) =
      U * Matrix.diagonal (fun i => a * d1 i + b * d2 i) * Uᴴ := by
  have hd : (Matrix.diagonal fun i => a * d1 i + b * d2 i) = a • Matrix.diagonal d1 + b • Matrix.diagonal d2 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]

lemma diag_comb_sub {κ : Type*} [Fintype κ] [DecidableEq κ] (U : Matrix κ κ ℂ) (a b : ℂ) (d1 d2 : κ → ℂ) :
    a • (U * Matrix.diagonal d1 * Uᴴ) - b • (U * Matrix.diagonal d2 * Uᴴ) =
      U * Matrix.diagonal (fun i => a * d1 i - b * d2 i) * Uᴴ := by
  have := diag_comb U a (-b) d1 d2
  rw [neg_smul, ← sub_eq_add_neg] at this
  rw [this]
  congr 2
  funext i
  ring

lemma diag_smul' {κ : Type*} [Fintype κ] [DecidableEq κ] (U : Matrix κ κ ℂ) (a : ℂ) (d : κ → ℂ) :
    a • (U * Matrix.diagonal d * Uᴴ) = U * Matrix.diagonal (fun i => a * d i) * Uᴴ := by
  have := diag_comb U a 0 d d
  simp only [zero_smul, add_zero, zero_mul] at this
  exact this

end A4L5


namespace A4P2

open A4CL6 A4CL7 A4CL3 A4P6 A4L5

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {dims : ι → ℕ}

lemma update_glue (i : ι) (s a : Fin (dims i)) (b : (j : {j : ι // j ≠ i}) → Fin (dims j)) :
    Function.update (glue1 i s b) i a = glue1 i a b := by
  funext j
  by_cases hj : j = i
  · subst hj; rw [Function.update_self, glue1_at]
  · rw [Function.update_of_ne hj, glue1_ne i s b j hj, glue1_ne i a b j hj]

/-- Kraus operators of the partial expectation. -/
noncomputable def Vop (e : RefVecs dims) (i : ι) (s : Fin (dims i)) : Op dims :=
  siteOp i (Matrix.of fun a b => e i a * if b = s then 1 else 0)

lemma siteOp_apply_glue (i : ι) (u : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) (s t : Fin (dims i))
    (b c : (j : {j : ι // j ≠ i}) → Fin (dims j)) :
    siteOp i u (glue1 i s b) (glue1 i t c) = if b = c then u s t else 0 := by
  simp only [siteOp]
  by_cases hbc : b = c
  · rw [if_pos ((glue1_cond i s t b c).mpr hbc), if_pos hbc, glue1_at, glue1_at]
  · rw [if_neg (fun h => hbc ((glue1_cond i s t b c).mp h)), if_neg hbc]

lemma glue1_self (i : ι) (x : Cfg dims) : glue1 i (x i) (fun j => x j) = x := by
  funext j
  by_cases hj : j = i
  · subst hj; rw [glue1_at]
  · rw [glue1_ne _ _ _ _ hj]

lemma Vop_apply (e : RefVecs dims) (i : ι) (s a t : Fin (dims i)) (b c : (j : {j : ι // j ≠ i}) → Fin (dims j)) :
    Vop e i s (glue1 i a b) (glue1 i t c) = if b = c then e i a * (if t = s then 1 else 0) else 0 := by
  unfold Vop
  rw [siteOp_apply_glue]
  simp

lemma Emap_eq (e : RefVecs dims) (i : ι) (Φ : Op dims) :
    Emap e i Φ = ∑ s, (Vop e i s)ᴴ * Φ * Vop e i s := by
  ext x y
  rw [Matrix.sum_apply, ← glue1_self i x, ← glue1_self i y]
  set sx := x i
  set bx : (j : {j : ι // j ≠ i}) → Fin (dims j) := fun j => x j
  set sy := y i
  set by' : (j : {j : ι // j ≠ i}) → Fin (dims j) := fun j => y j
  have hterm : ∀ s, ((Vop e i s)ᴴ * Φ * Vop e i s) (glue1 i sx bx) (glue1 i sy by') =
      (if sx = s then 1 else 0) * (if sy = s then 1 else 0) *
        ∑ b, ∑ a, star (e i a) * Φ (glue1 i a bx) (glue1 i b by') * e i b := by
    intro s
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [sum_cfg i]
    have inner : ∀ (t : Fin (dims i)) (c : (j : {j : ι // j ≠ i}) → Fin (dims j)),
        (∑ w, star (Vop e i s w (glue1 i sx bx)) * Φ w (glue1 i t c)) =
          (if sx = s then 1 else 0) * ∑ a, star (e i a) * Φ (glue1 i a bx) (glue1 i t c) := by
      intro t c
      rw [sum_cfg i, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_eq_single bx]
      · rw [Vop_apply, if_pos rfl]
        split_ifs <;> simp
      · intro c' _ hc'
        rw [Vop_apply, if_neg hc']; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [inner]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_eq_single by']
    · rw [Vop_apply, if_pos rfl]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      split_ifs <;> ring
    · intro c' _ hc'
      rw [Vop_apply, if_neg hc']; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hterm]
  rw [← Finset.sum_mul]
  have hs : ∑ s, ((if sx = s then (1 : ℂ) else 0) * (if sy = s then 1 else 0)) = if sx = sy then 1 else 0 := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  rw [hs]
  unfold Emap
  simp only [glue1_at, update_glue]
  split_ifs
  · rw [one_mul, Finset.sum_comm]
  · simp

lemma siteOp_sum' {β : Type*} (i : ι) (t : Finset β) (u : β → Matrix (Fin (dims i)) (Fin (dims i)) ℂ) :
    siteOp i (∑ s ∈ t, u s) = ∑ s ∈ t, siteOp i (u s) := by
  ext x y
  simp only [siteOp, Matrix.sum_apply]
  split_ifs <;> simp

lemma siteOp_smul' (i : ι) (c : ℂ) (u : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) :
    siteOp i (c • u) = c • siteOp (dims := dims) i u := by
  ext x y
  simp only [siteOp, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

lemma VV (e : RefVecs dims) (he : e.IsUnit) (i : ι) : ∑ s, (Vop e i s)ᴴ * Vop e i s = (1 : Op dims) := by
  unfold Vop
  simp only [siteOp_ct, siteOp_mul']
  rw [← siteOp_sum']
  have : (∑ s : Fin (dims i), (Matrix.of fun a b => e i a * if b = s then (1 : ℂ) else 0)ᴴ *
      (Matrix.of fun a b => e i a * if b = s then (1 : ℂ) else 0)) = 1 := by
    have hu := unit_sum (e i) (he i)
    ext a b
    rw [Matrix.sum_apply]
    have h1 : ∀ s : Fin (dims i), ((Matrix.of fun a b => e i a * if b = s then (1 : ℂ) else 0)ᴴ *
        (Matrix.of fun a b => e i a * if b = s then (1 : ℂ) else 0)) a b =
        (if a = s then 1 else 0) * (if b = s then 1 else 0) := by
      intro s
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      calc ∑ c, star (e i c * if a = s then (1 : ℂ) else 0) * (e i c * if b = s then 1 else 0)
          = (∑ c, star (e i c) * e i c) * ((if a = s then 1 else 0) * (if b = s then 1 else 0)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun c _ => ?_)
            split_ifs <;> simp [star_mul] <;> ring
        _ = (if a = s then 1 else 0) * (if b = s then 1 else 0) := by rw [hu, one_mul]
    rw [Finset.sum_congr rfl (fun s _ => h1 s)]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [Matrix.one_apply]
  rw [this, siteOp_one]

lemma Emap_bil (e : RefVecs dims) (i : ι) (Φ : Op dims) (u w : Cfg dims → ℂ) :
    cip u (Emap e i Φ *ᵥ w) = ∑ s, cip (Vop e i s *ᵥ u) (Φ *ᵥ (Vop e i s *ᵥ w)) := by
  rw [Emap_eq, Matrix.sum_mulVec]
  have : cip u (∑ s, ((Vop e i s)ᴴ * Φ * Vop e i s) *ᵥ w) = ∑ s, cip u (((Vop e i s)ᴴ * Φ * Vop e i s) *ᵥ w) := by
    unfold cip; simp only [Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  rw [this]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cip_mulVec, Matrix.conjTranspose_conjTranspose]

lemma Emap_norm (e : RefVecs dims) (he : e.IsUnit) (i : ι) (Φ : Op dims) :
    opNorm (Emap e i Φ) ≤ opNorm Φ := by
  have hsq : ∀ v : Cfg dims → ℂ, ∑ s, vnorm (Vop e i s *ᵥ v) ^ 2 = vnorm v ^ 2 := by
    intro v
    simp only [vnorm_sq_nsq, nsq_eq_re]
    rw [← Complex.re_sum]
    have : ∑ s, cip (Vop e i s *ᵥ v) (Vop e i s *ᵥ v) = cip v ((∑ s, (Vop e i s)ᴴ * Vop e i s) *ᵥ v) := by
      have e1 : ∀ s, cip (Vop e i s *ᵥ v) (Vop e i s *ᵥ v) = cip v (((Vop e i s)ᴴ * Vop e i s) *ᵥ v) := by
        intro s
        rw [← Matrix.mulVec_mulVec, cip_mulVec v (Vop e i s)ᴴ, Matrix.conjTranspose_conjTranspose]
      rw [Finset.sum_congr rfl (fun s _ => e1 s), Matrix.sum_mulVec]
      unfold cip; simp only [Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [this, VV e he i, Matrix.one_mulVec]
  have hbil : ∀ u w : Cfg dims → ℂ, ‖cip u (Emap e i Φ *ᵥ w)‖ ≤ opNorm Φ * vnorm u * vnorm w := by
    intro u w
    rw [Emap_bil]
    refine le_trans (norm_sum_le _ _) ?_
    have h1 : ∀ s, ‖cip (Vop e i s *ᵥ u) (Φ *ᵥ (Vop e i s *ᵥ w))‖ ≤
        opNorm Φ * (vnorm (Vop e i s *ᵥ u) * vnorm (Vop e i s *ᵥ w)) := by
      intro s
      refine le_trans (norm_cip_le' _ _) ?_
      have := vnorm_mulVec_le' Φ (Vop e i s *ᵥ w)
      have h0 := vnorm_nonneg' (Vop e i s *ᵥ u)
      calc vnorm (Vop e i s *ᵥ u) * vnorm (Φ *ᵥ (Vop e i s *ᵥ w))
          ≤ vnorm (Vop e i s *ᵥ u) * (opNorm Φ * vnorm (Vop e i s *ᵥ w)) := mul_le_mul_of_nonneg_left this h0
        _ = _ := by ring
    refine le_trans (Finset.sum_le_sum (fun s _ => h1 s)) ?_
    rw [← Finset.mul_sum, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (opN_nonneg _)
    have hCS := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun s => vnorm (Vop e i s *ᵥ u))
      (fun s => vnorm (Vop e i s *ᵥ w))
    rw [hsq u, hsq w, Real.sqrt_sq (vnorm_nonneg' _), Real.sqrt_sq (vnorm_nonneg' _)] at hCS
    exact hCS
  show ‖Matrix.toEuclideanCLM (n := Cfg dims) (𝕜 := ℂ) (Emap e i Φ)‖ ≤ opNorm Φ
  refine ContinuousLinearMap.opNorm_le_bound _ (opN_nonneg _) (fun x => ?_)
  have hx : x = WithLp.toLp 2 (WithLp.ofLp x) := rfl
  rw [hx, Matrix.toEuclideanCLM_toLp, ← vnorm_eq_euclid', ← vnorm_eq_euclid']
  set v := WithLp.ofLp x
  have h := hbil (Emap e i Φ *ᵥ v) v
  rw [cip_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _), ← vnorm_sq_nsq] at h
  have hn := vnorm_nonneg' (Emap e i Φ *ᵥ v)
  rcases eq_or_lt_of_le hn with h0 | hpos
  · rw [← h0]; exact mul_nonneg (opN_nonneg _) (vnorm_nonneg' v)
  · have : vnorm (Emap e i Φ *ᵥ v) * vnorm (Emap e i Φ *ᵥ v) ≤
        vnorm (Emap e i Φ *ᵥ v) * (opNorm Φ * vnorm v) := by nlinarith
    exact le_of_mul_le_mul_left this hpos

lemma VP (e : RefVecs dims) (i : ι) (s : Fin (dims i)) : Vop e i s * Pproj e i = e i s • Pproj e i := by
  unfold Vop Pproj
  rw [siteOp_mul', ← siteOp_smul']
  congr 1
  ext a b
  simp only [Matrix.mul_apply, Matrix.of_apply, Ploc, CollectivityEntanglement.ketbra, Matrix.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single s]
  · simp; ring
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ s) h

lemma PVct (e : RefVecs dims) (i : ι) (s : Fin (dims i)) :
    Pproj e i * (Vop e i s)ᴴ = star (e i s) • Pproj e i := by
  have h := congrArg Matrix.conjTranspose (VP e i s)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, P_herm] at h
  exact h

lemma P_Emap_P (e : RefVecs dims) (he : e.IsUnit) (i : ι) (X : Op dims) :
    Pproj e i * Emap e i X * Pproj e i = Pproj e i * X * Pproj e i := by
  rw [Emap_eq, Finset.mul_sum, Finset.sum_mul]
  have : ∀ s, Pproj e i * ((Vop e i s)ᴴ * X * Vop e i s) * Pproj e i =
      (star (e i s) * e i s) • (Pproj e i * X * Pproj e i) := by
    intro s
    calc Pproj e i * ((Vop e i s)ᴴ * X * Vop e i s) * Pproj e i
        = (Pproj e i * (Vop e i s)ᴴ) * X * (Vop e i s * Pproj e i) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [PVct, VP, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Finset.sum_congr rfl (fun s _ => this s), ← Finset.sum_smul, unit_sum (e i) (he i), one_smul]

lemma siteOp_comm (l m : ι) (hlm : l ≠ m) (a : Matrix (Fin (dims l)) (Fin (dims l)) ℂ)
    (b : Matrix (Fin (dims m)) (Fin (dims m)) ℂ) :
    siteOp l a * siteOp m b = siteOp m b * siteOp l a := by
  rw [siteOp_eq, siteOp_eq, prodOp_mul, prodOp_mul]
  congr 1
  funext j
  by_cases hj : j = l
  · subst hj
    rw [Function.update_self, Function.update_of_ne hlm, Matrix.mul_one, Matrix.one_mul]
  · by_cases hjm : j = m
    · subst hjm
      rw [Function.update_self, Function.update_of_ne hj, Matrix.mul_one, Matrix.one_mul]
    · rw [Function.update_of_ne hj, Function.update_of_ne hjm, Matrix.one_mul]

lemma Pj_comm_V (e : RefVecs dims) (i j : ι) (hij : i ≠ j) (s : Fin (dims i)) :
    Pproj e j * Vop e i s = Vop e i s * Pproj e j := by
  unfold Pproj Vop
  exact siteOp_comm j i (Ne.symm hij) _ _

lemma Pj_comm_Vct (e : RefVecs dims) (i j : ι) (hij : i ≠ j) (s : Fin (dims i)) :
    Pproj e j * (Vop e i s)ᴴ = (Vop e i s)ᴴ * Pproj e j := by
  have h := congrArg Matrix.conjTranspose (Pj_comm_V e i j hij s)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, P_herm] at h
  exact h.symm

lemma Pj_Emap_Pj (e : RefVecs dims) (i j : ι) (hij : i ≠ j) (Y : Op dims) :
    Pproj e j * Emap e i Y * Pproj e j = Emap e i (Pproj e j * Y * Pproj e j) := by
  rw [Emap_eq, Emap_eq, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  calc Pproj e j * ((Vop e i s)ᴴ * Y * Vop e i s) * Pproj e j
      = (Pproj e j * (Vop e i s)ᴴ) * Y * (Vop e i s * Pproj e j) := by simp only [Matrix.mul_assoc]
    _ = ((Vop e i s)ᴴ * Pproj e j) * Y * (Pproj e j * Vop e i s) := by
        rw [Pj_comm_Vct e i j hij, Pj_comm_V e i j hij]
    _ = _ := by simp only [Matrix.mul_assoc]

lemma Emap_herm (e : RefVecs dims) (i : ι) (X : Op dims) : (Emap e i X)ᴴ = Emap e i Xᴴ := by
  rw [Emap_eq, Emap_eq, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma Emap_zero' (e : RefVecs dims) (i : ι) : Emap e i (0 : Op dims) = 0 := by
  rw [Emap_eq]; simp

lemma restrict_update (Z : Finset ι) (i : ι) (hi : i ∈ Z) (x : Cfg dims) (a : Fin (dims i)) :
    restrict Z (Function.update x i a) = Function.update (restrict Z x) ⟨i, hi⟩ a := by
  funext ⟨j, hj⟩
  by_cases hji : j = i
  · subst hji
    simp [restrict]
  · simp only [restrict]
    rw [Function.update_of_ne hji, Function.update_of_ne (fun h => hji (congrArg Subtype.val h))]
    rfl

lemma Emap_supp (e : RefVecs dims) (i : ι) (Φ : Op dims) (Z : Finset ι) (hi : i ∈ Z)
    (hΦ : IsSupportedOn Φ Z) : IsSupportedOn (Emap e i Φ) Z := by
  obtain ⟨oZ, hoZ⟩ := hΦ
  refine ⟨fun xz yz => if xz ⟨i, hi⟩ = yz ⟨i, hi⟩ then
      ∑ a : Fin (dims i), ∑ b : Fin (dims i), star (e i a) *
        oZ (Function.update xz ⟨i, hi⟩ a) (Function.update yz ⟨i, hi⟩ b) * e i b else 0, ?_⟩
  intro x y
  unfold Emap
  have hcond : ∀ a b, (∀ l, l ∉ Z → Function.update x i a l = Function.update y i b l) ↔
      (∀ l, l ∉ Z → x l = y l) := by
    intro a b
    constructor
    · intro h l hl
      have hli : l ≠ i := fun h' => hl (h' ▸ hi)
      have := h l hl
      rwa [Function.update_of_ne hli, Function.update_of_ne hli] at this
    · intro h l hl
      have hli : l ≠ i := fun h' => hl (h' ▸ hi)
      rw [Function.update_of_ne hli, Function.update_of_ne hli]
      exact h l hl
  simp only [hoZ, hcond, restrict_update Z i hi]
  have hxi : restrict Z x ⟨i, hi⟩ = x i := rfl
  have hyi : restrict Z y ⟨i, hi⟩ = y i := rfl
  rw [hxi, hyi]
  by_cases h1 : x i = y i
  · by_cases h2 : ∀ l, l ∉ Z → x l = y l
    · simp only [if_pos h1, if_pos h2]
    · simp only [if_pos h1, if_neg h2]; simp
  · simp only [if_neg h1]
    split_ifs <;> rfl

lemma supp_sub (A B : Op dims) (Z : Finset ι) (hA : IsSupportedOn A Z) (hB : IsSupportedOn B Z) :
    IsSupportedOn (A - B) Z := by
  obtain ⟨oA, hoA⟩ := hA
  obtain ⟨oB, hoB⟩ := hB
  refine ⟨oA - oB, fun x y => ?_⟩
  rw [Matrix.sub_apply, hoA, hoB]
  split_ifs <;> simp

lemma Rmap_herm (e : RefVecs dims) (i : ι) (X : Op dims) (hX : Xᴴ = X) : (Rmap e i X)ᴴ = Rmap e i X := by
  unfold Rmap; rw [Matrix.conjTranspose_sub, Emap_herm, hX]

lemma Rmap_norm (e : RefVecs dims) (he : e.IsUnit) (i : ι) (X : Op dims) :
    opNorm (Rmap e i X) ≤ 2 * opNorm X := by
  unfold Rmap
  have := opN_sub X (Emap e i X)
  have := Emap_norm e he i X
  linarith

lemma Rmap_supp (e : RefVecs dims) (i : ι) (X : Op dims) (Z : Finset ι) (hi : i ∈ Z)
    (hX : IsSupportedOn X Z) : IsSupportedOn (Rmap e i X) Z :=
  supp_sub _ _ Z hX (Emap_supp e i X Z hi hX)

lemma P_Rmap_P (e : RefVecs dims) (he : e.IsUnit) (i : ι) (X : Op dims) :
    Pproj e i * Rmap e i X * Pproj e i = 0 := by
  unfold Rmap
  rw [Matrix.mul_sub, Matrix.sub_mul, P_Emap_P e he i X, sub_self]

lemma Pj_Rmap_Pj (e : RefVecs dims) (i j : ι) (hij : i ≠ j) (Y : Op dims) :
    Pproj e j * Rmap e i Y * Pproj e j = Rmap e i (Pproj e j * Y * Pproj e j) := by
  unfold Rmap
  rw [Matrix.mul_sub, Matrix.sub_mul, Pj_Emap_Pj e i j hij Y]

lemma Rmap_zero (e : RefVecs dims) (i : ι) : Rmap e i (0 : Op dims) = 0 := by
  unfold Rmap; rw [Emap_zero', sub_zero]

/-- secA factors for disjoint sets commute. -/
lemma sector_comm (e : RefVecs dims) (X Y S T : Finset ι) (hXY : Disjoint X Y) (hS : S ⊆ X) (hT : T ⊆ Y) :
    sectorProj e X S * sectorProj e Y T = sectorProj e Y T * sectorProj e X S := by
  rw [sector_eq, sector_eq, prodOp_mul, prodOp_mul]
  congr 1
  funext k
  unfold secA
  by_cases hkX : k ∈ X
  · have hkY : k ∉ Y := Finset.disjoint_left.mp hXY hkX
    have hkT : k ∉ T := fun h => hkY (hT h)
    simp only [hkT, hkY, if_false, Matrix.mul_one, Matrix.one_mul]
  · have hkS : k ∉ S := fun h => hkX (hS h)
    simp only [hkS, hkX, if_false, Matrix.mul_one, Matrix.one_mul]

lemma Q_sector_comm (e : RefVecs dims) (X S : Finset ι) (hS : S ⊆ X) (i : ι) (hi : i ∉ X) :
    Qproj e i * sectorProj e X S = sectorProj e X S * Qproj e i := by
  unfold Qproj
  rw [siteOp_eq, sector_eq, prodOp_mul, prodOp_mul]
  congr 1
  funext k
  unfold secA
  by_cases hk : k = i
  · subst hk
    have hkS : k ∉ S := fun h => hi (hS h)
    simp only [hkS, hi, if_false, Function.update_self, Matrix.mul_one, Matrix.one_mul]
  · simp only [Function.update_of_ne hk, Matrix.mul_one, Matrix.one_mul]

lemma piLe_comm (e : RefVecs dims) (X Y : Finset ι) (hXY : Disjoint X Y) (w w' : ℕ) :
    piLe e X w * piLe e Y w' = piLe e Y w' * piLe e X w := by
  rw [piLe_eq, piLe_eq]
  unfold secF
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun T hT => ?_)
  exact sector_comm e X Y S T hXY (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)

lemma Q_piLe_comm (e : RefVecs dims) (X : Finset ι) (w : ℕ) (i : ι) (hi : i ∉ X) :
    Qproj e i * piLe e X w = piLe e X w * Qproj e i := by
  rw [piLe_eq]
  unfold secF
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  exact Q_sector_comm e X S (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) i hi

lemma devNum_bound (e : RefVecs dims) (he : e.IsUnit) (X : Finset ι) (w : ℕ) (φ : Cfg dims → ℂ)
    (hφ : piLe e X w *ᵥ φ = φ) : (cip φ (devNum e X *ᵥ φ)).re ≤ w * nsq φ := by
  have hdev : devNum e X * piLe e X w =
      ∑ S ∈ X.powerset.filter (fun S => S.card ≤ w), (S.card : ℂ) • sectorProj e X S := by
    rw [piLe_eq]; unfold secF; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun S hS => devNum_sector e he X S
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1))
  have h1 : devNum e X *ᵥ φ = (devNum e X * piLe e X w) *ᵥ φ := by
    rw [← Matrix.mulVec_mulVec, hφ]
  rw [h1, hdev, Matrix.sum_mulVec]
  have h2 : cip φ (∑ S ∈ X.powerset.filter (fun S => S.card ≤ w), ((S.card : ℂ) • sectorProj e X S) *ᵥ φ) =
      ∑ S ∈ X.powerset.filter (fun S => S.card ≤ w), cip φ (((S.card : ℂ) • sectorProj e X S) *ᵥ φ) := by
    unfold cip; simp only [Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  rw [h2, Complex.re_sum]
  have h3 : nsq φ = ∑ S ∈ X.powerset.filter (fun S => S.card ≤ w), nsq (sectorProj e X S *ᵥ φ) := by
    conv_lhs => rw [← hφ]
    rw [piLe_eq, cip_secF e he X _ (Finset.filter_subset _ _)]
  rw [h3, Finset.mul_sum]
  refine Finset.sum_le_sum (fun S hS => ?_)
  have hSX : S ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hSw : S.card ≤ w := (Finset.mem_filter.mp hS).2
  rw [Matrix.smul_mulVec, cip_smul_right, cip_proj _ (sector_proj e he X S hSX)]
  have : ((S.card : ℂ) * ((nsq (sectorProj e X S *ᵥ φ) : ℝ) : ℂ)).re =
      (S.card : ℝ) * nsq (sectorProj e X S *ᵥ φ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [this]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSw) (nsq_nonneg _)

lemma herm_norm_le {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ) (hA : A.IsHermitian)
    (C : ℝ) (hC : 0 ≤ C) (hq : ∀ x, ‖cip x (A *ᵥ x)‖ ≤ C * nsq x) : opNorm A ≤ C := by
  have hspec := spec_A hA
  have hlam : ∀ a, |hA.eigenvalues a| ≤ C := by
    intro a
    have h1 : cip (uvec hA a) (A *ᵥ uvec hA a) = ((hA.eigenvalues a : ℝ) : ℂ) := by
      rw [M_uvec, cip_smul_right, cip_self, nsq_uvec, Complex.ofReal_one, mul_one]
    have h2 := hq (uvec hA a)
    rw [h1, nsq_uvec, mul_one, Complex.norm_real, Real.norm_eq_abs] at h2
    exact h2
  have hbound : ∀ v, nsq (A *ᵥ v) ≤ C ^ 2 * nsq v := by
    intro v
    conv_lhs => rw [hspec]
    exact spec_bound (Umat hA) (star_mul_U hA) (U_mul_star hA) _ v C (fun a _ => hlam a)
  show ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) A‖ ≤ C
  refine ContinuousLinearMap.opNorm_le_bound _ hC (fun x => ?_)
  have hx : x = WithLp.toLp 2 (WithLp.ofLp x) := rfl
  rw [hx, Matrix.toEuclideanCLM_toLp, ← vnorm_eq_euclid', ← vnorm_eq_euclid']
  rw [vnorm_eq_sqrt, vnorm_eq_sqrt]
  calc Real.sqrt (nsq (A *ᵥ WithLp.ofLp x)) ≤ Real.sqrt (C ^ 2 * nsq (WithLp.ofLp x)) :=
        Real.sqrt_le_sqrt (hbound _)
    _ = C * Real.sqrt (nsq (WithLp.ofLp x)) := by
        rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]

lemma siteOp_comm_Q (e : RefVecs dims) (i j : ι) (hij : i ≠ j) :
    Qproj e i * Qproj e j = Qproj e j * Qproj e i := by
  unfold Qproj; exact siteOp_comm i j hij _ _

end A4P2


namespace A4L2

open A4CL6 A4CL7 A4CL3 A4P6 A4L5 A4P2

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {dims : ι → ℕ}

/-- The product vector `χ ⊗ φ`. -/
def prodv (i : ι) (χ : Fin (dims i) → ℂ) (φ : ((j : {j : ι // j ≠ i}) → Fin (dims j)) → ℂ) :
    Cfg dims → ℂ := fun x => χ (x i) * φ (fun j => x j)

lemma prodv_glue (i : ι) (χ : Fin (dims i) → ℂ) (φ : ((j : {j : ι // j ≠ i}) → Fin (dims j)) → ℂ)
    (s : Fin (dims i)) (b : (j : {j : ι // j ≠ i}) → Fin (dims j)) :
    prodv i χ φ (glue1 i s b) = χ s * φ b := by
  unfold prodv
  rw [glue1_at]
  rw [show (fun j : {j : ι // j ≠ i} => glue1 i s b j) = b from funext (fun ⟨j, hj⟩ => glue1_ne i s b j hj)]

lemma cip_condOp (i : ι) (φ : ((j : {j : ι // j ≠ i}) → Fin (dims j)) → ℂ) (Y : Op dims)
    (χ : Fin (dims i) → ℂ) :
    cip χ (condOp i φ Y *ᵥ χ) = cip (prodv i χ φ) (Y *ᵥ prodv i χ φ) := by
  have inner : ∀ x, (Y *ᵥ prodv i χ φ) x = ∑ t, ∑ b', Y x (glue1 i t b') * (χ t * φ b') := by
    intro x
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_cfg i]
    simp only [prodv_glue]
  unfold cip
  simp only [inner]
  rw [sum_cfg i (fun x => star (prodv i χ φ x) * ∑ t, ∑ b', Y x (glue1 i t b') * (χ t * φ b'))]
  simp only [prodv_glue, Matrix.mulVec, dotProduct, condOp, Matrix.of_apply]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun b' _ => ?_)))
  rw [star_mul]
  ring

lemma nsq_prodv (i : ι) (χ : Fin (dims i) → ℂ) (φ : ((j : {j : ι // j ≠ i}) → Fin (dims j)) → ℂ) :
    nsq (prodv i χ φ) = nsq χ * nsq φ := by
  unfold nsq
  have := sum_cfg i (fun x => ((Complex.normSq (prodv i χ φ x) : ℝ) : ℂ))
  have h2 : ∑ x, Complex.normSq (prodv i χ φ x) = ∑ s, ∑ b, Complex.normSq (prodv i χ φ (glue1 i s b)) := by
    exact_mod_cast this
  rw [h2, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [prodv_glue, Complex.normSq_mul]

lemma condOp_herm (i : ι) (φ : ((j : {j : ι // j ≠ i}) → Fin (dims j)) → ℂ) (X : Op dims) (hX : Xᴴ = X) :
    (condOp i φ X)ᴴ = condOp i φ X := by
  ext s t
  simp only [Matrix.conjTranspose_apply, condOp, Matrix.of_apply, star_sum, star_mul, star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ => ?_))
  have hX' : star (X (glue1 i t b') (glue1 i s b)) = X (glue1 i s b) (glue1 i t b') := by
    have := congrFun (congrFun hX (glue1 i s b)) (glue1 i t b')
    rw [Matrix.conjTranspose_apply] at this
    exact this
  rw [hX']
  ring

lemma siteOp_other (i j : ι) (hji : j ≠ i) (u : Matrix (Fin (dims j)) (Fin (dims j)) ℂ)
    (s t s0 : Fin (dims i)) (b b' : (k : {k : ι // k ≠ i}) → Fin (dims k)) :
    siteOp j u (glue1 i s b) (glue1 i t b') =
      if s = t then siteOp j u (glue1 i s0 b) (glue1 i s0 b') else 0 := by
  by_cases hst : s = t
  · subst hst
    rw [if_pos rfl]
    simp only [siteOp]
    rw [glue1_ne i s b j hji, glue1_ne i s b' j hji, glue1_ne i s0 b j hji, glue1_ne i s0 b' j hji]
    have hc : (∀ l, l ≠ j → glue1 i s b l = glue1 i s b' l) ↔ (∀ l, l ≠ j → glue1 i s0 b l = glue1 i s0 b' l) := by
      constructor
      · intro h l hl
        by_cases hli : l = i
        · subst hli; rw [glue1_at, glue1_at]
        · have := h l hl
          rwa [glue1_ne i s b l hli, glue1_ne i s b' l hli, ← glue1_ne i s0 b l hli,
            ← glue1_ne i s0 b' l hli] at this
      · intro h l hl
        by_cases hli : l = i
        · subst hli; rw [glue1_at, glue1_at]
        · have := h l hl
          rwa [glue1_ne i s0 b l hli, glue1_ne i s0 b' l hli, ← glue1_ne i s b l hli,
            ← glue1_ne i s b' l hli] at this
    by_cases h1 : ∀ l, l ≠ j → glue1 i s b l = glue1 i s b' l
    · rw [if_pos h1, if_pos (hc.mp h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (hc.mpr h))]
  · rw [if_neg hst]
    simp only [siteOp]
    rw [if_neg]
    intro h
    apply hst
    have := h i (Ne.symm hji)
    rwa [glue1_at, glue1_at] at this

lemma condOp_other (i j : ι) (hji : j ≠ i) (u : Matrix (Fin (dims j)) (Fin (dims j)) ℂ)
    (φ : ((k : {k : ι // k ≠ i}) → Fin (dims k)) → ℂ) (s0 : Fin (dims i)) :
    condOp i φ (siteOp j u) =
      (∑ b, ∑ b', star (φ b) * siteOp j u (glue1 i s0 b) (glue1 i s0 b') * φ b') • (1 : Matrix _ _ ℂ) := by
  ext s t
  simp only [condOp, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [siteOp_other i j hji u s t s0]
  by_cases hst : s = t
  · simp [hst]
  · simp [hst]

lemma cip_prodv_other (i j : ι) (hji : j ≠ i) (u : Matrix (Fin (dims j)) (Fin (dims j)) ℂ)
    (φ : ((k : {k : ι // k ≠ i}) → Fin (dims k)) → ℂ) (χ χ' : Fin (dims i) → ℂ) (hχ : nsq χ = nsq χ') :
    cip (prodv i χ φ) (siteOp j u *ᵥ prodv i χ φ) = cip (prodv i χ' φ) (siteOp j u *ᵥ prodv i χ' φ) := by
  rw [← cip_condOp, ← cip_condOp]
  rcases isEmpty_or_nonempty (Fin (dims i)) with hne | hne
  · unfold cip; simp
  · obtain ⟨s0⟩ := hne
    rw [condOp_other i j hji u φ s0, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, cip_smul_right, cip_smul_right, cip_self, cip_self, hχ]

/-- The unnormalized complement vector `(⟨e_i| ⊗ 1)|Ω⟩`. -/
noncomputable def omt (Ω : Cfg dims → ℂ) (e : RefVecs dims) (i : ι) :
    ((j : {j : ι // j ≠ i}) → Fin (dims j)) → ℂ :=
  fun b => ∑ t, star (e i t) * Ω (glue1 i t b)

lemma P_Omega (Ω : Cfg dims → ℂ) (e : RefVecs dims) (i : ι) :
    Pproj e i *ᵥ Ω = prodv i (e i) (omt Ω e i) := by
  funext x
  rw [← glue1_self i x]
  unfold Pproj
  rw [siteOp_mulVec_glue, prodv_glue]
  unfold omt
  simp only [Ploc, CollectivityEntanglement.ketbra]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  ring

lemma phi0_eq (Ω : Cfg dims → ℂ) (e : RefVecs dims) (i : ι) :
    phi0 Ω e i = ((1 / Real.sqrt (lamMax (siteState Ω i)) : ℝ) : ℂ) • omt Ω e i := by
  funext b
  simp only [phi0, omt, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

lemma expect_P_top (Ω : Cfg dims → ℂ) (e : RefVecs dims) (i : ι) (he : IsTopEigvec (siteState Ω i) (e i)) :
    expect (Pproj e i) Ω = ((lamMax (siteState Ω i) : ℝ) : ℂ) := by
  obtain ⟨he0n, he0ev⟩ := he
  unfold Pproj
  rw [expect_siteOp]
  simp only [Ploc, CollectivityEntanglement.ketbra]
  set ρ := siteState Ω i with hρ
  have h1 : ∀ t, ∑ s, ρ t s * e i s = ((lamMax ρ : ℝ) : ℂ) * e i t := by
    intro t
    have := congrFun he0ev t
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    exact this
  calc ∑ s, ∑ t, e i s * star (e i t) * siteState Ω i t s
      = ∑ t, star (e i t) * ∑ s, ρ t s * e i s := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [hρ]; ring
    _ = ∑ t, ((lamMax ρ : ℝ) : ℂ) * (star (e i t) * e i t) := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [h1 t]; ring
    _ = ((lamMax ρ : ℝ) : ℂ) := by
        rw [← Finset.mul_sum, unit_sum (e i) he0n, mul_one]

lemma nsq_P_Omega (Ω : Cfg dims → ℂ) (e : RefVecs dims) (he : e.IsUnit) (i : ι)
    (hte : IsTopEigvec (siteState Ω i) (e i)) :
    nsq (Pproj e i *ᵥ Ω) = lamMax (siteState Ω i) := by
  have hP : IsOrthProj (Pproj e i) := ⟨P_herm e i, by
    unfold Pproj; rw [siteOp_mul', Ploc_idem _ (he i)]⟩
  have h1 := cip_proj _ hP Ω
  have h2 : cip Ω (Pproj e i *ᵥ Ω) = expect (Pproj e i) Ω := rfl
  rw [h2, expect_P_top Ω e i hte] at h1
  exact_mod_cast h1.symm

lemma nsq_omt (Ω : Cfg dims → ℂ) (e : RefVecs dims) (he : e.IsUnit) (i : ι)
    (hte : IsTopEigvec (siteState Ω i) (e i)) :
    nsq (omt Ω e i) = lamMax (siteState Ω i) := by
  rw [← nsq_P_Omega Ω e he i hte, P_Omega, nsq_prodv]
  have : nsq (e i) = 1 := by rw [← vnorm_sq_nsq, he i]; norm_num
  rw [this, one_mul]

lemma expect_Q_top (Ω : Cfg dims → ℂ) (hΩ : nsq Ω = 1) (e : RefVecs dims) (i : ι)
    (hte : IsTopEigvec (siteState Ω i) (e i)) :
    (expect (Qproj e i) Ω).re = qOcc Ω i := by
  have hQ : Qproj e i = 1 - Pproj e i := by rw [← P_add_Q e i]; abel
  unfold expect
  rw [hQ, Matrix.sub_mulVec, Matrix.one_mulVec, ← cip_eq_inner, cip_sub_right]
  have h2 : cip Ω (Pproj e i *ᵥ Ω) = expect (Pproj e i) Ω := rfl
  rw [h2, expect_P_top Ω e i hte, cip_self, hΩ]
  unfold qOcc
  simp

lemma lamMax_pos (Ω : Cfg dims → ℂ) (hΩ : nsq Ω = 1) (i : ι) (hd : 0 < dims i) :
    0 < lamMax (siteState Ω i) := by
  have hρH : (siteState Ω i).IsHermitian := siteState_herm Ω i
  have hspec := spec_A hρH
  have hUU : (Umat hρH)ᴴ * Umat hρH = 1 := star_mul_U hρH
  have htr : ∑ a, hρH.eigenvalues a = 1 := by
    have e1 : Matrix.trace (siteState Ω i) = ((∑ a, hρH.eigenvalues a : ℝ) : ℂ) := by
      conv_lhs => rw [hspec]
      rw [trace_conj _ hUU]
      push_cast; rfl
    have e2 : Matrix.trace (siteState Ω i) = ((nsq Ω : ℝ) : ℂ) := siteState_trace Ω i
    rw [e1, hΩ] at e2
    exact_mod_cast e2
  have hle : ∀ a, hρH.eigenvalues a ≤ lamMax (siteState Ω i) := fun a => lamMax_ge hρH a
  by_contra hneg
  push Not at hneg
  have : ∑ a, hρH.eigenvalues a ≤ 0 :=
    Finset.sum_nonpos (fun a _ => le_trans (hle a) hneg)
  linarith

lemma proj_contr {κ : Type*} [Fintype κ] [DecidableEq κ] (P : Matrix κ κ ℂ) (hP : IsOrthProj P)
    (v : κ → ℂ) : nsq (P *ᵥ v) ≤ nsq v := by
  have hsplit : v = P *ᵥ v + (1 - P) *ᵥ v := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  have hcross : cip (P *ᵥ v) ((1 - P) *ᵥ v) = 0 := by
    rw [cip_mulVec, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.1.eq, Matrix.mulVec_mulVec,
      Matrix.sub_mul, Matrix.one_mul, hP.2, sub_self, Matrix.zero_mulVec]
    simp [cip]
  have hcross' : cip ((1 - P) *ᵥ v) (P *ᵥ v) = 0 := by rw [cip_swap, hcross, star_zero]
  have hdec : nsq v = nsq (P *ᵥ v) + nsq ((1 - P) *ᵥ v) := by
    rw [nsq_eq_re, nsq_eq_re, nsq_eq_re]
    conv_lhs => rw [hsplit]
    rw [cip_add_left', cip_add_right', cip_add_right', hcross, hcross']
    simp
  have := nsq_nonneg ((1 - P) *ᵥ v)
  linarith

lemma prodv_smul (i : ι) (χ : Fin (dims i) → ℂ) (c : ℂ) (φ : ((j : {j : ι // j ≠ i}) → Fin (dims j)) → ℂ) :
    prodv i χ (c • φ) = c • prodv i χ φ := by
  funext x; simp only [prodv, Pi.smul_apply, smul_eq_mul]; ring

end A4L2


set_option autoImplicit false

open scoped BigOperators Matrix

open CollectivityEntanglement
open Classical

namespace W43C3

open A4CL6 A4CL7 A4CL3 A4P6 A4L5 A4P2 A4L2

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {dims : ι → ℕ}

/-- partial inner product with a complement vector -/
noncomputable def pip (i : ι) (φ : ((j : {j : ι // j ≠ i}) → Fin (dims j)) → ℂ) (Ψ : Cfg dims → ℂ) :
    Fin (dims i) → ℂ := fun s => ∑ b, star (φ b) * Ψ (glue1 i s b)

lemma pip_siteOp (i : ι) (φ : ((j : {j : ι // j ≠ i}) → Fin (dims j)) → ℂ)
    (a : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) (Ψ : Cfg dims → ℂ) :
    pip i φ (siteOp i a *ᵥ Ψ) = a *ᵥ pip i φ Ψ := by
  funext s
  unfold pip
  simp only [siteOp_mulVec_glue]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring

lemma nsq_pip_le (i : ι) (φ : ((j : {j : ι // j ≠ i}) → Fin (dims j)) → ℂ) (Ψ : Cfg dims → ℂ) :
    nsq (pip i φ Ψ) ≤ nsq φ * nsq Ψ := by
  have hs : ∀ s, Complex.normSq (pip i φ Ψ s) ≤ nsq φ * nsq (fun b => Ψ (glue1 i s b)) := by
    intro s
    have h := norm_cip_le φ (fun b => Ψ (glue1 i s b))
    have h0 : 0 ≤ Real.sqrt (nsq φ) * Real.sqrt (nsq (fun b => Ψ (glue1 i s b))) := by positivity
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow, Real.sq_sqrt (nsq_nonneg _), Real.sq_sqrt (nsq_nonneg _)] at hsq
    rw [Complex.normSq_eq_norm_sq]
    exact hsq
  have hΨ : nsq Ψ = ∑ s, nsq (fun b => Ψ (glue1 i s b)) := by
    unfold nsq
    have := sum_cfg i (fun x => ((Complex.normSq (Ψ x) : ℝ) : ℂ))
    exact_mod_cast this
  unfold nsq at hs ⊢
  rw [show (∑ x, Complex.normSq (Ψ x)) = ∑ s, nsq (fun b => Ψ (glue1 i s b)) from hΨ, Finset.mul_sum]
  exact Finset.sum_le_sum (fun s _ => hs s)

lemma pip_prodv (i : ι) (φ : ((j : {j : ι // j ≠ i}) → Fin (dims j)) → ℂ) (Y : Op dims)
    (χ : Fin (dims i) → ℂ) :
    pip i φ (Y *ᵥ prodv i χ φ) = condOp i φ Y *ᵥ χ := by
  funext s
  simp only [pip, Matrix.mulVec, dotProduct, condOp, Matrix.of_apply]
  have : ∀ b, (∑ x, Y (glue1 i s b) x * prodv i χ φ x) =
      ∑ t, ∑ b', Y (glue1 i s b) (glue1 i t b') * (χ t * φ b') := by
    intro b
    rw [sum_cfg i]
    simp only [prodv_glue]
  simp only [this, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ => ?_)))
  ring

/-- operators acting trivially on site `i` -/
def Indep (i : ι) (O : Op dims) : Prop :=
  ∀ (s t s0 : Fin (dims i)) (b b' : (j : {j : ι // j ≠ i}) → Fin (dims j)),
    O (glue1 i s b) (glue1 i t b') = if s = t then O (glue1 i s0 b) (glue1 i s0 b') else 0

lemma Indep_add (i : ι) (A B : Op dims) (hA : Indep i A) (hB : Indep i B) : Indep i (A + B) := by
  intro s t s0 b b'
  simp only [Matrix.add_apply, hA s t s0 b b', hB s t s0 b b']
  split_ifs <;> simp

lemma Indep_sub (i : ι) (A B : Op dims) (hA : Indep i A) (hB : Indep i B) : Indep i (A - B) := by
  intro s t s0 b b'
  simp only [Matrix.sub_apply, hA s t s0 b b', hB s t s0 b b']
  split_ifs <;> simp

lemma Indep_smul (i : ι) (c : ℂ) (A : Op dims) (hA : Indep i A) : Indep i (c • A) := by
  intro s t s0 b b'
  simp only [Matrix.smul_apply, hA s t s0 b b', smul_eq_mul]
  split_ifs <;> simp

lemma Indep_sum {β : Type*} (i : ι) (T : Finset β) (A : β → Op dims) (hA : ∀ k ∈ T, Indep i (A k)) :
    Indep i (∑ k ∈ T, A k) := by
  intro s t s0 b b'
  simp only [Matrix.sum_apply]
  split_ifs with h
  · exact Finset.sum_congr rfl (fun k hk => by rw [hA k hk s t s0 b b', if_pos h])
  · exact Finset.sum_eq_zero (fun k hk => by rw [hA k hk s t s0 b b', if_neg h])

lemma Indep_one (i : ι) : Indep i (1 : Op dims) := by
  intro s t s0 b b'
  simp only [Matrix.one_apply]
  by_cases hst : s = t
  · subst hst
    rw [if_pos rfl]
    by_cases hb : b = b'
    · subst hb; simp
    · have h1 : glue1 i s b ≠ glue1 i s b' := fun h => hb ((glue1_cond i s s b b').mp (fun j _ => by rw [h]))
      have h2 : glue1 i s0 b ≠ glue1 i s0 b' := fun h => hb ((glue1_cond i s0 s0 b b').mp (fun j _ => by rw [h]))
      rw [if_neg h1, if_neg h2]
  · rw [if_neg hst, if_neg]
    intro h
    apply hst
    have := congrFun h i
    rwa [glue1_at, glue1_at] at this

lemma Indep_of_supp (i : ι) (O : Op dims) (Z : Finset ι) (hO : IsSupportedOn O Z) (hi : i ∉ Z) :
    Indep i O := by
  obtain ⟨oZ, hoZ⟩ := hO
  intro s t s0 b b'
  rw [hoZ, hoZ]
  have hr : ∀ (u : Fin (dims i)) (c : (j : {j : ι // j ≠ i}) → Fin (dims j)),
      restrict Z (glue1 i u c) = restrict Z (glue1 i s0 c) := by
    intro u c
    funext ⟨k, hk⟩
    have hki : k ≠ i := fun h => hi (h ▸ hk)
    simp only [restrict]
    rw [glue1_ne _ _ _ _ hki, glue1_ne _ _ _ _ hki]
  rw [hr s b, hr t b']
  by_cases hst : s = t
  · subst hst
    rw [if_pos rfl]
    congr 1
    apply propext
    constructor
    · intro h k hk
      by_cases hki : k = i
      · subst hki; rw [glue1_at, glue1_at]
      · have := h k hk
        rwa [glue1_ne _ _ _ _ hki, glue1_ne _ _ _ _ hki] at this ⊢
    · intro h k hk
      by_cases hki : k = i
      · subst hki; rw [glue1_at, glue1_at]
      · have := h k hk
        rwa [glue1_ne _ _ _ _ hki, glue1_ne _ _ _ _ hki] at this ⊢
  · rw [if_neg hst, if_neg]
    intro h
    apply hst
    have := h i hi
    rwa [glue1_at, glue1_at] at this

end W43C3


set_option autoImplicit false

open scoped BigOperators Matrix

open CollectivityEntanglement
open Classical

namespace W43C3

open A4CL6 A4CL7 A4CL3 A4P6 A4L5 A4P2 A4L2

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {dims : ι → ℕ}

lemma siteOp_add' (i : ι) (u v : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) :
    siteOp i (u + v) = siteOp i u + siteOp (dims := dims) i v := by
  ext x y
  simp only [siteOp, Matrix.add_apply]
  split_ifs <;> simp

lemma Emap_add (e : RefVecs dims) (i : ι) (A B : Op dims) :
    Emap e i (A + B) = Emap e i A + Emap e i B := by
  ext x y
  simp only [Emap, Matrix.add_apply]
  split_ifs
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    ring
  · simp

lemma Emap_sum {β : Type*} (e : RefVecs dims) (i : ι) (T : Finset β) (A : β → Op dims) :
    Emap e i (∑ k ∈ T, A k) = ∑ k ∈ T, Emap e i (A k) := by
  induction T using Finset.induction_on with
  | empty =>
    ext x y; simp only [Emap, Finset.sum_empty, Matrix.zero_apply, mul_zero, zero_mul,
      Finset.sum_const_zero]; split_ifs <;> rfl
  | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Emap_add, ih]

lemma Rmap_add (e : RefVecs dims) (i : ι) (A B : Op dims) :
    Rmap e i (A + B) = Rmap e i A + Rmap e i B := by
  unfold Rmap; rw [Emap_add]; abel

lemma Rmap_sum {β : Type*} (e : RefVecs dims) (i : ι) (T : Finset β) (A : β → Op dims) :
    Rmap e i (∑ k ∈ T, A k) = ∑ k ∈ T, Rmap e i (A k) := by
  unfold Rmap; rw [Emap_sum, Finset.sum_sub_distrib]

/-- `Ĥ_i = h_i + Σ_{j≠i} h_{ij}` -/
noncomputable def Hloc (h : TwoLocal dims) (i : ι) : Op dims :=
  h.h1 i + ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), h.h2 i j

/-- the complement Hamiltonian -/
noncomputable def Hcomp (h : TwoLocal dims) (i : ι) : Op dims :=
  ∑ k ∈ (Finset.univ.filter fun k => k ≠ i), h.h1 k +
    (1 / 2 : ℂ) • ∑ k ∈ (Finset.univ.filter fun k => k ≠ i),
      ∑ l ∈ (Finset.univ.filter fun l => l ≠ k ∧ l ≠ i), h.h2 k l

lemma center_sum (e : RefVecs dims) (h : TwoLocal dims) (i : ι) :
    (h.center e).h1 i + (h.center e).inter {i} (Finset.univ.erase i) = Rmap e i (Hloc h i) := by
  unfold TwoLocal.center TwoLocal.inter Hloc
  simp only [Finset.sum_singleton]
  rw [Rmap_add, Rmap_sum, ← Finset.filter_ne' Finset.univ i, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hij : i ≠ j := Ne.symm (Finset.mem_filter.mp hj).2
  rw [if_neg hij, ← Rmap_add]
  congr 1
  unfold Rmap; abel

lemma ham_split (h : TwoLocal dims) (hsym : ∀ i j, h.h2 i j = h.h2 j i) (i : ι) :
    h.ham = Hloc h i + Hcomp h i := by
  unfold TwoLocal.ham Hloc Hcomp
  rw [← Finset.add_sum_erase Finset.univ h.h1 (Finset.mem_univ i), ← Finset.filter_ne' Finset.univ i]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), ← Finset.filter_ne' Finset.univ i]
  have hsplit : ∀ k ∈ (Finset.univ.filter fun k => k ≠ i),
      ∑ l ∈ (Finset.univ.filter fun l => l ≠ k), h.h2 k l =
        h.h2 i k + ∑ l ∈ (Finset.univ.filter fun l => l ≠ k ∧ l ≠ i), h.h2 k l := by
    intro k hk
    have hki : k ≠ i := (Finset.mem_filter.mp hk).2
    have hset : (Finset.univ.filter fun l => l ≠ k) =
        insert i (Finset.univ.filter fun l => l ≠ k ∧ l ≠ i) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hl; by_cases hli : l = i
        · left; exact hli
        · right; exact ⟨hl, hli⟩
      · rintro (hl | hl)
        · rw [hl]; exact Ne.symm hki
        · exact hl.1
    rw [hset, Finset.sum_insert (by simp), hsym k i]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  module

lemma Hcomp_Indep (h : TwoLocal dims) (hh : h.IsValid) (i : ι) : Indep i (Hcomp h i) := by
  obtain ⟨hk1, _, hk2, _⟩ := hh
  unfold Hcomp
  apply Indep_add
  · apply Indep_sum
    intro k hk
    have hki : k ≠ i := (Finset.mem_filter.mp hk).2
    exact Indep_of_supp i _ {k} (hk1 k).2 (by simp; exact Ne.symm hki)
  · apply Indep_smul
    apply Indep_sum; intro k hk
    apply Indep_sum; intro l hl
    have hki : k ≠ i := (Finset.mem_filter.mp hk).2
    have hl' := (Finset.mem_filter.mp hl).2
    exact Indep_of_supp i _ {k, l} (hk2 k l (Ne.symm hl'.1)).2
      (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨Ne.symm hki, Ne.symm hl'.2⟩)

end W43C3


set_option autoImplicit false

open scoped BigOperators Matrix

open CollectivityEntanglement
open Classical

namespace W43P4

open A4CL6 A4CL7 A4CL3 A4P6 A4L5 A4P2 A4L2

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {dims : ι → ℕ}

lemma devNum_sq_bound (e : RefVecs dims) (he : e.IsUnit) (X : Finset ι) (w : ℕ) (φ : Cfg dims → ℂ)
    (hφ : piLe e X w *ᵥ φ = φ) :
    (cip φ ((devNum e X * devNum e X) *ᵥ φ)).re ≤ (w : ℝ) ^ 2 * nsq φ := by
  have hdev : devNum e X * devNum e X * piLe e X w =
      ∑ S ∈ X.powerset.filter (fun S => S.card ≤ w), ((S.card : ℂ) ^ 2) • sectorProj e X S := by
    rw [piLe_eq]; unfold secF; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun S hS => ?_)
    have hSX := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    rw [Matrix.mul_assoc, devNum_sector e he X S hSX, Matrix.mul_smul, devNum_sector e he X S hSX,
      smul_smul, pow_two]
  have h1 : (devNum e X * devNum e X) *ᵥ φ = (devNum e X * devNum e X * piLe e X w) *ᵥ φ := by
    conv_rhs => rw [← Matrix.mulVec_mulVec, hφ]
  rw [h1, hdev, Matrix.sum_mulVec]
  have h2 : cip φ (∑ S ∈ X.powerset.filter (fun S => S.card ≤ w), (((S.card : ℂ) ^ 2) • sectorProj e X S) *ᵥ φ) =
      ∑ S ∈ X.powerset.filter (fun S => S.card ≤ w), cip φ ((((S.card : ℂ) ^ 2) • sectorProj e X S) *ᵥ φ) := by
    unfold cip; simp only [Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  rw [h2, Complex.re_sum]
  have h3 : nsq φ = ∑ S ∈ X.powerset.filter (fun S => S.card ≤ w), nsq (sectorProj e X S *ᵥ φ) := by
    conv_lhs => rw [← hφ]
    rw [piLe_eq, cip_secF e he X _ (Finset.filter_subset _ _)]
  rw [h3, Finset.mul_sum]
  refine Finset.sum_le_sum (fun S hS => ?_)
  have hSX : S ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hSw : S.card ≤ w := (Finset.mem_filter.mp hS).2
  rw [Matrix.smul_mulVec, cip_smul_right, cip_proj _ (sector_proj e he X S hSX)]
  have : (((S.card : ℂ) ^ 2) * ((nsq (sectorProj e X S *ᵥ φ) : ℝ) : ℂ)).re =
      (S.card : ℝ) ^ 2 * nsq (sectorProj e X S *ᵥ φ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [this]
  apply mul_le_mul_of_nonneg_right _ (nsq_nonneg _)
  have : (S.card : ℝ) ≤ w := by exact_mod_cast hSw
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 2

lemma devNum_sq_expand (e : RefVecs dims) (he : e.IsUnit) (X : Finset ι) :
    devNum e X * devNum e X = devNum e X + ∑ i ∈ X, ∑ j ∈ X.erase i, Qproj e i * Qproj e j := by
  unfold devNum
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.mul_sum, ← Finset.add_sum_erase X _ hi, Q_idem e he i]

end W43P4


set_option autoImplicit false

open scoped BigOperators Matrix

open CollectivityEntanglement
open Classical

namespace W43P4

open A4CL6 A4CL7 A4CL3 A4P6 A4L5 A4P2 A4L2

open scoped Matrix.Norms.L2Operator in
lemma opNorm_ct {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ) : opNorm Aᴴ = opNorm A := by
  show ‖Aᴴ‖ = ‖A‖
  exact Matrix.l2_opNorm_conjTranspose A

/-- the on-site estimate for one centered term -/
lemma onsite_bound {κ : Type*} [Fintype κ] [DecidableEq κ] (P Q T : Matrix κ κ ℂ)
    (hP : IsOrthProj P) (hQ : IsOrthProj Q) (hPQ : P + Q = 1) (hPTP : P * T * P = 0)
    (g δ : ℝ) (hT : opNorm T ≤ g) (hQTP : opNorm (Q * T * P) ≤ δ) (hPTQ : opNorm (P * T * Q) ≤ δ)
    (φ : κ → ℂ) (hφ : vnorm φ = 1) :
    ‖cip φ (T *ᵥ φ)‖ ≤ g * nsq (Q *ᵥ φ) + 2 * δ * Real.sqrt (nsq (Q *ᵥ φ)) := by
  have hφs : φ = P *ᵥ φ + Q *ᵥ φ := by rw [← Matrix.add_mulVec, hPQ, Matrix.one_mulVec]
  have hPn : vnorm (P *ᵥ φ) ≤ 1 := by
    rw [vnorm_eq_sqrt, ← hφ, vnorm_eq_sqrt]; exact Real.sqrt_le_sqrt (proj_contr P hP φ)
  set u := P *ᵥ φ
  set v := Q *ᵥ φ
  have hQv : Q *ᵥ v = v := by rw [Matrix.mulVec_mulVec, hQ.2]
  have hPu : P *ᵥ u = u := by rw [Matrix.mulVec_mulVec, hP.2]
  have e0 : cip φ (T *ᵥ φ) = cip u (T *ᵥ u) + cip u (T *ᵥ v) + cip v (T *ᵥ u) + cip v (T *ᵥ v) := by
    conv_lhs => rw [hφs]
    rw [Matrix.mulVec_add, cip_add_left', cip_add_right', cip_add_right']
    ring
  have e1 : cip u (T *ᵥ u) = 0 := by
    have : cip u (T *ᵥ u) = cip u ((P * T * P) *ᵥ u) := by
      conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPu, cip_mulVec, hP.1.eq, hPu]
    rw [this, hPTP, Matrix.zero_mulVec]; simp [cip]
  have e2 : cip u (T *ᵥ v) = cip u ((P * T * Q) *ᵥ v) := by
    conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQv, cip_mulVec, hP.1.eq, hPu]
  have e3 : cip v (T *ᵥ u) = cip v ((Q * T * P) *ᵥ u) := by
    conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPu, cip_mulVec, hQ.1.eq, hQv]
  rw [e0, e1, zero_add, e2, e3]
  have hvn : vnorm v = Real.sqrt (nsq v) := vnorm_eq_sqrt v
  have hδ0 : 0 ≤ δ := le_trans (opN_nonneg _) hQTP
  have b2 : ‖cip u ((P * T * Q) *ᵥ v)‖ ≤ δ * Real.sqrt (nsq v) := by
    refine (norm_cip_le' _ _).trans ?_
    calc vnorm u * vnorm ((P * T * Q) *ᵥ v) ≤ 1 * (opNorm (P * T * Q) * vnorm v) :=
          mul_le_mul hPn (vnorm_mulVec_le' _ _) (vnorm_nonneg' _) zero_le_one
      _ ≤ δ * Real.sqrt (nsq v) := by
          rw [one_mul, hvn]; exact mul_le_mul_of_nonneg_right hPTQ (Real.sqrt_nonneg _)
  have b3 : ‖cip v ((Q * T * P) *ᵥ u)‖ ≤ δ * Real.sqrt (nsq v) := by
    refine (norm_cip_le' _ _).trans ?_
    calc vnorm v * vnorm ((Q * T * P) *ᵥ u) ≤ vnorm v * (opNorm (Q * T * P) * vnorm u) :=
          mul_le_mul_of_nonneg_left (vnorm_mulVec_le' _ _) (vnorm_nonneg' _)
      _ ≤ vnorm v * (δ * 1) := by
          apply mul_le_mul_of_nonneg_left _ (vnorm_nonneg' _)
          exact mul_le_mul hQTP hPn (vnorm_nonneg' _) hδ0
      _ = δ * Real.sqrt (nsq v) := by rw [hvn]; ring
  have b4 : ‖cip v (T *ᵥ v)‖ ≤ g * nsq v := by
    refine (norm_cip_le' _ _).trans ?_
    calc vnorm v * vnorm (T *ᵥ v) ≤ vnorm v * (opNorm T * vnorm v) :=
          mul_le_mul_of_nonneg_left (vnorm_mulVec_le' _ _) (vnorm_nonneg' _)
      _ ≤ vnorm v * (g * vnorm v) := by
          apply mul_le_mul_of_nonneg_left _ (vnorm_nonneg' _)
          exact mul_le_mul_of_nonneg_right hT (vnorm_nonneg' _)
      _ = g * nsq v := by rw [← vnorm_sq_nsq]; ring
  calc ‖cip u ((P * T * Q) *ᵥ v) + cip v ((Q * T * P) *ᵥ u) + cip v (T *ᵥ v)‖
      ≤ ‖cip u ((P * T * Q) *ᵥ v)‖ + ‖cip v ((Q * T * P) *ᵥ u)‖ + ‖cip v (T *ᵥ v)‖ := by
        refine (norm_add_le _ _).trans ?_
        exact add_le_add (norm_add_le _ _) le_rfl
    _ ≤ δ * Real.sqrt (nsq v) + δ * Real.sqrt (nsq v) + g * nsq v := by linarith
    _ = g * nsq v + 2 * δ * Real.sqrt (nsq v) := by ring

end W43P4


set_option autoImplicit false

open scoped BigOperators Matrix

open CollectivityEntanglement
open Classical

set_option maxHeartbeats 8000000 in
open A4CL6 A4CL7 A4CL3 A4P6 A4L5 A4P2 A4L2 W43P4 in
/-- **Proposition 4** (internal block Hamiltonian on the low-flip sector). -/
theorem solution (D d : ℕ) (α J μ0 gbar Δ : ℝ) (hD : 1 ≤ D) (hα0 : 0 ≤ α) (hαD : α < D) (hd : 2 ≤ d)
    (hJ : 0 ≤ J) (hμ0 : 1 ≤ μ0) (hΔ : 0 < Δ) (bc : BC) (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (h : TwoLocal (microDims D ℓ d)) (Ω : Vec (microDims D ℓ d)) (E : ℝ)
    (hmic : MicroAssump bc α J μ0 gbar Δ h Ω E) (e : RefVecs (microDims D ℓ d)) (he : IsRefOf Ω e)
    (L : Finset (Site D ℓ)) (hL : L.Nonempty) (z : ℕ) :
    opNorm (piLe e L z * (h.center e).internal L * piLe e L z) ≤
      8 * J * z * gammaBar bc α μ0 L * Real.sqrt L.card / (nSites D ℓ : ℝ) ^ beta D α +
        2 * gbar * z +
        2 * deltaStar J (gamma0 bc D ℓ α μ0) gbar (qStar Ω) * Real.sqrt ((z : ℝ) * L.card) := by
  have hmic' := hmic
  obtain ⟨hh, hK, hloc, hgap⟩ := hmic
  obtain ⟨hk1, hk2sym, hk2, hk2diag⟩ := hh
  have heU : e.IsUnit := fun k => (he k).1
  have hnΩ : nsq Ω = 1 := by rw [← vnorm_sq_nsq, hgap.1]; norm_num
  have hdpos : ∀ k : Site D ℓ, 0 < (microDims D ℓ d) k := fun k => by show 0 < d; omega
  have hlam : ∀ k, 0 < lamMax (siteState Ω k) := fun k => lamMax_pos Ω hnΩ k (hdpos k)
  obtain ⟨i0, _⟩ := hL
  haveI : Nonempty (Site D ℓ) := ⟨i0⟩
  have hqle : ∀ k, qOcc Ω k ≤ qStar Ω := fun k => le_ciSup (Set.finite_range _).bddAbove k
  obtain ⟨kmax, hkmax⟩ := exists_eq_ciSup_of_finite (f := fun k : Site D ℓ => qOcc Ω k)
  have hqstar_lt : qStar Ω < 1 := by
    show (⨆ k, qOcc Ω k) < 1
    rw [← hkmax]; unfold qOcc; linarith [hlam kmax]
  have hq0 : ∀ k, 0 ≤ qOcc Ω k := by
    intro k
    have h1 := expect_Q_top Ω hnΩ e k (he k)
    rw [← h1]
    have h2 : cip Ω (Qproj e k *ᵥ Ω) = expect (Qproj e k) Ω := rfl
    rw [← h2, cip_proj _ ⟨Q_herm e k, Q_idem e heU k⟩]
    simp only [Complex.ofReal_re]; exact nsq_nonneg _
  have hqs0 : 0 ≤ qStar Ω := le_trans (hq0 i0) (hqle i0)
  set lS := lamStar Ω with hlS
  have hlS0 : 0 < lS := Real.sqrt_pos.mpr (by linarith)
  -- gbar ≥ 0 and the row bound
  have hrow : ∀ i, opNorm (h.h1 i) + ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), opNorm (h.h2 i j) ≤ gbar := by
    intro i
    have hs : ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), opNorm (h.h2 i j) ≤ J * kacRowSum bc α μ0 i := by
      unfold kacRowSum
      rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hij : i ≠ j := Ne.symm (Finset.mem_filter.mp hj).2
      refine le_trans (hK i j hij) (le_of_eq ?_)
      rw [Real.rpow_neg (Nat.cast_nonneg _)]
      ring
    have := hloc i i
    linarith
  have hgbar : 0 ≤ gbar := by
    have := hrow i0
    have h1 := opN_nonneg (h.h1 i0)
    have h2 : 0 ≤ ∑ j ∈ (Finset.univ.filter fun j => j ≠ i0), opNorm (h.h2 i0 j) :=
      Finset.sum_nonneg (fun j _ => opN_nonneg _)
    linarith
  -- γ₀ ≥ 0
  have hγ00 : 0 ≤ gamma0 bc D ℓ α μ0 := by
    have hk : 0 ≤ kacRowSum bc α μ0 i0 := by
      unfold kacRowSum
      apply div_nonneg _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      apply Finset.sum_nonneg; intro j _
      have : 0 ≤ muW bc μ0 i0 j := by unfold muW; split_ifs <;> linarith
      exact mul_nonneg this (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact le_trans hk (le_ciSup (Set.finite_range _).bddAbove i0)
  set δ := deltaStar J (gamma0 bc D ℓ α μ0) gbar (qStar Ω) with hδ
  have hlSeq : lS = Real.sqrt (1 - qStar Ω) := rfl
  have hδ0 : 0 ≤ δ := by
    rw [hδ]; unfold deltaStar; rw [← hlSeq]; positivity
  -- on-site norms
  have hcen1 : ∀ i, (h.center e).h1 i =
      Rmap e i (h.h1 i + ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), Emap e j (h.h2 i j)) := by
    intro i
    show Rmap e i (h.h1 i) + ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), Rmap e i (Emap e j (h.h2 i j)) = _
    rw [W43C3.Rmap_add, W43C3.Rmap_sum]
  have hTnorm : ∀ i, opNorm ((h.center e).h1 i) ≤ 2 * gbar := by
    intro i
    rw [hcen1]
    refine (Rmap_norm e heU i _).trans ?_
    have : opNorm (h.h1 i + ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), Emap e j (h.h2 i j)) ≤ gbar := by
      refine (opN_add _ _).trans ?_
      refine le_trans ?_ (hrow i)
      apply add_le_add le_rfl
      refine (opN_sum _ _).trans (Finset.sum_le_sum (fun j _ => Emap_norm e heU j _))
    linarith
  have hPTP : ∀ i, Pproj e i * (h.center e).h1 i * Pproj e i = 0 := by
    intro i; rw [hcen1]; exact P_Rmap_P e heU i _
  have hTherm : ∀ i, ((h.center e).h1 i)ᴴ = (h.center e).h1 i := by
    intro i; rw [hcen1]
    apply Rmap_herm
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sum, (hk1 i).1.eq]
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hij : i ≠ j := Ne.symm (Finset.mem_filter.mp hj).2
    rw [Emap_herm, (hk2 i j hij).1.eq]
  have hQTP : ∀ i, opNorm (Qproj e i * (h.center e).h1 i * Pproj e i) ≤ δ := by
    intro i
    have hc3 := CollectivityEntanglement.claim_3 D d α J μ0 gbar Δ hD hα0 hαD hd hJ hμ0 hΔ bc ℓ hℓ h Ω E
      hmic' e he i
    have hl2 := CollectivityEntanglement.lemma_2 D d α J μ0 gbar Δ hD hα0 hαD hd hJ hμ0 hΔ bc ℓ hℓ h Ω E
      hmic' e he i
    simp only at hc3
    set l0 := Real.sqrt (lamMax (siteState Ω i)) with hl0
    have hl0S : lS ≤ l0 := by
      rw [hlSeq, hl0]; apply Real.sqrt_le_sqrt
      have := hqle i; unfold qOcc at this; linarith
    have hl00 : 0 < l0 := lt_of_lt_of_le hlS0 hl0S
    have hinv : 1 / l0 ≤ 1 / lS := one_div_le_one_div_of_le hlS0 hl0S
    have hsq : Real.sqrt (qOcc Ω i) ≤ Real.sqrt (qStar Ω) := Real.sqrt_le_sqrt (hqle i)
    have h2 : gbar / l0 * (1 + 1 / l0) * Real.sqrt (qOcc Ω i) ≤
        gbar / lS * (1 + 1 / lS) * Real.sqrt (qStar Ω) := by
      have a1 : gbar / l0 ≤ gbar / lS := div_le_div_of_nonneg_left hgbar hlS0 hl0S
      have a2 : 1 + 1 / l0 ≤ 1 + 1 / lS := by linarith
      have a3 : 0 ≤ gbar / l0 := div_nonneg hgbar hl00.le
      have a4 : 0 ≤ 1 + 1 / l0 := by positivity
      calc gbar / l0 * (1 + 1 / l0) * Real.sqrt (qOcc Ω i)
          ≤ gbar / lS * (1 + 1 / lS) * Real.sqrt (qOcc Ω i) := by
            apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
            exact mul_le_mul a1 a2 a4 (div_nonneg hgbar hlS0.le)
        _ ≤ gbar / lS * (1 + 1 / lS) * Real.sqrt (qStar Ω) := by
            apply mul_le_mul_of_nonneg_left hsq; positivity
    have h3 : δ = 16 * J * gamma0 bc D ℓ α μ0 * Real.sqrt (qStar Ω) / lS +
        gbar / lS * (1 + 1 / lS) * Real.sqrt (qStar Ω) := by
      rw [hδ]; unfold deltaStar; rw [← hlSeq]; field_simp
    rw [h3]
    linarith
  have hPTQ : ∀ i, opNorm (Pproj e i * (h.center e).h1 i * Qproj e i) ≤ δ := by
    intro i
    have : (Qproj e i * (h.center e).h1 i * Pproj e i)ᴴ = Pproj e i * (h.center e).h1 i * Qproj e i := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, P_herm, Q_herm, hTherm, Matrix.mul_assoc]
    rw [← this, opNorm_ct]
    exact hQTP i
  -- the pair data
  set W := piLe e L z with hW
  set Hint := (h.center e).internal L with hHint
  set nb := (nSites D ℓ : ℝ) ^ beta D α with hnb
  have hn1 : (1 : ℝ) ≤ nSites D ℓ := by
    have : 1 ≤ nSites D ℓ := Nat.one_le_iff_ne_zero.mpr (by unfold nSites; positivity)
    exact_mod_cast this
  have hnb0 : 0 < nb := Real.rpow_pos_of_pos (by linarith) _
  set γ := gammaBar bc α μ0 L with hγ
  have hγ0 : 0 ≤ γ := by
    rw [hγ]; unfold gammaBar; rw [dif_pos ⟨i0, by assumption⟩]
    exact le_trans (Real.sqrt_nonneg _) (Finset.le_sup' (fun i => sqSum bc α μ0 {i} (L.erase i)) (by assumption))
  set Cst := 8 * J * z * γ * Real.sqrt L.card / nb + 2 * gbar * z + 2 * δ * Real.sqrt ((z : ℝ) * L.card)
    with hCst
  have hCst0 : 0 ≤ Cst := by positivity
  have hQp : ∀ k, IsOrthProj (Qproj e k) := fun k => ⟨Q_herm e k, Q_idem e heU k⟩
  have hPp : ∀ k, IsOrthProj (Pproj e k) := fun k => ⟨P_herm e k, by
    unfold Pproj; rw [siteOp_mul', Ploc_idem _ (heU k)]⟩
  set w : Site D ℓ → Site D ℓ → ℝ := fun i j => muW bc μ0 i j * ((CollectivityEntanglement.dist bc i j : ℝ) ^ (-α)) with hw
  have hw0 : ∀ i j, 0 ≤ w i j := by
    intro i j
    have : 0 ≤ muW bc μ0 i j := by unfold muW; split_ifs <;> linarith
    exact mul_nonneg this (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hw2 : ∑ i ∈ L, ∑ j ∈ L.erase i, w i j ^ 2 ≤ L.card * γ ^ 2 := by
    have hrow2 : ∀ i ∈ L, ∑ j ∈ L.erase i, w i j ^ 2 ≤ γ ^ 2 := by
      intro i hi
      have hle : sqSum bc α μ0 {i} (L.erase i) ≤ γ := by
        rw [hγ]; unfold gammaBar; rw [dif_pos ⟨i, hi⟩]
        exact Finset.le_sup' (fun i => sqSum bc α μ0 {i} (L.erase i)) hi
      have hsq : sqSum bc α μ0 {i} (L.erase i) ^ 2 = ∑ j ∈ L.erase i, w i j ^ 2 := by
        unfold sqSum
        rw [Real.sq_sqrt (Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun j _ =>
          mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))), Finset.sum_singleton]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [hw]
        have hr : ((CollectivityEntanglement.dist bc i j : ℝ) ^ (-α)) ^ 2 =
            (CollectivityEntanglement.dist bc i j : ℝ) ^ (-(2 * α)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
          congr 1; push_cast; ring
        rw [mul_pow, hr]
      rw [← hsq]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    calc ∑ i ∈ L, ∑ j ∈ L.erase i, w i j ^ 2 ≤ ∑ _i ∈ L, γ ^ 2 := Finset.sum_le_sum hrow2
      _ = L.card * γ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcen2 : ∀ i ∈ L, ∀ j ∈ L.erase i, (h.center e).h2 i j = Rmap e i (Rmap e j (h.h2 i j)) := by
    intro i _ j hj
    have hij : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
    show (if i = j then 0 else Rmap e i (Rmap e j (h.h2 i j))) = _
    rw [if_neg hij]
  -- core estimate
  have hcore : ∀ φ : Cfg (microDims D ℓ d) → ℂ, vnorm φ = 1 → W *ᵥ φ = φ →
      ‖cip φ (Hint *ᵥ φ)‖ ≤ Cst := by
    intro φ hφ1 hφW
    have hnφ : nsq φ = 1 := by rw [← vnorm_sq_nsq, hφ1]; norm_num
    set p1 : Site D ℓ → ℝ := fun i => nsq (Qproj e i *ᵥ φ) with hp1
    set p2 : Site D ℓ → Site D ℓ → ℝ := fun i j => nsq (Qproj e j *ᵥ (Qproj e i *ᵥ φ)) with hp2
    have hp1_0 : ∀ i, 0 ≤ p1 i := fun i => nsq_nonneg _
    have hp2_0 : ∀ i j, 0 ≤ p2 i j := fun i j => nsq_nonneg _
    have hsum_dev : ∀ (X : Finset (Site D ℓ)) (v : Cfg (microDims D ℓ d) → ℂ),
        (cip v (devNum e X *ᵥ v)).re = ∑ i ∈ X, nsq (Qproj e i *ᵥ v) := by
      intro X v
      unfold devNum
      rw [Matrix.sum_mulVec]
      have : cip v (∑ i ∈ X, Qproj e i *ᵥ v) = ∑ i ∈ X, cip v (Qproj e i *ᵥ v) := by
        unfold cip; simp only [Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
      rw [this, Complex.re_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [cip_proj _ (hQp i)]; simp
    have hS1 : ∑ i ∈ L, p1 i ≤ z := by
      have := devNum_bound e heU L z φ hφW
      rw [hsum_dev, hnφ, mul_one] at this
      exact this
    have hp2e : ∀ i j, i ≠ j → (cip φ ((Qproj e i * Qproj e j) *ᵥ φ)).re = p2 i j := by
      intro i j hij
      have e1 : cip φ ((Qproj e i * Qproj e j) *ᵥ φ) = cip (Qproj e i *ᵥ φ) (Qproj e j *ᵥ (Qproj e i *ᵥ φ)) := by
        calc cip φ ((Qproj e i * Qproj e j) *ᵥ φ) = cip φ (Qproj e i *ᵥ (Qproj e j *ᵥ φ)) := by
              rw [Matrix.mulVec_mulVec]
          _ = cip (Qproj e i *ᵥ φ) (Qproj e j *ᵥ φ) := by rw [cip_mulVec, (hQp i).1.eq]
          _ = cip (Qproj e i *ᵥ (Qproj e i *ᵥ φ)) (Qproj e j *ᵥ φ) := by
              rw [Matrix.mulVec_mulVec, (hQp i).2]
          _ = cip (Qproj e i *ᵥ φ) (Qproj e i *ᵥ (Qproj e j *ᵥ φ)) := by
              symm; rw [cip_mulVec, (hQp i).1.eq]
          _ = cip (Qproj e i *ᵥ φ) (Qproj e j *ᵥ (Qproj e i *ᵥ φ)) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, siteOp_comm_Q e i j hij]
      rw [e1, cip_proj _ (hQp j)]; simp [hp2]
    have hS2 : ∑ i ∈ L, ∑ j ∈ L.erase i, p2 i j ≤ (z : ℝ) ^ 2 := by
      have hb := devNum_sq_bound e heU L z φ hφW
      rw [devNum_sq_expand e heU L, Matrix.add_mulVec, cip_add_right', Complex.add_re, hsum_dev, hnφ,
        mul_one] at hb
      have hexp : (cip φ ((∑ i ∈ L, ∑ j ∈ L.erase i, Qproj e i * Qproj e j) *ᵥ φ)).re =
          ∑ i ∈ L, ∑ j ∈ L.erase i, p2 i j := by
        rw [Matrix.sum_mulVec]
        have hs : ∀ (T : Finset (Site D ℓ)) (f : Site D ℓ → Cfg (microDims D ℓ d) → ℂ),
            cip φ (∑ k ∈ T, f k) = ∑ k ∈ T, cip φ (f k) := by
          intro T f; unfold cip; simp only [Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
        rw [hs, Complex.re_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Matrix.sum_mulVec, hs, Complex.re_sum]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        exact hp2e i j (Ne.symm (Finset.ne_of_mem_erase hj))
      rw [hexp] at hb
      have : 0 ≤ ∑ i ∈ L, nsq (Qproj e i *ᵥ φ) := Finset.sum_nonneg (fun i _ => nsq_nonneg _)
      linarith
    -- pair term bound
    have hterm : ∀ i ∈ L, ∀ j ∈ L.erase i, ‖cip φ ((h.center e).h2 i j *ᵥ φ)‖ ≤
        8 * J / nb * (w i j * (Real.sqrt (p2 i j) + Real.sqrt (p1 i * p1 j))) := by
      intro i hi j hj
      have hij : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
      rw [hcen2 i hi j hj]
      set T := Rmap e i (Rmap e j (h.h2 i j)) with hT
      have hTH : T.IsHermitian := Rmap_herm e i _ (Rmap_herm e j _ (hk2 i j hij).1.eq)
      have hTS : IsSupportedOn T {i, j} :=
        Rmap_supp e i _ _ (by simp) (Rmap_supp e j _ _ (by simp) (hk2 i j hij).2)
      have hTPi : Pproj e i * T * Pproj e i = 0 := P_Rmap_P e heU i _
      have hTPj : Pproj e j * T * Pproj e j = 0 := by
        rw [hT, Pj_Rmap_Pj e i j hij, P_Rmap_P e heU j, Rmap_zero]
      have hL1 := CollectivityEntanglement.lemma_1 e heU i j hij T hTH hTS hTPi hTPj φ hφ1
      have hTn : opNorm T ≤ 4 * (J * w i j / nb) := by
        have h1 := Rmap_norm e heU i (Rmap e j (h.h2 i j))
        have h2 := Rmap_norm e heU j (h.h2 i j)
        have h3 := hK i j hij
        have h3' : opNorm (h.h2 i j) ≤ J * w i j / nb := by
          refine le_trans h3 (le_of_eq ?_)
          simp only [hw, hnb]
          rw [Real.rpow_neg (Nat.cast_nonneg _)]
          field_simp
        linarith
      have hpos : 0 ≤ Real.sqrt (p2 i j) + Real.sqrt (p1 i * p1 j) := by positivity
      have hp1e : ∀ k, (expect (Qproj e k) φ).re = p1 k := by
        intro k; unfold expect; rw [← cip_eq_inner, cip_proj _ (hQp k)]; simp [hp1]
      have hp2e' : (expect (Qproj e i * Qproj e j) φ).re = p2 i j := hp2e i j hij
      calc ‖cip φ (T *ᵥ φ)‖ = ‖expect T φ‖ := rfl
        _ ≤ 2 * opNorm T * (Real.sqrt (expect (Qproj e i * Qproj e j) φ).re +
            Real.sqrt ((expect (Qproj e i) φ).re * (expect (Qproj e j) φ).re)) := hL1
        _ = 2 * opNorm T * (Real.sqrt (p2 i j) + Real.sqrt (p1 i * p1 j)) := by
            rw [hp2e', hp1e, hp1e]
        _ ≤ 2 * (4 * (J * w i j / nb)) * (Real.sqrt (p2 i j) + Real.sqrt (p1 i * p1 j)) := by
            apply mul_le_mul_of_nonneg_right _ hpos; linarith
        _ = 8 * J / nb * (w i j * (Real.sqrt (p2 i j) + Real.sqrt (p1 i * p1 j))) := by ring
    -- Cauchy-Schwarz on the pairs
    have hCS1 : ∑ i ∈ L, ∑ j ∈ L.erase i, w i j * Real.sqrt (p2 i j) ≤ Real.sqrt (L.card * γ ^ 2) * z := by
      rw [Finset.sum_sigma' L (fun i => L.erase i) (fun i j => w i j * Real.sqrt (p2 i j))]
      refine le_trans (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) ?_
      rw [← Finset.sum_sigma' L (fun i => L.erase i) (fun i j => w i j ^ 2),
        ← Finset.sum_sigma' L (fun i => L.erase i) (fun i j => Real.sqrt (p2 i j) ^ 2)]
      apply mul_le_mul (Real.sqrt_le_sqrt hw2) _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      calc Real.sqrt (∑ i ∈ L, ∑ j ∈ L.erase i, Real.sqrt (p2 i j) ^ 2)
          = Real.sqrt (∑ i ∈ L, ∑ j ∈ L.erase i, p2 i j) := by
            congr 1
            exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => Real.sq_sqrt (hp2_0 i j)))
        _ ≤ Real.sqrt ((z : ℝ) ^ 2) := Real.sqrt_le_sqrt hS2
        _ = z := Real.sqrt_sq (Nat.cast_nonneg _)
    have hCS2 : ∑ i ∈ L, ∑ j ∈ L.erase i, w i j * Real.sqrt (p1 i * p1 j) ≤ Real.sqrt (L.card * γ ^ 2) * z := by
      rw [Finset.sum_sigma' L (fun i => L.erase i) (fun i j => w i j * Real.sqrt (p1 i * p1 j))]
      refine le_trans (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) ?_
      rw [← Finset.sum_sigma' L (fun i => L.erase i) (fun i j => w i j ^ 2),
        ← Finset.sum_sigma' L (fun i => L.erase i) (fun i j => Real.sqrt (p1 i * p1 j) ^ 2)]
      apply mul_le_mul (Real.sqrt_le_sqrt hw2) _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      calc Real.sqrt (∑ i ∈ L, ∑ j ∈ L.erase i, Real.sqrt (p1 i * p1 j) ^ 2)
          = Real.sqrt (∑ i ∈ L, ∑ j ∈ L.erase i, p1 i * p1 j) := by
            congr 1
            exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
              Real.sq_sqrt (mul_nonneg (hp1_0 i) (hp1_0 j))))
        _ ≤ Real.sqrt ((z : ℝ) ^ 2) := by
            apply Real.sqrt_le_sqrt
            calc ∑ i ∈ L, ∑ j ∈ L.erase i, p1 i * p1 j ≤ ∑ i ∈ L, ∑ j ∈ L, p1 i * p1 j := by
                  apply Finset.sum_le_sum; intro i _
                  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                    (fun j _ _ => mul_nonneg (hp1_0 i) (hp1_0 j))
              _ = (∑ i ∈ L, p1 i) * ∑ j ∈ L, p1 j := by rw [Finset.sum_mul_sum]
              _ ≤ (z : ℝ) * z := mul_le_mul hS1 hS1 (Finset.sum_nonneg (fun j _ => hp1_0 j)) (Nat.cast_nonneg _)
              _ = (z : ℝ) ^ 2 := by ring
        _ = z := Real.sqrt_sq (Nat.cast_nonneg _)
    have hsqL : Real.sqrt (L.card * γ ^ 2) = γ * Real.sqrt L.card := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hγ0]; ring
    -- on-site sum
    have hon : ∑ i ∈ L, ‖cip φ ((h.center e).h1 i *ᵥ φ)‖ ≤ 2 * gbar * z + 2 * δ * Real.sqrt ((z : ℝ) * L.card) := by
      have h1 : ∀ i ∈ L, ‖cip φ ((h.center e).h1 i *ᵥ φ)‖ ≤ 2 * gbar * p1 i + 2 * δ * Real.sqrt (p1 i) :=
        fun i _ => onsite_bound (Pproj e i) (Qproj e i) _ (hPp i) (hQp i) (P_add_Q e i) (hPTP i)
          (2 * gbar) δ (hTnorm i) (hQTP i) (hPTQ i) φ hφ1
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hs : ∑ i ∈ L, Real.sqrt (p1 i) ≤ Real.sqrt ((z : ℝ) * L.card) := by
        have := Real.sum_mul_le_sqrt_mul_sqrt L (fun _ => (1 : ℝ)) (fun i => Real.sqrt (p1 i))
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at this
        refine this.trans ?_
        rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
        apply Real.sqrt_le_sqrt
        rw [Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (hp1_0 i))]
        have : (L.card : ℝ) * ∑ i ∈ L, p1 i ≤ L.card * z := mul_le_mul_of_nonneg_left hS1 (Nat.cast_nonneg _)
        linarith
      have a1 := mul_le_mul_of_nonneg_left hS1 (by linarith : (0 : ℝ) ≤ 2 * gbar)
      have a2 := mul_le_mul_of_nonneg_left hs (by linarith : (0 : ℝ) ≤ 2 * δ)
      linarith
    -- assemble
    have hdecomp : cip φ (Hint *ᵥ φ) = ∑ i ∈ L, cip φ ((h.center e).h1 i *ᵥ φ) +
        (1 / 2 : ℂ) * ∑ i ∈ L, ∑ j ∈ L.erase i, cip φ ((h.center e).h2 i j *ᵥ φ) := by
      have hs : ∀ {β : Type} (T : Finset β) (f : β → Cfg (microDims D ℓ d) → ℂ),
          cip φ (∑ k ∈ T, f k) = ∑ k ∈ T, cip φ (f k) := by
        intro β T f; unfold cip; simp only [Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
      rw [hHint]; unfold TwoLocal.internal
      rw [Matrix.add_mulVec, cip_add_right', Matrix.sum_mulVec, hs, Matrix.smul_mulVec, cip_smul_right,
        Matrix.sum_mulVec, hs]
      congr 2
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Matrix.sum_mulVec, hs]
    rw [hdecomp]
    refine (norm_add_le _ _).trans ?_
    have hpair : ‖(1 / 2 : ℂ) * ∑ i ∈ L, ∑ j ∈ L.erase i, cip φ ((h.center e).h2 i j *ᵥ φ)‖ ≤
        8 * J * z * γ * Real.sqrt L.card / nb := by
      rw [norm_mul]
      have hn2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
      rw [hn2]
      have hb : ‖∑ i ∈ L, ∑ j ∈ L.erase i, cip φ ((h.center e).h2 i j *ᵥ φ)‖ ≤
          8 * J / nb * (∑ i ∈ L, ∑ j ∈ L.erase i, w i j * Real.sqrt (p2 i j) +
            ∑ i ∈ L, ∑ j ∈ L.erase i, w i j * Real.sqrt (p1 i * p1 j)) := by
        refine le_trans (norm_sum_le _ _) ?_
        refine le_trans (Finset.sum_le_sum (fun i _ => norm_sum_le _ _)) ?_
        refine le_trans (Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => hterm i hi j hj))) ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine le_of_eq (Finset.sum_congr rfl (fun i _ => ?_))
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_); ring
      have h8 : 0 ≤ 8 * J / nb := by positivity
      calc 1 / 2 * ‖∑ i ∈ L, ∑ j ∈ L.erase i, cip φ ((h.center e).h2 i j *ᵥ φ)‖
          ≤ 1 / 2 * (8 * J / nb * (Real.sqrt (L.card * γ ^ 2) * z + Real.sqrt (L.card * γ ^ 2) * z)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add hCS1 hCS2) h8)
        _ = 8 * J * z * γ * Real.sqrt L.card / nb := by rw [hsqL]; field_simp; ring
    have := norm_sum_le L (fun i => cip φ ((h.center e).h1 i *ᵥ φ))
    rw [hCst]
    linarith
  -- scaling
  have hWP : IsOrthProj W := by rw [hW, piLe_eq]; exact secF_proj e heU L _ (Finset.filter_subset _ _)
  have hgen : ∀ ψ : Cfg (microDims D ℓ d) → ℂ, W *ᵥ ψ = ψ → ‖cip ψ (Hint *ᵥ ψ)‖ ≤ Cst * nsq ψ := by
    intro ψ h0
    by_cases hz : nsq ψ = 0
    · have : ψ = 0 := nsq_zero_imp ψ hz
      rw [this]; simp [cip, nsq]
    · have hpos : 0 < nsq ψ := lt_of_le_of_ne (nsq_nonneg _) (Ne.symm hz)
      set ν := vnorm ψ with hν
      have hν0 : 0 < ν := by rw [hν, vnorm_eq_sqrt]; exact Real.sqrt_pos.mpr hpos
      have hν2 : ν ^ 2 = nsq ψ := by rw [hν, vnorm_sq_nsq]
      set φ := ((1 / ν : ℝ) : ℂ) • ψ with hφ
      have hφn : vnorm φ = 1 := by
        rw [vnorm_eq_sqrt, hφ, nsq_smul, Complex.normSq_ofReal, ← hν2]
        rw [show 1 / ν * (1 / ν) * ν ^ 2 = 1 by field_simp]
        exact Real.sqrt_one
      have hφ0 : W *ᵥ φ = φ := by rw [hφ, Matrix.mulVec_smul, h0]
      have hc := hcore φ hφn hφ0
      have hscale : cip ψ (Hint *ᵥ ψ) = ((ν ^ 2 : ℝ) : ℂ) * cip φ (Hint *ᵥ φ) := by
        rw [hφ, Matrix.mulVec_smul, cip_smul_left, cip_smul_right]
        simp only [Complex.star_def, Complex.conj_ofReal]
        rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        rw [show ν ^ 2 * (1 / ν) * (1 / ν) = 1 by field_simp]
        simp
      rw [hscale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hν2]
      calc nsq ψ * ‖cip φ (Hint *ᵥ φ)‖ ≤ nsq ψ * Cst := mul_le_mul_of_nonneg_left hc (nsq_nonneg _)
        _ = Cst * nsq ψ := by ring
  have hHintH : Hintᴴ = Hint := by
    rw [hHint]; unfold TwoLocal.internal
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sum]
    congr 1
    · exact Finset.sum_congr rfl (fun i _ => hTherm i)
    · congr 1
      · simp
      · refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Matrix.conjTranspose_sum]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hij : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
        rw [hcen2 i hi j hj]
        exact Rmap_herm e i _ (Rmap_herm e j _ (hk2 i j hij).1.eq)
  refine herm_norm_le _ ?_ Cst hCst0 ?_
  · show (W * Hint * W)ᴴ = W * Hint * W
    rw [Matrix.conjTranspose_mul (W * Hint) W, Matrix.conjTranspose_mul W Hint, hWP.1.eq, hHintH]
    simp only [Matrix.mul_assoc]
  · intro x
    have e1 : cip x ((W * Hint * W) *ᵥ x) = cip (W *ᵥ x) (Hint *ᵥ (W *ᵥ x)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cip_mulVec x W, hWP.1.eq]
    rw [e1]
    have h0 : W *ᵥ (W *ᵥ x) = W *ᵥ x := by rw [Matrix.mulVec_mulVec, hWP.2]
    refine le_trans (hgen _ h0) ?_
    exact mul_le_mul_of_nonneg_left (proj_contr W hWP x) hCst0
