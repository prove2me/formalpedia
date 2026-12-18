-- Prove2me | solution 1 for CollectivityEntanglement.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:33:40.829674+00:00
-- url     : https://prove2.me/submissions/52113f7b-a5fe-4fae-bfd4-22334fd65049

import Mathlib
import Definitions.hex_be.hex_23.Def_CollectivityEntanglement_Basic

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

open A4CL6 in
theorem solution {κ τ : Type*} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (H : Matrix κ κ ℂ) (hH : H.IsHermitian) (Ω : κ → ℂ) (E Δ : ℝ) (hΔ : 0 < Δ)
    (hΩ : IsGappedGroundState H Ω E Δ) (P : Matrix κ κ ℂ) (hP : IsOrthProj P) (hrank : 2 ≤ P.rank)
    (V : Matrix τ κ ℂ) (hV : IsCoisometryOnto V P)
    (hεP : vnorm ((1 - P) *ᵥ Ω) ^ 2 < 1) :
    let εP := vnorm ((1 - P) *ᵥ Ω) ^ 2
    let εE := (expect ((1 - P) * (H - (E : ℂ) • 1) * (1 - P)) Ω).re
    let eP := εE / (1 - εP)
    let HP := V * H * Vᴴ
    E0 HP ≤ E + eP ∧ E + Δ ≤ E1 HP ∧
      (eP < Δ → ∃ ΩP : τ → ℂ, IsGappedGroundState HP ΩP (E0 HP) (Δ - eP) ∧
        vnorm (Vᴴ *ᵥ ΩP - Ω) ≤ Real.sqrt (2 * eP / Δ)) := by
  intro εP εE eP HP
  obtain ⟨hΩn, hΩe, hgap⟩ := hΩ
  obtain ⟨hPh, hPP⟩ := hP
  obtain ⟨hVV, hVP⟩ := hV
  have hHPh : HP.IsHermitian := by
    show (V * H * Vᴴ)ᴴ = V * H * Vᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq,
      Matrix.mul_assoc]
  have hN : 2 ≤ Fintype.card τ := by
    refine le_trans hrank ?_
    rw [← hVP]
    exact le_trans (Matrix.rank_mul_le_right _ _) (Matrix.rank_le_card_height V)
  obtain ⟨i0, i1, h01, hl0, hl1, hmin, hsec⟩ := idx_facts hHPh hN
  -- the shifted Hamiltonian
  set M : Matrix κ κ ℂ := H - (E : ℂ) • 1 with hMdef
  have hMh : Mᴴ = M := by
    rw [hMdef, Matrix.conjTranspose_sub, hH.eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  have hMΩ : M *ᵥ Ω = 0 := by
    rw [hMdef, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hΩe, sub_self]
  have hMre : ∀ ψ : κ → ℂ, (cip ψ (M *ᵥ ψ)).re = (cip ψ (H *ᵥ ψ)).re - E * nsq ψ := by
    intro ψ
    rw [hMdef, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, cip_sub_right,
      cip_smul_right, cip_self, Complex.sub_re]
    simp
  have hnsqΩ : nsq Ω = 1 := by rw [← vnorm_sq_nsq, hΩn]; norm_num
  have hcipΩΩ : cip Ω Ω = 1 := by rw [cip_self, hnsqΩ]; simp
  have hgapq : ∀ ψ : κ → ℂ, cip Ω ψ = 0 → Δ * nsq ψ ≤ (cip ψ (M *ᵥ ψ)).re := by
    intro ψ hψ
    have h := hgap ψ hψ
    rw [vnorm_sq_nsq] at h
    exact h
  -- lower bound by the overlap with the ground state
  have hlow : ∀ φ : κ → ℂ, Δ * (nsq φ - Complex.normSq (cip Ω φ)) ≤ (cip φ (M *ᵥ φ)).re ∧
      Complex.normSq (cip Ω φ) ≤ nsq φ := by
    intro φ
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
    refine ⟨?_, ?_⟩
    · rw [hq]
      have := hgapq ψ hψΩ
      rw [hnsq]; simp only [add_sub_cancel_right]; exact this
    · rw [hnsq]; linarith [nsq_nonneg ψ]
  -- facts about the coisometry
  have hcipV : ∀ x y : τ → ℂ, cip x (HP *ᵥ y) = cip (Vᴴ *ᵥ x) (H *ᵥ (Vᴴ *ᵥ y)) := by
    intro x y
    show cip x ((V * H * Vᴴ) *ᵥ y) = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact cip_mulVec' _ _ _
  have hnsqV : ∀ w : τ → ℂ, nsq (Vᴴ *ᵥ w) = nsq w := by
    intro w
    rw [nsq_eq_re, nsq_eq_re, cip_mulVec', Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec,
      hVV, Matrix.one_mulVec]
  have hP1h : (1 - P)ᴴ = 1 - P := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh.eq]
  set q : κ → ℂ := (1 - P) *ᵥ Ω with hq
  have hΩsplit : P *ᵥ Ω = Ω - q := by
    rw [hq, Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  have hcross : cip (P *ᵥ Ω) q = 0 := by
    rw [cip_swap, cip_mulVec', hPh.eq, hq, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hPP,
      sub_self, Matrix.zero_mulVec]
    simp [cip]
  have hεP' : εP = nsq q := by show vnorm ((1 - P) *ᵥ Ω) ^ 2 = nsq q; rw [vnorm_sq_nsq]
  have hnsqPΩ : nsq (P *ᵥ Ω) = 1 - εP := by
    have h1 : cip Ω Ω = cip (P *ᵥ Ω) (P *ᵥ Ω) + cip q q := by
      have hΩeq : Ω = P *ᵥ Ω + q := by rw [hΩsplit]; abel
      conv_lhs => rw [hΩeq]
      rw [cip_add_left', cip_add_right', cip_add_right', hcross, cip_swap (P *ᵥ Ω) q, hcross,
        star_zero]
      ring
    have h2 := congrArg Complex.re h1
    rw [Complex.add_re, ← nsq_eq_re, ← nsq_eq_re, ← nsq_eq_re, hnsqΩ] at h2
    rw [hεP']
    linarith
  set x : τ → ℂ := V *ᵥ Ω with hx
  have hVx : Vᴴ *ᵥ x = P *ᵥ Ω := by rw [hx, Matrix.mulVec_mulVec, hVP]
  have hnsqx : nsq x = 1 - εP := by
    rw [← hnsqV x, hVx, hnsqPΩ]
  have hεE' : εE = (cip q (M *ᵥ q)).re := by
    show (expect ((1 - P) * M * (1 - P)) Ω).re = _
    unfold expect
    rw [← cip_eq_inner, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cip_mulVec, hP1h]
  have hxq : (cip x (HP *ᵥ x)).re = E * (1 - εP) + εE := by
    rw [hcipV, hVx]
    have h1 := hMre (P *ᵥ Ω)
    have h2 : (cip (P *ᵥ Ω) (M *ᵥ (P *ᵥ Ω))).re = εE := by
      rw [hεE', hΩsplit, Matrix.mulVec_sub, hMΩ, zero_sub, cip_sub_left]
      have h0 : cip Ω (M *ᵥ q) = 0 := by
        rw [cip_mulVec, hMh, hMΩ]; simp [cip]
      have hneg : ∀ a b : κ → ℂ, cip a (-b) = -cip a b := by
        intro a b; simp [cip, Finset.sum_neg_distrib]
      rw [hneg, hneg, h0]
      simp
    rw [← hnsqPΩ]
    linarith
  have hray : ∀ y : τ → ℂ, E0 HP * nsq y ≤ (cip y (HP *ᵥ y)).re := by
    intro y
    rw [rayleigh hHPh, nsq_U hHPh, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hmin i) (Complex.normSq_nonneg _))
  have h1εP : 0 < 1 - εP := by
    show 0 < 1 - vnorm ((1 - P) *ᵥ Ω) ^ 2
    linarith
  have claim1 : E0 HP ≤ E + eP := by
    have h := hray x
    rw [hnsqx, hxq] at h
    show E0 HP ≤ E + εE / (1 - εP)
    rw [← sub_nonneg]
    have : E + εE / (1 - εP) - E0 HP = (E * (1 - εP) + εE - E0 HP * (1 - εP)) / (1 - εP) := by
      field_simp
    rw [this]
    exact div_nonneg (by linarith) h1εP.le
  -- eigenvectors of the compressed Hamiltonian
  have hnsq_u : ∀ i, nsq (uvec hHPh i) = 1 := by
    intro i
    rw [nsq_U hHPh, Ustar_uvec]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_apply, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hRay_u : ∀ i, (cip (uvec hHPh i) (HP *ᵥ uvec hHPh i)).re = hHPh.eigenvalues i := by
    intro i
    rw [M_uvec, cip_smul_right, cip_self, hnsq_u]
    simp
  have hgapV : ∀ w : τ → ℂ, cip Ω (Vᴴ *ᵥ w) = 0 → (E + Δ) * nsq w ≤ (cip w (HP *ᵥ w)).re := by
    intro w hw
    rw [hcipV, ← hnsqV w]
    have h1 := hgapq (Vᴴ *ᵥ w) hw
    have h2 := hMre (Vᴴ *ᵥ w)
    linarith
  have hE01 : E0 HP ≤ E1 HP := by rw [← hl1]; exact hmin i1
  have claim2 : E + Δ ≤ E1 HP := by
    set u0 := uvec hHPh i0 with hu0
    set u1 := uvec hHPh i1 with hu1
    set c0 := cip Ω (Vᴴ *ᵥ u0) with hc0
    set c1 := cip Ω (Vᴴ *ᵥ u1) with hc1
    by_cases hc0z : c0 = 0
    · have h := hgapV u0 hc0z
      rw [hnsq_u, mul_one, hRay_u, hl0] at h
      linarith
    · set w : τ → ℂ := c1 • u0 - c0 • u1 with hw
      have hwperp : cip Ω (Vᴴ *ᵥ w) = 0 := by
        rw [hw, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, cip_sub_right,
          cip_smul_right, cip_smul_right, ← hc0, ← hc1]
        ring
      have hUw : ∀ i, ((Umat hHPh)ᴴ *ᵥ w) i =
          (if i = i0 then c1 else 0) - (if i = i1 then c0 else 0) := by
        intro i
        rw [hw, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hu0, hu1, Ustar_uvec,
          Ustar_uvec]
        simp [Pi.single_apply]
      have hup : (cip w (HP *ᵥ w)).re ≤ E1 HP * nsq w := by
        rw [rayleigh hHPh, nsq_U hHPh, Finset.mul_sum]
        refine Finset.sum_le_sum (fun i _ => ?_)
        by_cases hi0 : i = i0
        · subst hi0
          exact mul_le_mul_of_nonneg_right (by rw [hl0]; exact hE01) (Complex.normSq_nonneg _)
        · by_cases hi1 : i = i1
          · subst hi1; rw [hl1]
          · rw [hUw i, if_neg hi0, if_neg hi1, sub_zero]; simp
      have hpos : 0 < nsq w := by
        rw [nsq_U hHPh]
        have hterm : Complex.normSq (((Umat hHPh)ᴴ *ᵥ w) i1) = Complex.normSq c0 := by
          rw [hUw i1, if_neg (Ne.symm h01), if_pos rfl, zero_sub, Complex.normSq_neg]
        have h1 : Complex.normSq c0 ≤ ∑ i, Complex.normSq (((Umat hHPh)ᴴ *ᵥ w) i) := by
          rw [← hterm]
          exact Finset.single_le_sum (f := fun i => Complex.normSq (((Umat hHPh)ᴴ *ᵥ w) i))
            (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ i1)
        have h2 : 0 < Complex.normSq c0 := Complex.normSq_pos.mpr hc0z
        linarith
      have h := hgapV w hwperp
      have h3 : (E + Δ) * nsq w ≤ E1 HP * nsq w := le_trans h hup
      exact le_of_mul_le_mul_right h3 hpos
  refine ⟨claim1, claim2, ?_⟩
  intro heP
  set u0 := uvec hHPh i0 with hu0
  set c0 := cip Ω (Vᴴ *ᵥ u0) with hc0
  set z : ℂ := if c0 = 0 then 1 else star c0 / ((‖c0‖ : ℝ) : ℂ) with hz
  have hz1 : Complex.normSq z = 1 := by
    rw [hz]
    split_ifs with h
    · simp
    · rw [Complex.normSq_div, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, norm_star]
      have : ‖c0‖ ≠ 0 := norm_ne_zero_iff.mpr h
      field_simp
  have hz0 : z ≠ 0 := by
    intro h; rw [h, Complex.normSq_zero] at hz1; norm_num at hz1
  have hzc : z * c0 = ((‖c0‖ : ℝ) : ℂ) := by
    rw [hz]
    split_ifs with h
    · rw [h]; simp
    · have hn : ((‖c0‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
      rw [div_mul_eq_mul_div, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      field_simp
      push_cast
      ring
  set ΩP : τ → ℂ := z • u0 with hΩP
  have hnsqΩP : nsq ΩP = 1 := by rw [hΩP, nsq_smul, hz1, hnsq_u, one_mul]
  have hHPΩP : HP *ᵥ ΩP = ((E0 HP : ℝ) : ℂ) • ΩP := by
    rw [hΩP, Matrix.mulVec_smul, hu0, M_uvec, hl0, smul_comm]
  refine ⟨ΩP, ⟨?_, hHPΩP, ?_⟩, ?_⟩
  · have hv : vnorm ΩP = Real.sqrt (nsq ΩP) := rfl
    rw [hv, hnsqΩP, Real.sqrt_one]
  · intro ψ hψ
    rw [← cip_eq_inner, hΩP, cip_smul_left] at hψ
    have hψ0 : cip u0 ψ = 0 := by
      rcases mul_eq_zero.mp hψ with h | h
      · exact absurd (star_eq_zero.mp h) hz0
      · exact h
    have hUψ0 : ((Umat hHPh)ᴴ *ᵥ ψ) i0 = 0 := by rw [Ustar_apply]; exact hψ0
    have hexp : (expect (HP - ((E0 HP : ℝ) : ℂ) • 1) ψ).re =
        (cip ψ (HP *ᵥ ψ)).re - E0 HP * nsq ψ := by
      unfold expect
      rw [← cip_eq_inner, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, cip_sub_right,
        cip_smul_right, cip_self, Complex.sub_re]
      simp
    have hlowψ : E1 HP * nsq ψ ≤ (cip ψ (HP *ᵥ ψ)).re := by
      rw [rayleigh hHPh, nsq_U hHPh, Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      by_cases hi : i = i0
      · subst hi; rw [hUψ0]; simp
      · exact mul_le_mul_of_nonneg_right (hsec i hi) (Complex.normSq_nonneg _)
    rw [hexp, vnorm_sq_nsq]
    have hn := nsq_nonneg ψ
    have : (Δ - eP) * nsq ψ ≤ (E1 HP - E0 HP) * nsq ψ :=
      mul_le_mul_of_nonneg_right (by linarith) hn
    nlinarith
  · -- closeness
    set φ : κ → ℂ := Vᴴ *ᵥ ΩP with hφ
    have hnsqφ : nsq φ = 1 := by rw [hφ, hnsqV, hnsqΩP]
    have ha : cip Ω φ = ((‖c0‖ : ℝ) : ℂ) := by
      rw [hφ, hΩP, Matrix.mulVec_smul, cip_smul_right, ← hc0, hzc]
    have hMφ : (cip φ (M *ᵥ φ)).re = E0 HP - E := by
      rw [hMre, hnsqφ, hφ, ← hcipV, hHPΩP, cip_smul_right, cip_self, hnsqΩP]
      simp
    obtain ⟨hl, hle⟩ := hlow φ
    rw [hnsqφ, ha, Complex.normSq_ofReal, hMφ] at hl
    rw [hnsqφ, ha, Complex.normSq_ofReal] at hle
    have hc1 : ‖c0‖ ≤ 1 := by nlinarith [norm_nonneg c0]
    have hdist : nsq (φ - Ω) = 2 - 2 * ‖c0‖ := by
      have h1 : cip (φ - Ω) (φ - Ω) = cip φ φ - cip φ Ω - cip Ω φ + cip Ω Ω := by
        rw [cip_sub_left, cip_sub_right, cip_sub_right]; ring
      rw [nsq_eq_re, h1, cip_swap Ω φ, ha, hcipΩΩ, cip_self, hnsqφ]
      simp
      ring
    have hkey : 2 - 2 * ‖c0‖ ≤ 2 * eP / Δ := by
      have h2 : 1 - ‖c0‖ * ‖c0‖ ≤ eP / Δ := by
        rw [le_div_iff₀ hΔ]; nlinarith
      have h3 : 2 - 2 * ‖c0‖ ≤ 2 * (1 - ‖c0‖ * ‖c0‖) := by nlinarith [norm_nonneg c0]
      calc 2 - 2 * ‖c0‖ ≤ 2 * (1 - ‖c0‖ * ‖c0‖) := h3
        _ ≤ 2 * (eP / Δ) := by linarith
        _ = 2 * eP / Δ := by ring
    have hv : vnorm (φ - Ω) = Real.sqrt (nsq (φ - Ω)) := rfl
    rw [hv, hdist]
    exact Real.sqrt_le_sqrt hkey
