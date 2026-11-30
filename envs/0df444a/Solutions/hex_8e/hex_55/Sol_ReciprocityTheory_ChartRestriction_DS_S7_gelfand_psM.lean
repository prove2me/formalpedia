-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.S7.gelfand_psM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:17:42.892549+00:00
-- url     : https://prove2.me/submissions/d5182136-1827-4383-8c06-d7089279a0eb

import Definitions.hex_5a.hex_f9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IsClosedKset
import Definitions.hex_b8.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_GelfandPhi
import Definitions.hex_7c.hex_cc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ContinuousOnFderivPhiP
import Definitions.hex_f9.hex_46.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_GelfandPsB
import Definitions.hex_da.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_GelfandPs
import Theorems.hex_ba.hex_37.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_gelfand_Fint
import Theorems.hex_c2.hex_44.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_gelfand_conj
import Theorems.hex_aa.hex_86.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_isOpen_omega
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_DS_S7_Ps1_isOpen_Uset
import Theorems.hex_37.hex_32.Thm_ReciprocityTheory_ChartRestriction_DS_S7_Ps1_posSet_subset_Uset
import Theorems.hex_8d.hex_27.Thm_ReciprocityTheory_ChartRestriction_DS_S7_Ps1_toMK_inv_eq
import Theorems.hex_46.hex_b6.Thm_ReciprocityTheory_ChartRestriction_DS_S7_compactSpace_KG
import Theorems.hex_76.hex_c6.Thm_ReciprocityTheory_ChartRestriction_DS_S7_gelfand_phiM
import Theorems.hex_9c.hex_22.Thm_ReciprocityTheory_ChartRestriction_DS_S7_isOpen_omega
import Theorems.hex_22.hex_a2.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psM_holo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Finset MeasureTheory Matrix
open scoped ComplexOrder ContDiff ENNReal
namespace ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {ε : Fin n → Bool} {Λ : Fin n → ℝ}
private lemma conj_single_lemma (A B : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    A * Matrix.single a b (1 : ℂ) * B =
      ∑ c, ∑ d, (Aᵀ a c * Bᵀ d b) • Matrix.single c d (1 : ℂ) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply, ite_and, ite_mul, mul_ite,
    Finset.sum_ite_eq, Finset.sum_ite_eq']
private lemma mul_single_rev_mul_eq_sum (A B : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    A * Matrix.single (Fin.rev b) (Fin.rev a) (1 : ℂ) * B =
      ∑ c, ∑ d, (B.submatrix Fin.rev Fin.rev a c * A.submatrix Fin.rev Fin.rev d b) •
        Matrix.single (Fin.rev d) (Fin.rev c) (1 : ℂ) := by
  rw [conj_single_lemma, Finset.sum_comm]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun d => ?_
  refine Fintype.sum_equiv Fin.revPerm _ _ fun c => ?_
  simp [mul_comm]
private lemma toMK_inv_mul_and_mul_inv (g : KG ε) : toMK g⁻¹ * toMK g = 1 ∧ toMK g * toMK g⁻¹ = 1 := by
  have hg : toMK g ∈ Kset ε := g.2
  simp only [Kset, Set.mem_setOf_eq] at hg
  rw [Ps1.toMK_inv_eq]
  refine ⟨?_, ?_⟩
  · first
      | simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hg.1
      | simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hg.1
  · first
      | simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hg.1
      | simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hg.1
private lemma submatrix_rev_mul_eq_one_of_mul_eq_one (M N : Matrix (Fin n) (Fin n) ℂ) (h : M * N = 1) :
    M.submatrix Fin.rev Fin.rev * N.submatrix Fin.rev Fin.rev = 1 := by
  have e := Matrix.submatrix_mul_equiv M N (Fin.revPerm : Fin n → Fin n) Fin.revPerm
    (Fin.revPerm : Fin n → Fin n)
  rw [h, Matrix.submatrix_one_equiv] at e
  first
    | exact e
    | simpa [Fin.revPerm] using e
end ReciprocityTheory.ChartRestriction.DS.S7
end
end

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ComplexOrder ContDiff ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {ε : Fin n → Bool} {Λ : Fin n → ℝ}
namespace ReciprocityTheory.ChartRestriction.DS.S7
theorem _root_.solution (T : KType ε Λ) (μ : Fin n → ℤ) (lam : Fin n → ℝ) (hμ : IsMu lam μ) :
    ∃ U : Set (Matrix (Fin n) (Fin n) ℂ), IsOpen U ∧ posSet n ⊆ U ∧ DifferentiableOn ℂ (psM T μ) U ∧
      ∀ z ∈ U, ∀ k : ℕ,
        opGelfand (fun a b => Lhol (Matrix.single a b (1 : ℂ))) k (psM T μ) z =
            ((-1 : ℂ) ^ k * gval (icShift lam) k) • psM T μ z ∧
          opGelfand (fun a b => Lhol (Matrix.single (Fin.rev b) (Fin.rev a) (1 : ℂ))) k (psM T μ) z =
            gval (icShift (-lam)) k • psM T μ z := by
  haveI := compactSpace_KG ε
  obtain ⟨U₀, hU₀o, hpos, -, hdiff, -⟩ := psM_holo T μ
  refine ⟨U₀ ∩ Ps1.Uset ε, hU₀o.inter Ps1.isOpen_Uset,
    fun z hz => ⟨hpos hz, Ps1.posSet_subset_Uset hz⟩, hdiff.mono Set.inter_subset_left,
    fun z hz k => ⟨?_, ?_⟩⟩
  · refine GPs.gelfand_Fint T μ _ k _ (fun g y hy => ?_) hz.2
    have hAB : toMK g⁻¹ * toMK g = 1 := by
      exact (toMK_inv_mul_and_mul_inv g).1
    have hBA : toMK g * toMK g⁻¹ = 1 := by
      exact (toMK_inv_mul_and_mul_inv g).2
    rw [GPs.gelfand_conj isOpen_omega _ (toMK g⁻¹) (toMK g) hAB hBA (toMK g⁻¹)ᵀ (toMK g)ᵀ
      (fun a b => conj_single_lemma _ _ a b)
      (by rw [← Matrix.transpose_mul, hBA, Matrix.transpose_one])
      (by rw [← Matrix.transpose_mul, hAB, Matrix.transpose_one]) (phiM_contDiffOn μ) k hy]
    exact (gelfand_phiM μ lam hμ k hy).1
  · refine GPs.gelfand_Fint T μ _ k _ (fun g y hy => ?_) hz.2
    have hAB : toMK g⁻¹ * toMK g = 1 := by
      exact (toMK_inv_mul_and_mul_inv g).1
    have hBA : toMK g * toMK g⁻¹ = 1 := by
      exact (toMK_inv_mul_and_mul_inv g).2
    rw [GPs.gelfand_conj isOpen_omega _ (toMK g⁻¹) (toMK g) hAB hBA
      ((toMK g).submatrix Fin.rev Fin.rev) ((toMK g⁻¹).submatrix Fin.rev Fin.rev)
      (fun a b => mul_single_rev_mul_eq_sum _ _ a b)
      (submatrix_rev_mul_eq_one_of_mul_eq_one _ _ hBA) (submatrix_rev_mul_eq_one_of_mul_eq_one _ _ hAB) (phiM_contDiffOn μ) k hy]
    exact (gelfand_phiM μ lam hμ k hy).2
end ReciprocityTheory.ChartRestriction.DS.S7
