-- Prove2me | solution 1 for BN.GramAux.exists_rankTwo_writing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:40:34.40849+00:00
-- url     : https://prove2.me/submissions/bda2668a-b6b4-4b5e-800d-e686abbf4038

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c5.hex_f8.Def_BN_Spectral_Weighted
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram
import Theorems.hex_d6.hex_93.Thm_BN_GramAux_eigenvectorBasis_dotProduct_self
import Theorems.hex_f9.hex_88.Thm_BN_GramAux_eigenvectorBasis_dotProduct
import Theorems.hex_91.hex_fa.Thm_BN_IsCompletelyPositive_isHermitian
import Theorems.hex_ab.hex_8c.Thm_BN_IsTotallyNonneg_apply
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_7d.hex_48.Thm_BN_configExtendx_castSucc
import Theorems.hex_ec.hex_be.Thm_BN_configExtendx_last
import Theorems.hex_b4.hex_c1.Thm_BN_idxY_eq_iff
import Theorems.hex_cd.hex_10.Thm_BN_idxY_ne_idxZ
import Theorems.hex_7b.hex_2f.Thm_BN_idxY_ne_idxZ0
import Theorems.hex_aa.hex_92.Thm_BN_idxZ_eq_iff
import Theorems.hex_a8.hex_56.Thm_BN_idxZ_ne_idxZ0
import Theorems.hex_e2.hex_a6.Thm_BN_isHermitian_eq_sum_smul_vecMulVec
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_7e.hex_4f.Thm_BN_row3_one
import Theorems.hex_d4.hex_d7.Thm_BN_row3_two
import Theorems.hex_fe.hex_48.Thm_BN_row3_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
import Theorems.hex_00.hex_60.Thm_BN_yVec_zero
import Theorems.hex_1f.hex_54.Thm_BN_z0_one
import Theorems.hex_b0.hex_45.Thm_BN_z0_zero
import Theorems.hex_19.hex_4c.Thm_BN_zVec_one
import Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
import Theorems.hex_5c.hex_37.Thm_P2M_BN_configExtend__castSucc_089b21209123
import Theorems.hex_e6.hex_b4.Thm_P2M_BN_configExtend__last_25fc774a4db8
attribute [local simp] BN.cVec_one
attribute [local simp] BN.cVec_two
attribute [local simp] BN.cVec_zero
attribute [local simp] BN.configExtendx_castSucc
attribute [local simp] BN.configExtendx_last
attribute [local simp] BN.idxY_eq_iff
attribute [local simp] BN.idxY_ne_idxZ
attribute [local simp] BN.idxY_ne_idxZ0
attribute [local simp] BN.idxZ_eq_iff
attribute [local simp] BN.idxZ_ne_idxZ0
attribute [local simp] BN.posPart_apply
attribute [local simp] BN.row3_one
attribute [local simp] BN.row3_two
attribute [local simp] BN.row3_zero
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two
attribute [local simp] BN.v_zero
attribute [local simp] BN.yVec_one
attribute [local simp] BN.yVec_zero
attribute [local simp] BN.z0_one
attribute [local simp] BN.z0_zero
attribute [local simp] BN.zVec_one
attribute [local simp] BN.zVec_zero
attribute [local simp] P2M_BN_configExtend__castSucc_089b21209123
attribute [local simp] P2M_BN_configExtend__last_25fc774a4db8



set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
open BN.GramAux
open Finset
open scoped InnerProductSpace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
set_option linter.unusedSectionVars false
noncomputable section
namespace BN.GramAux
theorem _root_.solution [Nontrivial n] {X : Matrix n n ℝ}
    (hX : X.PosSemidef) (hr : X.rank ≤ 2) :
    ∃ (u v : n → ℝ) (α β : ℝ),
      0 ≤ β ∧ β ≤ α ∧ u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ u ⬝ᵥ v = 0 ∧
        X = α • vecMulVec u u + β • vecMulVec v v := by
  let hA := hX.isHermitian
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let i0 : n := e ⟨0, Fintype.card_pos⟩
  let i1 : n := e ⟨1, Fintype.one_lt_card⟩
  let u : n → ℝ := hA.eigenvectorBasis i0
  let v : n → ℝ := hA.eigenvectorBasis i1
  let α := hA.eigenvalues i0
  let β := hA.eigenvalues i1
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val (e.injective h)
    exact Nat.zero_ne_one this
  have hβ : 0 ≤ β := hX.eigenvalues_nonneg i1
  have hβα : β ≤ α := by
    have : hA.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩ ≤
        hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
      hA.eigenvalues₀_antitone (Fin.zero_le _)
    simpa [α, β, i0, i1, e, IsHermitian.eigenvalues] using this
  have hu : u ⬝ᵥ u = 1 := eigenvectorBasis_dotProduct_self hA i0
  have hv : v ⬝ᵥ v = 1 := eigenvectorBasis_dotProduct_self hA i1
  have huv : u ⬝ᵥ v = 0 := eigenvectorBasis_dotProduct hA hne
  have htail (k : n) (hk0 : k ≠ i0) (hk1 : k ≠ i1) : hA.eigenvalues k = 0 := by
    by_contra hnz
    have hkpos : 0 < hA.eigenvalues k :=
      lt_of_le_of_ne (hX.eigenvalues_nonneg k) (Ne.symm hnz)
    have h0 : e.symm k ≠ ⟨0, Fintype.card_pos⟩ := by
      intro h
      apply hk0
      simpa [i0, e] using (e.apply_symm_apply k).symm.trans (congrArg e h)
    have h1 : e.symm k ≠ ⟨1, Fintype.one_lt_card⟩ := by
      intro h
      apply hk1
      simpa [i1, e] using (e.apply_symm_apply k).symm.trans (congrArg e h)
    have hval : 2 ≤ (e.symm k).val := by
      have : (e.symm k).val ≠ 0 ∧ (e.symm k).val ≠ 1 :=
        ⟨fun h ↦ h0 (Fin.ext h), fun h ↦ h1 (Fin.ext h)⟩
      omega
    have h0pos : 0 < hA.eigenvalues i0 := by
      have : hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≥ hA.eigenvalues₀ (e.symm k) :=
        hA.eigenvalues₀_antitone (Fin.zero_le _)
      have : α ≥ hA.eigenvalues k := by
        simpa [α, i0, e, IsHermitian.eigenvalues] using this
      exact lt_of_lt_of_le hkpos this
    have h1pos : 0 < hA.eigenvalues i1 := by
      have : hA.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩ ≥ hA.eigenvalues₀ (e.symm k) :=
        hA.eigenvalues₀_antitone
          (Fin.le_iff_val_le_val.mpr (by
            change 1 ≤ (e.symm k).val
            omega))
      have : β ≥ hA.eigenvalues k := by
        simpa [β, i1, e, IsHermitian.eigenvalues] using this
      exact lt_of_lt_of_le hkpos this
    have hsubset :
        ({i0, i1, k} : Finset n) ⊆
          univ.filter (fun j ↦ hA.eigenvalues j ≠ 0) := by
      intro j hj
      simp only [mem_insert, mem_singleton] at hj
      simp only [mem_filter, mem_univ, true_and]
      rcases hj with rfl | rfl | rfl
      · exact h0pos.ne'
      · exact h1pos.ne'
      · exact hnz
    have hcard3 : ({i0, i1, k} : Finset n).card = 3 := by
      have h01 : i0 ∉ ({i1, k} : Finset n) := by
        simp [mem_insert, mem_singleton, hne, hk0.symm]
      have h1k : i1 ∉ ({k} : Finset n) := by
        simp [mem_singleton, hk1.symm]
      rw [card_insert_of_notMem h01, card_insert_of_notMem h1k, card_singleton]
    have hle := card_le_card hsubset
    have hfilter :
        (univ.filter (fun j ↦ hA.eigenvalues j ≠ 0)).card =
          Fintype.card {j // hA.eigenvalues j ≠ 0} :=
      (Fintype.card_subtype _).symm
    have hrank : Fintype.card {j // hA.eigenvalues j ≠ 0} ≤ 2 := by
      rwa [← hA.rank_eq_card_non_zero_eigs]
    omega
  refine ⟨u, v, α, β, hβ, hβα, hu, hv, huv, ?_⟩
  have hx :
      X = ∑ k, hA.eigenvalues k •
        vecMulVec (hA.eigenvectorBasis k : n → ℝ)
          (hA.eigenvectorBasis k : n → ℝ) := by
    simpa [IsHermitian.eigenvectorUnitary_col_eq] using
      isHermitian_eq_sum_smul_vecMulVec hA
  have hdecomp :=
    (sum_add_sum_compl ({i0, i1} : Finset n)
      (fun k => hA.eigenvalues k •
        vecMulVec (hA.eigenvectorBasis k : n → ℝ)
          (hA.eigenvectorBasis k : n → ℝ))).symm
  have hpair :
      ∑ k ∈ ({i0, i1} : Finset n),
          hA.eigenvalues k •
            vecMulVec (hA.eigenvectorBasis k : n → ℝ)
              (hA.eigenvectorBasis k : n → ℝ) =
        α • vecMulVec u u + β • vecMulVec v v := by
    rw [sum_pair hne]
  have hrest :
      ∑ k ∈ ({i0, i1} : Finset n)ᶜ,
          hA.eigenvalues k •
            vecMulVec (hA.eigenvectorBasis k : n → ℝ)
              (hA.eigenvectorBasis k : n → ℝ) =
        0 := by
    refine sum_eq_zero fun k hk ↦ ?_
    have hk' : k ≠ i0 ∧ k ≠ i1 := by
      simpa [mem_compl, mem_insert, mem_singleton] using hk
    simp [htail k hk'.1 hk'.2]
  rw [hx, hdecomp, hpair, hrest, add_zero]
end BN.GramAux
