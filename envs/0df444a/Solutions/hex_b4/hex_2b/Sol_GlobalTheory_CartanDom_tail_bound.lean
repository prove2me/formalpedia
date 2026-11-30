-- Prove2me | solution 1 for GlobalTheory.CartanDom.tail_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:38:37.776744+00:00
-- url     : https://prove2.me/submissions/3beab6d7-ca32-49cd-b402-f07bcbc3d9ba

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_a7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardValLt
import Definitions.hex_43.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanDecompositionDominanceLocalField
import Theorems.hex_21.hex_aa.Thm_GlobalTheory_CartanDom_val_det_le_one
import Theorems.hex_5c.hex_d7.Thm_GlobalTheory_CartanDom_minor_mul_int
import Theorems.hex_9d.hex_fe.Thm_GlobalTheory_CartanDom_minor_int_mul
import Theorems.hex_08.hex_8b.Thm_GlobalTheory_CartanDom_KO_int
import Theorems.hex_be.hex_ee.Thm_GlobalTheory_CartanDom_val_torus_prod
import Theorems.hex_23.hex_34.Thm_GlobalTheory_CartanDom_tail_diag
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_7d.hex_e9.Thm_GlobalTheory_GLDoubling_val_torusElt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
open GlobalTheory GlobalTheory.CartanDom
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CartanDom
theorem _root_.solution {N : ℕ} (ϖ : kˣ) (hϖ : valuation k (ϖ : k) = uniformizer k) (μ ν ε : Fin N → ℤ)
    (hμ : Antitone μ) (hε : Antitone ε) (g : GL (Fin N) k)
    (hg : ∃ κ ∈ KO k (Fin N), ∃ κ' ∈ KO k (Fin N), g = κ * torusElt k (Fin N) ϖ ε * κ')
    (hmain : ∃ κ ∈ KO k (Fin N), ∃ κ' ∈ KO k (Fin N),
      torusElt k (Fin N) ϖ μ * g = κ * torusElt k (Fin N) ϖ ν * κ') (j : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ (i : ℕ) < j), μ i +
        ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ (i : ℕ) < j), ε i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ (i : ℕ) < j), ν i := by
  by_cases hj : j < N
  swap
  · have : Finset.univ.filter (fun i : Fin N => ¬ (i : ℕ) < j) = ∅ := by
      ext i; simp; omega
    rw [this]
    simp
  obtain ⟨κ, hκ, κ', hκ', rfl⟩ := hg
  obtain ⟨κ₁, hκ₁, κ₁', hκ₁', h1⟩ := hmain
  have hw1 : valuation k (ϖ : k) < 1 := hϖ ▸ uniformizer_lt_one
  have hw0 : 0 < valuation k (ϖ : k) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ϖ.ne_zero)
  have hA : ∀ f h : {i : Fin N // ¬ (i : ℕ) < j} → Fin N,
      valuation k (((torusElt k (Fin N) ϖ ε).1 * κ'.1).submatrix f h).det ≤
        valuation k (ϖ : k) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ (i : ℕ) < j), ε i) * 1 := by
    intro f h
    rw [val_torusElt]
    exact tail_diag ϖ hϖ ε hε j hj κ'.1 1 (fun f h => val_det_le_one _ (fun a b => KO_int hκ' _ _)) f h
  have hB : ∀ f h : {i : Fin N // ¬ (i : ℕ) < j} → Fin N,
      valuation k ((κ * torusElt k (Fin N) ϖ ε * κ').1.submatrix f h).det ≤
        valuation k (ϖ : k) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ (i : ℕ) < j), ε i) * 1 := by
    intro f h
    rw [Units.val_mul, Units.val_mul, mul_assoc]
    exact minor_int_mul _ _ _ (KO_int hκ) hA f h
  have hC : ∀ f h : {i : Fin N // ¬ (i : ℕ) < j} → Fin N,
      valuation k ((torusElt k (Fin N) ϖ μ * (κ * torusElt k (Fin N) ϖ ε * κ')).1.submatrix f h).det ≤
        valuation k (ϖ : k) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ (i : ℕ) < j), μ i) *
          (valuation k (ϖ : k) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ (i : ℕ) < j), ε i) * 1) := by
    intro f h
    rw [Units.val_mul (torusElt k (Fin N) ϖ μ), val_torusElt]
    exact tail_diag ϖ hϖ μ hμ j hj _ _ hB f h
  have e : torusElt k (Fin N) ϖ ν =
      κ₁⁻¹ * (torusElt k (Fin N) ϖ μ * (κ * torusElt k (Fin N) ϖ ε * κ')) * κ₁'⁻¹ := by
    rw [h1]; group
  have hD : ∀ f h : {i : Fin N // ¬ (i : ℕ) < j} → Fin N,
      valuation k ((torusElt k (Fin N) ϖ ν).1.submatrix f h).det ≤
        valuation k (ϖ : k) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ (i : ℕ) < j), μ i) *
          (valuation k (ϖ : k) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ (i : ℕ) < j), ε i) * 1) := by
    intro f h
    rw [e, Units.val_mul, Units.val_mul]
    exact minor_mul_int _ _ _ (KO_int (inv_mem hκ₁')) (minor_int_mul _ _ _ (KO_int (inv_mem hκ₁)) hC) f h
  have hE := hD Subtype.val Subtype.val
  rw [val_torusElt, submatrix_diagonal _ _ Subtype.val_injective, det_diagonal] at hE
  simp only [Function.comp_apply] at hE
  rw [val_torus_prod, mul_one, ← zpow_add₀ hw0.ne'] at hE
  have hle := (zpow_le_zpow_iff_right_of_lt_one₀ hw0 hw1).1 hE
  rwa [← Finset.sum_subtype (Finset.univ.filter (fun i : Fin N => ¬ (i : ℕ) < j)) (fun i => by simp) ν] at hle
end GlobalTheory.CartanDom
