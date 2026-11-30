-- Prove2me | solution 1 for GlobalTheory.Proof.boundary_norm_zero_iff_open_compl.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:46:13.452731+00:00
-- url     : https://prove2.me/submissions/ae8d8acb-61aa-47bc-b621-dd6362f678ea

import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_a7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryNormZeroIffOpenCompl
import Theorems.hex_5b.hex_bc.Thm_GlobalTheory_Proof_boundary_norm_zero_iff_open_compl_sec_self_eq_zero_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.boundary_norm_zero_iff_open_compl
namespace GlobalTheory.Proof.boundary_norm_zero_iff_open_compl
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) {m : ℕ}
    (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X) :
    IsBoundary A L s D → (∀ i y, normSec (L i) (s i) y = 0 ↔ y ∈ D i) ∧ IsOpen (⋃ i, D i)ᶜ := by
  intro hB
  refine ⟨fun i y => ?_, ?_⟩
  · rw [normSec, mul_eq_zero, or_iff_left (Real.exp_pos _).ne', norm_eq_zero]
    exact sec_self_eq_zero_iff A (L i) (s i) D i (hB i).2.2.1 y
  · rw [isOpen_compl_iff]
    refine isClosed_iUnion_of_finite fun i => ?_
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨ψ, -, hyψ, -, σ, -, hD, -⟩ := (hB i).2.2.1 y
    have hDi := hD i
    cases hσ : σ i with
    | none =>
      refine ⟨ψ.source, fun y' hy' hy'D => ?_, ψ.open_source, hyψ⟩
      have : y' ∈ D i ∩ ψ.source := ⟨hy'D, hy'⟩
      rw [hDi] at this
      obtain ⟨j, hj, -⟩ := this.2
      rw [hσ] at hj; cases hj
    | some j =>
      refine ⟨ψ.source ∩ ψ ⁻¹' {z | z j ≠ 0}, fun y' hy' hy'D => ?_,
        ψ.continuousOn.isOpen_inter_preimage ψ.open_source
          (isOpen_ne_fun (continuous_apply j) continuous_const), ⟨hyψ, ?_⟩⟩
      · have : y' ∈ D i ∩ ψ.source := ⟨hy'D, hy'.1⟩
        rw [hDi] at this
        obtain ⟨j', hj', h0⟩ := this.2
        rw [hσ] at hj'; cases hj'
        exact hy'.2 h0
      · intro h0
        apply hy
        have : y ∈ {y ∈ ψ.source | ∃ k, σ i = some k ∧ ψ y k = 0} := ⟨hyψ, j, hσ, h0⟩
        rw [← hDi] at this
        exact this.1
end GlobalTheory.Proof.boundary_norm_zero_iff_open_compl
