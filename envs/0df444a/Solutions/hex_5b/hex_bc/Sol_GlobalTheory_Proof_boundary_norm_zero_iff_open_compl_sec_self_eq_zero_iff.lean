-- Prove2me | solution 1 for GlobalTheory.Proof.boundary_norm_zero_iff_open_compl.sec_self_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:35:34.334438+00:00
-- url     : https://prove2.me/submissions/46794597-deb0-4bbb-94cb-fb24c956821b

import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_a7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryNormZeroIffOpenCompl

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
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    {m : ℕ} (L : LocPot X) (s : X → X → ℂ) (D : Fin m → Set X) (i : Fin m)
    (h : IsSNC A L s (Pi.single i 1) D) (y : X) : s y y = 0 ↔ y ∈ D i := by
  obtain ⟨ψ, -, hy, -, σ, -, hD, u, -, hu, hs⟩ := h y
  have hmem : y ∈ D i ↔ ∃ j, σ i = some j ∧ ψ y j = 0 := by
    have := Set.ext_iff.mp (hD i) y
    simpa [hy] using this
  rw [hs y hy, Finset.prod_eq_single i, hmem, mul_eq_zero]
  · simp only [hu y hy, false_or]
    cases σ i <;> simp
  · intro k _ hk
    cases σ k <;> simp [Pi.single_apply, hk]
  · intro hi; exact absurd (Finset.mem_univ i) hi
end GlobalTheory.Proof.boundary_norm_zero_iff_open_compl
