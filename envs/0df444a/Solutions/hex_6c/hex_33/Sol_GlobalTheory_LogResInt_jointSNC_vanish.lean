-- Prove2me | solution 1 for GlobalTheory.LogResInt.jointSNC_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:08:55.0248+00:00
-- url     : https://prove2.me/submissions/08b0275a-3203-4926-b7a3-c45764e052ba

import Mathlib
import Definitions.hex_fe.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedOfIsAnalyticSubset
import Definitions.hex_6d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasHoloImmOfFiniteClosedCover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogResInt
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions
noncomputable section
namespace GlobalTheory.LogResInt
theorem _root_.solution {n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {B : FinHolAtlas n Y} {μ : Y → X} {q r : ℕ} {L : Fin q → LocPot X} {t : Fin q → X → X → ℂ}
    {W : Fin r → Set Y} {e : Fin q → Fin r → ℕ} (hsnc : IsJointSNC B μ L t W e) {k : Fin r}
    {i : Fin q} (hik : 1 ≤ e i k) {w : Y} (hw : w ∈ W k) : t i (μ w) (μ w) = 0 := by
  obtain ⟨χ, -, hwχ, κ, -, hWχ, hsec⟩ := hsnc w
  obtain ⟨a, ha, hχa⟩ := ((hWχ k).le ⟨hw, hwχ⟩).2
  obtain ⟨-, u, -, -, heq⟩ := hsec i
  rw [heq w hwχ]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k) ?_)
  simp only [ha, hχa]
  exact zero_pow (by omega)
end GlobalTheory.LogResInt
