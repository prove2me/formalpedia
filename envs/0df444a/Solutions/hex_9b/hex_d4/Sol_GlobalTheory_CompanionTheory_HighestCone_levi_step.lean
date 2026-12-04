-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HighestCone.levi_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:26:45.371553+00:00
-- url     : https://prove2.me/submissions/50f575e2-f5b5-4c14-89b7-b17a855e0771

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_d8.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightMemCone
import Theorems.hex_0d.hex_75.Thm_GlobalTheory_CompanionTheory_HighestCone_letter_comm
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HighestCone
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {K : Fin n → Fin n → Module.End ℂ V}
namespace GlobalTheory.CompanionTheory.HighestCone
theorem _root_.solution (hg : Formalism.REAL.GlRel K) (lev : Fin n → ℕ) (C : Fin n → Fin n → Prop)
    (Y Z : Submodule ℂ V)
    (hmin : ∀ S : Submodule ℂ V, Y ≤ S →
      (∀ a b, lev a = lev b → ∀ v ∈ S, K a b v ∈ S) → Z ≤ S)
    (hZ : ∀ a b, lev a = lev b → ∀ v ∈ Z, K a b v ∈ Z) (hYZ : Y ≤ Z)
    (hC : ∀ a b c d, C a b → lev c = lev d → (b = c → C a d) ∧ (d = a → C c b))
    (hY : ∀ a b, C a b → ∀ y ∈ Y, K a b y ∈ Z) :
    ∀ a b, C a b → ∀ z ∈ Z, K a b z ∈ Z := by
  let S : Submodule ℂ V :=
    { carrier := {z | z ∈ Z ∧ ∀ a b, C a b → K a b z ∈ Z}
      add_mem' := fun {u w} hu hw => ⟨Z.add_mem hu.1 hw.1, fun a b h => by
        rw [map_add]; exact Z.add_mem (hu.2 a b h) (hw.2 a b h)⟩
      zero_mem' := ⟨Z.zero_mem, fun a b _ => by rw [map_zero]; exact Z.zero_mem⟩
      smul_mem' := fun r u hu => ⟨Z.smul_mem r hu.1, fun a b h => by
        rw [map_smul]; exact Z.smul_mem r (hu.2 a b h)⟩ }
  have hle : Z ≤ S := by
    refine hmin S (fun y hy => ⟨hYZ hy, fun a b h => hY a b h y hy⟩) ?_
    intro c d hcd v hv
    refine ⟨hZ c d hcd v hv.1, fun a b hab => ?_⟩
    rw [letter_comm hg a b c d v]
    refine Z.sub_mem (Z.add_mem (hZ c d hcd _ (hv.2 a b hab)) ?_) ?_
    · split_ifs with h
      · exact hv.2 a d ((hC a b c d hab hcd).1 h)
      · exact Z.zero_mem
    · split_ifs with h
      · exact hv.2 c b ((hC a b c d hab hcd).2 h)
      · exact Z.zero_mem
  intro a b hab z hz
  exact (hle hz).2 a b hab
end GlobalTheory.CompanionTheory.HighestCone
