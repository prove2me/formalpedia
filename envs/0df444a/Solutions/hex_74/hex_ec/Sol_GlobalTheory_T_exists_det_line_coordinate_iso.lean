-- Prove2me | solution 1 for GlobalTheory.T.exists_det_line_coordinate_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:52:12.49088+00:00
-- url     : https://prove2.me/submissions/3f0b11d7-772d-4ee7-a361-4b3008f666c2

import Mathlib
import Definitions.hex_51.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDetLineCoordinateIso
import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_4a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDetLineCoordinateIsoStatement
import Theorems.hex_94.hex_7c.Thm_GlobalTheory_detLine_coord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C : Type) [Field C] (O : Type) [CommRing O] [Algebra O C] (Λ : Type) [CommRing Λ] (h N : ℕ) (ρ : Λ → Matrix (Fin h) (Fin h) O) (σ : Λ →+* O) (q : eig C ρ σ ≃ₗ[C] (Fin N → C)), (∀ x, x ∈ quotLattice C ρ σ ↔ ∀ i, q x i ∈ (algebraMap O C).range) → ∃ δ : detLine C ρ σ N ≃ₗ[C] C, (∀ x : Fin N → eig C ρ σ, δ (exteriorPower.ιMulti C N x) = (Matrix.of fun i => q (x i)).det) ∧ ∀ w, w ∈ detLattice C ρ σ N ↔ δ w ∈ (algebraMap O C).range := by
  first | exact @GlobalTheory.detLine_coord | exact GlobalTheory.detLine_coord | (intros; apply GlobalTheory.detLine_coord <;> assumption)
end _root_.GlobalTheory.T
