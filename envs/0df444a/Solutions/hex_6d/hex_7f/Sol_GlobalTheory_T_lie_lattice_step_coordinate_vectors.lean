-- Prove2me | solution 1 for GlobalTheory.T.lie_lattice_step_coordinate_vectors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:44:09.336178+00:00
-- url     : https://prove2.me/submissions/fdac563e-7d08-42cd-a0ef-ac7684a877c6

import Mathlib
import Definitions.hex_89.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeStepCoordinateVectors
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepIdeal
import Definitions.hex_3a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LetterConjugation
import Definitions.hex_8a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeStepCoordinateVectorsStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_df.hex_a4.Thm_GlobalTheory_LieRead_stepVec_letters
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.LieRead
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (O : Setup D) (K : Type) [Field K] [NumberField K] (F : SemiFib K), F.P₀.g = (letters O.S.Dw).length → ∀ (τ : D.host.E →+* ℂ) (i : ℕ), i < O.S.Dw.mult τ → ∃ p : Fin (i + 1) → Fin F.P₀.g, Function.Injective p ∧ (∀ j : Fin (i + 1), stepVec O F τ j = Pi.single (p j) 1) ∧ (∀ v, stepCoef O F τ i v = v (p (Fin.last i))) ∧ stepLat O F τ (i + 1) = F.lieLat ⊓ (Submodule.span K (Set.range fun j => (Pi.single (p j) 1 : Fin F.P₀.g → K))).restrictScalars (𝓞 K) ∧ stepLat O F τ i = F.lieLat ⊓ (Submodule.span K (Set.range fun j : Fin i => (Pi.single (p j.castSucc) 1 : Fin F.P₀.g → K))).restrictScalars (𝓞 K) := by
  first | exact @GlobalTheory.LieRead.stepVec_letters | exact GlobalTheory.LieRead.stepVec_letters | (intros; apply GlobalTheory.LieRead.stepVec_letters <;> assumption)
end _root_.GlobalTheory.T
