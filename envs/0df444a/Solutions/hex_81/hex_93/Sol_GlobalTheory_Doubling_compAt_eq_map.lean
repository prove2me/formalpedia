-- Prove2me | solution 1 for GlobalTheory.Doubling.compAt_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:15:12.29299+00:00
-- url     : https://prove2.me/submissions/5dac15d6-3d94-464c-8de8-cc1c8ebd604b

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisAdaptedToCartanInvolution
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Theorems.hex_91.hex_52.Thm_GlobalTheory_Doubling_infProj_fst
import Theorems.hex_33.hex_3f.Thm_GlobalTheory_AdelicU_eq_infProj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct Matrix ComplexOrder
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.IndefR.Datum (IsCartanInv InfFam compAt)
open Formalism.MainNotions.StandardLattice (infMat)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {θ : InfFam D}
namespace GlobalTheory.Doubling
theorem _root_.solution (hθ : IsInfFam θ) (τ : D.what₂.Tau) {m n : ℕ} (y : Matrix (Fin m) (Fin n) (AE D)) :
    compAt θ τ y = (y.map (compInf _ _ (placeOf D τ))).map (infEmb (embOverOf D τ)) := by
  ext i j
  change θ τ (infPart D (y i j)) = infEmb (embOverOf D τ) (compInf _ _ (placeOf D τ) (y i j))
  rw [eq_infProj hθ (embOverOf D τ) rfl]
  exact infProj_fst _ _
end GlobalTheory.Doubling
