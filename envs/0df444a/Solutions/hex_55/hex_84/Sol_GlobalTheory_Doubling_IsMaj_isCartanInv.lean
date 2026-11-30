-- Prove2me | solution 1 for GlobalTheory.Doubling.IsMaj.isCartanInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:28:15.553227+00:00
-- url     : https://prove2.me/submissions/510d3015-8070-449f-b78e-696d73fbde26

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisAdaptedToCartanInvolution
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Theorems.hex_b8.hex_1f.Thm_GlobalTheory_Doubling_diagonal_sign_mul_self
import Theorems.hex_76.hex_0f.Thm_GlobalTheory_Doubling_diagonal_sign_conjTranspose
import Theorems.hex_b6.hex_e7.Thm_GlobalTheory_Doubling_isCartanInv_of_frame
import Theorems.hex_2e.hex_68.Thm_GlobalTheory_Doubling_compAt_mul_inv
import Theorems.hex_79.hex_2e.Thm_GlobalTheory_Doubling_isMaj_iff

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
variable {V : HSp D} {a : GL (Fin V.rank) (AE D)}
namespace GlobalTheory.Doubling
namespace IsMaj
theorem _root_.solution (h : IsMaj V a) (hθ : IsInfFam θ) (τ : D.what₂.Tau) :
    IsCartanInv (gramAt D V τ) (frameInv θ V a τ) := by
  obtain ⟨ε, hε⟩ := (isMaj_iff hθ).1 h τ
  exact isCartanInv_of_frame (compAt_mul_inv τ a) hε (diagonal_sign_mul_self ε) (diagonal_sign_conjTranspose ε)
end IsMaj
end GlobalTheory.Doubling
