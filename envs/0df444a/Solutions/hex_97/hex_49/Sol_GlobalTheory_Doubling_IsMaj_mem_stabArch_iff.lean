-- Prove2me | solution 1 for GlobalTheory.Doubling.IsMaj.mem_stabArch_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:42:37.499744+00:00
-- url     : https://prove2.me/submissions/bd955220-e746-493b-a669-dd99d4671063

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisAdaptedToCartanInvolution
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Theorems.hex_b8.hex_1f.Thm_GlobalTheory_Doubling_diagonal_sign_mul_self
import Theorems.hex_19.hex_be.Thm_GlobalTheory_Doubling_unitary_iff_commute
import Theorems.hex_df.hex_9c.Thm_GlobalTheory_Doubling_mem_stabArch_iff_unitary
import Theorems.hex_81.hex_93.Thm_GlobalTheory_Doubling_compAt_eq_map
import Theorems.hex_2e.hex_68.Thm_GlobalTheory_Doubling_compAt_mul_inv
import Theorems.hex_79.hex_2e.Thm_GlobalTheory_Doubling_isMaj_iff
import Theorems.hex_bd.hex_34.Thm_GlobalTheory_Doubling_infMat_isometry
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_33.hex_3f.Thm_GlobalTheory_AdelicU_eq_infProj
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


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
theorem _root_.solution (h : IsMaj V a) (hθ : IsInfFam θ) (τ : D.what₂.Tau) (g : GA D V) :
    projArch D.sp.cm.sig V.gram (placeOf D τ) g ∈
        stabArch D.sp.cm.sig V.gram (placeOf D τ) (bc (compInf _ _ (placeOf D τ)) a) ↔
      Commute (infMat D.sp.cm.sig V.gram (θ τ) g) (frameInv θ V a τ) := by
  obtain ⟨ε, hε⟩ := (isMaj_iff hθ).1 h τ
  refine Iff.trans ?_ (unitary_iff_commute (compAt_mul_inv τ a) hε (diagonal_sign_mul_self ε) (infMat_isometry hθ τ g))
  rw [compAt_eq_map hθ, compAt_eq_map hθ, eq_infProj hθ (embOverOf D τ) rfl]
  exact mem_stabArch_iff_unitary (isCMExt_host D) (embOverOf D τ) V.gram a g
end IsMaj
end GlobalTheory.Doubling
