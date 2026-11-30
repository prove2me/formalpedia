-- Prove2me | solution 1 for GlobalTheory.Doubling.infMat_isometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:11:15.279627+00:00
-- url     : https://prove2.me/submissions/7e60d3db-bfca-4b89-8ec5-6d64f91fdb27

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisAdaptedToCartanInvolution
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Theorems.hex_33.hex_3f.Thm_GlobalTheory_AdelicU_eq_infProj
import Theorems.hex_79.hex_49.Thm_GlobalTheory_AdelicU_infMat_infProj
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
theorem _root_.solution (hθ : IsInfFam θ) (τ : D.what₂.Tau) (g : GA D V) :
    (infMat D.sp.cm.sig V.gram (θ τ) g)ᴴ * gramAt D V τ * infMat D.sp.cm.sig V.gram (θ τ) g = gramAt D V τ := by
  rw [eq_infProj hθ (embOverOf D τ) rfl, infMat_infProj V.gram (isCMExt_host D)]
  exact (archEquiv V.gram (isCMExt_host D) (embOverOf D τ) (projArch _ _ _ g)).2
end GlobalTheory.Doubling
