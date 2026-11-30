-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.frame_axioms_bessel_datum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:36:44.776584+00:00
-- url     : https://prove2.me/submissions/17b726ec-fe40-4ee1-b3f9-1b693dd34eb5

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_54.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalVolumePositivity
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Theorems.hex_60.hex_0e.Thm_Formalism_MainNotions_BridgeLemma_plEmb_gE
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_e5.hex_32.Thm_Formalism_MainNotions_S_rdE_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.S.LocalFrameAxioms Formalism.MainNotions.LocalBesselAndTopKernel Formalism.QuantumDeterminants NumberField IsDedekindDomain ValuativeRel
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {Cw : ℝ} (Y : LoopTie D large₂ X u u' Cw)
    (hT : 0 < Tr D u) (hT' : 0 < Tr D u') {L : LatticeDataWithDual D} (h : IsLatGLOB D L) :
    FrameAx D (gE D) L (fun v => localBesselDatumAtRealPlace Y hT hT' v) := by
  refine ⟨D.host.rdE, ⟨rdE_pos D, fun i s _ => (h i s).2.2⟩, fun v => ?_⟩
  have hr : (D.host.rdE : ℂ) ≠ 0 := by exact_mod_cast (rdE_pos D).ne'
  have h0 : ((D.host.g 0 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (D.host.g_prime 0).ne_zero
  have h1 : ((D.host.g 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (D.host.g_prime 1).ne_zero
  show (((2 * D.host.ka / ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) : ℝ) : ℂ)) = cPsi D (gE D) v / (D.host.rdE : ℂ)
  unfold cPsi
  rw [plEmb_gE]
  unfold Formalism.BasicNotions.Host.ka Formalism.BasicNotions.Host.v
  push_cast
  field_simp
  ring
end Formalism.MainNotions.BridgeLemma
