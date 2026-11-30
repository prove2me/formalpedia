-- Prove2me | solution 1 for GlobalTheory.Amp.StabHaar.hm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:50:38.53788+00:00
-- url     : https://prove2.me/submissions/3ce0207a-93d7-449a-b495-a20407d2caf2

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LintegralInvEqOfBiInvariantMatGroup
import Definitions.hex_e4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar
variable {r : ℕ}
variable {k : ℕ}
variable {j : ℕ}
namespace GlobalTheory.Amp.StabHaar
theorem _root_.solution (B B' : Matrix (Fin r) (Fin (k + 1)) ℂ) (a b : Fin r) :
    hm B B' a b = (herm (Hb k) (B b) (B' a) - herm (Hb k) (B' b) (B a)) / 2 := by
  show (2⁻¹ : ℂ) * (herm (Hb k) (B b) (B' a) - herm (Hb k) (B' b) (B a)) = _
  ring
end GlobalTheory.Amp.StabHaar
