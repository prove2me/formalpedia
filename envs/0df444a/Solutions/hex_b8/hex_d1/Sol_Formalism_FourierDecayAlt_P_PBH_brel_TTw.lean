-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.brel_TTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:55:29.464158+00:00
-- url     : https://prove2.me/submissions/50023860-93ee-4341-b296-a8509bc003fe

import Definitions.hex_fd.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableEmbeddingLevM
import Definitions.hex_33.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockRelationTwistedHeight
import Theorems.hex_40.hex_ba.Thm_Formalism_FourierDecayAlt_P_PBH_brel_mul
import Theorems.hex_bf.hex_77.Thm_Formalism_FourierDecayAlt_P_PBH_brel_lift0
import Theorems.hex_d6.hex_74.Thm_Formalism_FourierDecayAlt_P_PBH_block_relation_height
import Theorems.hex_c9.hex_68.Thm_Formalism_FourierDecayAlt_P_PBH_block_relation_twisted_height

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {T : V →ₗ[ℂ] V'}
  {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution {QQ : ℂ → Wd.M2 (Pr V)} {QQ' : ℂ → Wd.M2 (Pr V')} (hQ : ∀ Y, MRel T (QQ Y) (QQ' Y)) :
    ∀ (w : List (Wd.Letter ℂ S)) (Y : ℂ), BRel T (Wd.TTw QQ w Y) (Wd.TTw QQ' w Y)
  | [], Y => by
    unfold Wd.TTw; exact brel_lift0 (hQ Y)
  | l :: w, Y => by
    unfold Wd.TTw
    split_ifs
    · exact brel_mul (solution hQ w Y) (block_relation_height _ _)
    · exact brel_mul (block_relation_twisted_height _ _) (solution hQ w Y)
end Formalism.FourierDecayAlt.P.PBH
