-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.arel_RRw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:04:58.999547+00:00
-- url     : https://prove2.me/submissions/ef2b1414-fe83-45e0-83d6-2d6389ff7ec8

import Definitions.hex_fd.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableEmbeddingLevM
import Definitions.hex_33.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockRelationTwistedHeight
import Theorems.hex_68.hex_3b.Thm_Formalism_FourierDecayAlt_P_PBH_arel_one
import Theorems.hex_3b.hex_5c.Thm_Formalism_FourierDecayAlt_P_PBH_arel_mul
import Theorems.hex_2b.hex_d4.Thm_Formalism_FourierDecayAlt_P_PBH_brel_transpose
import Theorems.hex_00.hex_a3.Thm_Formalism_FourierDecayAlt_P_PBH_arel_ins
import Theorems.hex_b8.hex_d1.Thm_Formalism_FourierDecayAlt_P_PBH_brel_TTw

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
    ∀ w : List (Wd.Letter ℂ S), ARel T (Wd.RRw QQ w) (Wd.RRw QQ' w)
  | [] => by unfold Wd.RRw; exact arel_one
  | l :: w => by
    unfold Wd.RRw
    refine arel_mul (solution hQ w) (arel_ins _ ?_)
    split_ifs
    · exact brel_TTw hQ w _
    · exact brel_transpose (brel_TTw hQ w _)
end Formalism.FourierDecayAlt.P.PBH
