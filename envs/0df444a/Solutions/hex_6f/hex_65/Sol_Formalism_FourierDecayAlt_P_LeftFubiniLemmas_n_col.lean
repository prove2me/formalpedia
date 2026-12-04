-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LeftFubiniLemmas.n_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:44:55.038229+00:00
-- url     : https://prove2.me/submissions/1b7dd50c-87fa-4701-8c3b-5b0603529e6d

import Definitions.hex_bf.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffBumpG
import Definitions.hex_fc.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightCosetActionMeasurePreserving
import Definitions.hex_1d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBZero
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p m : ℕ}
namespace Formalism.FourierDecayAlt.P.LeftFubiniLemmas
theorem _root_.solution (nn : B.Mat k (p + m)) (hn : nn ∈ Nset k (p + m)) (b : Fin p) (c : Fin (2 * (p + m) + k + 1))
    (hc : b.val ≤ c.val) : nn c ⟨b.val, by omega⟩ = if c.val = b.val then 1 else 0 := by
  have h := hn.2.1 ⟨b.val, by omega⟩ c hc
  have e : eI k (p + m) ⟨b.val, by omega⟩ = ⟨b.val, by omega⟩ := rfl
  rw [e] at h
  rw [h]
  by_cases hcb : c.val = b.val
  · rw [if_pos (Fin.ext hcb), if_pos hcb]
  · rw [if_neg (fun h' => hcb (congrArg Fin.val h')), if_neg hcb]
end Formalism.FourierDecayAlt.P.LeftFubiniLemmas
