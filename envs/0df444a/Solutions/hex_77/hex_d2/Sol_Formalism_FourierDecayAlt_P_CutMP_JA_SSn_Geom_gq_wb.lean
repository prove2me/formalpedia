-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.gq_wb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:49:57.929092+00:00
-- url     : https://prove2.me/submissions/d2a27007-d220-4084-b3d2-914373981545

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_35.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDecomposition
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Theorems.hex_c1.hex_86.Thm_Formalism_FourierDecayAlt_P_BigCellDecomposition_bigCell_one_fixes_vector
import Theorems.hex_1b.hex_10.Thm_Formalism_FourierDecayAlt_P_bruhat_big_cell_factorization


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Matrix Formalism.REAL Formalism.QuantumDeterminants PI.UnitaryGroupMassFormula.GsFr
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
variable (z z' : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ) (μ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
theorem _root_.solution {v : Fin (2 * r + k + 1) → ℂ} (hv : inWb k r v) :
    bigCell k r c μ *ᵥ v = B2.embWb k r μ *ᵥ v := by
  rw [(Formalism.FourierDecayAlt.P.bruhat_big_cell_factorization k r c μ).2, ← mulVec_mulVec, Formalism.FourierDecayAlt.P.BigCellDecomposition.bigCell_one_fixes_vector hv c]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
