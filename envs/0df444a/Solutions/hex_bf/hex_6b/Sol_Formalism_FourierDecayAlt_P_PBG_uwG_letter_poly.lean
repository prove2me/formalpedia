-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.uwG_letter_poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:49:22.475657+00:00
-- url     : https://prove2.me/submissions/b2ddf20b-dd9b-4173-ab70-5e684aed0b8c

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_55.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieDecompositionLocal
import Definitions.hex_83.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeadingTermIdentity
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_cd.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGLet
import Theorems.hex_89.hex_b1.Thm_Formalism_FourierDecayAlt_P_PBG_vLet_poly
import Theorems.hex_da.hex_0a.Thm_Formalism_FourierDecayAlt_P_PBG_uwG_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.CapelliWordSumExpansion Formalism.FourierDecayAlt.P.LieDecompositionLocal
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Classical
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (z z' : Fin (2 * r + k + 1) → ℂ) (j : ℕ) (hj : j ≤ r)
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution {F : B.Mat k r → E} (hF : B.CkOn ⊤ (B.GV k r) F) (w : List C.Letter)
    (e' : Wd.Ix (Fin w.length)) (g₀ : B.Mat k r) (hg₀ : g₀ ∈ GV k r) (hD : Dmin k r z z' g₀ ⟨j, by omega⟩ ≠ 0)
    (b : Bool) (e : Fin 2) :
    ∃ c : Fin (j + 1) → E, c (Fin.last j) = (if e = 0 then D.uwG k r z z' F j hj w e' g₀ else 0) ∧
      ∀ Y : ℝ, D.vLet k r z z' j hj (b, Y) e (D.uwG k r z z' F j hj w e') g₀ =
        ∑ l : Fin (j + 1), ((Y : ℂ) ^ (l : ℕ)) • c l :=
  vLet_poly hj z z' _ g₀ hg₀ hD (uwG_mem z z' j hj hF w e' g₀ hD hg₀) b e
end Formalism.FourierDecayAlt.P.PBG
