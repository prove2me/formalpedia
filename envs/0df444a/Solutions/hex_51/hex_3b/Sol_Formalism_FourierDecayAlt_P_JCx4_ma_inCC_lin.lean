-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCx4.ma_inCC_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:41:16.210153+00:00
-- url     : https://prove2.me/submissions/acdf1af3-9324-4739-bda8-31d7e4ff2b8f

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Theorems.hex_1f.hex_8c.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_CCle_add
import Theorems.hex_eb.hex_b0.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_CCle_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCx4
open Formalism.FourierDecayAlt.P.BetaSesquilinearity Formalism.FourierDecayAlt.P.JCx2
variable {k r : ℕ} (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {Wp Wq}
namespace Formalism.FourierDecayAlt.P.JCx4
theorem _root_.solution {A : ℝ} {m : ℕ} {F F' : Mat k r → (Wq →L[ℂ] Wp)} (c : ℂ) (hF : InCC A m F)
    (hF' : InCC A m F') : InCC A m (F + c • F') := by
  obtain ⟨a, ha⟩ := hF
  obtain ⟨b, hb⟩ := hF'
  exact ⟨a + ‖c‖ * b, CCle_add ha (CCle_smul c hb)⟩
end Formalism.FourierDecayAlt.P.JCx4
