-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCx4.ma_op_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:15:06.38941+00:00
-- url     : https://prove2.me/submissions/8a329ae5-5664-46a5-a18d-c1a872002a37

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Theorems.hex_e4.hex_29.Thm_Formalism_FourierDecayAlt_P_JCx2_pd_ccle_mono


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
theorem _root_.solution {d o d' o' : ℕ} (hd : d ≤ d') (ho : o ≤ o')
    {Θ : (Mat k r → (Wq →L[ℂ] Wp)) → Mat k r → (Wq →L[ℂ] Wp)} (h : maOp Wp Wq d o Θ) : maOp Wp Wq d' o' Θ := by
  have hdr : (d : ℝ) ≤ d' := by exact_mod_cast hd
  have hdn : ∀ (A : ℝ) (m : ℕ) (F : Mat k r → (Wq →L[ℂ] Wp)) (b : ℝ),
      CCle (A + d') (m + o') F b → CCle (A + d) (m + o) F b := fun A m F b hF =>
    pd_ccle_mono (by linarith) (by omega) hF
  have hin : ∀ (A : ℝ) (m : ℕ) (F : Mat k r → (Wq →L[ℂ] Wp)),
      InCC (A + d') (m + o') F → InCC (A + d) (m + o) F := fun A m F ⟨b, hb⟩ => ⟨b, hdn A m F b hb⟩
  refine ⟨fun A m => ?_, fun A m F F' c hF hF' => h.2.1 A m F F' c (hin A m F hF) (hin A m F' hF'),
    fun A m F F' hF hF' hE => h.2.2 A m F F' (hin A m F hF) (hin A m F' hF') hE⟩
  obtain ⟨K, hK0, hK⟩ := h.1 A m
  exact ⟨K, hK0, fun F b hF => hK F b (hdn A m F b hF)⟩
end Formalism.FourierDecayAlt.P.JCx4
