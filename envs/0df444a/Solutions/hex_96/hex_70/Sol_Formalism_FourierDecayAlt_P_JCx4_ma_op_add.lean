-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCx4.ma_op_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:14:58.756813+00:00
-- url     : https://prove2.me/submissions/a89f8fe5-4848-4286-b9fd-68e318cdb009

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Theorems.hex_1f.hex_8c.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_CCle_add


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
theorem _root_.solution {d o : ℕ} {Θ₁ Θ₂ : (Mat k r → (Wq →L[ℂ] Wp)) → Mat k r → (Wq →L[ℂ] Wp)}
    (h₁ : maOp Wp Wq d o Θ₁) (h₂ : maOp Wp Wq d o Θ₂) : maOp Wp Wq d o (fun F g => Θ₁ F g + Θ₂ F g) := by
  refine ⟨fun A m => ?_, fun A m F F' c hF hF' g hg => ?_, fun A m F F' hF hF' hE g hg => ?_⟩
  · obtain ⟨K₁, hK₁, h1⟩ := h₁.1 A m
    obtain ⟨K₂, hK₂, h2⟩ := h₂.1 A m
    refine ⟨K₁ + K₂, add_nonneg hK₁ hK₂, fun F b hF => ?_⟩
    rw [add_mul]
    exact Formalism.FourierDecayAlt.P.BetaSesquilinearity.CCle_add (h1 F b hF) (h2 F b hF)
  · show Θ₁ (F + c • F') g + Θ₂ (F + c • F') g = (Θ₁ F g + Θ₂ F g) + c • (Θ₁ F' g + Θ₂ F' g)
    rw [h₁.2.1 A m F F' c hF hF' g hg, h₂.2.1 A m F F' c hF hF' g hg, smul_add]
    abel
  · show Θ₁ F g + Θ₂ F g = Θ₁ F' g + Θ₂ F' g
    rw [h₁.2.2 A m F F' hF hF' hE g hg, h₂.2.2 A m F F' hF hF' hE g hg]
end Formalism.FourierDecayAlt.P.JCx4
