-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.QQA.slice_cpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:54:29.157488+00:00
-- url     : https://prove2.me/submissions/ffb4ff19-a972-4784-8698-32a52fbedece

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_2f.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRadAdj
import Definitions.hex_37.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSQQAdj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix ContDiff InnerProductSpace ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE Formalism.FourierDecayAlt.P.CutSE.QQA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.CutSE
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.CutSE.QQA
theorem _root_.solution {Ψ : RadSp k r z z' π π'} (hΨ : RTest Ψ) (c : Fin r → ℂ) :
    ∃ Kc : Set (Mx k r), IsCompact Kc ∧ Kc ⊆ Qx5.Dp k r z z' ∧
      ∀ g, g ∉ Kc → (Ψ : Fn k r (Wq →L[ℂ] Wp)) c g = 0 := by
  obtain ⟨K, hK, hKD, h0⟩ := hΨ
  refine ⟨Prod.snd '' (K ∩ Prod.fst ⁻¹' {c}),
    (hK.inter_right (isClosed_singleton.preimage continuous_fst)).image continuous_snd, ?_,
    fun g hg => h0 (c, g) fun hcg => hg ⟨(c, g), ⟨hcg, rfl⟩, rfl⟩⟩
  rintro _ ⟨x, ⟨hxK, -⟩, rfl⟩
  exact (hKD hxK).2.2
end Formalism.FourierDecayAlt.P.CutSE.QQA
