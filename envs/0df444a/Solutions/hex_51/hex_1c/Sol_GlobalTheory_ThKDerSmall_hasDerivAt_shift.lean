-- Prove2me | solution 1 for GlobalTheory.ThKDerSmall.hasDerivAt_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:17:09.94159+00:00
-- url     : https://prove2.me/submissions/7c3db3a9-436a-4bef-8b72-ce72e1ed2b06

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_71.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineCorrespondsToLineStatement
import Definitions.hex_fc.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineActionDerivativePureTensor
import Definitions.hex_a2.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtIntegralDominatedFamily
import Definitions.hex_c2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeftInvariantDual
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_15.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ImportsExtra
import Definitions.hex_57.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawUnfoldingPositive
import Definitions.hex_77.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftAlongRealLineBound
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_51.hex_17.Thm_GlobalTheory_FunObj_SquareTriple_of_forall
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_0f.hex_fb.Thm_GlobalTheory_RatWeilOp_IsOp_theta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.ThKDerSmall
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
namespace GlobalTheory.ThKDerSmall
theorem _root_.solution {γ : Multiplicative ℝ →* UA σ G.W.J} {Φ Φ₁}
    (hd : ∀ g h, HasDerivAt (fun s : ℝ => theta om' Φ g (h * γ (Multiplicative.ofAdd s))) (theta om' Φ₁ g h) 0)
    (g h) (s : ℝ) :
    HasDerivAt (fun r : ℝ => theta om' Φ g (h * γ (Multiplicative.ofAdd r)))
      (theta om' Φ₁ g (h * γ (Multiplicative.ofAdd s))) s := by
  have e0 : HasDerivAt (fun u : ℝ => theta om' Φ g (h * γ (Multiplicative.ofAdd s) * γ (Multiplicative.ofAdd u)))
      (theta om' Φ₁ g (h * γ (Multiplicative.ofAdd s))) (s - s) := by
    rw [sub_self]; exact hd g _
  have e := e0.comp_sub_const s s
  refine e.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
  show theta om' Φ g (h * γ (Multiplicative.ofAdd r)) =
    theta om' Φ g (h * γ (Multiplicative.ofAdd s) * γ (Multiplicative.ofAdd (r - s)))
  rw [mul_assoc, ← map_mul, ← ofAdd_add, add_sub_cancel]
end GlobalTheory.ThKDerSmall
