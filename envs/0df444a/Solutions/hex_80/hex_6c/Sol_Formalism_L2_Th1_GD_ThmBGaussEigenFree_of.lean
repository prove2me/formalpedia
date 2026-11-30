-- Prove2me | solution 1 for Formalism.L2.Th1.GD.ThmBGaussEigenFree_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:58:28.575211+00:00
-- url     : https://prove2.me/submissions/1bddce74-f386-4921-9311-679ea295f96d

import Definitions.hex_75.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementJ
import Definitions.hex_36.hex_d7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_EigenFinal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom IsSelfDual Th alphaQ kernel4)
open Formalism.L2.Th1.Top (IsLatH phC)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.A (logSer expSer)
open Formalism.L2.Th1.G (betaPair)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.DworkPowerSeriesWeights (JetsIntegral jetPair jetPairPoly minorProd)
namespace Formalism.L2.Th1.GD
theorem _root_.solution (hN : LocNormFree) (h : ThmBGaussEigenLoc) : ThmBGaussEigenFree := by
  intro a₀ b₀ c₀ dK ha hdK lam hlam hcmok n _ _ hm Λ g₀ hLat
  obtain ⟨κ, k1, k2, k3, hκ⟩ := hN a₀ b₀ c₀ dK ha hdK lam hlam hcmok n hm Λ g₀ hLat
  refine ⟨κ, k1, k2, k3, ?_⟩
  intro θ hθ hten p _ hd ι hW
  exact h a₀ b₀ c₀ dK ha hdK lam hlam hcmok n hm Λ hLat.2.1 hLat.2.2.1 θ hθ p hd ι hW (hκ θ hθ hten p ι)
end Formalism.L2.Th1.GD
