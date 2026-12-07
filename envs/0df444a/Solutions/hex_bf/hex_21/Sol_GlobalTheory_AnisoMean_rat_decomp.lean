-- Prove2me | solution 1 for GlobalTheory.AnisoMean.rat_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:08:52.786613+00:00
-- url     : https://prove2.me/submissions/19fb7e21-ef2d-4d20-916d-f04a350f9f7a

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_15.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittTowerRestrictionUnipotentRadicalInvariantStatement
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertieStatement
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_bb.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AnisotropicTermsMeanZeroUnipotentRadical
import Theorems.hex_d4.hex_6a.Thm_GlobalTheory_AnisoMean_frame_identity
import Theorems.hex_bd.hex_12.Thm_GlobalTheory_AnisoMean_rationalMatrix_decomposition_isotropicFrame
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AnisoMean
variable {D : D7}
local infixl:70 " ⬝ " => HMul.hMul
local notation "𝕚⟨" M "⟩" => (Matrix.map M (incA D) : Matrix _ _ (AE D))
namespace GlobalTheory.AnisoMean
theorem _root_.solution {V V' W : HSp D} {r : ℕ} {C C' : Matrix (Fin V.rank) (Fin r) D.host.E}
    {B : Matrix (Fin V.rank) (Fin V'.rank) D.host.E} (hs : IsIsoSplit V V' C B)
    (h1 : adj D C * V.gram * C' = 1) (h2 : adj D C' * V.gram * C' = 0) (h3 : adj D C' * V.gram * B = 0)
    (y : Matrix (Fin W.rank) (Fin r) D.host.E) (γ : GA D V)
    (hfix : Formalism.L2.Theta.mt V γ ⬝ C.map (incA D) = C.map (incA D))
    (u : Matrix (Fin V.rank) (Fin V.rank) D.host.E) (hu : Formalism.L2.Theta.mt V γ = u.map (incA D)) :
    ∃ (a : Matrix (Fin W.rank) (Fin V'.rank) D.host.E) (b : Matrix (Fin W.rank) (Fin r) D.host.E),
      (y * (adj D C' * V.gram)).map (incA D) ⬝ Formalism.L2.Theta.mt V γ =
        (y * (adj D C' * V.gram)).map (incA D) + midPart V V' W B (a.map (incA D)) +
          isoPart V W C (b.map (incA D)) := ⟨_, _, rationalMatrix_decomposition_isotropicFrame C C' B _ _ _ (frame_identity hs h1 h2 h3) y _ hfix u hu⟩
end GlobalTheory.AnisoMean
