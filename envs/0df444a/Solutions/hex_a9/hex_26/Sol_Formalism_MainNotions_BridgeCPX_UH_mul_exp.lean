-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCPX.UH_mul_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:24:58.850377+00:00
-- url     : https://prove2.me/submissions/0c57ca75-94f1-4e03-afd2-127055bce91a

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
import Theorems.hex_73.hex_01.Thm_Formalism_MainNotions_BridgeCPX_umat_expG
import Theorems.hex_15.hex_cd.Thm_Formalism_MainNotions_BridgeCPX_cj_mul
import Theorems.hex_12.hex_72.Thm_Formalism_MainNotions_BridgeCPX_cj_mem
import Theorems.hex_cb.hex_05.Thm_Formalism_MainNotions_BridgeCPX_cj_lie
import Theorems.hex_dc.hex_2c.Thm_Formalism_MainNotions_BridgeCPX_cj_exp
import Theorems.hex_66.hex_01.Thm_Formalism_MainNotions_BridgeCPX_cj_smul
import Theorems.hex_d1.hex_57.Thm_Formalism_MainNotions_BridgeCPX_exists_UJ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace ContDiff Convolution
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCPX
open Formalism.MainNotions.S Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Hm Pc : Matrix (Fin n) (Fin n) ℂ}
namespace Formalism.MainNotions.BridgeCPX
theorem _root_.solution (hP : IsCay ε Hm Pc) {g X : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ Formalism.QuantumDeterminants.UH Hm)
    (hX : Xᴴ * Hm + Hm * X = 0) (t : ℝ) :
    ∃ γ : UJ ε, umat γ = cj Pc g ∧
      cj Pc (g * NormedSpace.exp ((t : ℂ) • X)) = umat (γ * expG ε (cj Pc X) t) := by
  obtain ⟨γ, hγ⟩ := exists_UJ (cj_mem hP hg)
  refine ⟨γ, hγ, ?_⟩
  show _ = umat γ * umat (expG ε (cj Pc X) t)
  rw [cj_mul hP, cj_exp hP, cj_smul, hγ, umat_expG (cj_lie hP hX)]
end Formalism.MainNotions.BridgeCPX
