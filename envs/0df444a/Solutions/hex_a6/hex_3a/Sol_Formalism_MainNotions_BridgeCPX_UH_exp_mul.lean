-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCPX.UH_exp_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:24:44.060397+00:00
-- url     : https://prove2.me/submissions/6e9d5e37-b0ff-4f43-88b2-75f8756cc467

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
import Theorems.hex_e5.hex_4e.Thm_Formalism_MainNotions_BridgeCPX_mem_of_cj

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
open Formalism.MainNotions.BridgeLemma Formalism.MainNotions.PlaceDegreeData Formalism.BasicNotions
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Hm Pc : Matrix (Fin n) (Fin n) ℂ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace Formalism.MainNotions.BridgeCPX
theorem _root_.solution (hP : IsCay ε Hm Pc) {g X : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ Formalism.QuantumDeterminants.UH Hm)
    (hX : Xᴴ * Hm + Hm * X = 0) (t : ℝ) : NormedSpace.exp ((t : ℂ) • X) * g ∈ Formalism.QuantumDeterminants.UH Hm := by
  obtain ⟨γ, hγ⟩ := exists_UJ (cj_mem hP hg)
  apply mem_of_cj hP
  rw [cj_mul hP, cj_exp hP, cj_smul, ← hγ, ← umat_expG (cj_lie hP hX) t]
  exact umat_mem (expG ε (cj Pc X) t * γ)
end Formalism.MainNotions.BridgeCPX
